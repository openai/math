module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Couplet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Armed

/-!
# Double packing: matrix test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
open CategoryTheory Log Pack

structure Rack (C : Context) (R : Type*) [Ring R] where
  plot : Plot R
  pal : Support ℝ R
  w : Pool C → Window R
  armed : Armed plot pal w

variable {C : Context} {R S : Type*} [Ring R] [Ring S] {r : Rack C R}

structure Strand (r : Rack C R) where
  x : Pool C → ℕ → Raw R
  X : Pool C → Raw R
  p : ∀ P, Patch (r.w P) (x P) (X P)
  aligned : Aligned r.plot r.pal r.w x X p

structure Change (r : Rack C R) (S : Type*) [Ring S] where
  plot : Plot S
  pal : Support ℝ S
  hom : PlotHom r.plot plot
  live : ∀ s x, x ∈ r.pal s → hom.f x ∈ pal s
  armed : Armed plot pal (fun P => (r.w P).map hom.f)

abbrev Change.rack (g : Change r S) : Rack C S := ⟨_,_,_, g.armed⟩

abbrev Change.out (g : Change r S) (a : Strand r) : Strand g.rack :=
  ⟨_,_,_,a.aligned.baseChange g.hom g.live⟩

abbrev mat (X Y Z T : Raw R) :=
  Matrix (Z.shape * T.shape : Log.Shape) (X.shape * Y.shape : Log.Shape) R

abbrev Turn {w : Window R} {x y : ℕ → Raw R} {X Y : Raw R}
    (p : Patch w x X) (q : Patch w y Y) (S T : Raw R) :=
  Encodes w (by exact fun j => p.tint j.1) (by exact fun j => q.tint j.1)
    (fun i => mkron (p.enc i).matrix S.proj)
    (fun i => mkron (q.enc i).matrix T.proj)

variable (z : Duo C) (a b c d : Strand r)

abbrev Tiles := ∀ i j, mat (a.x z.P i) (b.x z.Q j) (c.x z.P i) (d.x z.Q j)

abbrev Cloth := mat (a.X z.P) (b.X z.Q) (c.X z.P) (d.X z.Q)

/-- Double packing: right first, then left. -/
def Loom (s : Tiles z a b c d) (t : Cloth z a b c d) : Prop :=
  ∃ m, (∀ i, Stitch (a.x z.P i) (c.x z.P i) (b.p z.Q) (d.p z.Q) (s i) (m i)) ∧
    Turn (a.p z.P) (c.p z.P) (b.X z.Q) (d.X z.Q) m t

variable {z a b c d} {s : Tiles z a b c d} {t : Cloth z a b c d}

lemma Loom.change (g : Change r S) (h : Loom z a b c d s t) :
    Loom z (g.out a) (g.out b) (g.out c) (g.out d)
      (fun i j => (s i j).map g.hom.f) (t.map g.hom.f) := by
  obtain ⟨m,v,u⟩ := h
  refine ⟨_, fun i => ?_, (u.map g.hom.f).congr
    (fun _ => Knot.push_mkron ..) (fun _ => Knot.push_mkron ..) (fun _ => rfl) rfl⟩
  exact ((v i).map g.hom.f).congr (fun _ => Knot.push_mkron ..)
    (fun _ => Knot.push_mkron ..) (fun _ => rfl) rfl

lemma Loom.comp {e f : Strand r} {s' : Tiles z c d e f} {t' : Cloth z c d e f}
    (h : Loom z a b c d s t) (g : Loom z c d e f s' t') :
    Loom z a b e f (fun i j => s' i j * s i j) (t' * t) := by
  obtain ⟨m,v,u⟩ := h
  obtain ⟨n,w,k⟩ := g
  exact ⟨_, fun i => (v i).comp (w i), u.comp k⟩

variable {ι : Type*} [Fintype ι]

private lemma enc_sum {m n : Log.Shape} {u v : ℕ → Log.Shape} {w : Window R}
    {s : m → Tint} {t : n → Tint} {e : ∀ i, Matrix m (u i) R} {g : ∀ i, Matrix n (v i) R}
    {A : ι → ∀ i, Matrix (v i) (u i) R} {B : ι → Matrix n m R}
    (h : ∀ k, Encodes w s t e g (A k) (B k)) :
    Encodes w s t e g (fun i => ∑ k, A k i) (∑ k, B k) where
  loc i a b := by
    rw [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (h k).loc i a b
  glob i a b := by
    rw [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (h k).glob i a b
  square i := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    ext a b
    simp only [rs_apply, Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => congrArg (· a b) ((h k).square i)

lemma Loom.sum {s : ι → Tiles z a b c d} {t : ι → Cloth z a b c d}
    (h : ∀ k, Loom z a b c d (s k) (t k)) :
    Loom z a b c d (fun i j => ∑ k, s k i j) (∑ k, t k) := by
  choose m v u using h
  exact ⟨_, fun i => enc_sum (fun k => v k i), enc_sum u⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
