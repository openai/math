module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HdrPlot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {I J : Type} {b : Budget I} {s t : I → Set ℝ}
local notation "L" => C.R.W.plotAQ
local notation "M" => C.R.paletteAQ.live

/-- A joint finite formula comes from rational entries with control. -/
def Drops (C : Context) (b : Budget I) (s : I → Set ℝ) (f : I → ∀ p, C.R.F p) : Prop :=
  ∃ g, C.R.W.plotAQ.Tame b g ∧ (∀ i, g i ∈ C.R.paletteAQ.live (s i)) ∧
    ∀ i p, C.R.af p (g i) = f i p

namespace Drops

variable {f g : I → ∀ p, C.R.F p}

lemma congr (h : Drops C b s f) (e : ∀ i p, f i p = g i p) : Drops C b s g :=
  (show f = g from funext₂ e) ▸ h

lemma mono (h : Drops C b s f) (e : s ≤ t) : Drops C b t f := by
  obtain ⟨x,a,c,d⟩ := h
  exact ⟨x,a,fun i => (M).mono (e i) (c i),d⟩

lemma inter (h : Drops C b s f) (k : Drops C b t f) :
    Drops C b (fun i => s i ∩ t i) f := by
  obtain ⟨x,a,c,d⟩ := h
  obtain ⟨y,_,v,r⟩ := k
  have e : x = y := funext fun i => C.R.af_injective default ((d i default).trans (r i default).symm)
  subst y
  exact ⟨x,a,fun i => by
    change _ ∈ C.R.aqSupport (physical _)
    rw [physical_inter, C.R.aqSupport_inter]; exact ⟨c i,v i⟩,d⟩

lemma mul (h : Drops C b s f) (k : Drops C b s g) :
    Drops C b s (fun i p => f i p * g i p) := by
  obtain ⟨x,a,c,d⟩ := h
  obtain ⟨y,b,v,r⟩ := k
  exact ⟨x*y,(L).mul a b,fun i => mul_mem (c i) (v i),by simp [d,r]⟩

lemma sum {k : I → Log.Shape} (l : b.Fits k)
    (F : ∀ i, k i → ∀ p, C.R.F p)
    (h : Drops C (b.comp Sigma.fst) (s ∘ Sigma.fst)
      (fun j : Σ i, k i => F j.1 j.2)) :
    Drops C b s (fun i p => ∑ u, F i u p) := by
  obtain ⟨x,a,c,d⟩ := h
  exact ⟨_,(L).sum (fun i j => x ⟨i,j⟩) l a,fun i => sum_mem (fun j _ => c ⟨i,j⟩),
    fun _ _ => by rw [map_sum]; simp only [d]⟩

end Drops

abbrev Seen (C : Context) (b : Budget I) (s : I → Set ℝ) :=
  C.R.W.plotAQ.ShowsObj b (C.R.paletteAQ.live ∘ s)

abbrev Sight (C : Context) (b : Budget I) (s : I → Set ℝ)
    {X Y : I → Raw C.R.W.AQ} (f : ∀ i, X i ⟶ Y i) :=
  C.R.W.plotAQ.Shows b (C.R.paletteAQ.live ∘ s) f

variable {X Y : I → Raw C.R.W.AQ}

lemma sight_drops {f : ∀ i, X i ⟶ Y i} (h : Sight C b s f)
    (y : ∀ i, (Y i).shape) (x : ∀ i, (X i).shape) :
    Drops C b s (fun i p => ((f i).toFinite p).matrix (y i) (x i)) :=
  ⟨_,h.good.entry y x,fun i => h.over i (y i) (x i),fun _ _ => rfl⟩

lemma matrix_drops {m n : I → Log.Shape} (α : b.Fits m) (β : b.Fits n)
    (A : ∀ i p, Matrix (m i) (n i) (C.R.F p))
    (h : ∀ {J : Type} (r : J → I) (x : ∀ j, m (r j)) (y : ∀ j, n (r j)),
      Drops C (b.comp r) (s ∘ r) (fun j p => A (r j) p (x j) (y j))) :
    ∃ a : ∀ i, Matrix (m i) (n i) C.R.W.AQ, (L).Good b a ∧ (∀ i u v, a i u v ∈ M (s i)) ∧
      ∀ i p, (a i).map (C.R.af p) = A i p := by
  obtain ⟨g,t,k,e⟩ := h (J := Σ i, m i × n i) Sigma.fst (·.2.1) (·.2.2)
  exact ⟨fun i => Matrix.of fun u v => g ⟨i,u,v⟩, ⟨α,β,t⟩, fun i u v => k ⟨i,u,v⟩,
    fun i p => Matrix.ext fun u v => e ⟨i,u,v⟩ p⟩

lemma drops_sight (α : b.Fits fun i => (X i).shape) (β : b.Fits fun i => (Y i).shape)
    (F : ∀ i p, (X i).toFinite p ⟶ (Y i).toFinite p)
    (h : ∀ {J : Type} (r : J → I) (y : ∀ j, (Y (r j)).shape) (x : ∀ j, (X (r j)).shape),
      Drops C (b.comp r) (s ∘ r) (fun j p => (F (r j) p).matrix (y j) (x j))) :
    ∃ f, Sight C b s (X := X) (Y := Y) f ∧ ∀ i p, (f i).toFinite p = F i p := by
  obtain ⟨a,t,k,e⟩ := matrix_drops β α (fun i p => (F i p).matrix) h
  refine ⟨fun i => Raw.hom (a i) ?_ ?_, ⟨k,t⟩, fun i p => Proj.Hom.ext_matrix (e i p)⟩
  all_goals
    apply Matrix.map_injective (C.R.af_injective default)
    beta_reduce
    rw [Matrix.map_mul,e]
  · exact (F i _).right_matrix
  · exact (F i _).left_matrix

lemma arrow_ext {X Y : Raw C.R.W.AQ} (p : Nat.Primes) (f g : X ⟶ Y)
    (h : f.toFinite p = g.toFinite p) : f = g :=
  Proj.Hom.ext_matrix (Matrix.map_injective (C.R.af_injective p) (congrArg Proj.Hom.matrix h))


abbrev Plus (C : Context) (p : Nat.Primes) := (C.R.paletteFPlus p).live

variable {d : Nat.Primes → Log.Shape}

/-- Array of vectors of entries; dR index last. -/
structure Profile (C : Context) (d : Nat.Primes → Log.Shape) (s : I → Set ℝ) where
  slot : I → Type
  vec : ∀ i, slot i → ∀ p, d p → C.R.F p
  over : ∀ i x p k, vec i x p k ∈ Plus C p (s i)

def Laced (b : Budget I) (A : Profile C d s) (B : Profile C d t) : Prop :=
  ∀ {J : Type} (r : J → I) (x : ∀ j, A.slot (r j)) (y : ∀ j, B.slot (r j)),
    Drops C (b.comp r) (fun j => s (r j) ∪ t (r j)) (fun j p =>
      ∑ k, A.vec (r j) (x j) p k * B.vec (r j) (y j) p k)

lemma Laced.symm {A : Profile C d s} {B : Profile C d t} (h : Laced b A B)
    (hd : ∀ i, Disjoint (s i) (t i)) : Laced b B A := by
  intro J r y x
  refine ((h r x y).mono (fun _ => (Set.union_comm _ _).le)).congr fun j p =>
    Finset.sum_congr rfl fun k _ => ?_
  exact ((Plus C p).commute (hd (r j)) _ (A.over (r j) (x j) p k) _ (B.over (r j) (y j) p k)).eq

structure Socket (C : Context) (d : Nat.Primes → Log.Shape)
    (b : Budget I) (s : I → Set ℝ) where
  row : Profile C d s
  col : Profile C d s
  size : I → Log.Shape
  fits : b.Fits size
  entry : ∀ i, size i → row.slot i
  entry' : ∀ i, size i → col.slot i
  ortho i p (k l : d p) :
    ∑ j, row.vec i (entry i j) p k * col.vec i (entry' i j) p l =
      if k = l then 1 else 0

private lemma thru {R n m : Type*} [Ring R] [Fintype m] [DecidableEq m] [Fintype n]
    (f g : n → m → R) (x y : m → R)
    (h : ∀ k l, ∑ i, f i k * g i l = if k = l then 1 else 0) :
    ∑ i, (∑ k, x k * f i k) * (∑ l, g i l * y l) = ∑ k, x k * y k := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [← mul_assoc, ← Finset.sum_mul,h]
  simp

abbrev waters (P : I → Pool C) (i : I) := (P i).supp

lemma Laced.snake {A : Profile C d s} {B : Profile C d t}
    (hs : ∀ i, (s i).Countable) (ht : ∀ i, (t i).Countable)
    (h : ∀ P : I → Pool C,
      (∀ i, Disjoint (s i) (P i).supp) →
      (∀ i, Disjoint (t i) (P i).supp) →
      ∃ z : Socket C d b (waters P), Laced b A z.row ∧ Laced b z.col B) :
    Laced b A B := by
  intro J r x y
  let u i := s i ∪ t i
  have k (P : I → Pool C) (hd : ∀ i, Disjoint (u i) (P i).supp) :
      Drops C (b.comp r) (fun j => u (r j) ∪ (P (r j)).supp) (fun j p =>
        ∑ n, A.vec (r j) (x j) p n * B.vec (r j) (y j) p n) := by
    obtain ⟨z,a,c⟩ := h P (fun i => (hd i).mono_left Set.subset_union_left)
      (fun i => (hd i).mono_left Set.subset_union_right)
    let m j := z.size (r j)
    let F (j : J) (l : m j) (p : Nat.Primes) :=
      (∑ n, A.vec (r j) (x j) p n * z.row.vec (r j) (z.entry (r j) l) p n) *
      (∑ n, z.col.vec (r j) (z.entry' (r j) l) p n * B.vec (r j) (y j) p n)

    refine (Drops.sum (z.fits.comp r) F ?_).congr (fun j p => thru
      (fun l => z.row.vec (r j) (z.entry _ l) p)
      (fun l => z.col.vec (r j) (z.entry' _ l) p) _ _ (z.ortho (r j) p))
    let r' (a : Σ j, m j) := r a.1
    exact ((a r' (fun v => x v.1) (fun v => z.entry _ v.2)).mono (fun _ =>
      Set.union_subset_union_left _ Set.subset_union_left)).mul
      ((c r' (fun v => z.entry' _ v.2) (fun v => y v.1)).mono (fun _ =>
        Set.union_subset Set.subset_union_right
          (Set.subset_union_right.trans Set.subset_union_left)))
  choose Q d using fun i => Pool.exists_disjoint C ((hs i).union (ht i))
  have k' n := k (fun i => (Q i).sub n)
    (fun i => (d i).symm.mono_right ((Q i).sub_supp n))
  refine ((k' 0).inter (k' 1)).mono (fun j => ?_)
  rintro v ⟨a,c⟩
  rcases a with a|a
  · exact a
  rcases c with c|c
  · exact c
  exact (Set.disjoint_left.mp ((Q (r j)).sub_disjoint Nat.zero_ne_one) a c).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
