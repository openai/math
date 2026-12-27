module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Mirror

/-!
# External products and uniqueness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
open CategoryTheory Log Pack

variable {C : Context} {R : Type*} [Ring R] {r : Rack C R}
variable {z : Duo C} {a b c d : Strand r}

/-- Single packing, with support on pool. -/
structure Thread (P : Pool C) (a c : Strand r) (g : ∀ i, a.x P i ⟶ c.x P i)
    (G : a.X P ⟶ c.X P) : Prop where
  has : (a.p P).Has (c.p P) g G
  loc : ∀ i, (g i).over (r.pal P.supp)
  glob : G.over (r.pal P.supp)

private lemma locPool (a : Strand r) (P : Pool C) (i) : (a.x P i).over (r.pal P.supp) :=
  fun _ _ => r.pal.mono (P.root_subset i) (a.aligned.loc.over (P,i) _ _)

lemma Thread.id (P : Pool C) (a : Strand r) :
    Thread P a a (fun _ => 𝟙 _) (𝟙 _) :=
  ⟨.id _, fun i => (locPool a P i).id, (a.aligned.glob.over P).id⟩

lemma cross (z : Duo C) (r : Rack C R) :
    Cross (r.pal z.P.supp) (r.pal z.Q.supp) (r.pal z.supp) :=
  ⟨r.pal.mono Set.subset_union_left, r.pal.mono Set.subset_union_right,
    r.pal.commute z.apart⟩

lemma scaleE {m n k l : Log.Shape} (w : Window R) (t : m → Tint) (i)
    (C : Matrix m n R) (D : Matrix k l R) :
    rs (w.e (fun j => t j.1) i) (mkron C D) = mkron (rs (w.e t i) C) D :=
  scale_left (w.e t i) C D

variable {g : ∀ i, a.x z.P i ⟶ c.x z.P i} {G : a.X z.P ⟶ c.X z.P}
  (hg : Thread z.P a c g G)
include hg

private lemma turn {H : b.X z.Q ⟶ d.X z.Q} (hH : H.over (r.pal z.Q.supp)) :
    Turn (a.p z.P) (c.p z.P) (b.X z.Q) (d.X z.Q)
      (fun i => mkron (g i).matrix H.matrix) (mkron G.matrix H.matrix) where
  loc i := ((r.armed.away _ _ z.apart.symm).d_slide hH i).mirror (hg.has.loc i)
  glob i := ((r.armed.away _ _ z.apart.symm).e_slide hH _ i).mirror (hg.has.glob i)
  square i := by
    rw [(cross z r).mul _ _ _ _ ((a.aligned.over z.P).1 i) hH,
      (cross z r).mul _ _ _ _ (hg.loc i) (d.aligned.glob.over z.Q),
      H.right_matrix, H.left_matrix]
    rw [scaleE, scaleE, hg.has.square]

lemma Thread.prod {h : ∀ j, b.x z.Q j ⟶ d.x z.Q j} {H : b.X z.Q ⟶ d.X z.Q}
    (hh : Thread z.Q b d h H) :
    Loom z a b c d (fun i j => mkron (g i).matrix (h j).matrix) (mkron G.matrix H.matrix) :=
  ⟨_, fun i => hh.has.stitch (cross z r) (r.armed.away _ _ z.apart)
    (locPool a z.P i) (hg.loc i) (d.aligned.over z.Q) hh.glob, turn hg hh.glob⟩

omit hg

lemma Loom.eq {s s' : Tiles z a b c d} {t t' : Cloth z a b c d}
    (h : Loom z a b c d s t) (h' : Loom z a b c d s' t')
    (full : mkron (a.X z.P).proj (b.X z.Q).proj = 1) (hs : ∀ i j, s i j = s' i j) :
    t = t' := by
  obtain ⟨m,v,u⟩ := h
  obtain ⟨n,w,k⟩ := h'
  have mid (i) :
      m i * mkron (a.x z.P i).proj (b.X z.Q).proj =
      n i * mkron (a.x z.P i).proj (b.X z.Q).proj := by
    refine (v i).eq_mul (w i) (r.armed.sep _) (hs i) _
      (fun j => mkron (a.x z.P i).proj ((b.p z.Q).dec j).matrix) fun j => ?_
    have scale := ((r.armed.away _ _ z.apart).e_slide (locPool a z.P i) (b.p z.Q).tint j)
    rw [(cross z r).mul _ _ _ _ (locPool a z.P i) ((b.aligned.over z.Q).1 j),
      Proj.proj_idem, scale.scale, scale.scale, Patch.enc_dec]
  have e := turn (z := z) (Thread.id z.P a) (b.aligned.glob.over z.Q).id
  have e' := (e.comp u).eq_mul (e.comp k) (r.armed.sep _) mid
    (mkron (a.X z.P).proj (b.X z.Q).proj)
    (fun i => mkron ((a.p z.P).dec i).matrix (b.X z.Q).proj) (fun i => by
      rw [(cross z r).mul _ _ _ _ ((a.aligned.over z.P).2 i) (b.aligned.glob.over z.Q),
        Proj.proj_idem, scaleE, scaleE, Patch.enc_dec])
  simpa only [Proj.Hom.matrix_id, full, Matrix.mul_one] using e'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
