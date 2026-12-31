module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic

/-! Cost and size identities from the price laws. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
variable {A B D E : Ports C} {L : Type} [Finite L] {F : Format (H × ℝ) L} {s : L → ℝ}

namespace Price.Law

variable {p : Price C H} (hp : p.Law good)
include hp

theorem pre_cost {f g} (hf : Allowed good A B F s f) (a : D.Good good) (hg : Runs D A g) :
    p.val D B F s (fun i => g ≫ₐ f i) ≤ p.cost D A g + p.val A B F s f := by
  have ht := Allowed.trivial (H × ℝ) a hf.source hg
  refine le_trans (le_of_eq ?_) (hp.seq ht hf)
  exact hp.reindex (ht.seq hf) (Equiv.punitProd L) (by simp) (by simp) (by simp)

theorem post_cost {f g} (hf : Allowed good A B F s f) (a : D.Good good) (hg : Runs B D g) :
    p.val A D F s (fun i => f i ≫ₐ g) ≤ p.val A B F s f + p.cost B D g := by
  have ht := Allowed.trivial (H × ℝ) hf.target a hg
  refine le_trans (le_of_eq ?_) (hp.seq hf ht)
  exact hp.reindex (hf.seq ht) (Equiv.prodPUnit L) (by simp) (by simp) (by simp)

variable {t : ℝ} {c d : ℝ≥0}

theorem cost_of_at (a : A.Good good) (b : B.Good good) (ha : A.At t c) (hb : B.At t d) (f) :
    p.cost A B f = p.size c d f := by
  unfold Price.cost
  rw [Subsingleton.elim Format.triv (.single (0, t))]
  rw [hp.instant _ _ a b ha hb]
  simp

theorem size_scalar (c d) (f) : p.size c d f = p.scalar f :=
  (hp.cost_of_at .one .one (.one (t := 0)) .one f).symm

theorem cost_seq (a : A.Good good) (b : B.Good good) (d : D.Good good)
    {f g} (hf : Runs A B f) (hg : Runs B D g) :
    p.cost A D (f ≫ₐ g) ≤ p.cost A B f + p.cost B D g :=
  hp.post_cost (.trivial _ a b hf) d hg

theorem cost_tensor (a : A.Good good) (b : B.Good good) (d : D.Good good) (e : E.Good good)
    {f g} (hf : Runs A B f) (hg : Runs D E g) :
    p.cost (A ⊗ₚ D) (B ⊗ₚ E) (f ⊗ₐ g) = p.cost A B f + p.cost D E g := by
  have u := Allowed.trivial (H × ℝ) a b hf
  have v := Allowed.trivial (H × ℝ) d e hg
  refine Eq.trans ?_ (hp.tensor u v)
  exact hp.reindex (u.tensor v) (Equiv.prodPUnit Unit) (by simp) (by simp) (by simp)


theorem cost_id (a : A.Good good) : p.cost A A (aid _) ≤ 0 := by
  induction A using Ports.induction with
  | one => exact hp.unit.le
  | leaf =>
    rw [hp.cost_of_at a a .leaf .leaf]
    exact hp.size_id (hp.good_obj a) _
  | pair A B ha hb =>
    have e := hp.cost_tensor a.left a.left a.right a.right (Runs.id A) (Runs.id B)
    simp at e
    exact le_trans e.le (add_nonpos (ha a.left) (hb a.right))

theorem cost_rewire (a : A.Good good) {e} (h : Rewire A B e) : p.cost A B e.hom ≤ 0 := by
  refine le_trans (le_of_eq ?_) (hp.cost_id a)
  simpa [IsoA.refl] using hp.rewire (.trivial _ a a (Runs.id A)) (.refl A) h

theorem size_rewire (a : A.Good good) {e} (h : Rewire A B e)
    (ha : A.At t c) (hb : B.At t d) : p.size c d e.hom ≤ 0 := by
  rw [← hp.cost_of_at a ((h.good_iff good).mp a) ha hb]
  exact hp.cost_rewire a h

variable {X Y Z T : C}

theorem size_seq (hx : good X) (hy : good Y) (hz : good Z)
    (c d e) (f : Mor X Y) (g : Mor Y Z) :
    p.size c e (f ≫ₐ g) ≤ p.size c d f + p.size d e g :=
  hp.cost_seq (.leaf hx) (.leaf hy) (.leaf hz)
    (.instant .leaf .leaf f) (.instant .leaf .leaf g)

theorem size_tensor (hx : good X) (hy : good Y) (hz : good Z) (ht : good T)
    (c d) (f : Mor X Y) (g : Mor Z T) :
    p.size c d (f ⊗ₐ g) = p.size c d f + p.size c d g := by
  exact (hp.cost_of_at (.pair (.leaf hx) (.leaf hz)) (.pair (.leaf hy) (.leaf ht))
    (.pair .leaf .leaf) (.pair .leaf .leaf) _).symm.trans
      (hp.cost_tensor (.leaf hx) (.leaf hy) (.leaf hz) (.leaf ht)
        (.instant .leaf .leaf f) (.instant .leaf .leaf g))

theorem size_zero (hx : good X) (hy : good Y) (c d) : p.size c d (0 : Mor X Y) = ⊥ :=
  hp.zero (.leaf hx) (.leaf hy) (.const _)

theorem size_neg (hx : good X) (hy : good Y) (c d) (f : Mor X Y) :
    p.size c d (-f) = p.size c d f :=
  hp.neg (.trivial _ (.leaf hx) (.leaf hy) (.instant .leaf .leaf f))

theorem size_finsum (hx : good X) (hy : good Y) (c d)
    {ι : Type} [Finite ι] (f : ι → Mor X Y) :
    p.size c d (∑ᶠ i, f i) ≤ ⨆ i, p.size c d (f i) := by
  have h := hp.sum_le (A := .leaf X 0 c) (B := .leaf Y 0 d) (F := .triv)
    (s := 0) (fun i (_ : Unit) => f i) {(0,0)} (.leaf hx) (.leaf hy) (.const _)
    (fun _ _ => .instant .leaf .leaf _) (fun _ => Finset.mem_singleton_self _)
    (fun _ => Finset.mem_singleton_self _) (fun _ _ _ _ => trivial)
  rw [hp.width_singleton, Tensor.soft, ite_eq_right (lt_irrefl _)] at h
  exact h

theorem size_add (hx : good X) (hy : good Y) (c d) (f g : Mor X Y) :
    p.size c d (f + g) ≤ max (p.size c d f) (p.size c d g) := by
  have h := hp.size_finsum hx hy c d (fun i : Bool => if i then f else g)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h
  exact h.trans (ciSup_le (by rintro (_|_); exact le_max_right ..; exact le_max_left ..))

theorem size_tAssoc (hx : good X) (hy : good Y) (hz : good Z) (c) :
    p.size c c (tAssoc X Y Z).hom ≤ 0 :=
  hp.size_rewire (.pair (.pair (.leaf hx) (.leaf hy)) (.leaf hz))
    (Rewire.assoc (.leaf X 0 c) (.leaf Y 0 c) (.leaf Z 0 c))
    (.pair (.pair .leaf .leaf) .leaf) (.pair .leaf (.pair .leaf .leaf))

theorem size_tAssoc_inv (hx : good X) (hy : good Y) (hz : good Z) (c) :
    p.size c c (tAssoc X Y Z).inv ≤ 0 :=
  hp.size_rewire (.pair (.leaf hx) (.pair (.leaf hy) (.leaf hz)))
    (Rewire.assoc (.leaf X 0 c) (.leaf Y 0 c) (.leaf Z 0 c)).symm
    (.pair .leaf (.pair .leaf .leaf)) (.pair (.pair .leaf .leaf) .leaf)

theorem size_tBraid (hx : good X) (hy : good Y) (c) :
    p.size c c (tBraid X Y).hom ≤ 0 :=
  hp.size_rewire (.pair (.leaf hx) (.leaf hy))
    (Rewire.braid (.leaf X 0 c) (.leaf Y 0 c))
    (.pair .leaf .leaf) (.pair .leaf .leaf)

theorem size_tBraid_inv (hx : good X) (hy : good Y) (c) :
    p.size c c (tBraid X Y).inv ≤ 0 :=
  hp.size_rewire (.pair (.leaf hy) (.leaf hx))
    (Rewire.braid (.leaf X 0 c) (.leaf Y 0 c)).symm
    (.pair .leaf .leaf) (.pair .leaf .leaf)

theorem size_tLUnit (hx : good X) (c) :
    p.size c c (tLUnit X).hom ≤ 0 :=
  hp.size_rewire (.pair .one (.leaf hx))
    (Rewire.lunit (.leaf X 0 c))
    (.pair .one .leaf) .leaf

theorem size_tLUnit_inv (hx : good X) (c) :
    p.size c c (tLUnit X).inv ≤ 0 :=
  hp.size_rewire (.leaf hx)
    (Rewire.lunit (.leaf X 0 c)).symm
    .leaf (.pair .one .leaf)

theorem size_tRUnit (hx : good X) (c) :
    p.size c c (tRUnit X).hom ≤ 0 :=
  hp.size_rewire (.pair (.leaf hx) .one)
    (Rewire.runit (.leaf X 0 c))
    (.pair .leaf .one) .leaf

theorem size_tRUnit_inv (hx : good X) (c) :
    p.size c c (tRUnit X).inv ≤ 0 :=
  hp.size_rewire (.leaf hx)
    (Rewire.runit (.leaf X 0 c)).symm
    .leaf (.pair .leaf .one)

theorem pre_nonpos {f g} (hf : Allowed good A B F s f) (a : D.Good good) (hg : Runs D A g)
    (hc : p.cost D A g ≤ 0) :
    p.val D B F s (fun i => g ≫ₐ f i) ≤ p.val A B F s f :=
  (hp.pre_cost hf a hg).trans (add_le_of_nonpos_left hc)

theorem post_nonpos {f g} (hf : Allowed good A B F s f) (a : D.Good good) (hg : Runs B D g)
    (hc : p.cost B D g ≤ 0) :
    p.val A D F s (fun i => f i ≫ₐ g) ≤ p.val A B F s f :=
  (hp.post_cost hf a hg).trans (add_le_of_nonpos_right hc)

theorem fuse_left {f} (hf : Allowed good A B F s f) (ha : A.At t c) :
    p.val (.leaf A.obj t c) B F s f = p.val A B F s f := by
  have hX := hp.good_obj hf.source
  let D := Ports.leaf A.obj t c
  have a : D.Good good := .leaf hX
  have r : Runs D A (aid _) := .instant .leaf ha _
  have r' : Runs A D (aid _) := .instant ha .leaf _
  apply le_antisymm
  · have hc := (hp.cost_of_at a hf.source .leaf ha _).le.trans (hp.size_id hX c)
    simpa using hp.pre_nonpos hf a r hc
  · have hc := (hp.cost_of_at hf.source a ha .leaf _).le.trans (hp.size_id hX c)
    have hf' : Allowed good D B F s f :=
      ⟨a, hf.target, hf.scores, fun i => by simpa using r.seq (hf.runs i)⟩
    simpa using hp.pre_nonpos hf' hf.source r' hc

theorem fuse_right {f} (hf : Allowed good A B F s f) (hb : B.At t c) :
    p.val A (.leaf B.obj t c) F s f = p.val A B F s f := by
  have hY := hp.good_obj hf.target
  let D := Ports.leaf B.obj t c
  have b : D.Good good := .leaf hY
  have r : Runs B D (aid _) := .instant hb .leaf _
  have r' : Runs D B (aid _) := .instant .leaf hb _
  apply le_antisymm
  · have hc := (hp.cost_of_at hf.target b hb .leaf _).le.trans (hp.size_id hY c)
    simpa using hp.post_nonpos hf b r hc
  · have hc := (hp.cost_of_at b hf.target .leaf hb _).le.trans (hp.size_id hY c)
    have hf' : Allowed good A D F s f :=
      ⟨hf.source, b, hf.scores, fun i => by simpa using (hf.runs i).seq r⟩
    simpa using hp.post_nonpos hf' hf.target r' hc

end Price.Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
