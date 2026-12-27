module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Shear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
# From shears to the GL action

Take the Weyl word for the signed block swap with upper-right
block g. Feed x tensor y, then take head. When the output depends
only on y, think of this as reading the action of g (we always
define it taking x=y). Call p good if whenever the reading is
well-defined for g,y it remains well-defined at pg,y and is
the action of p on that reading.

Staggered-grid p conjugates the Weyl word to the one for pg;
the identity-matrix case already yields agreement of its exact
action with our action by reading. Further, conjugation shows p
is good. By density and composition all |det|=1 are good; we
obtain multiplication on these matrices.

Finally, the action tensorizes, because already the Weyl words
do. Doubling (block sum with a counterweight) reduces multiplication
to the balanced case above.
-/

open EquivLike _root_.Matrix Matrix CAT _root_.Filter Filter Topology Labels

namespace World.Pad

variable {S : World} {I : Span}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g g' : Matrix α α ℝ} {h : Matrix β β ℝ}

lemma bd_det (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    (blockSum g h).det ≠ 0 := by rw [det_blockSum]; exact mul_ne_zero hg hh

lemma mul_det_ne (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) :
    (g*g').det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hg hg'

lemma act_reindex_impl : ∀ (e : α ≃ β) (g : Matrix α α ℝ) (x : S.Pad I α),
    (x.perm e).act (reindex e e g) = (x.act g).perm e := by
  intro e g x
  by_cases hg : g.det = 0
  · rw [act_singular (by rwa [det_reindex_self]), act_singular hg]
  have hr : (reindex e e g).det ≠ 0 := by rwa [det_reindex_self]
  rw [act_eq_reflect hr, act_eq_reflect hg, ← perm_sumCongr]
  unfold reflectGate
  rw [inv_reindex, show -(reindex e e g⁻¹) = reindex e e (-g⁻¹) from rfl,
    reindex_upper, reindex_lower, reindex_upper, head_sumCongr]

lemma act_blockSum_impl : g.det ≠ 0 → h.det ≠ 0 → ∀ (x : S.Pad I α) (y : S.Pad I β),
    (x.ten y).act (blockSum g h) = (x.act g).ten (y.act h) := by
  intro hg hh x y
  rw [act_eq_reflect (bd_det hg hh), act_eq_reflect hg, act_eq_reflect hh]
  have e : (x.ten y).ten (x.ten y) =
      ((x.ten x).ten (y.ten y)).perm (Equiv.sumSumSumComm ..) := by dance <;> exact fun _ => rfl
  unfold reflectGate
  rw [e, inv_blockSum hg hh, neg_blockSum, tensor_upper, tensor_lower, tensor_upper,
    head_shuffle]

section
variable {ι : Type*} {l : Filter ι} {f : ι → Matrix α α ℝ}

private lemma tends_reflect {z : S.Pad I (α ⊕ α)} {Z}
    (hf : Tendsto f l (𝓝 g)) (hg : g.det ≠ 0) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (Z i).reflectGate (f i)) l (𝓝 (z.reflectGate g)) :=
  tends_upper hf (tends_lower (hf.ad_inv hg).neg (tends_upper hf hz))

lemma tends_action {x : S.Pad I α} {X}
    (hf : Tendsto f l (𝓝 g)) (hg : g.det ≠ 0) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => (X i).act (f i)) l (𝓝 (x.act g)) := by
  rw [act_eq_reflect hg]
  refine (tends_head (tends_reflect hf hg (tends_ten hx hx))).congr' ?_
  have ht : ∀ᶠ i in l, (f i).det ≠ 0 :=
    ((continuous_id'.matrix_det.tendsto _).comp hf).eventually (compl_singleton_mem_nhds hg)
  exact ht.mono fun i hi => (act_eq_reflect hi (X i)).symm

end

lemma continuousAt_act_impl : g.det ≠ 0 → ∀ (x : S.Pad I α),
    ContinuousAt (Function.uncurry act) (g,x) := by
  exact fun hg x => tends_action continuousAt_fst hg continuousAt_snd

section

variable {x y : S.Pad I α}

private def Reads (g : Matrix α α ℝ) (y z : S.Pad I α) : Prop :=
  ∀ x : S.Pad I α, ((x.ten y).reflectGate g).head = z

private lemma reads_eq (hx : Reads g y x) (hg : g.det ≠ 0) :
    y.act g = x :=
  (act_eq_reflect hg _).trans (hx _)

private lemma reads_one (y : S.Pad I α) : Reads 1 y y := by
  have i : GridIso (1 : Matrix α α ℝ) 0 0 := .one _
  have m : GridIso (-1 : Matrix α α ℝ) 0 0 := .negOne _
  have u : GridIso (upperMatrix (1 : Matrix α α ℝ)) 0 0 := .upper i.fwd
  have l : GridIso (shearMatrix (-1 : Matrix α α ℝ)) 0 0 := .shear m.fwd
  have d : GridIso (blockSum (1 : Matrix α α ℝ) (-1 : Matrix α α ℝ)) 0 0 := .block i m
  intro x
  rw [reflectGate, inv_one, upper_dy .one, lower_dy DyMat.one.neg,
    ← mul_exactGrid l u, ← mul_exactGrid u (l.mul u), weyl_one_matrix,
    mul_exactGrid d (GridIso.perm _ _), perm_exactGrid, ten_swap,
    tensor_exactGrid i.staggerIso m.staggerIso, head_ten, one_exactGrid]

private lemma conjugate (hg : StaggerIso g) (z : S.Pad I (α ⊕ α)) :
    (z.exactGrid (blockSum g 1)).reflectGate (g*g') =
    (z.reflectGate g').exactGrid (blockSum g 1) := by
  have hl (z : S.Pad I (α ⊕ α)) :=
    lower_natural hg StaggerIso.one (-(g'⁻¹*g⁻¹)) z
  simp only [one_mul,Matrix.neg_mul,Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det),Matrix.mul_one] at hl
  unfold reflectGate
  rw [upper_natural hg StaggerIso.one, mul_one, Matrix.mul_inv_rev, hl,
    upper_natural hg StaggerIso.one, mul_one]

private lemma reads_stagger (hg : StaggerIso g) (hr : Reads g' y x) :
    Reads (g*g') y (x.exactGrid g) := by
  intro z
  obtain ⟨w,rfl⟩ := surjective_exactGrid hg z
  rw [← one_exactGrid y, ← tensor_exactGrid hg StaggerIso.one,
    conjugate hg, (grade_exactGrid hg StaggerIso.one _).1, hr]

lemma action_exact (hg : StaggerIso g) (x : S.Pad I α) :
    x.act g = x.exactGrid g :=
  reads_eq (by simpa using reads_stagger hg (reads_one x)) hg.det

private def Good (S : World) (I : Span) (g : Matrix α α ℝ) : Prop :=
  ∀ {p : Matrix α α ℝ}, p.det ≠ 0 → ∀ {y x : S.Pad I α}, Reads p y x →
    Reads (g*p) y (x.act g)

private lemma Good.reads (h : Good S I g) (y : S.Pad I α) :
    Reads g y (y.act g) := by simpa using h (by simp) (reads_one y)

private lemma good_product (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (h : Good S I g) (h' : Good S I g') (y : S.Pad I α) :
    y.act (g * g') = (y.act g').act g :=
  reads_eq (h hg' (h'.reads y)) (mul_det_ne hg hg')

private lemma good_balanced (hg : |g.det| = 1) : Good S I g := by
  refine GridWord.extend (Good S I) ?_ ?_ ?_ hg
  · intro g d w hw _ H p hp y x hr z
    have dg := det_ne_of_abs_one d
    exact tendsto_nhds_unique_of_eventuallyEq
      (tends_head (tends_reflect (hw.mul tendsto_const_nhds)
        (mul_det_ne dg hp) tendsto_const_nhds))
      (tends_action hw dg tendsto_const_nhds)
      (.of_forall fun n => H n hp hr z)
  · intro a b da db h h' p hp y x hr
    have ha := det_ne_of_abs_one da
    have hb := det_ne_of_abs_one db
    rw [Matrix.mul_assoc, good_product ha hb h h']
    exact h (mul_det_ne hb hp) (h' hp hr)
  · intro a r ha p hp y x hr
    rw [action_exact ha.staggerIso]
    exact reads_stagger ha.staggerIso hr

private lemma mul_balanced (hg : |g.det| = 1) (hg' : |g'.det| = 1) (x : S.Pad I α) :
    x.act (g*g') = (x.act g').act g :=
  good_product (det_ne_of_abs_one hg) (det_ne_of_abs_one hg')
    (good_balanced hg) (good_balanced hg') x

end

lemma view_act_impl : ∀ {b c} (p : FitsBands g b c) (x : S.Pad I α),
    (x.act g).view c = (x.view b).perm (toEquiv p.map) := by
  intro _ _ p x
  rw [action_exact p.staggerIso, view_exactGrid p]

lemma act_perm_impl : ∀ (e : α ≃ α) (x : S.Pad I α),
    x.act ((1 : Matrix α α ℝ).submatrix id e) = x.perm e := by
  intro e x
  rw [action_exact (GridIso.perm e 0).staggerIso, perm_exactGrid]

lemma act_mul_impl : g.det ≠ 0 → g'.det ≠ 0 → ∀ (x : S.Pad I α),
    x.act (g * g') = (x.act g').act g := by
  intro hg hg' x
  have h := mul_balanced (balanced_det hg) (balanced_det hg') (x.ten x)
  have hi : g⁻¹.det ≠ 0 := by simp [hg]
  have hi' : g'⁻¹.det ≠ 0 := by simp [hg']
  rw [blockSum_mul, act_blockSum_impl (mul_det_ne hg hg') (mul_det_ne hi hi'),
    act_blockSum_impl hg' hi', act_blockSum_impl hg hi] at h
  exact (ten_eq_ten.mp h).1

/-! Distance and disks, balanced case then general. -/

private lemma wp_balanced (hg : |g.det| = 1) :
    Isometry (act (S:=S) (I:=I) g) ∧ W.Preserves (act (S:=S) (I:=I) g) := by
  refine GridWord.extend
    (fun a => Isometry (act (S:=S) (I:=I) a) ∧ W.Preserves (act (S:=S) (I:=I) a))
    ?_ ?_ ?_ hg
  · intro a da w hw _ h
    have t (x : S.Pad I α) := tends_action hw (det_ne_of_abs_one da) (tendsto_const_nhds (x:=x))
    have i : Isometry (act (S:=S) (I:=I) a) := by
      apply Isometry.of_dist_eq
      intro x y
      exact tendsto_nhds_unique_of_eventuallyEq ((t x).dist (t y)) tendsto_const_nhds
        (.of_forall fun n => (h n).1.dist_eq ..)
    exact ⟨i,W.Preserves.of_limit i.continuous _ (.of_forall fun n => (h n).2) t⟩
  · intro a b da db h h'
    have : act (S:=S) (I:=I) (a*b) = act a ∘ act b :=
      funext (act_mul_impl (det_ne_of_abs_one da) (det_ne_of_abs_one db))
    rw [this]
    exact ⟨h.1.comp h'.1,h.2.comp h'.2⟩
  · intro a r ha
    rw [funext (action_exact ha.staggerIso)]
    exact ⟨isometry_exactGrid ha.staggerIso,preserves_exactGrid ha.staggerIso⟩

lemma isometry_act_impl : ∀ (g : Matrix α α ℝ),
    Isometry (act (S:=S) (I:=I) g) := by
  intro g
  apply Isometry.of_dist_eq
  intro x y
  by_cases hg : g.det = 0
  · rw [act_singular hg, act_singular hg]
  have h := (wp_balanced (balanced_det hg)).1.dist_eq (x.ten x) (y.ten x)
  rwa [act_blockSum_impl hg (by simp [hg]), act_blockSum_impl hg (by simp [hg]),
    dist_ten_right, dist_ten_right] at h

lemma preserves_act_impl : ∀ (g : Matrix α α ℝ),
    W.Preserves (act (S:=S) (I:=I) g) := by
  intro g
  cases isEmpty_or_nonempty (S.Pad I α)
  · rw [show act (S:=S) (I:=I) g = id from funext (fun x => isEmptyElim x)]
    exact .id
  by_cases hg : g.det = 0
  · rw [show act (S:=S) (I:=I) g = id from funext (act_singular hg)]
    exact .id
  let y : S.Pad I α := Classical.ofNonempty
  apply W.Preserves.of_emb (preserves_ten.unary .id (.const (y.act g⁻¹))) (isTensor.isometry_left _)
  have e : (fun x => x.ten (y.act g⁻¹)) ∘ act g =
      act (blockSum g g⁻¹) ∘ (fun x => x.ten y) :=
    funext fun x => (act_blockSum_impl hg (by simp [hg]) x y).symm
  simp only [id_eq]
  rw [e]
  exact (wp_balanced (balanced_det hg)).2.comp (preserves_ten.unary .id (.const y))

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
