module
public import OAI.NumberTheory.BSD.C05.TensorWall.Cast
public import OAI.NumberTheory.BSD.C05.TensorWall.Frame
public import OAI.NumberTheory.BSD.C05.TensorWall.Basic
import OAI.NumberTheory.BSD.C05.TensorWall.MarkBasic
import OAI.NumberTheory.BSD.C04.Herm.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Additive approximation for rational → real tensor wall extension

Use Hamel basis approximation fixing 1. Rounding coefficients need not
preserve nonnegativity globally, but does so eventually pointwise on
each finite list of nonnegative thicknesses. Likewise for PD widths.

* Construct scalar approximations `σ`.
* Define raw data by evaluating at σ: widths entrywise, labels on coefficients
  of the wall exponent, with default if some coefficient went negative. Reindex
  and join are the ones already given, evaluated at transformed widths.
* Show width approximation implies the Approach conditions.
* Likewise with markers (no change on labels since their weights are rational).

Here we leave the continuity input (scalar approximations also approximate
widths) to a later file.
-/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.TensorWall

@[expose] public section

/-- An evaluation of real parameters into the rationals, additive and
identity on ℚ. -/
structure Round where
  val : ℝ →+ ℚ
  rat (q : ℚ) : val q = q

variable {I : Type}

/-- Pointwise convergence of evaluations to identity. -/
def Rounds (l : Filter I) (σ : I → Round) : Prop :=
  ∀ x : ℝ, Tendsto (fun i => ((σ i).val x : ℝ)) l (𝓝 x)

end

open Module

theorem exists_basis : ∃ (ι : Type) (b : Basis ι ℚ ℝ) (i : ι), b i = 1 := by
  have hs : LinearIndepOn ℚ id {(1 : ℝ)} :=
    (linearIndepOn_singleton_iff ℚ).mpr one_ne_zero
  exact ⟨_, .extend hs, ⟨1, Basis.subset_extend hs (Set.mem_singleton _)⟩,
    Basis.extend_apply_self ..⟩

theorem exists_approx (x : ℝ) :
    ∃ u : ℕ → ℚ, (x = 1 → ∀ n, u n = 1) ∧ Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) := by
  by_cases h : x = 1
  · subst x
    exact ⟨fun _ => 1, fun _ _ => rfl, by simp⟩
  obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto x
  exact ⟨u, fun he => (h he).elim, hu⟩

public theorem exists_rounds : ∃ σ : ℕ → Round, Rounds atTop σ := by
  obtain ⟨ι, b, i, hi⟩ := exists_basis
  choose u hone ht using exists_approx
  let f (n : ℕ) := b.constr ℚ (fun j => u (b j) n)
  have hf n j : f n (b j) = u (b j) n := b.constr_basis ..
  have hone' n : f n 1 = 1 := by
    rw [← hi, hf]
    exact hone _ hi _
  have hrat n (q : ℚ) : f n q = q := by
    simpa [hone', smul_eq_mul, Rat.smul_def] using (f n).map_smul q 1
  refine ⟨fun n => ⟨(f n).toAddMonoidHom, hrat n⟩, ?_⟩
  intro x
  change Tendsto (fun n => (f n x : ℝ)) atTop (𝓝 x)
  have hx : x ∈ Submodule.span ℚ (Set.range b) := b.span_eq ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
      obtain ⟨j, rfl⟩ := h
      simp_rw [hf]
      exact ht _
  | zero => simp
  | add x y _ _ hx hy =>
      simp_rw [map_add, Rat.cast_add]
      exact hx.add hy
  | smul a x _ hx =>
      simp_rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.smul_def]
      exact tendsto_const_nhds.mul hx

public theorem exists_rounds_of_le {l : Filter ℕ} (h : l ≤ atTop) :
    ∃ σ, Rounds l σ :=
  exists_rounds.imp fun _ ht x => (ht x).mono_left h

@[expose] public section

namespace Round

variable (s : Round) {ι κ : Type}

def width : Herm ι ℝ →+ Herm ι ℚ := Herm.changeAdd s.val

theorem width_cast (A : Herm ι ℚ) : s.width (A.cast ℝ) = A := by
  ext i j; exact s.rat _

theorem width_reindex {A : Herm ι ℝ} {B : Herm κ ℝ}
    {e : ι ≃ κ} (h : A.reindex e = B) :
    (s.width A).reindex e = s.width B :=
  congrArg (fun Z => s.width Z) h

theorem width_block {A : Herm ι ℝ} {B : Herm κ ℝ} {S}
    (h : A.block B = S) :
    (s.width A).block (s.width B) = s.width S := by
  subst S
  ext (i|i) (j|j)
  · rfl
  · exact (map_zero s.val).symm
  · exact (map_zero s.val).symm
  · rfl

def Maps (p : WallPos ι ℝ) (q : WallPos ι ℚ) : Prop :=
  WallExp.changeAdd s.val p.val = q.val

open Classical in
def label (p : WallPos ι ℝ) : WallPos ι ℚ :=
  if h : 0 ≤ WallExp.changeAdd s.val p.val then ⟨_, h⟩ else 0

theorem maps_cast (q : WallPos ι ℚ) : s.Maps (WallPos.cast ℝ q) q := by
  unfold Maps
  ext w
  exact s.rat _

theorem maps_zero : s.Maps (0 : WallPos ι ℝ) 0 := map_zero _

theorem maps_single (a : Wall ι) {t : Thick ℝ} {u : Thick ℚ} (h : s.val t.val = u.val) :
    s.Maps (WallPos.single a t) (WallPos.single a u) := by
  change WallExp.changeAdd s.val (Finsupp.single a t.val) = Finsupp.single a u.val
  rw [WallExp.changeAdd_single, h]

namespace Maps

variable {s} {p : WallPos ι ℝ} {q : WallPos ι ℚ} (h : s.Maps p q)
include h

theorem label : s.label p = q := by
  have hn : 0 ≤ WallExp.changeAdd s.val p.val := h.symm ▸ q.property
  rw [Round.label, dite_eq_left hn]
  exact Subtype.ext h

theorem weight : s.width p.weight = q.weight := by
  change Herm.changeAdd s.val (WallExp.weight p.val) = WallExp.weight q.val
  rw [← WallExp.weight_changeAdd]
  exact congrArg _ h

theorem width_wall {A B : Herm ι ℝ} (ha : A + p.weight = B) :
    s.width A + q.weight = s.width B := by
  rw [← ha, map_add, h.weight]

theorem add {p' : WallPos ι ℝ} {q' : WallPos ι ℚ} (h' : s.Maps p' q') :
    s.Maps (p + p') (q + q') :=
  (map_add _ p.val p'.val).trans (congrArg₂ (· + ·) h h')

theorem pad (e : ι ↪ κ) : s.Maps (p.pad e) (q.pad e) :=
  (WallExp.changeAdd_pad s.val e p.val).trans (congrArg _ h)

end Maps

end Round

namespace Rounds

variable {I : Type} {l : Filter I} {σ : I → Round} (h : Rounds l σ)
include h

/-- Eventually a given thickness is mapped to a rational thickness. -/
theorem thickness (t : Thick ℝ) :
    ∀ᶠ i in l, ∃ u : Thick ℚ, (σ i).val t.val = u.val := by
  rcases t.property.eq_or_lt with he | ht
  · exact .of_forall fun _ => ⟨0, by rw [← he, map_zero]; rfl⟩
  · filter_upwards [(h t.val).eventually (le_mem_nhds ht)] with i hi
    exact ⟨⟨_, Rat.cast_nonneg (K := ℝ) |>.mp hi⟩, rfl⟩

/-- Eventually a given wall label is mapped to a rational label. -/
theorem label {ι : Type} (p : WallPos ι ℝ) :
    ∀ᶠ i in l, ∃ q, (σ i).Maps p q := by
  induction p using WallPos.induction with
  | zero => exact .of_forall fun i => ⟨_, (σ i).maps_zero⟩
  | single a t =>
      filter_upwards [h.thickness t] with i hi
      obtain ⟨_, hu⟩ := hi
      exact ⟨_, (σ i).maps_single a hu⟩
  | add x y hx hy =>
      filter_upwards [hx, hy] with i hi hj
      obtain ⟨_, hi⟩ := hi
      obtain ⟨_, hj⟩ := hj
      exact ⟨_, hi.add hj⟩

end Rounds

/-! ## The frames, given rational tensor wall system -/

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] (W : TensorWall ℚ C)
variable {ι κ : Type} [Finite ι] [Finite κ]

namespace Round

variable (s : Round)

-- evaluate at one stage
def frame : Frame ℝ C where
  obj A := W.obj (s.width A)
  wall p A B := (W.D (s.label p)).run (s.width A) (s.width B)
  reindex e := fun h => (W.reindex e (s.width_reindex h)).hom
  join h := (W.join (s.width_block h)).hom
  one := (W.unitAt _).symm.hom

variable {s} {p : WallPos ι ℝ} {q : WallPos ι ℚ}

theorem Maps.wall (h : s.Maps p q) (A B : Herm ι ℝ) :
    (s.frame W).wall p A B = (W.D q).run (s.width A) (s.width B) := by
  rw [← h.label]; rfl

theorem Maps.image (h : s.Maps p q) (A : Herm ι ℝ) :
    (s.frame W).image p A = (W.D q).range (s.width A) := by
  rw [Frame.image, h.wall]
  exact (GOp.range_eq _ (by rw [WallAct.deg]; exact h.width_wall (sub_add_cancel ..))).symm

variable (s)

theorem single (a : Wall ι) {t : Thick ℝ} {u : Thick ℚ} (h : s.val t.val = u.val)
    (A : Herm ι ℝ) :
    (s.frame W).single a t A = ((W.sys ι).D.single a u).range (s.width A) :=
  (s.maps_single a h).image W A

theorem cover {a b : Wall ι} (h : a.Alt b)
    {t t' : Thick ℝ} {u u' : Thick ℚ}
    (h₁ : s.val t.val = u.val) (h₂ : s.val t'.val = u'.val)
    (A : Herm ι ℝ) (hA : (s.width (A - (t.val + t'.val) • a.sq ℝ)).PD) :
    (s.frame W).single a t A ⊔ (s.frame W).single b t' A = ⊤ := by
  have hw : s.width ((t.val + t'.val) • a.sq ℝ) = (u.val + u'.val) • a.sq ℚ := by
    rw [width, Herm.changeAdd_smul_sq, map_add, h₁, h₂]
  rw [map_sub, hw] at hA
  rw [s.single W a h₁, s.single W b h₂]
  exact (W.sys ι).cover h (s.width A) u u' hA

end Round

variable {I : Type} {l : Filter I} {σ : I → Round}

/-- Rounding the width parameters as well. This will follow from scalar
pointwise approximation, using continuity of the truncated determinant. -/
structure WidthRounds (l : Filter I) (σ : I → Round) : Prop where
  scalar : Rounds l σ
  delta {ι : Type} [Finite ι] (A : Herm ι ℝ) :
    Tendsto (fun i => algebraMap ℚ ℝ ((σ i).width A).delta) l (𝓝 A.delta)
  pd {ι : Type} [Finite ι] {A : Herm ι ℝ} :
    A.PD → ∀ᶠ i in l, ((σ i).width A).PD

theorem WidthRounds.approach (hw : WidthRounds l σ) :
    Approach l (fun i => (σ i).frame W) where
  tendsto_vol A := (hw.delta A).congr (fun i => (W.vol ((σ i).width A)).symm)
  zero A := .of_forall fun i => by
    rw [(σ i).maps_zero.wall, WallAct.zero, GOp.run_one]; rfl
  add x y := fun hy _ => by
    filter_upwards [hw.scalar.label x, hw.scalar.label y] with i hx hy'
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy'⟩ := hy'
    rw [(hx.add hy').wall, hx.wall, hy'.wall, WallAct.add]
    exact GOp.run_mul_right _ _ (by rw [WallAct.deg]; exact hy'.width_wall hy) _
  cover h t t' A hA := by
    filter_upwards [hw.scalar.thickness t, hw.scalar.thickness t', hw.pd hA] with i h₁ h₂ hA
    obtain ⟨_, h₁⟩ := h₁
    obtain ⟨_, h₂⟩ := h₂
    exact (σ i).cover W h h₁ h₂ A hA
  reindex_id A h := .of_forall fun i => W.reindex_id _ ((σ i).width_reindex h)
  reindex_trans e f := fun he hf h => .of_forall fun i =>
    W.reindex_trans e f ((σ i).width_reindex he) ((σ i).width_reindex hf) ((σ i).width_reindex h)
  reindex_nat e p := fun h h' _ => by
    filter_upwards [hw.scalar.label p] with i hp
    obtain ⟨q, hp⟩ := hp
    rw [hp.wall, (hp.pad _).wall]
    exact W.reindex_nat' e q ((σ i).width_reindex h) ((σ i).width_reindex h')
  join_nat x y := fun h h' _ _ => by
    filter_upwards [hw.scalar.label x, hw.scalar.label y] with i hx hy
    obtain ⟨p, hx⟩ := hx
    obtain ⟨q, hy⟩ := hy
    rw [((hx.pad _).add (hy.pad _)).wall, hx.wall, hy.wall]
    exact W.join_nat p q ((σ i).width_block h) ((σ i).width_block h')
  join_reindex e f := fun h h' ha hb hs => .of_forall fun i =>
    W.join_reindex e f ((σ i).width_block h) ((σ i).width_block h')
      ((σ i).width_reindex ha) ((σ i).width_reindex hb) ((σ i).width_reindex hs)
  assoc h₁ h₂ hl ht he := .of_forall fun i =>
    W.join_assoc ((σ i).width_block h₁) ((σ i).width_block h₂)
      ((σ i).width_block hl) ((σ i).width_block ht) ((σ i).width_reindex he)
  braid h h' he := .of_forall fun i =>
    W.join_braid ((σ i).width_block h) ((σ i).width_block h') ((σ i).width_reindex he)
  unitLeft h he := .of_forall fun i =>
    W.join_unitLeftAt ((σ i).width_block h) ((σ i).width_reindex he)
  unitRight h he := .of_forall fun i =>
    W.join_unitRightAt ((σ i).width_block h) ((σ i).width_reindex he)
  join_surjective h _ _ := .of_forall fun i => (W.join ((σ i).width_block h)).surjective
  one_surjective := .of_forall fun _ => (W.unitAt _).symm.surjective

variable {W} {M : MarkAlg} {K : C.Scalars Kalg} (m : W.Mark M K)

namespace Round

variable (s : Round)

def mark : (s.frame W).Mark M where
  act a A B := (m.act a).run (s.width A) (s.width B)

theorem mark_degree (a : M.Lbl ι) :
    s.width (a.wt.cast ℝ) = (m.act a).deg := by
  rw [s.width_cast, MarkerAct.deg, Herm.castAdd_apply]
  ext; simp

theorem mark_width (a : M.Lbl ι) {A B : Herm ι ℝ} (h : A + a.wt.cast ℝ = B) :
    s.width A + (m.act a).deg = s.width B := by
  rw [← h, map_add, s.mark_degree m]

theorem mark_image (a : M.Lbl ι) (A : Herm ι ℝ) :
    (s.mark m).image a A = (m.act a).range (s.width A) :=
  (GOp.range_eq _ (s.mark_width m a (sub_add_cancel A _))).symm

theorem mark_cover {a b : M.Lbl ι} (h : a.Pencil b) (A : Herm ι ℝ)
    (hA : (s.width (A - a.wt.cast ℝ - b.wt.cast ℝ)).PD) :
    (s.mark m).image a A ⊔ (s.mark m).image b A = ⊤ := by
  rw [map_sub, map_sub, s.mark_degree m, s.mark_degree m, MarkerAct.deg, MarkerAct.deg] at hA
  rw [s.mark_image, s.mark_image]
  exact m.cover ι h (s.width A) hA

end Round

theorem WidthRounds.markApproach (hw : WidthRounds l σ) :
    MarkApproach l (fun i => (σ i).frame W) K (fun i => (σ i).mark m) where
  one A := .of_forall fun i => by
    change (m.act 1).run ((σ i).width A) ((σ i).width A) = _
    rw [MarkerAct.one, GOp.run_one]
    rfl
  mul a b A _ E hb _ := .of_forall fun i => by
    change (m.act (a * b)).run ((σ i).width A) ((σ i).width E) = _
    rw [MarkerAct.mul]
    exact GOp.run_mul_right _ _ ((σ i).mark_width m b hb) _
  add h A B _ := .of_forall fun _ => m.act.add h _ _
  linear r A := .of_forall fun _ => m.linear _ r _
  commutes a p A _ _ B' ha hb _ := .of_forall fun i => by
    let q := (σ i).label p
    have h := congrArg (fun f => f.run ((σ i).width A) ((σ i).width B')) (m.commutes _ a q).eq
    rw [GOp.run_mul_left _ _ _ ((σ i).mark_width m a hb),
      GOp.run_mul_right _ _ ((σ i).mark_width m a ha)] at h
    exact h
  cover h A hA := (hw.pd hA).mono fun i hi => (σ i).mark_cover m h A hi
  reindex_nat e a := fun h h' _ => .of_forall fun i =>
    m.reindex_nat' e a ((σ i).width_reindex h) ((σ i).width_reindex h')
  join_nat a b := fun h h' _ _ => .of_forall fun i =>
    m.join_nat a b ((σ i).width_block h) ((σ i).width_block h')

end
end OAI.NumberTheory.BSD.TensorWall
