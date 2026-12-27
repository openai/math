module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BanSlice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol.BanSlice
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]
variable {U V : P.C} {X Y : BanSlice 𝕜 U}

/-- A slice operator maps one part into another. -/
@[expose] def Maps (f : X ⟶ Y) (S : X.base.obj.Part) (T : Y.base.obj.Part) : Prop :=
  ∀ ⦃V⦄ (a : V ⟶ U) ⦃x : X.base.obj V⦄, S x → T (f.hom a x)

/-- A slice endomorphism stabilizes a space. -/
@[expose] def Stable (f : X ⟶ X) (S : X.base.Space) : Prop :=
  Maps f S.part S.part

section
variable (f : X ⟶ Y) (T : Y.base.obj.Part)

/-- Largest part in the source from which the slice operator maps to T. -/
private def pre : X.base.obj.Part where
  has {V} x := ∀ ⦃W⦄ (b : W ⟶ V) (a : W ⟶ U), T (f.hom a (X.base.obj.res b x))
  zero := by simp
  res b h _ c a := by simpa using h (c ≫ b) a
  of_loc h _ b a := by
    apply T.of_loc
    refine (h.res b).mono fun c hc => ?_
    rw [f.hom.natural]
    simpa using hc (𝟙 _) (c ≫ a)

private theorem maps_iff (S : X.base.obj.Part) :
    Maps f S T ↔ S ≤ pre f T :=
  ⟨fun h _ _ hx _ b a => h a (S.res b hx),
    fun h _ a _ hx => by simpa using h hx (𝟙 _) a⟩

private theorem pre_group (h : T.IsGroup) : (pre f T).IsGroup where
  add _ _ _ hx hy _ b a := by rw [PreAb.res_add, f.hom.app_add]; exact h.add (hx b a) (hy b a)
  neg _ _ hx _ b a := by rw [PreAb.res_neg, f.hom.app_neg]; exact h.neg (hx b a)

end

theorem Maps.iSup_part {f : X ⟶ Y}
    {ι : Sort*} {S : ι → Subobject X.base.obj} {T : Subobject Y.base.obj}
    (h : ∀ i, Maps f (S i).part T.part) :
    Maps f (⨆ i, S i).part T.part := by
  have e := (pre_group f _ T.isGroup_part).part_subobject
  rw [maps_iff, ← e, Subobject.part_le_iff]
  refine iSup_le fun i => ?_
  rw [← Subobject.part_le_iff, e, ← maps_iff]
  exact h i

variable {f : X ⟶ Y} {S : X.base.obj.Part} {T : Y.base.obj.Part}

/-! ### Transport cost on a slice -/

/-- Cost of imposing that an input in S maps into T. -/
@[expose] def fee (f : X ⟶ Y) (S : X.base.obj.Part) (T : Y.base.obj.Part) : ℝ≥0∞ :=
  ⨆ V, ⨆ a : V ⟶ U, ⨆ x, ⨆ _ : S x, T.cost (f.hom a x)

theorem fee_le_iff {c : ℝ≥0∞} :
    fee f S T ≤ c ↔ ∀ ⦃V⦄ (a : V ⟶ U) ⦃x⦄, S x → T.cost (f.hom a x) ≤ c := by
  simp [fee]

theorem cost_le_fee (f : X ⟶ Y) (T : Y.base.obj.Part) (a : V ⟶ U) {x} (hx : S x) :
    T.cost (f.hom a x) ≤ fee f S T :=
  fee_le_iff.mp le_rfl a hx

theorem fee_eq_zero : fee f S T = 0 ↔ Maps f S T := by
  rw [← nonpos_iff_eq_zero, fee_le_iff]
  refine ⟨fun h _ a _ hx => Part.mem_iff_cost.mpr ?_,
    fun h _ a _ hx => (Part.cost_eq_zero (h _ hx)).le⟩
  intro W b
  rw [f.hom.natural]
  exact nonpos_iff_eq_zero.mp (h _ (S.res b hx))

theorem fee_mono (f : X ⟶ Y) {S' T'} (hs : S ≤ S') (ht : T' ≤ T) :
    fee f S T ≤ fee f S' T' :=
  fee_le_iff.mpr (fun _ _ _ hx => (Part.cost_anti _ ht).trans (cost_le_fee _ _ _ (hs hx)))

variable (f S T)

theorem fee_res (a : V ⟶ U) :
    fee (f.res a) S T ≤ fee f S T :=
  fee_le_iff.mpr (fun _ b _ hx => cost_le_fee f T (b ≫ a) hx)

theorem fee_bound (t : ℝ) {r : ℝ} (hr : 0 < r) :
    fee f (X.ball r) (Y.ball (Real.exp t*r)) ≤ raw X Y f.hom t :=
  fee_le_iff.mpr (fun _ a _ hx => cost_le_raw f.hom t hr a hx)

/-- Impose through a second condition. -/
private theorem via {J K : P.RAb} {A : J.Part} (B : K.Part) {x : J V}
    (y : K V) {c : ℝ≥0∞}
    (hy : ∀ ⦃W⦄ (b : W ⟶ V), B (K.res b y) → A.cost (J.res b x) ≤ c) :
    A.cost x ≤ B.cost y + c := by
  refine cost_bind _ fun b hb => ?_
  simpa [Part.cost] using hy b hb

theorem fee_comp {Z : BanSlice 𝕜 U} (g : Y ⟶ Z) (R : Z.base.obj.Part) :
    fee (f ≫ g) S R ≤ fee f S T + fee g T R := by
  rw [fee_le_iff]
  intro V a x hx
  refine (via T (f.hom a x) ?_).trans (add_le_add (cost_le_fee _ _ _ hx) le_rfl)
  intro W b hb
  rw [comp_hom, SliceR.comp_apply, g.hom.natural]
  exact cost_le_fee _ _ _ hb

theorem fee_id (S' : X.base.obj.Part) :
    fee (𝟙 X) S S' ≤ h S S' :=
  fee_le_iff.mpr (fun _ _ _ hx => cost_le_h _ hx)

theorem fee_change_source (S' : X.base.obj.Part) :
    fee f S T ≤ h S S' + fee f S' T := by
  have h := fee_comp (𝟙 X) S S' f T
  rw [Category.id_comp] at h
  exact h.trans (add_le_add (fee_id ..) le_rfl)

theorem fee_change_target (T' : Y.base.obj.Part) :
    fee f S T ≤ fee f S T' + h T' T := by
  have h := fee_comp f S T' (𝟙 Y) T
  rw [Category.comp_id] at h
  exact h.trans (add_le_add le_rfl (fee_id ..))

theorem fee_inf_inf (S' : X.base.obj.Part) (T' : Y.base.obj.Part) :
    fee f (S ⊓ S') (T ⊓ T') ≤ fee f S T + fee f S' T' := by
  rw [fee_le_iff]
  intro V a x hx
  refine (via T (f.hom a x) ?_).trans (add_le_add (cost_le_fee _ _ _ hx.1) le_rfl)
  intro W b hb
  rw [Part.cost_inf hb T', f.hom.natural]
  exact cost_le_fee _ _ _ (S'.res b hx.2)

private theorem fee_mix_add (S' : X.base.obj.Part) (T' : Y.base.obj.Part)
    (g : X ⟶ Y) (a : V ⟶ U) {x y} (hx : S x) (hy : S' y) :
    (T + T').cost (f.hom a x + g.hom a y) ≤ fee f S T + fee g S' T' := by
  refine (via T (f.hom a x) ?_).trans (add_le_add (cost_le_fee _ _ _ hx) le_rfl)
  intro W b hb
  rw [PreAb.res_add, g.hom.natural]
  refine le_trans ?_ (cost_le_fee g T' (b ≫ a) (S'.res b hy))
  apply cost_mono
  intro _ c hc
  rw [PreAb.res_add]
  exact Part.mem_add (T.res c hb) hc

theorem fee_add (T' : Y.base.obj.Part) (g : X ⟶ Y) :
    fee (f + g) S (T + T') ≤ fee f S T + fee g S T' :=
  fee_le_iff.mpr (fun _ a _ hx => fee_mix_add f S T S T' g a hx hx)

theorem fee_add_add (S' : X.base.obj.Part) (T' : Y.base.obj.Part) :
    fee f (S + S') (T + T') ≤ fee f S T + fee f S' T' := by
  rw [fee_le_iff]
  intro V a x hx
  apply Part.cost_le_loc
  refine ((Part.add_apply ..).mp hx).mono ?_
  rintro W b ⟨y,z,hy,hz,he⟩
  rw [f.hom.natural, ← he, f.hom.app_add]
  exact fee_mix_add f S T S' T' f _ hy hz

@[simp] theorem fee_zero : fee (0 : X ⟶ Y) S T = 0 :=
  fee_eq_zero.mpr (fun _ _ _ _ => T.zero)

@[simp] theorem fee_bot : fee f ⊥ T = 0 := by
  rw [fee_eq_zero]
  intro V a x hx
  rw [Part.bot_apply] at hx
  simp [hx]

theorem fee_sum {ι : Type*} (s : Finset ι) (g : ι → (X ⟶ Y))
    (T : ι → Y.base.obj.Part) :
    fee (∑ i ∈ s, g i) S (∑ i ∈ s, T i) ≤ ∑ i ∈ s, fee (g i) S (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    simp_rw [Finset.sum_insert h]
    exact (fee_add ..).trans (add_le_add le_rfl ih)

theorem fee_sum_sum {ι : Type*} (s : Finset ι)
    (S : ι → X.base.obj.Part) (T : ι → Y.base.obj.Part) :
    fee f (∑ i ∈ s, S i) (∑ i ∈ s, T i) ≤ ∑ i ∈ s, fee f (S i) (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (fee_bot f _).le
  | insert i s h ih =>
    simp_rw [Finset.sum_insert h]
    exact (fee_add_add ..).trans (add_le_add le_rfl ih)

theorem fee_of_res {r s : ℝ≥0∞}
    (h : ∀ ⦃V⦄ (a : V ⟶ U),
      cost (fun b => fee (f.res (b ≫ a)) S T ≤ s) ≤ r) :
    fee f S T ≤ r + s := by
  rw [fee_le_iff]
  intro V a x hx
  refine le_trans (cost_bind _ ?_) (add_le_add (h a) le_rfl)
  intro W b hb
  have h' : T.cost (Y.base.obj.res b (f.hom a x)) ≤ s := by
    rw [f.hom.natural]
    have := (cost_le_fee (f.res (b ≫ a)) T (𝟙 W) (S.res b hx)).trans hb
    change T.cost (f.hom (𝟙 W ≫ _) _) ≤ s at this
    simpa using this
  simpa [Part.cost] using h'

theorem fee_inf_target {ι : Sort*} (T : ι → Y.base.obj.Part)
    (h : ∀ i, fee f S (T i) = 0) : fee f S (⨅ i, T i) = 0 :=
  fee_eq_zero.mpr (fun _ _ _ hx =>
    (Part.iInf_apply ..).mpr fun i => fee_eq_zero.mp (h i) _ hx)

/-! ### Stability and joins -/

variable {f S T}

/-- Slice action respects closure. -/
theorem Maps.cl (h : Maps f S T) : Maps f (X.base.gauge.cl S) (Y.base.gauge.cl T) := by
  rw [← fee_eq_zero]
  apply fee_inf_target
  intro r
  apply fee_inf_target
  intro hr
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto f.cont
  filter_upwards with t
  let s := r / Real.exp t
  have hs : 0 < s := by unfold s; positivity
  have h₁ := fee_bound f t hs
  have eq : Real.exp t * s = r := mul_div_cancel₀ _ (Real.exp_pos _).ne'
  rw [eq] at h₁
  refine (fee_mono f (X.base.gauge.cl_le S hs) le_rfl).trans
    ((fee_add_add ..).trans ?_)
  rw [fee_eq_zero.mpr h, zero_add]
  exact h₁

theorem Maps.mono (h : Maps f S T) {S' T'} (hs : S' ≤ S) (ht : T ≤ T') :
    Maps f S' T' :=
  fun _ _ _ hx => ht (h _ (hs hx))

/-- Slice action respects joins of closed spaces. -/
theorem Maps.iSup {ι : Sort*} {S : ι → X.base.Space} {T : ι → Y.base.Space}
    (h : ∀ i, Maps f (S i).part (T i).part) :
    Maps f (⨆ i, S i).part (⨆ i, T i).part := by
  unfold Ban.Space.part
  rw [Ban.Space.sub_iSup, Ban.Space.sub_iSup,
    X.base.gauge.part_closure, Y.base.gauge.part_closure]
  exact Maps.cl (Maps.iSup_part (fun i =>
    (h i).mono le_rfl (Subobject.part_mono (le_iSup (fun i => (T i).sub) i))))

theorem Stable.iSup {f : X ⟶ X} {ι : Sort*} {S : ι → X.base.Space}
    (h : ∀ i, Stable f (S i)) :
    Stable f (⨆ i, S i) :=
  Maps.iSup h

theorem Stable.sSup {f : X ⟶ X} {S : Set X.base.Space}
    (h : ∀ s ∈ S, Stable f s) :
    Stable f (sSup S) := by
  rw [sSup_eq_iSup']
  exact Stable.iSup fun s => h s s.property

end BSD.P3.Vol.BanSlice

end OAI.NumberTheory.BirchSwinnertonDyer
