module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Compact recording of regular fields

A symbolic analogue of compact embedding. `exists_fieldCodec` gives a
compact space of codes. Evaluation is jointly liftable. It produces
analytic fields of given width `w'` and price `p'`. All liftable fields
with slightly stronger bounds (`w < w'`, `p > p'`) can be encoded. Even
such partial fields (on any union of `w`-discs) can be matched there.

Construction: on raw coordinates, codes are continuous profiles bounded
at the `p'` scale. Decode via low-pass filtering at the `w'` scale.

This is infrastructure for the reflecting argument. E.g. it allows a
closed-graph trick to get joint liftability of solutions to equations:
quantify over a compact code space instead of fields; apply
`LiftsOn.of_compact_closed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

open Ultra

variable [Zoom]

set_option genSizeOf false in
set_option genInjectivity false in
/-- A compact space of fields, with price parameters for encoding (`w`, `p`)
and decoding (`w'`, `p'`). -/
structure FieldCodec (C A B : Type) {T R S : Type} [Reps C T]
    [Sub A] [Prices A] [Prices B] [Arcs A] [Arcs B]
    [Reps A R] [Reps B S] (w w' p p' : ℝ) where
  eval : C → A → B
  injective : Function.Injective eval
  compact : CompactZ (Set.univ : Set C)
  lifts : Lifts (Function.uncurry eval)
  hol (c : C) (x : A) : Hol (eval c) (disc w' x)
  price (c : C) (x : A) : Price p' (eval c x)
  encodeOn {U : Set A} {f : A → B} :
    LiftsOn f U → (∀ x ∈ U, disc w x ⊆ U) →
    (∀ x ∈ U, Hol f (disc w x)) → (∀ x ∈ U, Price p (f x)) →
    ∃ c, Set.EqOn (eval c) f U

variable {C A B T R S : Type} {w w' p p' : ℝ}

theorem FieldCodec.encode [Reps C T]
    [Sub A] [Prices A] [Prices B] [Arcs A] [Arcs B] [Reps A R] [Reps B S]
    (z : FieldCodec C A B w w' p p') {f : A → B}
    (hf : Lifts f) (hw : ∀ x, Hol f (disc w x)) (hp : ∀ x, Price p (f x)) :
    ∃ c, z.eval c = f :=
  let ⟨_, hc⟩ := z.encodeOn hf (fun _ _ => Set.subset_univ _) (fun _ _ => hw _) (fun _ _ => hp _)
  ⟨_, funext fun _ => hc (Set.mem_univ _)⟩

namespace Encoding

section Raw

variable [Sub A] [Prices A] [Prices B] [Arcs A] [Arcs B] [Reps A R] [Reps B S]

/-- Build code space from a raw decoder on a specified internal set. -/
private theorem from_raw (good : Hy (Set T)) (dec : Hy (T → R → S))
    (decode : ∀ g : Hy T, Ev (g ∈ good) →
      ∃ f : A → B, Models f (dec g) ∧ (∀ x, Hol f (disc w' x)) ∧ (∀ x, Price p' (f x)))
    (encode : ∀ {U : Set A} {f : A → B}, LiftsOn f U → (∀ x ∈ U, disc w x ⊆ U) →
      (∀ x ∈ U, Hol f (disc w x)) → (∀ x ∈ U, Price p (f x)) →
      ∃ g : Hy T, Ev (g ∈ good) ∧ ModelsOn f (dec g) U) :
    ∃ (C T : Type) (_ : Reps C T), Nonempty (FieldCodec C A B w w' p p') := by
  let C := {f : A → B // (∃ g : Hy T, Ev (g ∈ good) ∧ Models f (dec g)) ∧
    (∀ x, Hol f (disc w' x)) ∧ (∀ x, Price p' (f x))}
  let inst : Reps C T := {
    Reads := fun c g => Models c.val (dec g)
    exists_reads := fun c =>
      let ⟨_, _, hm⟩ := c.property.1
      ⟨_, hm⟩
    unique := fun hm hm' => Subtype.ext (funext fun _ => hm.uniq hm' (Set.mem_univ _))
    congr := fun hm e => hm.congr_raw (e.mono fun h => congrArg _ h)
  }
  have cm : CompactModel (Set.univ : Set C) good := {
    sound := fun hg =>
      let ⟨f, hm, hr⟩ := decode _ hg
      ⟨⟨f, ⟨_, hg, hm⟩, hr⟩, Set.mem_univ _, hm⟩
    complete := fun {c} _ => c.property.1
  }
  refine ⟨C, T, inst, ⟨{
    eval := Subtype.val
    injective := Subtype.val_injective
    compact := ⟨_, cm⟩
    lifts := ⟨Function.uncurry dec, fun _ _ _ hx => hx.fst (Set.mem_univ _) hx.snd⟩
    hol := fun c => c.property.2.1
    price := fun c => c.property.2.2
    encodeOn := ?_
  }⟩⟩
  intro U f hf hU hw hp
  obtain ⟨g, hg, hm⟩ := encode hf hU hw hp
  obtain ⟨c, _, hc⟩ := cm.sound hg
  change Models c.val _ at hc
  exact ⟨c, (hc.restrict U).uniq hm⟩

end Raw

section Clamp

omit [Zoom]

variable [NormedAddCommGroup S] [NormedSpace ℝ S] {r : ℝ}

private noncomputable def clip (r : ℝ) (x : S) : S :=
  (r / max r ‖x‖) • x

private theorem clip_cont (hr : 0 < r) : Continuous (clip (S := S) r) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (hr.trans_le (le_max_left ..)).ne')).smul continuous_id

private theorem clip_bound (hr : 0 < r) (x : S) : ‖clip r x‖ ≤ r := by
  have hm := hr.trans_le (le_max_left r ‖x‖)
  rw [clip, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hm), div_mul_eq_mul_div]
  exact (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left (le_max_right ..) hr.le)

private theorem clip_eq (hr : 0 < r) {x : S} (hx : ‖x‖ ≤ r) : clip r x = x := by
  rw [clip, max_eq_left hx, div_self hr.ne', one_smul]

end Clamp

variable [FilterTheory] [TransferTheory]

section Coord

variable (ι κ : Type) [Fintype ι] [Fintype κ]

private theorem coord (hw : w < w') (hp : p' < p) :
    ∃ (C T : Type) (_ : Reps C T), Nonempty (FieldCodec C (ι → K) (κ → K) w w' p p') := by
  let good : Hy (Set ((ι → ℝ) → κ → ℝ)) :=
    {g | Continuous g ∧ ∀ x, ‖g x‖ ≤ stepR p'}
  let σ : Hy (ι → ℝ) := fun _ => stepR w'
  refine from_raw good (filterRaw (stepR (-1)) σ) ?_ ?_
  · intro g hg
    have hr : RateZ (filterRaw (stepR (-1)) σ g) (Set.univ : Set (ι → K)) p' w' := by
      rw [← boxRateZ_const_iff]
      exact filterRaw_boxRate (moderate_stepR _) (.of_forall fun _ => stepR_pos _) hg.left
        (fun _ => .rfl) fun _ _ _ _ _ _ =>
          .of_le (.of_forall (norm_nonneg _)) (hg.mono fun h => h.2 _)
    exact ⟨_, hr.tame.models_shadowZ, fun _ => (hr.mono (Set.subset_univ _)).hol_shadowZ,
      fun _ => hr.price_shadowZ (Set.mem_univ _)⟩
  · intro U f hf hU hfhol hfp
    obtain ⟨g, hm, hc⟩ := hf.exists_continuous
    let g' : Hy ((ι → ℝ) → κ → ℝ) := (clip (stepR p')).comp g
    have hg : Ev (g' ∈ good) :=
      hc.mono fun h => ⟨(clip_cont (stepR_pos _)).comp h.1,
        fun _ => clip_bound (stepR_pos _) _⟩
    have hm' : ModelsOn f g' U := by
      intro a ha x hx
      have h := hm ha hx
      exact h.congr ((thin_lt (h.price_norm_iff.mp (hfp _ ha)) hp).mono fun hb =>
        (clip_eq (stepR_pos _) ((le_abs_self _).trans hb.le)).symm)
    refine ⟨g', hg, fun a ha => ?_⟩
    have hfilt : ModelsOn f (filterRaw (stepR (-1)) σ g') (disc w a) := by
      rw [← box_const]
      refine ModelsOn.filtered ?_ ?_ hg.left ?_ fun _ => stepR_thin_strict_iff.mpr hw
      · rw [box_const]
        exact hm'.mono (hU _ ha)
      · rw [box_const]
        exact hfhol _ ha
      · simpa only [stepR, neg_neg, Real.rpow_one] using Zoom.huge.const_lt
    exact hfilt mem_disc_self

end Coord
end Encoding

/-- Compact recording of regular fields on Cartesian shapes. Use e.g.
`obtain ⟨C, T, inst, ⟨z⟩⟩ := exists_fieldCodec A B hw hp`; then `z.compact`,
`z.lifts`, `z.hol`, `z.price`, `z.encode`, `z.encodeOn`. -/
theorem exists_fieldCodec [TransferTheory] [FilterTheory] (A B : Type)
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (hw : w < w') (hp : p' < p) :
    ∃ (C T : Type) (_ : Reps C T), Nonempty (FieldCodec C A B w w' p p') := by
  let := Fintype.ofFinite (Cart.Index A)
  let := Fintype.ofFinite (Cart.Index B)
  obtain ⟨C, T, inst, ⟨z⟩⟩ := Encoding.coord (Cart.Index A) (Cart.Index B) hw hp
  let e := Cart.coord (A := A)
  let g := Cart.coord (A := B)
  refine ⟨C, T, inst, ⟨{
    eval := fun c x => g.symm (z.eval c (e x))
    injective := ?_
    compact := z.compact
    lifts := ?_
    hol := ?_
    price := ?_
    encodeOn := ?_
  }⟩⟩
  · intro c d h
    apply z.injective
    funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact g.symm.injective (congrFun h x)
  · exact ((LiftsOn.id.fst.pair LiftsOn.id.snd.coord).post z.lifts).linear g.symm.toLinearMap
  · intro c x
    have hm : Set.MapsTo e (disc w' x) (disc w' (e x)) := by
      intro y hy
      change High w' (e y - e x)
      rw [← map_sub]
      exact Cart.high_coord.mpr hy
    exact ((z.hol c (e x)).comp (Hol.id.linear e.toLinearMap) hm).linear g.symm.toLinearMap
  · intro c x
    apply Cart.price_coord.mp
    rw [LinearEquiv.apply_symm_apply]
    exact z.price _ _
  · intro U f hf hU hfhol hfp
    let V := e.symm ⁻¹' U
    have hm y : Set.MapsTo e.symm (disc w y) (disc w (e.symm y)) := by
      intro z hz
      apply Cart.high_coord.mp
      rw [← map_sub, LinearEquiv.apply_symm_apply]
      exact hz
    obtain ⟨c, hc⟩ := z.encodeOn (U := V)
      (hf.coord.comp (LiftsOn.id.linear e.symm.toLinearMap) (fun _ h => h))
      (fun y hy _ hz => hU _ hy (hm y hz))
      (fun y hy => ((hfhol _ hy).linear g.toLinearMap).comp
        (Hol.id.linear e.symm.toLinearMap) (hm y))
      (fun _ hy => Cart.price_coord.mpr (hfp _ hy))
    refine ⟨c, fun x hx => ?_⟩
    have h : e x ∈ V := Set.mem_preimage.mpr (by rwa [LinearEquiv.symm_apply_apply])
    have he : z.eval c (e x) = g (f (e.symm (e x))) := hc h
    rw [LinearEquiv.symm_apply_apply] at he
    exact g.symm_apply_eq.mpr he

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
