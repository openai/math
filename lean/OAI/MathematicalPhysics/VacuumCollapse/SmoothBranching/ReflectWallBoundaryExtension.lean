module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps

/-!
# Smooth ambient extensions

For gluing at a reflecting boundary, we want to combine solutions
given as relative germs, for example identification germs at a seam.
The solutions match on the physical side, not necessarily on the other
side. The results here let us glue with smoothness in the ambient
manifold, including on that other side.

First, a patching principle, generalizing the countable bump selection
method of `Man.Bump`. Then, using interpolation in target charts:
smooth local extensions of compatible germs (on a subset) combine
into a global extension on a neighborhood. Finally, `Wall.glue_imm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

/-! ## Patchwork -/

section

variable {m : ℕ} {M : Mfd m} {Y : Type*} {S : Set M}

private lemma patch_absorbers [Nonempty Y] (P : M → (M → Y) → Prop)
    (congr : ∀ x ∈ S, ∀ f g, P x f → g =ᶠ[𝓝 x] f → P x g)
    (hex : ∀ a ∈ S, ∃ u : M → Y → Y,
      (∀ᶠ x in 𝓝 a, ∀ y z, u x y = u x z) ∧
      ∀ x ∈ S, ∀ g, P x g → P x (fun t => u t (g t)))
    (loc : ∀ x ∈ S, ∃ g, P x g) :
    ∃ g, ∀ x ∈ S, P x g := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨Classical.ofNonempty, fun _ h => h.elim⟩
  choose u hu hp using fun a : S => hex a a.2
  have cov : S ⊆ ⋃ a, interior {x | ∀ y z, u a x y = u a x z} :=
    fun a ha => mem_iUnion.mpr ⟨_, mem_interior_iff_mem_nhds.mpr (hu ⟨a, ha⟩)⟩
  have := hs.to_subtype
  obtain ⟨e, he⟩ := (show IsLindelof S from .of_coe).indexed_countable_subcover _
    (fun _ => isOpen_interior) cov
  -- Compose the first n update operators (earlier outermost).
  let F : ℕ → M → Y → Y := Nat.rec (fun _ y => y)
    (fun i f t y => f t (u (e i) t y))
  let result (t : M) (z : Y) := ∀ᶠ n in atTop, ∀ y, F n t y = z
  refine ⟨fun t => Classical.epsilon (result t), fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (he hx)
  have h (n) (g) (hg : P x g) : P x (fun t => F n t (g t)) := by
    induction n generalizing g with
    | zero => exact hg
    | succ n ih => exact ih _ (hp (e n) _ hx _ hg)
  obtain ⟨g, hg⟩ := loc x hx
  apply congr x hx _ _ (h (i + 1) g hg)
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with t ht
  -- At t near x the result stabilizes by step i + 1.
  have hr : result t (F (i + 1) t (g t)) := by
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun y => congrArg (F i t) (ht _ _)
    | succ _ _ ih => exact fun _ => ih _
  have hr' := Classical.epsilon_spec (show ∃ z, result t z from ⟨_, hr⟩)
  obtain ⟨_, h₁, h₂⟩ := (Eventually.and hr hr').exists
  exact (h₂ (g t)).symm.trans (h₁ _)

/-- A patching principle for a property `P` of germs. Suppose we are given:
* around each point a local solution;
* around each point a binary interpolation rule, with which we can blend
  any two solution germs there (the blend factor may be any smooth cutoff).

Then there is a global simultaneous solution. -/
theorem patch_germs [Nonempty Y] (P : M → (M → Y) → Prop)
    (congr : ∀ x ∈ S, ∀ f g, P x f → g =ᶠ[𝓝 x] f → P x g)
    (loc : ∀ a ∈ S, ∃ f, ∀ᶠ x in 𝓝[S] a, P x f)
    (blend : ∀ a ∈ S, ∃ mix : ℝ → Y → Y → Y,
      (∀ y z, mix 0 y z = z) ∧ (∀ y z, mix 1 y z = y) ∧
      ∀ᶠ x in 𝓝[S] a, ∀ b, BestCd M b → (∀ t, b t ∈ Icc 0 1) →
        ∀ f g, P x f → P x g → P x (fun t => mix (b t) (f t) (g t))) :
    ∃ g, ∀ x ∈ S, P x g := by
  refine patch_absorbers P congr ?_ (fun x hx => ?_)
  · intro a ha
    obtain ⟨f, hf⟩ := loc a ha
    obtain ⟨mix, h₀, h₁, hp⟩ := blend a ha
    obtain ⟨b, hb, hr, he, hs, -⟩ := M.exists_bump
      (eventually_nhdsWithin_iff.mp (hf.and hp))
    refine ⟨fun t => mix (b t) (f t), ?_, fun x hx g hg => ?_⟩
    · filter_upwards [he] with t ht y z
      rw [show b t = 1 from ht, h₁, h₁]
    by_cases hx' : x ∈ tsupport b
    · obtain ⟨hf, hp⟩ := hs hx' hx
      exact hp b hb hr f g hf hg
    · apply congr x hx _ _ hg
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with t ht
      rw [show b t = 0 from ht, h₀]
  · obtain ⟨f, hf⟩ := loc x hx
    exact ⟨f, hf.self_of_nhdsWithin hx⟩

theorem patch_linear [AddCommGroup Y] [Module ℝ Y] (P : M → (M → Y) → Prop)
    (congr : ∀ x ∈ S, ∀ f g, P x f → g =ᶠ[𝓝 x] f → P x g)
    (loc : ∀ a ∈ S, ∃ f, ∀ᶠ x in 𝓝[S] a, P x f)
    (blend : ∀ x ∈ S, ∀ b, BestCd M b → (∀ t, b t ∈ Icc 0 1) →
      ∀ f g, P x f → P x g → P x (b • f + (1 - b) • g)) :
    ∃ g, ∀ x ∈ S, P x g :=
  patch_germs P congr loc fun _ _ =>
    ⟨fun r y z => r • y + (1 - r) • z, by simp, by simp,
      eventually_mem_nhdsWithin.mono blend⟩

end

namespace ADS

/-! ## Extension -/

section

variable {m n : ℕ} {M : Mfd m} {N : Mfd n} {k : ℕ∞ω}
variable {S U : Set M} {x : M} {f g : M → N} {T : Set N}

-- Chart interpolation, with hard resets (ensuring exact endpoints
-- even when the other argument is outside the chart).

open Classical in
private def mix (e : OpenPartialHomeomorph N (V n)) (r : ℝ) (y z : N) : N :=
  if r = 0 then z else if r = 1 then y else e.symm (e z + r • (e y - e z))

private lemma mix_chart {e : OpenPartialHomeomorph N (V n)} (r : ℝ) {y z : N}
    (hy : y ∈ e.source) (hz : z ∈ e.source) :
    mix e r y z = e.symm (e z + r • (e y - e z)) := by
  unfold mix
  split_ifs with hr hr
  · rw [hr, zero_smul, add_zero, e.left_inv hz]
  · rw [hr, one_smul, add_sub_cancel, e.left_inv hy]
  · rfl

private lemma mix_ext {e : OpenPartialHomeomorph N (V n)} (ce : IsChart N k e)
    (hx : x ∈ U) (cf : ∀ᶠ y in 𝓝 x, CdAt M N k f y)
    (cg : ∀ᶠ y in 𝓝 x, CdAt M N k g y)
    {b : M → ℝ} (cb : ∀ᶠ y in 𝓝 x, CdAt M line k b y)
    (he : f =ᶠ[𝓝[U] x] g) (hf : f x ∈ e.source) :
    let F := fun t => mix e (b t) (f t) (g t)
    (∀ᶠ y in 𝓝 x, CdAt M N k F y) ∧ F =ᶠ[𝓝[U] x] f := by
  intro F
  have ef := cf.self_of_nhds.continuousAt.eventually (e.open_source.eventually_mem hf)
  have eg := cg.self_of_nhds.continuousAt.eventually
    (e.open_source.eventually_mem (show g x ∈ e.source by rwa [← he.self_of_nhdsWithin hx]))
  let z (t) := e (g t) + b t • (e (f t) - e (g t))
  have eq : F =ᶠ[𝓝 x] e.symm ∘ z :=
    (ef.and eg).mono fun _ h => mix_chart _ h.1 h.2
  have cz : ∀ᶠ y in 𝓝 x, CdAt M (flat n) k z y := by
    filter_upwards [cf, cg, cb, ef, eg] with y cf cg cb hf hg
    have cg := (ce.cdAt hg).comp _ cg
    exact cg.add (cb.smul (((ce.cdAt hf).comp _ cf).sub cg))
  have ez : z =ᶠ[𝓝[U] x] e ∘ f := by
    filter_upwards [he] with y he
    simp only [z, ← he, sub_self, smul_zero, add_zero, Function.comp_apply]
  have hxz : z x ∈ e.target := by
    rw [ez.self_of_nhdsWithin hx]
    exact e.map_source hf
  constructor
  · filter_upwards [eq.eventuallyEq_nhds, cz, cz.self_of_nhds.continuousAt.eventually
      (e.open_target.eventually_mem hxz)] with y eq cz hz
    exact ((ce.symm_cdAt hz).comp _ cz).congr_of_eventuallyEq eq
  · filter_upwards [eq.filter_mono nhdsWithin_le_nhds, ez, ef.filter_mono nhdsWithin_le_nhds]
      with y eq ez hf
    rw [eq, Function.comp_apply, ez, Function.comp_apply, e.left_inv hf]

/-- Glue smooth representatives of compatible relative germs.
Here `S` is the patching set, `U` the set for relative germs. No assumptions
on these sets except containment. Atlas regularity is required near `S`
and near the values on `S` (use `T` as a target containing those values). -/
theorem glue_relative [Nonempty N] (hk : k ≤ ∞) (hS : S ⊆ U)
    (rM : CdNear M M k id S) (rN : CdNear N N k id T)
    (P : M → (M → N) → Prop)
    (loc : ∀ a ∈ S, ∃ f, ∀ᶠ x in 𝓝[S] a, P x f)
    (reg : ∀ x ∈ S, ∀ f, P x f → f x ∈ T ∧ ∀ᶠ y in 𝓝 x, CdAt M N k f y)
    (unq : ∀ x ∈ S, ∀ f g, P x f → P x g → f =ᶠ[𝓝[U] x] g) :
    ∃ f, CdNear M N k f S ∧ ∀ x ∈ S, ∀ g, P x g → f =ᶠ[𝓝[U] x] g := by
  let Q (x : M) (f : M → N) := (∀ᶠ y in 𝓝 x, CdAt M N k f y) ∧
    ∀ g, P x g → f =ᶠ[𝓝[U] x] g
  suffices ∃ f, ∀ x ∈ S, Q x f by
    obtain ⟨f, hf⟩ := this
    exact ⟨f, cdNear_iff.mpr fun x hx => (hf x hx).1, fun x hx => (hf x hx).2⟩
  apply patch_germs Q
  · intro x _ f g hf he
    refine ⟨?_, fun _ h => (he.filter_mono nhdsWithin_le_nhds).trans (hf.2 _ h)⟩
    filter_upwards [hf.1, he.eventuallyEq_nhds] with _ cf he using cf.congr_of_eventuallyEq he
  · intro a ha
    obtain ⟨f, hf⟩ := loc a ha
    use f
    filter_upwards [hf, self_mem_nhdsWithin] with x hf hx
    exact ⟨(reg x hx _ hf).2, fun _ hg => unq x hx _ _ hf hg⟩
  · intro a ha
    obtain ⟨r, hr⟩ := loc a ha
    obtain ⟨hm, cr⟩ := reg a ha _ (hr.self_of_nhdsWithin ha)
    obtain ⟨_, ho, hs, hc⟩ := rN
    obtain ⟨e, he, -, -, ce, -⟩ := exists_chart_with_jac ho hc (hs hm) (A := 1) (by simp)
    refine ⟨mix e, by simp [mix], by simp [mix], ?_⟩
    have h := cr.self_of_nhds.continuousAt.eventually (e.open_source.eventually_mem he)
    filter_upwards [hr, self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with x hr hx he
    intro b cb _ f g hf hg
    obtain ⟨c, eq⟩ := mix_ext ce (hS hx) hf.1 hg.1
      ((rM.eventually hx).mono fun _ hr => cb.cdAt hr hk)
      ((hf.2 r hr).trans (hg.2 r hr).symm)
      (by rwa [(hf.2 r hr).self_of_nhdsWithin (hS hx)])
    exact ⟨c, fun z hz => eq.trans (hf.2 z hz)⟩

/-- Extend a given function to a smoother function on a neighborhood of
`S`, with equality there on `U`. One may take `U = S`. -/
theorem extend_relative (hk : k ≤ ∞) (hS : S ⊆ U) (rM : CdNear M M k id S)
    (rN : CdNear N N k id (f '' S))
    (loc : ∀ x ∈ S, ∃ g, (∀ᶠ y in 𝓝 x, CdAt M N k g y) ∧ g =ᶠ[𝓝[U] x] f) :
    ∃ g, CdNear M N k g S ∧ (∀ x ∈ S, g =ᶠ[𝓝[U] x] f) ∧ EqOn g f S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · exact ⟨f, cdNear_iff.mpr fun _ h => h.elim, fun _ _ => .refl _ _, fun _ _ => rfl⟩
  have : Nonempty N := ⟨f x⟩
  let P (x : M) (g) := (∀ᶠ y in 𝓝 x, CdAt M N k g y) ∧ g =ᶠ[𝓝[U] x] f
  have hl : ∀ a ∈ S, ∃ g, ∀ᶠ x in 𝓝[S] a, P x g := by
    intro a ha
    obtain ⟨g, cg, eq⟩ := loc a ha
    use g
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [cg.eventually_nhds, (eventually_nhdsWithin_iff.mp eq).eventually_nhds]
      with _ cg he using ⟨cg, eventually_nhdsWithin_iff.mpr he⟩
  obtain ⟨g, cg, hg⟩ := glue_relative hk hS rM rN P hl
    (fun x hx _ hp => ⟨⟨x, hx, (hp.2.self_of_nhdsWithin (hS hx)).symm⟩, hp.1⟩)
    (fun _ _ _ _ hp hq => hp.2.trans hq.2.symm)
  have he x (hx : x ∈ S) : g =ᶠ[𝓝[U] x] f := by
    obtain ⟨_, h⟩ := loc x hx
    exact (hg x hx _ h).trans h.2
  exact ⟨g, cg, he, fun x hx => (he x hx).self_of_nhdsWithin (hS hx)⟩

end

/-! ## Gluing immersions -/

namespace Wall

variable {M N : Mfd 4} {W : Wall M} {X : Wall N} {k : ℕ∞ω}
    {S U : Set M} {T : Set N} {x : M} {f g : M → N}

/-- Germ of immersion between fixed regions at a point. -/
def ImmHere (W : Wall M) (X : Wall N) (k : ℕ∞ω) (U : Set M) (T : Set N)
    (f : M → N) (x : M) : Prop :=
  ∃ A, RelOpen A U ∧ x ∈ A ∧ W.Imm X k A T f

lemma Imm.here (i : W.Imm X k U T f) (hx : x ∈ U) : W.ImmHere X k U T f x :=
  ⟨_, .refl _, hx, i⟩

namespace ImmHere

lemma mem (i : W.ImmHere X k U T f x) : x ∈ U := by
  obtain ⟨A, h, hx, -⟩ := i
  exact h.subset hx

lemma eventually (i : W.ImmHere X k U T f x) :
    ∀ᶠ y in 𝓝[U] x, W.ImmHere X k U T f y := by
  obtain ⟨A, h, hx, i⟩ := i
  filter_upwards [h.mem x hx] with _ hy using ⟨A, h, hy, i⟩

lemma congr (i : W.ImmHere X k U T f x) (h : W.Basic k U)
    (cg : ∀ᶠ y in 𝓝 x, CdAt M N (k + 1) g y) (he : g =ᶠ[𝓝[U] x] f) :
    W.ImmHere X k U T g x := by
  obtain ⟨A, ha, hx, i⟩ := i
  obtain ⟨O, hs, ho, hxo⟩ := mem_nhds_iff.mp (cg.and (eventually_nhdsWithin_iff.mp he))
  have h' : RelOpen (A ∩ O) U := ha.inter_open ho
  exact ⟨_, h', ⟨hx, hxo⟩, (i.restrict inter_subset_left subset_rfl).congr (h.mono h')
    ⟨_, ho, inter_subset_right, fun _ hy => (hs hy).1.cdWithinAt⟩
    (fun _ hy => (hs hy.2).2 (h'.subset hy))⟩

lemma around (h : W.Basic k U) (h' : X.Basic k T)
    (i : ∀ x ∈ S, W.ImmHere X k U T f x) :
    ∃ A, RelOpen A U ∧ S ⊆ A ∧ W.Imm X k A T f := by
  let A := {x | W.ImmHere X k U T f x}
  have ha : RelOpen A U := ⟨fun _ hx => mem hx, fun _ hx => eventually hx⟩
  refine ⟨_, ha, fun x => i x, Imm.of_local (h.mono ha) h' fun _ hx => ?_⟩
  obtain ⟨_, ho, hx, hi⟩ := hx
  exact ⟨_, hx, h.mono ho, hi⟩

end ImmHere

/-- Glue compatible immersion germs along `S` to an immersion on a
neighborhood. -/
theorem glue_imm [Nonempty N] (h : W.Basic k U) (h' : X.Basic k T)
    (P : M → (M → N) → Prop)
    (loc : ∀ a ∈ S, ∃ f, ∀ᶠ x in 𝓝[S] a, P x f)
    (imm : ∀ x ∈ S, ∀ f, P x f → W.ImmHere X k U T f x)
    (unq : ∀ x ∈ S, ∀ f g, P x f → P x g → f =ᶠ[𝓝[U] x] g) :
    ∃ f A, RelOpen A U ∧ S ⊆ A ∧ W.Imm X k A T f ∧
      ∀ x ∈ S, ∀ g, P x g → f =ᶠ[𝓝[U] x] g := by
  have hex x (hx : x ∈ S) : ∃ g, P x g := by
    obtain ⟨g, hg⟩ := loc x hx
    exact ⟨g, hg.self_of_nhdsWithin hx⟩
  have hs : S ⊆ U := fun x hx => (imm x hx _ (hex x hx).choose_spec).mem
  have hk : k + 1 ≤ ∞ := by simpa using add_le_add_left h.high 1
  obtain ⟨f, cf, hf⟩ := glue_relative hk hs (h.reg.mono hs) h'.reg P loc
    (fun x hx g hp => by
      obtain ⟨_, ho, hxa, i⟩ := imm x hx g hp
      exact ⟨i.maps (h.mono ho) hxa, i.cdNear.eventually hxa⟩) unq
  have hi x (hx : x ∈ S) : W.ImmHere X k U T f x := by
    obtain ⟨g, hp⟩ := hex x hx
    exact (imm x hx g hp).congr h (cf.eventually hx) (hf x hx g hp)
  obtain ⟨_, ho, hs, i⟩ := ImmHere.around h h' hi
  exact ⟨f, _, ho, hs, i, hf⟩

/-- An immersion given only on values on the nonnegative side,
with local extensions, has a global ambient extension. -/
theorem globalize_imm (h : W.Basic k U) (h' : X.Basic k T)
    (loc : ∀ x ∈ U, ∃ g, W.ImmHere X k U T g x ∧ g =ᶠ[𝓝[U] x] f) :
    ∃ g, W.Imm X k U T g ∧ EqOn g f U := by
  by_cases ne : Nonempty N
  · let P := fun x g => W.ImmHere X k U T g x ∧ g =ᶠ[𝓝[U] x] f
    have hp x (hx : x ∈ U) : ∃ g, ∀ᶠ y in 𝓝[U] x, P y g := by
      obtain ⟨g, i, he⟩ := loc x hx
      use g
      filter_upwards [i.eventually, (eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono
        nhdsWithin_le_nhds] with _ j he using ⟨j, eventually_nhdsWithin_iff.mpr he⟩
    obtain ⟨g, _, -, hu, i, hg⟩ := glue_imm h h' P hp (fun _ _ _ h => h.1)
      (fun _ _ _ _ h h' => h.2.trans h'.2.symm)
    refine ⟨g, i.restrict hu subset_rfl, fun x hx => ?_⟩
    obtain ⟨_, hp⟩ := loc x hx
    exact ((hg x hx _ hp).trans hp.2).self_of_nhdsWithin hx
  · exact ⟨f, Imm.of_local h h' (fun x _ => (ne ⟨f x⟩).elim), fun _ _ => rfl⟩

end Wall
end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
