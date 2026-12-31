module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.ACloudJoint
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Sharp
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Range
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Kernel

/-!
# Joint injectivity and faithfulness of temperature

Use the joint repair estimate on the representatives of a
candidate kernel vector: any given precision requires only finitely
many tests, so the representative does eventually satisfy all
those tests simultaneously.

Transfer also lifts ball-image surjections such as onto range.
Factorization now gives faithfulness, and reflection of joint kernel
inclusions follows by making joint annihilator a cloud.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ACloud

open Function Scale

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  (A : ACloud E X) (T : Zoom E)
  {Z : Type} [AddCommGroup Z] [Module E.R Z]

section

variable {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
  (B : ∀ i, ACloud E (Y i)) (f : ∀ i, A.tame →ₗ[E.R] (B i).tame)

private lemma sent (C : ACloud E Z) (hc : C.rank ≠ ⊤)
    (g : A.tame →ₗ[E.R] C.tame) (x : A.warm T)
    (zero : A.tmap T C g (A.pack T x) = 0) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ ω in T.env, ∃ h,
      (g ⟨T.rep x.val ω, h⟩).val ∈ C.ball (δ * 2⁻¹^(T.idx ω + 1)) := by
  rw [tmap_pack, pack_eq_zero] at zero
  filter_upwards [(T.mem_set).mp ((C.cold_eq_mul T hc hδ).subset zero),
    A.rep_wmap T C g x] with _ h ⟨p, e⟩
  exact ⟨p, e ▸ h⟩

theorem tmap_joint (ha : A.rank ≠ ⊤) (hb : ∀ i, (B i).rank ≠ ⊤)
    (inj : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∀ x, (∀ i, A.tmap T (B i) (f i) x = 0) → x = 0 := by
  intro y hy
  obtain ⟨x, rfl⟩ := A.pack_surjective T y
  rw [pack_eq_zero]
  apply (A.cold_eq T ha).symm.subset
  refine T.reflect_melt (A.zoom_full T) (Eventually.of_forall fun _ => A.stable _) ?_
  intro c hc
  obtain ⟨s, δ, hδ, dec⟩ := A.joint_decay B f ha inj
    (show (0 : ℝ≥0) < 2⁻¹ by norm_num) (by norm_num) (ENNReal.ofReal_pos.mpr hc)
  refine ⟨fun n => {u | A.fee u (2⁻¹^(n+1)) ≤ ENNReal.ofReal c * (n+1 : ℝ≥0∞)},
    Eventually.of_forall (fun _ m u h => (A.fee_smul m u _).trans h), ?_,
    Eventually.of_forall fun _ => iSup_le fun _ => iSup_le fun h => h⟩
  rw [T.mem_set]
  filter_upwards [(T.mem_set).mp ((A.warm_eq T ha).subset x.property),
    eventually_all.mpr (fun i : ↥s => A.sent T _ (hb i) _ x (hy i) hδ)]
    with ω warm hit
  rw [mul_comm, ← Nat.cast_add_one]
  exact dec _ ⟨_, A.bounded warm⟩ warm fun i hi => (hit ⟨i, hi⟩).choose_spec

end

section

variable (C : ACloud E Z) (g : A.tame →ₗ[E.R] C.tame)

theorem tmap_injective (ha : A.rank ≠ ⊤) (hc : C.rank ≠ ⊤)
    (inj : Injective g) :
    Injective (A.tmap T C g) := by
  rw [injective_iff_map_eq_zero] at inj ⊢
  exact fun x h => A.tmap_joint T (fun _ : Unit => C) (fun _ => g) ha (fun _ => hc)
    (fun _ h => inj _ (h ())) x (fun _ => h)

theorem tmap_onto (ha : A.rank ≠ ⊤) (hc : C.rank ≠ ⊤)
    (onto : ∀ z ∈ C.ball 1, ∃ x : A.tame, x.val ∈ A.ball 1 ∧ (g x).val = z) :
    Surjective (A.tmap T C g) := by
  intro v
  obtain ⟨z, rfl⟩ := C.pack_surjective T v
  let R (_ : ℕ) : Set (Z × X) :=
    {p | p.2 ∈ A.ball 1 ∧ ∃ h, (g ⟨p.2, h⟩).val = p.1}
  have st n : E.Stable (R n) := by
    rintro m ⟨y, x⟩ ⟨hx, h, e⟩
    refine ⟨A.stable 1 m hx, A.bounded (A.stable 1 m hx), ?_⟩
    have a := E.equivar_linearMap (C.tame.subtype.comp g) m ⟨x, h⟩
    exact a.trans (congrArg (m • ·) e)
  have hz := (T.mem_set).mp ((C.warm_eq T hc).subset z.property)
  obtain ⟨x, hx⟩ := T.solve R (Eventually.of_forall st) z.val (hz.mono fun _ hz => by
    obtain ⟨u, p, e⟩ := onto _ hz
    exact ⟨u.val, p, u.property, e⟩)
  have warm := (A.warm_eq T ha).symm.subset ((T.mem_set).mpr (hx.mono fun _ h => h.1))
  refine ⟨A.pack T ⟨x, warm⟩, ?_⟩
  rw [tmap_pack]
  refine congrArg _ (Subtype.ext (T.ext ?_))
  filter_upwards [A.rep_wmap T C g ⟨x, warm⟩, hx] with _ ⟨_, e⟩ h
  exact e.trans h.2.choose_spec

theorem tmap_eq_zero_iff (ha : A.rank ≠ ⊤) (hc : C.rank ≠ ⊤) :
    A.tmap T C g = 0 ↔ g = 0 := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ A.tmap_zero T C⟩
  let D := A.range C g
  have hd : D.rank ≠ ⊤ := ne_top_of_le_ne_top ha (A.range_rank C g)
  let e : A.tame →ₗ[E.R] D.tame := A.rangeMap C g
  let m : D.tame →ₗ[E.R] C.tame := Submodule.inclusion (A.range_tame C g)
  have mono := D.tmap_injective T C m hd hc (Submodule.inclusion_injective _)
  have epi := A.tmap_onto T D e ha hd (fun _ hx => hx)
  have zero (x) : D.tmap T C m x = 0 := by
    obtain ⟨y, rfl⟩ := epi x
    rw [← LinearMap.comp_apply, ← tmap_comp, show m ∘ₗ e = g from LinearMap.ext (fun _ => rfl),
      h, LinearMap.zero_apply]
  have : Subsingleton (D.Temp T) :=
    ⟨fun x y => mono ((zero x).trans (zero y).symm)⟩
  have bot := D.rank_zero_iff.mp ((D.temp_length T hd).symm.trans (T.target.length_subsingleton _))
  exact LinearMap.ext fun x => Subtype.ext ((Submodule.mem_bot _).mp
    ((le_of_eq bot) (e x).property))

end

section

variable {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module E.R (Y i)]
  (B : ∀ i, ACloud E (Y i)) (f : ∀ i, A.tame →ₗ[E.R] (B i).tame)

theorem of_tmap_vanish (ha : A.rank ≠ ⊤)
    (C : ACloud E Z) (hc : C.rank ≠ ⊤) (g : A.tame →ₗ[E.R] C.tame)
    (h : ∀ x, (∀ i, A.tmap T (B i) (f i) x = 0) → A.tmap T C g x = 0) :
    ∀ x, (∀ i, f i x = 0) → g x = 0 := by
  let D := A.annihilator B f
  have hd : D.rank ≠ ⊤ := ne_top_of_le_ne_top ha (A.annihilator_rank B f)
  let m : D.tame →ₗ[E.R] A.tame := Submodule.inclusion (A.annihilator_tame_le B f)
  have zero (i) : f i ∘ₗ m = 0 :=
    LinearMap.ext fun y => (A.annihilator_tame B f (m y)).mp y.property i
  have m0 : g ∘ₗ m = 0 := by
    apply (D.tmap_eq_zero_iff T C _ hd hc).mp
    rw [tmap_comp]
    refine LinearMap.ext fun y => h _ fun i => ?_
    rw [← LinearMap.comp_apply, ← tmap_comp, zero, tmap_zero, LinearMap.zero_apply]
  intro x hx
  exact LinearMap.congr_fun m0 ⟨_, (A.annihilator_tame B f x).mpr hx⟩

theorem tmap_joint_iff (ha : A.rank ≠ ⊤) (hb : ∀ i, (B i).rank ≠ ⊤) :
    (∀ x, (∀ i, A.tmap T (B i) (f i) x = 0) → x = 0) ↔
      ∀ x, (∀ i, f i x = 0) → x = 0 := by
  refine ⟨fun h => ?_, A.tmap_joint T B f ha hb⟩
  exact A.of_tmap_vanish T B f ha A ha LinearMap.id fun x hx => by
    rw [h x hx, map_zero]

end

theorem tmap_injective_iff (C : ACloud E Z) (g : A.tame →ₗ[E.R] C.tame)
    (ha : A.rank ≠ ⊤) (hc : C.rank ≠ ⊤) :
    Injective (A.tmap T C g) ↔ Injective g := by
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  simpa using A.tmap_joint_iff T (fun _ : Unit => C) (fun _ => g) ha (fun _ => hc)

theorem tmap_faithful (C : ACloud E Z) (ha : A.rank ≠ ⊤) (hc : C.rank ≠ ⊤) :
    Injective (A.tmap T C) := by
  intro f g h
  rw [← sub_eq_zero, ← A.tmap_eq_zero_iff T C _ ha hc, tmap_sub, h, sub_self]

end OAI.NumberTheory.Langlands.BlochKato.TP.ACloud
