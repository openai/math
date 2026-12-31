module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWindLabel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CuffAcross
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Clearing the constraint

First we derive uniqueness from the armor assumption for bounded,
regular fields. When the residual and allocation vanish, we get
vacuum by applying this to C. Likewise, for bounded regular variations
with zero linearized residual and allocation we get the linearized
Einstein equation.

Some helpers for this and further consequences of stability:
* `Cloak`: spatially periodic field with bounded classical derivatives.
* `Static.fits`: getting phase compatibility (including velocity)
  in particular after extending canonically by stencil.
* `Mask`: producing compatibility at the E inlet.
* `env_both`, `C_both`: bounded regularity including the variation,
  assuming a smooth constraint function (we clip to apply this).
* `Palace.bundle`, `Palace.dbundle`: abstracting the essential
  equation of the constraint from any conditions on growth.
* `Keep`: stability and solution in a single chamber; here
  the remaining condition needed to clear the constraint is zero
  on the inlet strip. We apply this via overlap in a pair of chambers.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.EAlg SmoothBranching.EAlg Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra
open scoped Topology ContDiff

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

namespace PB

/-! ## Bounded regular fields -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n j : ℕ}

structure Cloak (n : ℕ) (w : Ground E) : Prop where
  profile : Profile n w
  iso : (Iso n univ).mem w

namespace Cloak

variable {w : Ground E}

theorem of_le (h : Cloak n w) (hle : j ≤ n) : Cloak j w :=
  ⟨h.profile.of_le (by exact_mod_cast hle), h.iso.imp fun _ g => Iso_of_le g hle⟩

theorem cd (h : Cloak n w) : ContDiff ℝ n w.uncurry := h.profile.cd

theorem cls (h : Cloak n w) : w.Class n univ :=
  fun _ _ _ => h.cd.contDiffAt

theorem per (h : Cloak n w) : w.Per univ :=
  fun _ _ => h.profile.per _

theorem of_cls (hc : w.Class n univ) (hp : w.Per univ) (hi : (Iso n univ).mem w) :
    Cloak n w :=
  ⟨⟨contDiff_iff_contDiffAt.mpr fun _ => hc.at (mem_univ _), fun _ => hp _ (mem_univ _)⟩, hi⟩

theorem bound (h : Cloak n w) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, jnorm n w.uncurry z ≤ B :=
  let ⟨_, hi⟩ := h.iso
  ⟨_, hi.1, fun z => ((Iso_jnorm_iff .univ h.cls).mp hi).2 z (mem_univ _)⟩

theorem of_bound (hc : ContDiff ℝ n w.uncurry) (hp : w.Per univ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z, jnorm n w.uncurry z ≤ B) : Cloak n w :=
  have hd : w.Class n univ := fun _ _ _ => hc.contDiffAt
  of_cls hd hp ⟨_, (Iso_jnorm_iff .univ hd).mpr ⟨hB, fun z _ => hb z⟩⟩

theorem periodic (hp : Profile n w) {P : ℝ} (he : Function.Periodic w P) (hl : 0 < P) :
    Cloak n w :=
  ⟨hp, hp.iso he hl⟩

theorem j1 (h : Cloak (n+1) w) : Cloak n w.j1 :=
  have hc := h.cls.of_le (show 1 ≤ n+1 by omega)
  of_cls h.cls.j1 (h.per.j1 hc .univ)
    (h.iso.imp fun _ g => Iso_j1 g hc .univ)

theorem prod {v : Ground F} (h : Cloak n w) (g : Cloak n v) :
    Cloak n (fun t x => (w t x, v t x)) :=
  let ⟨_, hi⟩ := h.iso
  let ⟨_, gi⟩ := g.iso
  ⟨⟨h.cd.prodMk g.cd,
    fun t x k => Prod.ext (h.profile.per t x k) (g.profile.per t x k)⟩,
    ⟨_, Track.iso_pair.mpr
      ⟨Iso_valid.mono hi (le_max_left ..), Iso_valid.mono gi (le_max_right ..)⟩⟩⟩

variable [FiniteDimensional ℝ E]

theorem comp (h : Cloak n w) {f : E → F} (hf : ContDiff ℝ n f) :
    Cloak n (fun t x => f (w t x)) :=
  let ⟨B, _, hb⟩ := h.bound
  let ⟨_, hc, hc'⟩ := Track.comp_bound hf B
  of_bound (hf.comp h.cd) (fun t _ x k => congrArg _ (h.profile.per t x k))
    hc (fun z => hc' h.cd.contDiffAt (hb z))

theorem of_iso (h : (Iso (n+1) univ).mem w) (hp : w.Per univ) : Cloak n w :=
  let ⟨_, hi⟩ := h
  of_cls (Iso_class hi isOpen_univ) hp ⟨_, Iso_of_le hi (by omega)⟩

variable [RegAPI]

theorem tri (h : Cloak (n+1) w) : (Tri n n univ).mem w :=
  let ⟨_, hi⟩ := h.iso
  let ⟨_, _, he⟩ := Iso_tri (E := E) n
  ⟨_, he hi h.per⟩

theorem of_tri {s : ℝ} (h : (Tri s j univ).mem w) (hs : n + 3 ≤ s) (hj : n < j) :
    Cloak n w :=
  let ⟨_, ht⟩ := h
  let ⟨_, _, he⟩ := Tri_iso (E := E) (n+1)
  of_iso ⟨_, he (Tri_of_le ht (by push_cast; linarith) hj)⟩ (WS_per (Tri_ws_zero ht))

theorem wave (h : Cloak (n+2) w) : (Wave (n+1) univ).mem w := by
  obtain ⟨B, ht⟩ := h.tri
  push_cast at ht
  have hc : w.Class 1 univ := h.cls.of_le (by omega)
  exact ⟨B, Wave_iff.mpr
    ⟨hc, Tri_ws_zero ht, Tri_ws_zero (Tri_dt ht hc .univ)⟩⟩

end Cloak

abbrev tube (K : Set (V 3)) := sp ⁻¹' K

abbrev Vanish (K : Set (V 3)) {α : Type} [Zero α] (w : Ground α) :=
  ∀ t x, x ∈ K → w t x = 0

variable {K Z : Set (V 3)} {c : Shop}

/-! ## Canonical representative -/

section
variable [RegAPI] [FiniteDimensional ℝ E]

theorem Static.fits {T} {v : Ground E}
    (h : Static c K) (hT : Span T) (hv : v.Class 2 T)
    (hp : ∀ t ∈ T, (Phase.gauge 6).mem (v.pair t))
    (hc : ∀ t ∈ T, c.Canon (v t)) (hs : ∀ t ∈ T, c.Safe t (v t)) :
    c.FitsOn T v := by
  intro t ht
  have hv' := hv.of_le (show 1 ≤ 2 by decide)
  refine ⟨⟨hc t ht, hs t ht⟩, ?_, fun x hx => ?_⟩
  · exact dt_extendPhys h.shop.out hT hv' (fun _ hτ => (hp _ hτ).imp fun _ g => by
      exact without_expected_type (Phase.gauge_of_le g (show 5 ≤ _ by norm_num)).1) hc ht
      ((hp t ht).imp fun _ g => by rw [show (5 : ℝ) = 6-1 by norm_num]; exact g.2) (fun _ _ => rfl)
  · have e := h.jets_zero hT hv hs ht (subset_closure (h.inner t ▸ hx))
    exact (hv'.onSpace.grad ht (mem_univ x) 0).symm.trans (congrArg (fun q => q.1.2 0) e)

theorem Static.canonical [ParaPhysAPI] {w : Ground E}
    (h : Static c K) (hw : Cloak 100 w) (hs : ∀ t, c.Safe t (w t)) :
    ∃ v : Ground E, v.Class 2 univ ∧ c.FitsOn univ v ∧
      (Wave 32 univ).mem v ∧ EqOn w.uncurry v.uncurry (tube K) := by
  let v : Ground E := fun t => c.cut (w t)
  obtain ⟨_, ht⟩ := (hw.of_le (by decide : 61 ≤ 100)).tri (n := 60)
  have hv : Cloak 33 v := by
    obtain ⟨_, _, he⟩ := Tri_extendPhys (E := E) c.st (s := 50) (j := 40) (by norm_num)
    exact Cloak.of_tri ⟨_, he h.shop.out.torOpen.isOpen
      (Tri_of_le ht (by norm_num) (by decide))⟩ (by norm_num) (by decide)
  have hm (t) : (torGauge (sob 60)).mem (w t) := ⟨_, WS_apply (Tri_ws_zero ht) (mem_univ t)⟩
  have he (t) : EqOn (v t) (w t) (closure c.out) :=
    (h.shop.out.eqOn_extendPhys (by norm_num) (hm t)).closure
      (hv.cls.space (mem_univ t)).continuous (hw.cls.space (mem_univ t)).continuous
  have hc := hv.cls.of_le (show 2 ≤ 33 by decide)
  have hwave : (Wave 32 univ).mem v := by
    convert hv.wave (n := 31) using 2; norm_num
  refine ⟨v, hc, ?_, hwave, fun _ hz => (he _ (h.subset hz)).symm⟩
  exact h.fits .univ hc
    (fun _ hτ => Wave_pair_mem (Wave_mem_of_le hwave (by norm_num)) hτ)
    (fun t _ => h.shop.out.extendPhys_extendPhys (by norm_num) (hm t))
    (fun t _ x hx => (he t (subset_closure (h.shop.sub t hx))).trans (hs t x hx))

end

/-! ## Mask at the E inlet

A bounded regular field may vanish on a strip of the chamber at
the inlet, but be nonzero further in. We mask it out to get
the homogeneous inflow property.
-/

structure Mask (c : Shop) (K Z : Set (V 3)) : Prop where
  dense : tube K ⊆ closure (interior (tube K))
  strip : Z ⊆ K
  apply {n : ℕ} {w : Ground X} (hw : Cloak n w) (hz : Vanish Z w) :
    ∃ v : Ground X, Cloak n v ∧ (∀ t, c.Safe t (v t)) ∧
      EqOn w.uncurry v.uncurry (tube K) ∧ (∀ t, w t = 0 → v t = 0)

theorem maskI : Mask shopI ki ∅ :=
  ⟨fun _ hz => closure_sp_ki hz, empty_subset _,
    fun hw _ => ⟨_, hw, fun _ _ h => h.elim, fun _ _ => rfl, fun _ => id⟩⟩

theorem maskE {b r : ℝ} (hb : b ≤ 0.133) (hr : 0.18 ≤ r) :
    Mask (inlet b) (ke r) (ke 0.133) := by
  refine ⟨fun _ hz => closure_sp_ke hr hz,
    fun _ hx => ⟨hx.1, hx.2.trans (le_trans (by norm_num) hr)⟩, ?_⟩
  intro n w hw hz
  let v : Ground X := fun t x => if torRadF x < 0.130 then 0 else w t x
  have hwz (t) (x) (hx : torRadF x ∈ Icc 0.123 0.133) : w t x = 0 := by
    obtain ⟨k, _, e⟩ := torRadF_cube x
    rw [← hw.profile.per t x k]
    rw [e] at hx
    exact hz _ _ hx
  have zero (t) (x) (hx : torRadF x ≤ 0.133) : v t x = 0 := by
    dsimp [v]; split
    · rfl
    · rename_i h
      exact hwz t x ⟨le_trans (by norm_num) (not_lt.mp h), hx⟩
  have eq (t) (x) (hx : 0.123 ≤ torRadF x) : v t x = w t x := by
    dsimp [v]; split
    · rename_i h
      exact (hwz t x ⟨hx, h.le.trans (by norm_num)⟩).symm
    · rfl
  refine ⟨v, ?_, fun t x h => zero t x ((mem_ballE.mp h).le.trans hb),
    fun _ h => (eq _ _ (h.1.trans (le_torRadF _))).symm,
    fun t he => funext fun x => by simp [v, he]⟩
  obtain ⟨B, hB, hb⟩ := hw.bound
  have claim (z) : ContDiffAt ℝ n v.uncurry z ∧ jnorm n v.uncurry z ≤ B := by
    have hc := (continuous_torRadF.comp continuous_sp).continuousAt (x := z)
    by_cases h : torRadF (sp z) < 0.133
    · have e : v.uncurry =ᶠ[𝓝 z] fun _ => 0 :=
        (hc.eventually (ge_mem_nhds h)).mono fun _ hy => zero _ _ hy
      rw [jnorm_congr e]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq e, by simp [jnorm_le_iff, hB]⟩
    · have l : 0.123 < torRadF (sp z) := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
      have e : v.uncurry =ᶠ[𝓝 z] w.uncurry :=
        (hc.eventually (le_mem_nhds l)).mono fun _ hy => eq _ _ hy
      rw [jnorm_congr e]
      exact ⟨hw.cd.contDiffAt.congr_of_eventuallyEq e, hb _⟩
  exact Cloak.of_bound (contDiff_iff_contDiffAt.mpr fun z => (claim z).1)
    (fun t ht x k => by simp only [v, torRadF_per x k, hw.per t ht x k]) hB (fun z => (claim z).2)

/-! ## Uniqueness at the machine and raw level -/

variable {P r : ℝ}

namespace Service

variable {I : Type} [Fintype I] {l : Machine I} {w : Ground (I → ℝ)} [RunAPI]

theorem hom_solution (h : Service l c r) (hc : Static c K)
    {T : Set ℝ} (hT : Span T) (hwin : l.Window T) (hw : w.Class 2 T) (hf : c.FitsOn T w)
    {s : ℝ} (hb : (Wave s T).mem w) (he : ∀ t ∈ T, ∀ x ∈ K, l.raw w t x = 0) :
    l.Sol c s T 0 w := by
  refine ⟨hb, hf, hw, fun t ht => ?_⟩
  obtain ⟨_, hb⟩ := hb
  have hp := WS_per (Wave_iff.mp hb).2.1
  rw [h.op_eq hwin hw ht]
  exact hc.eqOn_out (h.raw_per hT hw hp t ht) (fun _ _ => rfl)
    (h.raw_safe hc hT hw hf ht) Shop.safe_zero (fun _ hx => he t ht _ hx)

theorem sol_zero (h : Service l c r) (hn : l.NoTrail c 32 (-4))
    (hw : l.Sol c 32 univ 0 w) : w = 0 := by
  have hp := hw.mono (subset_univ (Iic 0))
  have he := Machine.noTrail_zero_iff.mp (hn.rate (by norm_num)) w hp
  funext t
  by_cases ht : t ≤ 0
  · exact he ht
  have hs := (hw.mono (subset_univ (Icc 0 t))).of_le (show (20 : ℝ) ≤ 32 by norm_num)
  exact ((h.ready.mono (subset_univ _)).runs (not_le.mp ht) Machine.aligned_zero).unique hs .zero
    (hp.class_one.pair_congr Class.zero (span_Iic _) he (mem_Iic.mpr le_rfl)) ⟨(not_le.mp ht).le, le_rfl⟩

end Service

theorem delay_local {I : Type} [Fintype I] {w v : Ground (I → ℝ)}
    {d : Delay I}
    (h : ∀ i, EqOn w.j1.uncurry v.j1.uncurry (footprint (d.sensor i))) :
    d.act w = d.act v := by
  suffices d.readings w = d.readings v by unfold Delay.act; rw [this]
  funext n i
  refine sample_congr fun t _ x hx => ?_
  by_cases he : d.sensor i t x = 0
  · simp [he, Delay.dot]
  · rw [← uncurry_tx w.j1, ← uncurry_tx v.j1, h i (tx_mem_footprint hx he)]

variable {s : Scene} {u : Ground G} {γ : ℕ} {w : Ground X}

theorem aux_congr (a : Aux)
    (hs : ∀ z ∈ s.setup.sensors, sp z ∈ K)
    (hd : tube K ⊆ closure (interior (tube K)))
    {v : Ground X} (hw : ∀ z ∈ tube K, ContDiffAt ℝ 2 w.uncurry z)
    (hv : ∀ z ∈ tube K, ContDiffAt ℝ 2 v.uncurry z)
    (he : EqOn w.uncurry v.uncurry (tube K)) (t x) (hx : x ∈ K) :
    s.aux a u w t x = s.aux a u v t x := by
  have hj : EqOn w.j2.uncurry v.j2.uncurry (tube K) := by
    rw [uncurry_j2, uncurry_j2]
    exact fun _ hz => j2_closure (hw _ hz) (hv _ hz) (hd hz) he
  have ha : (s.auxDelay a u).act w = (s.auxDelay a u).act v :=
    delay_local (fun _ _ hz => congrArg Prod.fst (hj (hs _ (a.sensors hz))))
  unfold Scene.aux
  rw [ha, ← uncurry_tx w.j2, ← uncurry_tx v.j2, hj (by simpa [tube])]

section
variable [ClipAPI] [RegAPI] [ParaPhysAPI] [LabelAPI] [RunAPI]

/-- Only asking bounded regularity of a representative agreeing in K. -/
theorem Boreas.zero_on (h : Boreas s γ u K c P r) (hm : Mask c K Z)
    (ha : s.Armored u K c) (a : Aux)
    (hw : ∀ z ∈ tube K, ContDiffAt ℝ 2 w.uncurry z)
    (hr : ∃ v : Ground X, Cloak 100 v ∧ EqOn w.uncurry v.uncurry (tube K))
    (hz : Vanish Z w)
    (he : Vanish K (s.aux a u w)) :
    Vanish K w := by
  obtain ⟨w₁, h₁, e₁⟩ := hr
  obtain ⟨w₂, h₂, hs, e₂, -⟩ := hm.apply h₁ (by
    intro t x hx
    rw [← uncurry_tx w₁, ← e₁ (by simpa [tube] using hm.strip hx), uncurry_tx]
    exact hz t x hx)
  obtain ⟨v, hv, hf, hb, e₃⟩ := h.toStatic.canonical h₂ hs
  have eq := (e₁.trans e₂).trans e₃
  have ser := h.service a
  have hsol := ser.hom_solution h.toStatic .univ ser.ready.window_univ hv hf hb (fun t _ x hx =>
    (h.ready.windRaw h.sensors a _ t hx).trans
      ((aux_congr a h.sensors hm.dense hw (fun _ _ => hv.at (mem_univ _)) eq t x hx).symm.trans
        (he t x hx)))
  intro t x hx
  rw [← uncurry_tx w, eq (by simpa [tube]), ser.sol_zero (h.armored_iff.mp ha a) hsol]
  rfl

end

/-! ## Regularity of the constraint -/

section
variable [Wiring.API]

private theorem Cloak.touch (h : Cloak 1 u) (b : Hy Box) :
    Wiring.Touch .base b {z | z 0 ∈ (univ : Set ℝ)} u 1 :=
  Wiring.touch_of_iso ((Iso_valid.bound_const h.iso).const_box Iso_evValid b)
    (.of_forall fun _ => h.cls) (.of_forall .univ)

set_option synthInstance.maxSize 2048

theorem env_both {D : Doctrine} (hc : ContDiff ℝ ∞ D.C)
    (h : Shape ((n : ℕ∞) + 1) s) (hp : s.Periodic P)
    (hu : Cloak 1 u) :
    Cloak n (D.env s u) ∧
    ∀ v, Cloak 1 v → Cloak n (D.denv s u v) := by
  let b : Box := ⟨∅, fun _ => 1, fun _ => zero_lt_one, fun _ => le_rfl⟩
  have hm : Wiring.Mix .base b n s.setup s := .fixed (.const _) h hp
  have ht := hu.touch b
  have hr := Wiring.CReady.of_smooth hc Wiring.Cover.full hm.envBase_safe ht.j1.safeValues
  exact ⟨⟨h.env _ _, ev_const.mp (hm.env hr ht (.of_forall .univ)).of_const_box.mem⟩,
    fun _ hv => ⟨h.denvξ .., ev_const.mp
      (hm.denv hr ht (hv.touch b) (.of_forall .univ)).of_const_box.mem⟩⟩

theorem C_both {D : Doctrine} (hc : ContDiff ℝ ∞ D.C)
    (h : Shape ((n : ℕ∞) + 1) s) (hp : s.Periodic P)
    (hu : Cloak (n+1) u) :
    Cloak n (D.Cfull s u) ∧
    ∀ v, Cloak (n+1) v → Cloak n (D.dCfull s u v) :=
  have le_inf : ∀ k : ℕ, (k : ℕ∞ω) ≤ ∞ := fun _ => WithTop.coe_le_coe.mpr le_top
  have hc' : ContDiff ℝ n (fderiv ℝ D.C) :=
    hc.fderiv_right (by simp)
  let ⟨he, hd⟩ := env_both hc h hp (hu.of_le (by omega))
  have hu' := he.prod hu.j1
  ⟨hu'.comp (hc.of_le (le_inf _)), fun _ hv =>
    (hu'.prod ((hd _ (hv.of_le (by omega))).prod hv.j1)).comp
      ((hc'.comp contDiff_fst).clm_apply contDiff_snd)⟩

end

lemma j1_cd_pb {n : ℕ∞ω} {v : Ground E} {z : V 4}
    (hv : ContDiffAt ℝ (n + 1) v.uncurry z) :
    ContDiffAt ℝ n v.j1.uncurry z := by
  rw [uncurry_j1]; exact WJ.j1_cd hv le_rfl

section
variable {z : V 4} {l : ℕ∞} (h : Shape (l + 1) s)
    (hu : ContDiffAt ℝ ((l : ℕ∞ω) + 1) u.uncurry z)
include h hu

theorem auxState_cd : ContDiffAt ℝ l (s.auxState u).uncurry z :=
  ((h.env orthodox u).cd.contDiffAt).prodMk (j1_cd_pb hu)

variable (hg : Reduced.Good (u.uncurry z))
include hg

theorem C_cd : ContDiffAt ℝ l (s.C u).uncurry z :=
  Reduced.C_cd (auxState_cd h hu) hg

theorem dC_cd {v : Ground G} (hv : ContDiffAt ℝ ((l : ℕ∞ω) + 1) v.uncurry z) :
    ContDiffAt ℝ l (s.dC u v).uncurry z :=
  have hf : ContDiffAt ℝ ((l : ℕ∞ω) + 1) Reduced.C ((s.auxState u).uncurry z) :=
    Reduced.C_cd contDiffAt_id hg
  ((hf.fderiv_right le_rfl).comp z (auxState_cd h hu)).clm_apply
    ((h.denvξ orthodox u v 0).cd.contDiffAt.prodMk (j1_cd_pb hv))

end

/-! ## Bianchi and the clearing argument -/

variable {ch : Cyl.Ch} {z : V 4} {v : Ground G}

/-- A constraint and physical quantity from a background or variation.
The auxiliary equation is homogeneous and the physical quantity
vanishes if the constraint does. -/
structure Bundle (s : Scene) (u : Ground G) (K : Set (V 3))
    (w : Ground X) (f : V 4 → G) : Prop where
  cd : ∀ z ∈ tube K, ContDiffAt ℝ 2 w.uncurry z
  eq : Vanish K (s.aux .c u w)
  clear (hw : Vanish K w) : EqOn f 0 (tube K)

/-- Background solution with allocator stress off. -/
structure Palace (s : Scene) (ch : Cyl.Ch) (u : Ground G)
    (K : Set (V 3)) : Prop where
  shape : Shape 500 s
  paint : s.paint = Paint.basic ch.sgn
  cloak : Cloak 500 u
  good : ∀ z ∈ tube K, Reduced.Good (u.uncurry z)
  dense : tube K ⊆ closure (interior (tube K))
  sensors : ∀ z ∈ s.setup.sensors, sp z ∈ K
  eq : Vanish K (s.F u)
  off : s.alloc (s.output u) = 0

lemma Vanish.jet (h : Vanish K w) (hd : tube K ⊆ closure (interior (tube K)))
    (hz : z ∈ tube K) (hw : ContDiffAt ℝ 1 w.uncurry z) :
    w.j1.uncurry z = 0 := by
  rw [uncurry_j1, j1_closure hw (g := 0) contDiffAt_const (hd hz) (fun _ hy => h _ _ hy)]
  exact Prod.ext rfl (funext fun _ => pd_zero)

namespace Palace

variable (h : Palace s ch u K)
include h

theorem cd (z : V 4) : ContDiffAt ℝ 3 u.uncurry z :=
  h.cloak.cd.contDiffAt.of_le (by decide)

theorem desk (hz : z ∈ tube K) : s.Desk ch u z :=
  ⟨h.shape.of_le (by decide), h.paint, h.cd _, h.good _ hz⟩

theorem constraint (hz : z ∈ tube K) : ContDiffAt ℝ 2 (s.C u).uncurry z :=
  C_cd (l := 2) (h.shape.of_le (by decide)) (h.cd _) (h.good _ hz)

theorem jet (hc : Vanish K (s.C u)) (hz : z ∈ tube K) : (s.C u).j1.uncurry z = 0 :=
  hc.jet h.dense hz ((h.constraint hz).of_le (by decide))

theorem correction (hz : z ∈ tube K)
    (hw : ContDiffAt ℝ 2 w.uncurry z) : ContDiffAt ℝ 1 (s.B u w).uncurry z :=
  let ⟨_, hp, ht⟩ := h.shape.timed
  Scene.B_cd (k := 1) (h.shape.of_le (by decide)).smooth.setup
    h.shape.span_pos ⟨_, hp, ht.setup⟩
    ((h.shape.of_le (by decide)).env (k := 1) ..).cd.contDiffAt
    ((h.cd _).of_le (by decide)) (h.good _ hz) hw

variable [WardAPI]

private theorem pack (hw : ∀ z ∈ tube K, ContDiffAt ℝ 2 w.uncurry z)
    {f : V 4 → G}
    (he : ∀ z ∈ tube K, 0 = f z + (s.B u w).uncurry z)
    (hb : ∀ g : Ground G, EqOn f g.uncurry (tube K) →
      ∀ z ∈ tube K, ContDiffAt ℝ 1 g.uncurry z → rip ch u g z = 0) :
    Bundle s u K w f := by
  refine ⟨hw, ?_, ?_⟩
  · have eq : EqOn f (uncurry ((-1 : ℝ) • (s.B u w))) (tube K) := by
      rw [neg_one_smul]
      exact fun _ hz => eq_neg_of_add_eq_zero_left (he _ hz).symm
    intro t x hx
    have hz : tx t x ∈ tube K := by simpa [tube]
    have hr := hb _ eq _ hz ((h.correction hz (hw _ hz)).const_smul (-1 : ℝ))
    rw [rip_smul, neg_one_smul, neg_eq_zero] at hr
    rw [← uncurry_tx (s.aux .c u w)]
    apply (Aux.c.N_eq_zero (h.good _ hz)).mp
    exact ((h.desk hz).aux_c (hw _ hz)).trans hr
  · intro hv z hz
    have e := hv.jet h.dense hz ((hw _ hz).of_le (by decide))
    have eb : (s.B u w).uncurry z = 0 :=
      Scene.B_eq_zero e (fun y hy _ => hv _ _ (h.sensors y hy))
    simpa only [eb, add_zero, Pi.zero_apply] using (he z hz).symm

variable [GeometryAPI]

theorem bundle : Bundle s u K (s.C u) (weft ch u) := by
  refine h.pack (fun _ hz => h.constraint hz) ?_
    (fun _ he _ hz hg => weft_bianchi (h.dense hz) (h.cd _) (h.good _ hz) hg he)
  intro z hz
  have e := (h.desk hz).ward
  rw [(NE_eq_zero (f := s.F u) (h.good _ hz)).mpr (h.eq _ _ hz), h.off] at e
  exact e.trans (sub_zero _)

theorem dbundle (hc : Vanish K (s.C u))
    (hv : ∀ z ∈ tube K, ContDiffAt ℝ 3 v.uncurry z) {dξ}
    (hf : Vanish K (s.dFξ u v dξ)) (ho : s.alloc (s.setup.readA v + dξ) = 0) :
    Bundle s u K (s.dC u v) (dWeft ch u v) := by
  have hw := h.bundle.clear hc
  refine h.pack (fun _ hz => dC_cd (l := 2) (h.shape.of_le (by decide))
    (h.cd _) (h.good _ hz) (hv _ hz)) ?_
    (fun _ he _ hz hg =>
      dWeft_bianchi (h.dense hz) (h.cd _) (hv _ hz) (h.good _ hz) hg (hw hz) he)
  intro z hz
  have e := (h.desk hz).dward ((hv _ hz).of_le (by decide)) dξ (h.jet hc hz) (h.eq _ _ hz)
    (fun _ g => hc _ _ (h.sensors _ g))
  rw [(NE_eq_zero (f := s.dFξ u v dξ) (h.good _ hz)).mpr (hf _ _ hz), ho] at e
  exact e.trans (sub_zero _)

end Palace

/-! ## Applying stability -/

structure Keep (s : Scene) (ch : Cyl.Ch) (u : Ground G)
    (K Z : Set (V 3)) : Prop extends Palace s ch u K where
  gate : ∃ c P γ, Boreas s γ u K c P 250000 ∧ Mask c K Z ∧ s.Armored u K c

variable [ClipAPI]

namespace Keep

variable [Wiring.API] [WardAPI] [GeometryAPI] [RegAPI] [ParaPhysAPI] [LabelAPI] [RunAPI]
  (h : Keep s ch u K Z)
include h

theorem clear (hz : Vanish Z (s.C u)) :
    Vanish K (s.C u) ∧ EqOn (weft ch u) 0 (tube K) := by
  obtain ⟨_, _, γ, hb, hm, ha⟩ := h.gate
  obtain ⟨_, hl, _⟩ := hb.label
  have hw := (C_both (n := 100) (ClipAPI.C_cd γ)
    (h.shape.of_le (by decide)) hl.period (h.cloak.of_le (by decide))).1
  have he := ClipAPI.match_ready hb.ready h.sensors
  have hu := h.bundle
  have hc := hb.zero_on hm ha .c hu.cd
    ⟨_, hw, fun _ g => (he.C (hb.ready _ _ g)).symm⟩ hz hu.eq
  exact ⟨hc, hu.clear hc⟩

theorem dclear (hc : Vanish K (s.C u)) (hv : Cloak 500 v)
    {dξ} (hf : Vanish K (s.dFξ u v dξ)) (ho : s.alloc (s.setup.readA v + dξ) = 0)
    (hz : Vanish Z (s.dC u v)) :
    Vanish K (s.dC u v) ∧ EqOn (dWeft ch u v) 0 (tube K) := by
  obtain ⟨_, _, γ, hb, hm, ha⟩ := h.gate
  obtain ⟨_, hl, _⟩ := hb.label
  have hw := (C_both (n := 100) (ClipAPI.C_cd γ)
    (h.shape.of_le (by decide)) hl.period (h.cloak.of_le (by decide))).2 v (hv.of_le (by decide))
  have he := ClipAPI.match_ready hb.ready h.sensors
  have hu := h.dbundle hc (fun _ _ => hv.cd.contDiffAt.of_le (by decide)) hf ho
  have hd := hb.zero_on hm ha .c hu.cd
    ⟨_, hw, fun _ g => (he.dC (ξ := 0) (v := v) (hb.ready _ _ g)).symm⟩ hz hu.eq
  exact ⟨hd, hu.clear hd⟩

end Keep

/-! ## In the two chambers -/

variable {i e : Setup} {ξ : Slots ℝ} {k : ℕ∞}

omit [ClipAPI] in
private theorem Station.keep (h : Station s u k P)
    (hp : s.paint = Paint.basic ch.sgn) (hk : 1000000 ≤ k)
    (hg : ∀ t x, x ∈ K → Reduced.Good (u t x))
    (hh : Harbor s γ u K c) (hm : Mask c K Z)
    (ha : s.Armored u K c)
    (he : Vanish K (s.F u)) (ho : s.alloc (s.output u) = 0) :
    Keep s ch u K Z := by
  have hl : 0 < P := h.period.setup.pos
  have hn : (↑(500 : ℕ) : ℕ∞) ≤ k := le_trans (by norm_num) hk
  refine ⟨⟨h.shape.of_le hn, hp, .periodic (h.profile.of_le hn) h.periodic hl,
    fun _ hz => hg _ _ hz, hm.dense, hh.sensors, he, ho⟩, ?_⟩
  -- Repeat temporarily if necessary for the unit period minimum.
  obtain ⟨d, hd⟩ := exists_nat_gt (1/P)
  have hd' : 0 < d := by exact_mod_cast lt_trans (show (0 : ℝ) < _ by positivity) hd
  have h' : Station s u k (d*P) :=
    { h with period := h.period.repeat hd'
             periodic := by simpa [nsmul_eq_mul] using h.periodic.nsmul d }
  exact ⟨_, _, _, h'.boreas ((div_lt_iff₀ hl).mp hd).le hh (gap_250 hk), hm, ha⟩

theorem readyI (h : HallI i u k P) :
    ∃ γ, Ready γ ki u :=
  (ClipAPI.eventually_ready isCompact_ki h.profile.cd.continuous
    h.setup.periodic.pos h.periodic h.good).exists

theorem readyE (h : HallE e ξ r v k P) :
    ∃ γ, Ready γ (ke r) v :=
  (ClipAPI.eventually_ready (isCompact_ke r) h.profile.cd.continuous
    h.studio.setup.periodic.pos h.periodic h.studio.good).exists

omit [ClipAPI] in
theorem rim_le (h : HallE e ξ r v k P) : (0.133 : ℝ) ≤ r :=
  le_trans (by norm_num) h.studio.radius.1

variable [PanelAPI]

theorem keepI (h : HallI i u k P) (hk : 1000000 ≤ k)
    (ha : i.shrink.Armored u ki shopI)
    (hf : Vanish ki (i.shrink.F u)) :
    Keep i.shrink .i u ki ∅ :=
  let ⟨_, hr⟩ := readyI h
  (stationI h).keep rfl hk h.good (harborI h.setup h.out (fun _ _ => h.profile.per _) hr)
    maskI ha hf (Scene.alloc_eq_zero h.setup.no_alloc _)

theorem keepE (h : HallE e ξ r v k P) (hk : 1000000 ≤ k)
    (ha : (e.expand ξ).Armored v (ke r) (shopE r))
    (hp : Pairing e ξ r u v) (ho : (e.expand ξ).output v = 0) :
    Keep (e.expand ξ) .e v (ke r) (ke 0.133) :=
  let ⟨_, hr⟩ := readyE h
  (stationE h).keep rfl hk h.studio.good
    (harborE h.studio (fun _ _ => h.profile.per _)
      (b := 0.130) ⟨by norm_num, by norm_num⟩ hr)
    (maskE (by norm_num) (le_trans (by norm_num) h.studio.radius.1))
    ha hp.solves (by rw [ho, Scene.alloc_zero])

end PB
open PB SmoothBranching.World

variable {i e : Setup} {ξ : Slots ℝ} {k : ℕ∞} {P r : ℝ} {u v : Ground G}

theorem HemOne.rim {a b : Ground X} (h : HemOne a b) (hz : Vanish ki a) :
    Vanish (ke 0.133) b := by
  intro t x hx
  have hy : tx t x ∈ overlap := by simpa [overlap, ke] using hx
  rw [← uncurry_tx b, h _ hy]
  have he : a.uncurry (switchF (tx t x)) = 0 :=
    hz _ _ (switchF_overlap hy).2
  rw [he, Matrix.mulVec_zero]

variable [ClipAPI] [Wiring.API] [WardAPI] [GeometryAPI] [LapAPI]
  [RegAPI] [ParaPhysAPI] [LabelAPI] [RunAPI] [PanelAPI]

private theorem pair_hold (hi : HallI i u k P) (he : HallE e ξ r v k P) (hk : 1000000 ≤ k)
    (hai : i.shrink.Armored u ki shopI)
    (hae : (e.expand ξ).Armored v (ke r) (shopE r))
    (hc : Cipher i e k P)
    (hf : Vanish ki (i.shrink.F u))
    (hp : Pairing e ξ r u v) (ho : (e.expand ξ).output v = 0) :
    Keep i.shrink .i u ki ∅ ∧
    Keep (e.expand ξ) .e v (ke r) (ke 0.133) ∧
    LapLaws i e ξ u v ∧
    Vanish ki (i.shrink.C u) ∧
    Vanish (ke r) ((e.expand ξ).C v) ∧
    VacPair r u v :=
  have w := keepI hi hk hai hf
  have z := keepE he hk hae hp ho
  have l := hc.laps (le_trans (by decide) hk) ξ hp.cuff
    (fun _ _ => w.cd _) (fun _ _ => z.cd _)
    (fun _ h => w.good _ h.2)
    (fun _ h => z.good _ ⟨h.1, h.2.trans (rim_le he)⟩)
  let ⟨hu, hu'⟩ := w.clear (fun _ _ h => h.elim)
  let ⟨hv, hv'⟩ := z.clear (l.lap_C.rim hu)
  ⟨w, z, l, hu, hv, fun _ g => hu' g, fun _ g => hv' g⟩

theorem barrierApi : BarrierAPI where
  clear hi hk ha hf :=
    let ⟨hu, hu'⟩ := (keepI hi hk ha hf).clear (fun _ _ h => h.elim)
    ⟨hu, fun _ g => hu' g⟩
  clear_pair hi he hk hai hae hc hf hp ho :=
    (pair_hold hi he hk hai hae hc hf hp ho).2.2.2
  tangent h hk _ _ _ hdu hdv hi he hf hp ho := by
    obtain ⟨w, z, l, hu, hv, -⟩ :=
      pair_hold h.hallI h.hallE hk h.armorI.stable h.armorE.stable
        h.cipher h.west_eq h.pair h.out_zero
    obtain ⟨a, a'⟩ := w.dclear hu ⟨hdu, hi⟩ (dξ := 0) hf
      (Scene.alloc_eq_zero h.hallI.setup.no_alloc _) (fun _ _ g => g.elim)
    have hl := l.lap_dC
      (fun _ _ => hdu.cd.contDiffAt.of_le (by decide))
      (fun _ _ => hdv.cd.contDiffAt.of_le (by decide))
      (h.pair.dcuff hp)
    obtain ⟨b, b'⟩ := z.dclear hv ⟨hdv, he⟩ hp.solves
      ((congrArg _ ho).trans (Scene.alloc_zero _)) (hl.rim a)
    exact ⟨a, b, fun _ g => a' g, fun _ g => b' g⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.barrierApi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
