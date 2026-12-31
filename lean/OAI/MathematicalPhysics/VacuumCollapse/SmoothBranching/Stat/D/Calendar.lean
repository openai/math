module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Sob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI

/-!
# Background estimates for the closing solve

From a good calendar (compact family of macroscopic data in the joint
renderer, or single datum) we get `Background`, as well as estimates
on the gas variation and bounds under small changes of the data.
The calendar is standard at
level one and the regularity parameter is unlimited over level zero;
the bounds hold with old constants and through any absolutely standard
order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl
open scoped Render.ModuleShortcut

/-! ## Calendars -/

namespace Calendar

variable {C : Calendar}

theorem macroG_valid : C.macroG.Valid := dataC_solid.valid

theorem macroG_evValid {C : Hy Calendar} : EvValid (C.macroG) := .of_forall macroG_valid

abbrev seeds (C : Calendar) : Set Seed := Prod.fst '' C.K

theorem Single.at_mem (h : Single C) {d : Core} (hd : d ∈ C.K) :
    Solo C.l d := by
  obtain ⟨a,hk,h⟩ := h.solo
  obtain rfl : d = a := Set.mem_singleton_iff.mp (hk ▸ hd)
  exact h

namespace Good

variable {C : Hy Calendar} (h : Good C) {d : Hy Core}
include h

theorem old' : Std 2 C := h.old.mono (by decide)

theorem compact : Ev (C.macroG.Compact C.K) := by
  rcases h.either with h|h
  · exact h.setup.mono fun hs => hs.compact
  · refine h.mono fun h => ?_
    obtain ⟨d,hk,hd⟩ := h.solo
    rw [hk]
    refine Gauge.Valid.compact_singleton macroG_valid ?_
    unfold macroG c
    rw [h.alpha]
    exact hd.mem

theorem budget (k : ℕ) : Ev (k ≤ C.l) :=
  (h.huge.const_lt k).mono fun h => Nat.cast_le.mp h.le

theorem high (k : ℕ) : Ev (k ≤ 3000 + C.l) :=
  (h.budget k).mono fun h => h.trans (Nat.le_add_left ..)

variable (hd : Ev (d ∈ C.K))
include hd

theorem pos : Ev (BlockField.Pos d.block) := by
  rcases h.either with h|h
  · exact (h.setup.and hd).mono fun ⟨hs, hd⟩ => hs.pos hd
  · filter_upwards [h, hd] with _ h hd x hx
    obtain ⟨_,_,hs,hh⟩ := (h.at_mem hd).block
    exact hs (hh x hx)

theorem base : Ev (Cyl.Base d.g) := by
  rcases h.either with h|h
  · exact (h.setup.and hd).mono fun ⟨hs, hd⟩ => hs.base hd
  · exact (h.and hd).mono fun ⟨h, hd⟩ => (h.at_mem hd).base

theorem exactData : Ev (ExactData d) := by
  rcases h.either with h|h
  · filter_upwards [h.stationed, hd] with _ hs hd
    rw [← hs d hd]
    exact stationed_exactData _
  · exact (h.and hd).mono fun ⟨h, hd⟩ => (h.at_mem hd).exactData

theorem val : d ≲g[sharp, C.macroG] 1 := by
  obtain ⟨r, hr, hx⟩ := (h.old'.map fun C => fun r => ∀ d ∈ C.K, C.macroG d r).ev_exists.mp
    (h.compact.mono fun h => h.bound macroG_valid)
  exact ⟨r, (hd.and hx).mono (fun h => h.2 d h.1), hr.level_bound⟩

theorem cap : Ev (Cap C.α d.stress) :=
  (h.val hd).mem.mono fun ⟨_, h⟩ => h.2.1.1

end Good

namespace Classic

variable {C : Hy Calendar} (h : Classic C) {d : Hy Core}
include h

theorem hp : Ev (0 < C.p) := h.setup.mono fun hs => hs.hp

theorem harbor : Ev (Gas.Harbor (gasBudget C.l) 1 (3000 + C.l) C.seeds) :=
  h.setup.mono fun hs => Gas.Harbor.of_image hs.compact _ (.inl rfl)
    (fun _ hd => .of_echo hs.hp (hs.loops hd).fst.fst.echo (hs.gentle hd rfl))
    (fun _ _ => rfl) (fun _ _ h => ⟨h.1.1, h.1.2.2⟩)

variable (hd : Ev (d ∈ C.K))
include hd

theorem gentle (k : ℕ) : Ev (Damping.Gentle k d.g) := by
  filter_upwards [h.setup, hd, h.budget k] with _ hs hd h using
    (hs.gentle hd rfl).of_le (h.trans (le_gasBudget _))

theorem canonical : Ev (Render.canonical d.g = d.block) :=
  (h.stationed.and hd).mono fun ⟨hs, hd⟩ => congrArg Core.block (hs d hd)

end Classic

section

variable {R : Hy ℝ → Hy ℝ → Prop} {C : Hy Calendar} {d : Hy Core} {r : Hy ℝ}

/-- Any bound in the macro gauge gives one at every fixed order. -/
theorem Good.data_lower (h : Good C) (hd : GBound R C.macroG d r) (k : ℕ) :
    GBound R (dataC C.c k) d r :=
  hd.map ((h.high k).mono fun hi _ h =>
    ⟨⟨CdBall.lower h.1.1 hi, h.1.2.1, Gas.PhaseBall.of_le h.1.2.2 hi⟩,
      ⟨h.2.1.1, CdBall.lower h.2.1.2 hi⟩, CdBall.lower h.2.2 hi⟩)

theorem Good.seed_lower (h : Good C) (hd : GBound R C.macroG d r) (k : ℕ) :
    GBound R (Gas.srcG 1 k) d.1 r :=
  (h.data_lower hd k).map (.of_forall fun _ h => ⟨h.1.1, h.1.2.2⟩)

theorem Good.g_lower (h : Good C) (hd : GBound R C.macroG d r) (k : ℕ) :
    GBound R (cdGauge k) d.g r :=
  (h.data_lower hd k).map (.of_forall fun _ h => h.1.1)

theorem Good.block_lower (h : Good C) (hd : GBound R C.macroG d r) (k : ℕ) :
    GBound R (cdGauge k) d.block r :=
  (h.data_lower hd k).map (.of_forall fun _ h => h.2.2)

theorem Good.stress_lower (h : Good C) (hd : GBound R C.macroG d r) (k : ℕ) :
    GBound R (cdGauge k) d.stress r :=
  (h.data_lower hd k).map (.of_forall fun _ h => h.2.1.2)

theorem Good.launch_lower (h : Good C) (hd : GBound R C.macroG d r) (k : ℕ) :
    GBound R (Gas.phaseGauge 1 k) d.launch r :=
  (h.data_lower hd k).map (.of_forall fun _ h => h.1.2.2)

end

/-! ## Background and compact value sets -/

section Compact

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def values (C : Calendar) (π : Core → V 4 → E) : Set E :=
  {e | ∃ d ∈ C.K, ∃ x, x ≠ 0 ∧ π d x = e}

private theorem values_compact (h : C.macroG.Compact C.K) (hp : 0 < C.p)
    (π : Core → V 4 → E)
    (bound : ∀ d r, C.macroG d r → CdBall (3000+C.l) (π d) r)
    (sub : ∀ d d', π (d-d') = π d - π d')
    (echo : ∀ d ∈ C.K, Echo C.p (π d)) :
    IsCompact (C.values π) := by
  let B : Set (V 4) := band 0 (0 + shift C.p)
  have aux (e : E) : ∃ d x, e ∈ C.values π → d ∈ C.K ∧ x ∈ B ∧ π d x = e := by
    by_cases he : e ∈ C.values π
    · obtain ⟨d, hd, x, hx, rfl⟩ := he
      obtain ⟨k, hk⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
      exact ⟨_, _, fun _ => ⟨hd, hk, (echo _ hd).int_mul k x⟩⟩
    · exact ⟨0, 0, fun h => (he h).elim⟩
  choose d x hdx using aux
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun u hu => ?_
  have hu : ∀ᶠ e in (u : Filter E), e ∈ C.values π := hu
  obtain ⟨d₀, hd, ht⟩ := h.lim (hu.mono fun e he => (hdx e he).1)
  obtain ⟨x₀, hx, hx'⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_band ..) (u.map x) (hu.mono fun e he => (hdx e he).2.1)
  obtain ⟨r, hr⟩ := h.mem hd
  have lim₀ : Tendsto (π d₀ ∘ x) (u : Filter E) (nhds (π d₀ x₀)) :=
    ((bound _ _ hr).1.contDiffAt hx.1).continuousAt.tendsto.comp hx'
  have lim : Tendsto (fun e => e - (π d₀ ∘ x) e) (u : Filter E) (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hu, ht _ (half_pos hε)] with e he h
    have h := (bound _ _ h).eval (x e)
    rw [sub, Pi.sub_apply, (hdx e he).2.2] at h
    rw [dist_zero_right]
    exact h.trans_lt (half_lt_self hε)
  refine ⟨π d₀ x₀, ⟨d₀, hd, x₀, hx.1, rfl⟩, tendsto_id'.mp ?_⟩
  change Tendsto (fun x => x) _ _
  simpa only [zero_add, sub_add_cancel] using lim.add lim₀

end Compact

namespace Good

variable {C : Hy Calendar} {d : Hy Core} (h : Good C) (hd : Ev (d ∈ C.K))
include h hd

private theorem halo_of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (hn : 1 ≤ n)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) (π : Core → V 4 → E) (S : Set E)
    (bound : ∀ C : Calendar, ∀ d r, C.macroG d r → CdBall (3000+C.l) (π d) r)
    (sub : ∀ d d', π (d-d') = π d - π d')
    (usual : ∀ C : Calendar, Setup C.c C.p C.l C.K →
      ∀ d ∈ C.K, Echo C.p (π d) ∧ ∀ x, x ≠ 0 → π d x ∈ S)
    (solo : ∀ l d, Solo l d → ∃ B, IsCompact B ∧ B ⊆ S ∧ ∀ x, x ≠ 0 → π d x ∈ B) :
    Halo n S (π d x) := by
  let P (C : Calendar) (B : Set E) :=
    IsCompact B ∧ B ⊆ S ∧ ∀ d ∈ C.K, ∀ x, x ≠ 0 → π d x ∈ B
  have e : Ev (∃ B, P C B) := by
    rcases h.either with h|h
    · refine h.setup.mono fun hs => ⟨C.values π,
        values_compact hs.compact hs.hp π (bound _) sub
          (fun _ h => (usual C hs _ h).1), ?_, fun d hd x hx => ⟨_, hd, _, hx, rfl⟩⟩
      rintro _ ⟨d, hd, x, hx, rfl⟩
      exact (usual C hs _ hd).2 x hx
    · refine h.mono fun h => ?_
      obtain ⟨a,hk,ha⟩ := h.solo
      obtain ⟨B,hb,hs,ha⟩ := solo _ _ ha
      exact ⟨B,hb,hs, fun d hd => (show d = a from Set.mem_singleton_iff.mp (hk ▸ hd)) ▸ ha⟩
  obtain ⟨B, hb, he⟩ := (h.old.map P).ev_exists.mp e
  refine Halo.of_compact_subset (hb.mono hn) (he.mono fun h => h.1) (he.mono fun h => h.2.1) ?_
  filter_upwards [he, hd, hx] with _ h hd hx using h.2.2 d hd x hx

private theorem halo_g_level (n : ℕ) (hn : 1 ≤ n)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    Halo n {a | Sliced (EAlg.mat a)} (d.g x) :=
  h.halo_of hd n hn hx Core.g _ (fun _ _ _ h => h.1.1) (fun _ _ => rfl)
    (fun _ hs _ hd => ⟨(hs.loops hd).fst.fst.echo, hs.good hd⟩) (fun _ _ => Solo.g)

private theorem halo_block_level (n : ℕ) (hn : 1 ≤ n)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    Halo n {a | Block.Pos a} (d.block x) :=
  h.halo_of hd n hn hx Core.block _ (fun _ _ _ h => h.2.2) (fun _ _ => rfl)
    (fun _ hs _ hd => ⟨(hs.loops hd).snd.snd.echo, @hs.pos _ hd⟩) (fun _ _ => Solo.block)

theorem halo {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    Halo 1 {a | Sliced (EAlg.mat a)} (d.g x) :=
  h.halo_g_level hd 1 le_rfl hx

theorem halo_block {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    Halo 1 {a | Block.Pos a} (d.block x) :=
  h.halo_block_level hd 1 le_rfl hx

theorem bg : Background d where
  g := .of_cdGauge (h.g_lower (h.val hd))
  stress := .of_cdGauge (h.stress_lower (h.val hd))
  block := .of_cdGauge (h.block_lower (h.val hd))
  launch := h.launch_lower (h.val hd)
  metric _ := h.halo_g_level hd 2 (by decide)
  blockPos _ := h.halo_block_level hd 2 (by decide)
  good := (h.base hd).mono Cyl.Base.good
  pos := h.pos hd

omit hd in
theorem regime [Freq] (P : Hy ℕ) (hP : Ev (C.p ∣ P))
    (hs : Ev ((Real.log Freq.N)^2 ≤ P ∧ P ≤ (Real.log Freq.N)^4)) :
    Regime C.K P where
  size := hs
  loops _ hd := ((h.loops hd).and hP).mono fun a => a.1.of_dvd a.2
  background _ := h.bg

end Good

end Calendar

/-! ## Macroscopic proximity -/

section Nearby
open scoped Ultra.Grow

variable [Freq] {C : Hy Calendar} {d d' d'' : Hy Core}

namespace Nearby

theorem of_eq (he : Ev (d = d')) : Nearby C d d' :=
  Calendar.macroG_evValid.zero.congr (he.mono fun he => (sub_eq_zero.mpr he).symm)

theorem refl (C : Hy Calendar) (d : Hy Core) : Nearby C d d :=
  of_eq (.of_forall rfl)

theorem symm (h : Nearby C d d') : Nearby C d' d :=
  (Calendar.macroG_evValid.neg h).congr (.of_forall (neg_sub ..))

theorem trans (h : Nearby C d d') (h' : Nearby C d' d'') : Nearby C d d'' :=
  (Calendar.macroG_evValid.add h h').congr (.of_forall (sub_add_sub_cancel ..))

end Nearby

theorem fuzz_of_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : Hy ℕ}
    {f g : Hy (V 4 → E)} (h : f - g ≺₀g[poly, cdGauge k] 1) : f ≋ g := by
  obtain ⟨s, hs, hb⟩ := h
  intro x
  have hd : Ev (0 ≤ dist (f x) (g x) ∧ dist (f x) (g x) ≤ s) :=
    hs.mono fun h => ⟨dist_nonneg, by rw [dist_eq_norm]; exact CdBall.eval h x⟩
  unfold Tiny
  ugrow [hb, hd]

theorem Calendar.Good.nudge (h : Calendar.Good C) (hdd : Nearby C d d') : Nudge d d' where
  g := fuzz_of_cd (h.g_lower hdd 0)
  block := fuzz_of_cd (h.block_lower hdd 0)
  stress := fuzz_of_cd (h.stress_lower hdd 0)
  launch := by
    obtain ⟨s, hs, hb⟩ := h.launch_lower hdd 0
    intro x
    change Tiny (dist (d.launch x.1 x.2) (d'.launch x.1 x.2))
    have hd : Ev (0 ≤ dist (d.launch x.1 x.2) (d'.launch x.1 x.2) ∧
        dist (d.launch x.1 x.2) (d'.launch x.1 x.2) ≤ s) :=
      hs.mono fun h => ⟨dist_nonneg, Gas.PhaseBall.abs_le h⟩
    unfold Tiny
    ugrow [hb, hd]

end Nearby

/-! ## A polynomial representative of the residual -/

open Render.Gas

/-- Algebraic linear extension of the gas response. Used to exploit
polynomial dependence when choosing splittings. It agrees with the
actual gas response on sufficiently regular fields at our backgrounds. -/
def gradMist (d : Core) : Seed →ₗ[ℝ] Tensor :=
  Classical.epsilon fun (L : Seed →ₗ[ℝ] Tensor) =>
    ∀ e, (srcG 1 8).mem e → L e = dStressSeed d.1 e

theorem gradMist_apply {d : Core} (h : LightLaw d.1) :
    ∀ e, (srcG 1 8).mem e → gradMist d e = dStressSeed d.1 e := by
  let S := (srcG_valid (k := 8) (ℓ := 1)).dom
  let L : S →ₗ[ℝ] Tensor := {
    toFun := fun e => dStressSeed d.1 e
    map_add' := fun e f => congrArg Prod.snd (h.add e.2 f.2)
    map_smul' := fun a e => congrArg Prod.snd (h.smul e.2 a) }
  obtain ⟨L', he⟩ := L.exists_extend
  exact Classical.epsilon_spec (p := fun M : Seed →ₗ[ℝ] Tensor =>
      ∀ e, (srcG 1 8).mem e → M e = dStressSeed d.1 e)
    ⟨L', fun e h => LinearMap.congr_fun he ⟨e, h⟩⟩

attribute [irreducible] gradMist

def formalRes (N ag : ℝ) (d : Core) (p : Parts) (x : Tensor) : Tensor :=
  let h := Parts.v N p + x
  stressSeed d.1 + gradMist d (Parts.lo N ag p, p.2) +
    lhs d x + quadOp d h h + cubicOp d h h h

theorem formalRes_eq {N ag : ℝ} {d : Core} {p : Parts} {x : Tensor}
    (h : LightLaw d.1)
    (hp : (srcG 1 8).mem (Parts.lo N ag p, p.2)) :
    formalRes N ag d p x = residue N ag d p x := by
  unfold formalRes residue fog mist
  rw [gradMist_apply h _ hp]

theorem formalRes_poly {N ag B : ℝ} {d : Core} {m : ℕ} {X : Y → Tensor} (hx : LinePoly m X) :
    LinePoly (3 * (m+1)) (fun y => formalRes N ag d (crop B y) (X y)) := by
  have hp := LinePoly.linear (crop B)
  have hh := ((hp.map (Parts.v N)).mono (by omega : 1 ≤ m+1)).add (hx.mono (by omega))
  have hm := ((hp.map (Parts.lo N ag)).prodMk (hp.map (LinearMap.snd ..))).map (gradMist d)
  exact ((((LinePoly.const _).add hm).mono (by omega)).add
    ((poly_lhs d hx).mono (by omega))).add
      ((poly_quadOp d hh hh).mono (by omega)) |>.add
        ((poly_cubicOp d hh hh hh).mono (by omega))

attribute [irreducible] formalRes

theorem residue_scroll {N ag : ℝ} {d : Core} {p : Parts} {x : Tensor}
    (h : LightLaw d.1)
    (hp : (srcG 1 8).mem (Parts.lo N ag p, p.2)) (j : ℤ) :
    residue N ag (scroll j d) (scroll j p) (scroll j x) = scroll j (residue N ag d p x) := by
  unfold residue
  dsimp only
  rw [Parts.v_scroll, ← map_add, lhs_scroll, quadOp_scroll, cubicOp_scroll,
      show fog N ag (scroll j d) (scroll j p) = scroll j (fog N ag d p) from ?_,
      ← map_add, ← map_add, ← map_add]
  unfold fog mist
  rw [Parts.lo_scroll, map_add]
  have hj : (0:ℝ) < 2^j := by positivity
  exact congrArg₂ (· + ·)
    (congrArg Prod.snd (h.dilate_output hj).symm)
    (congrArg Prod.snd (h.dilate_dOutput hj hp).symm)

/-! ## Estimates on the gas stress and linear response -/

namespace Calendar

variable {C : Hy Calendar} {d d' : Hy Core}

theorem seed_mem (hd : Ev (d ∈ C.K)) : Ev (d.1 ∈ C.seeds) :=
  hd.mono fun hd => ⟨_, hd, rfl⟩

namespace Classic

variable [BoundsAPI] (h : Classic C) (hd : Ev (d ∈ C.K)) (hd' : Ev (d' ∈ C.K))
include h

theorem uniform (j : ℕ) : ∃ c : Hy ℝ, Std 1 c ∧ Ev (Uniform 1 j C.seeds c) := by
  refine (h.old.map fun C => Uniform 1 j C.seeds).ev_exists.mp ?_
  filter_upwards [h.harbor, h.budget (j+8), h.high (j+8)] with _ hi hk hl using
    hi.uniform (hk.trans (le_gasBudget _)) hl

include hd

private theorem bounds (j : ℕ) : ∃ c : Hy ℝ, c ≲[sharp] 1 ∧ Ev (Bounds 1 j d.1 c) := by
  obtain ⟨c, hc, hu⟩ := h.uniform j
  exact ⟨c, (hc.mono (by decide)).level_bound,
    (hu.and (seed_mem hd)).mono fun a => a.1.single a.2⟩

theorem sound : Ev (Sound 8 d.g) :=
  let ⟨_, _, hb⟩ := h.bounds hd 0; hb.mono fun hb => hb.sound

include hd'

private theorem pair (j : ℕ) : ∃ c : Hy ℝ, c ≲[sharp] 1 ∧ Ev (LipBounds 1 j d'.1 d.1 c) := by
  obtain ⟨c, hc, hu⟩ := h.uniform j
  refine ⟨c, (hc.mono (by decide)).level_bound, ?_⟩
  filter_upwards [hu, seed_mem hd', seed_mem hd] with _ hu hd' hd using hu.pair hd' hd

end Classic

namespace Good

variable (h : Calendar.Good C) (hd : Ev (d ∈ C.K)) (hd' : Ev (d' ∈ C.K)) {e : Hy Seed}

include h
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [gr : GRel R b] {A B : Hy ℝ}

section

variable [BoundsAPI]

include hd

theorem law : Ev (LightLaw d.1) := by
  rcases h.either with h|h
  · obtain ⟨_, _, hb⟩ := h.bounds hd 0
    exact hb.mono fun hb =>
      ⟨hb.law.dilate_output, hb.law.add, hb.law.smul, hb.law.dilate_dOutput⟩
  · exact (h.and hd).mono fun ⟨h, hd⟩ => (h.at_mem hd).law

private theorem cost (j : ℕ) : ∃ c : Hy ℝ, c ≲[sharp] 1 ∧ Ev (Cost j d.1 c) := by
  rcases h.either with hc|hs
  · obtain ⟨c,hc,hb⟩ := hc.bounds hd j
    exact ⟨c,hc,hb.mono fun h => ⟨h.bound.2, fun _ _ hu he => (h.d_bound hu he).2⟩⟩
  · let P (C : Calendar) (c : ℝ) := ∀ d ∈ C.K, Cost j d.1 c
    have he : Ev (∃ c, P C c) := by
      filter_upwards [hs, h.budget j] with _ h hj
      obtain ⟨a,hk,ha⟩ := h.solo
      exact (ha.cost j hj).imp fun _ h d hd => (show d = a from Set.mem_singleton_iff.mp (hk ▸ hd)) ▸ h
    obtain ⟨c,hc,hb⟩ := (h.old'.map P).ev_exists.mp he
    exact ⟨c,hc.level_bound,(hb.and hd).mono fun ⟨h, hd⟩ => h d hd⟩

theorem gas_stress (j : ℕ) : stressSeed d.1 ≲g[sharp, cdGauge j] 1 :=
  let ⟨_, hc, hb⟩ := h.cost hd j
  ⟨_, hb.mono (fun hb => hb.1), hc⟩

include gr in
theorem d_stress (hb : sharp ≤ b) (j : ℕ)
    (hem : Ev ((srcG 1 8).mem e))
    (he : GBound R (srcG 1 (j+3)) e A) :
    GBound R (cdGauge j) (dStressSeed d.1 e) A := by
  obtain ⟨c, hc, hu⟩ := h.cost hd j
  obtain ⟨r, he, hr⟩ := he
  refine ⟨c * r, ?_, by simpa only [one_mul] using GRel.mul_right (hc.mono hb) hr⟩
  filter_upwards [hu, hem, he] with _ hu hem he using hu.2 _ _ hem he

include hd'

omit [BoundsAPI] in
private theorem eq_or_classic : Ev (d = d') ∨ Classic C := by
  rcases h.either with h|h
  · exact .inr h
  · left
    filter_upwards [h, hd, hd'] with _ h hd hd'
    obtain ⟨a,hk,_⟩ := h.solo
    rw [hk, Set.mem_singleton_iff] at hd hd'
    exact hd.trans hd'.symm

include gr

theorem gas_stress_lip (hb : sharp ≤ b) (j : ℕ)
    (hdd : GBound R C.macroG (d - d') A) :
    GBound R (cdGauge j) (stressSeed d.1 - stressSeed d'.1) A := by
  rcases h.eq_or_classic hd hd' with heq|hc
  · exact cd_evValid.zero.congr (heq.mono fun e => by rw [e, sub_self])
  obtain ⟨c, hc, hu⟩ := hc.pair hd hd' j
  obtain ⟨r, hdd, hr⟩ := h.seed_lower hdd (j+3)
  exact ⟨c * r, (hu.and hdd).mono (fun a => (a.1.lip a.2).2),
    by simpa only [one_mul] using GRel.mul_right (hc.mono hb) hr⟩

theorem d_stress_lip (hb : sharp ≤ b) (j : ℕ)
    (hdd : GBound R C.macroG (d - d') A)
    (hem : Ev ((srcG 1 8).mem e))
    (he : e ≲g[b, srcG 1 (j+3)] B) :
    GBound R (cdGauge j) (dStressSeed d.1 e - dStressSeed d'.1 e) (A * B) := by
  rcases h.eq_or_classic hd hd' with heq|hc
  · exact cd_evValid.zero.congr (heq.mono fun e => by rw [e, sub_self])
  obtain ⟨c, hc, hu⟩ := hc.pair hd hd' j
  obtain ⟨r, hdd, hr⟩ := h.seed_lower hdd (j+3)
  obtain ⟨s, he, hs⟩ := he
  refine ⟨c * r * s, ?_,
    GRel.mul_left (by simpa only [one_mul] using GRel.mul_right (hc.mono hb) hr) hs⟩
  filter_upwards [hu, hdd, hem, he] with _ hu hdd hem he using (hu.d_lip hdd hem he).2

end

variable [Damping.TransferAPI] [SmoothingAPI]

private def SobBound (s : ℝ) (C : Calendar) (c : ℝ) :=
  ∀ d ∈ C.seeds, CostH s d c

private theorem sob (s : ℝ) (hs : 0 ≤ s) : ∃ c : Hy ℝ, Std 1 c ∧ Ev (SobBound s C c) := by
  refine (h.old.map (SobBound s)).ev_exists.mp ?_
  rcases h.either with hc|hh
  · filter_upwards [hc.harbor, h.budget ⌈s⌉₊, h.high (⌈s⌉₊+15)] with _ hi hk hl using
      (hi.smoothing hs (gasBudget_mono hk) hl (loc_valid _)).imp fun c h _ hd _ _ => h.2 _ _ _ hd
  · filter_upwards [hh,h.budget ⌈s⌉₊] with _ h hk
    obtain ⟨a,hK,h⟩ := h.solo
    refine (h.costH s hs hk).imp ?_
    rintro c h e ⟨d,hd,rfl⟩
    exact (show d = a from Set.mem_singleton_iff.mp (hK ▸ hd)) ▸ h

include hd gr

/-- Gas smoothing persists in the sharp regime. -/
theorem smooth (hb : sharp ≤ b) {s : ℝ} (hs : 0 ≤ s)
    (hem : Ev ((srcG 1 12).mem e))
    (he : GBound R (srcH s) e A) :
    GBound R (hLoc (s + 1/1000)) (dStressSeed d.1 e) A := by
  obtain ⟨c, hc, hu⟩ := h.sob s hs
  obtain ⟨r, he, hr⟩ := he
  have hc := (hc.mono (by decide)).level_bound.mono hb
  refine ⟨c * r, ?_, by simpa only [one_mul] using GRel.mul_right hc hr⟩
  filter_upwards [hu, seed_mem hd, hem, he] with _ hu hd hem he using hu _ hd _ _ hem he

/-- In particular the metric contribution to the gas response gains over
the naive order-one budget. -/
theorem smooth_metric [Freq] (hb : sharp ≤ b)
    (i : ℕ) (hi : 1 ≤ i) (σ : ℝ) (hσ : σ ≤ 1/1000)
    {v : Hy Tensor} (hm : Ev ((cdGauge 12).mem v))
    (hv : GBound R (twoG Freq.N (sExp+1-σ) (i+1-σ)) v A) :
    GBound R (plusG Freq.N i) (dStressSeed d.1 (v, 0)) A := by
  have aux (s : ℝ) (hs : 1/1000 ≤ s) (B : Hy ℝ)
      (hv : GBound R (hLoc (s+1-σ)) v B) :
      GBound R (hLoc s) (dStressSeed d.1 (v, 0)) B := by
    rw [show (s+1-σ) = s-σ+1 by ring] at hv
    refine (h.smooth hd hb (sub_nonneg.mpr (hσ.trans hs)) ?_ ?_).map (.of_forall fun _ g =>
      LocBall.wmono g (Micro.sob_mono (by linarith only [hσ])))
    · exact hm.mono fun hm => srcG_mem.mpr ⟨hm, phaseGauge_valid.zero_mem⟩
    · exact (hLoc_evValid.prod_iff phaseGauge_valid.evValid).mpr
        ⟨hv, phaseGauge_valid.evValid.zero⟩
  obtain ⟨hv, hhv⟩ := (gbound_twoG Freq.huge.pos).mp hv
  simp only [sub_sub_sub_cancel_right, add_sub_add_right_eq_sub] at hhv
  have hlow : 1/1000 ≤ sExp := by norm_num [sExp]
  exact (gbound_twoG Freq.huge.pos).mpr
    ⟨aux _ hlow _ hv, aux _ (hlow.trans (sExp_le hi)) _ hhv⟩

end Good

end Calendar

/-- There is a long echo period suitable for the statistical wave machinery. -/
theorem Calendar.Classic.exists_regime [Freq] [Later] {C : Hy Calendar} (h : Calendar.Classic C) :
    ∃ P : Hy ℕ, Ev (C.p ∣ P) ∧ Regime C.K P := by
  let L : Hy ℝ := Real.log Freq.N
  let P : Hy ℕ := C.p * ⌈L^2⌉₊
  have hd : Ev (C.p ∣ P) := .of_forall (dvd_mul_right ..)
  refine ⟨P, hd, h.regime P hd ?_⟩
  filter_upwards [h.hp, Later.huge.log _ (h.old'.map fun C => (C.p : ℝ)),
    Later.huge.log.const_lt 2] with _ hp hu hl
  dsimp only [P, L]
  rw [Nat.cast_mul]
  have hp' : (1:ℝ) ≤ C.p := by exact_mod_cast hp
  refine ⟨(Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) hp'), ?_⟩
  have hl' : (2:ℝ) < L := hl
  calc
      _ ≤ L * (L^2 + 1) := mul_le_mul hu.le
        (Nat.ceil_lt_add_one (by positivity)).le (by positivity) (by positivity)
      _ ≤ L * (L^2 * L) := mul_le_mul_of_nonneg_left
        (by nlinarith only [hl']) (by positivity)
      _ = L^4 := by ring

namespace Calendar

variable [BoundsAPI] {C : Hy Calendar} {d : Hy Core}

theorem Classic.tune (h : Classic C) (hd : Ev (d ∈ C.K)) : Ev (Render.Tune C.c d) := by
  filter_upwards [(h.data_lower (h.val hd) 8).mem, (h.bg hd).good, h.sound hd]
    with _ hm hg hs using ⟨hm, (mem_dataC.mp hm).1, hg, fun _ => hs⟩

theorem Good.div [Gravity.API] [Gas.Conservation] (h : Good C) (hd : Ev (d ∈ C.K)) :
    Ev (divert d.g d.stress = 0) := by
  rcases h.either with hc|hs
  · filter_upwards [hc.tune hd, h.exactData hd] with _ ht he
    exact (congrArg (divert d.g) he.symm).trans ht.harmony.bianchi
  · filter_upwards [hs,hd] with _ h hd
    rw [(h.at_mem hd).stress]
    exact (divert_linear _).zero

end Calendar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
