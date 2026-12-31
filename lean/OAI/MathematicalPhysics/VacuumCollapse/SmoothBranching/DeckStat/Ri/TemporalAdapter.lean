module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.Trimming
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatEgAPI

/-!
# The chart tilt, on the launched waves

This applies the covariance and deformation arguments to the actual input
in R.i. We connect the local wave estimates at a single insertion with
the symbolic profiles we use, with compact annular support. We obtain
the horizontal and tilted readings for one launch; these suffice for
the disk preparation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

/-!
# Identification of spectral transport

We will select annuli capturing the supported horizontal spectrum on
the interval of interest. The trimmed phase is still exact there.
At a contributing frequency the deformation carries the symbol
exactly to the true shifted covector, and carries its polarization
unchanged; the scalar is multiplied by the appropriate reciprocal
Jacobian. Conversely if a frequency does not contribute, the
transported symbol vanishes at the true shifted covector. Note that
the trimmed phase need **not** give the true shift at a noncontributing
frequency.
-/

section
namespace Temporal

open Ultra Micro Stat Stat.D Set Filter
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
  Topology ContDiff
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "G" => knee Freq.N
local notation "K" => capFreq

/-! ## The spectrum, on natural time sets -/

/-- Horizontal density, using actual frequency. -/
def density (n : ℝ) (c : Chart) (d : Core) (j : ℤ) : Z → ℝ :=
  natural c.D (song c n d.g d.launch j)

def loud (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (z : Z) : Prop :=
  (z.s / c.D, z.x, z.ξ) ∈ tsupport (Function.uncurry (song c n d.g d.launch j))

variable [Freq]

/-- A set of natural times controlled with one age budget. -/
structure Hours (β : Budget) (c : Hy Chart) (S : Hy (Set ℝ)) : Prop where
  lower : sharp ≤ β
  upper : β ≤ subpow
  cap {s : Hy ℝ} : Ev (s ∈ S) → Ev (s / c.D ∈ propCap)
  cost {s : Hy ℝ} : Ev (s ∈ S) → Chart.age c (s / c.D) ≤ β

variable {β : Budget} {c : Hy Chart} {d : Hy Core} {j : Hy ℤ} {S : Hy (Set ℝ)}
  {U s t : Hy ℝ} {z : Hy Z}

def watch : Set ℝ := {s | |s| ≤ 1}

omit [Freq] in
private theorem short (ht : Ev (t ∈ propCap)) : t ≲ 1 := by
  have e : Ev (|t| ≤ 1) := ht.mono fun h => by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  ugrow [e]

theorem hours_one [Later] (hc : Chart.Valid c) (ht : Ev (t ∈ propCap)) :
    Hours (Chart.age c t) c {c.D*t} := by
  have he {s : Hy ℝ} (hs : Ev (s ∈ ({c.D*t} : Set ℝ))) : Ev (s / c.D = t) := by
    filter_upwards [hs, hc.dPos] with _ hs hd
    rw [mem_singleton_iff.mp hs, mul_div_cancel_left₀ _ hd.ne']
  exact ⟨Chart.sharp_le_age _ _, hc.age_subpow (short ht),
    fun hs => by filter_upwards [he hs, ht] with _ e h using e.symm ▸ h,
    fun hs => (hc.age_eq_of_near (Budget.Bound.trans (.of_ev_eq
      ((he hs).mono fun e => by rw [e, sub_self, mul_zero])) .zero)).le⟩

theorem hours_watch [Later] (hc : Chart.Valid c) : Hours sharp c watch := by
  refine ⟨le_rfl, sharp_le, fun {s} hs => ?_, fun {s} hs => (hc.age_sharp_iff.mpr ?_).le⟩
  · filter_upwards [hs, hc.dPos, hc.dHuge _ (Std.const 9)] with _ hs hd h
    change |s| ≤ 1 at hs
    obtain ⟨l, u⟩ := abs_le.mp hs
    exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
  · change Ev (|s| ≤ 1) at hs; ugrow [hs]

theorem Hours.interval (a : Hours β c S) (hs : Ev (s ∈ S)) :
    Ev (s / c.D ∈ Chart.interval) :=
  (a.cap hs).mono fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

section

variable [TransportAPI]

/-- Annulus captures all spectrum on a set of times. -/
structure Hears (c : Hy Chart) (d : Hy Core) (j : Hy ℤ) (S : Hy (Set ℝ)) (U : Hy ℝ) : Prop where
  singer : Singer c N d.g d.launch
  when_loud : Ev (∀ z : Z, z.s ∈ S → loud N c d j z →
    Encircled N U z.ξ ∧ z.ξ ∈ Wave.ann c N 1 ∧ z.ξ ∈ Wave.ann c N (1/2))
  pos : Ev (0 < U)

private theorem loud_size (src : Singer c N d.g d.launch) (a : Hours β c S)
    (hs : Ev (z.s ∈ S)) (h : Ev (loud N c d j z)) :
    ‖z.ξ‖ ≐[β] N ∧ ‖z.ξ‖ ≐[Chart.mid c] N := by
  have hl := (src.supp (a.interval hs) h).2
  exact ⟨hl.mono (a.cost hs), hl.mono (src.pilot.valid.age_le_mid (short (a.cap hs)))⟩

theorem exists_hears [Later] (src : Singer c N d.g d.launch) (a : Hours β c S) (j : Hy ℤ)
    {U₀ : Hy ℝ} (w : Width β U₀) :
    ∃ U : Hy ℝ, Width β U ∧ Hears c d j S U ∧ Ev (U₀ ≤ U) := by
  obtain ⟨U, u, hu⟩ := exists_width (fun z => z.s ∈ S ∧ loud N c d j z) Z.ξ
    (fun z h => (loud_size src a (h.mono And.left) (h.mono And.right)).1)
  refine ⟨_, u.max w, ⟨src, ev_forall.mpr fun z => ev_imp.mpr fun hs => ev_imp.mpr fun hl => ?_,
    (u.max w).pos⟩, .of_forall (le_max_right ..)⟩
  have hm := (loud_size src a hs hl).2
  refine Filter.Eventually.and ?_ ((Wave.ann_of_mid src.pilot.valid Freq.high zero_lt_one hm).and
    (Wave.ann_of_mid src.pilot.valid Freq.high (by norm_num) hm))
  filter_upwards [hu, hs, hl, Freq.scale.pos] with _ h hs hl hn
  exact (h _ ⟨hs, hl⟩).mono hn (le_max_left ..)

omit [Freq] [TransportAPI] in
private theorem silence {n : ℝ} {c : Chart} {d : Core} {j : ℤ} {z : Z}
    (h : ¬ loud n c d j z) :
    density n c d j =ᶠ[𝓝 z] fun _ => 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
    (((continuous_snd.fst.div_const c.D).prodMk continuous_snd.snd).continuousAt (x := z))

theorem Hears.ring (h : Hears c d j S U) (a : Hours β c S) {u : Hy ℝ}
    (hs : Ev (s ∈ S)) : OnRing β u s 1 1 (density N c d j) where
  per := (h.singer.per j).mono fun h => Per.of_shift fun _ _ _ _ _ => h _ _ _ _
  jet x {ξ _} hl := by
    by_cases loud : Ev (loud N c d j (u, s, x, ξ))
    · refine ((natural_good (h.singer.good j (a.interval hs) x ξ)).budget (a.cost hs)).mono ?_
      ugrow [hl.ok (loud_size h.singer a hs loud).1]
    · exact At.zero.congr ((ev_not.mpr loud).mono silence)

end

/-! ## Characteristic transport -/

section

omit [Freq]

private theorem natural_ds {q : Wave.Sym ℝ} {D : ℝ} (hd : D ≠ 0) {z : Z}
    (h : DifferentiableAt ℝ (natural D q) z) :
    hTime q (z.s/D) (z.x, z.ξ) = D * ds (natural D q) z := by
  let k (a : ℝ) := (z.u, D*a, z.x, z.ξ)
  have e : k (z.s/D) = z := by unfold k; rw [show D * (z.s / D) = z.s by field_simp]
  have ek : HasDerivAt k (D • es) (z.s/D) := by
    simpa [es] using! (hasDerivAt_const (z.s/D) z.u).prodMk
      (((hasDerivAt_id' _).const_mul D).prodMk (hasDerivAt_const _ (z.x, z.ξ)))
  have t := (show DifferentiableAt ℝ (natural D q) (k (z.s/D)) by rwa [e]).hasFDerivAt.comp_hasDerivAt
    _ ek

  have eq : natural D q ∘ k = fun t => q t (z.x, z.ξ) := by
    funext a
    change q (D*a/D) _ = _
    rw [mul_div_cancel_left₀ _ hd]
  rw [eq, e, map_smul] at t
  exact t.deriv

private theorem natural_ray {q H : Wave.Sym ℝ} {D : ℝ} {z : Z} {p : Z → ℝ}
    (hd : D ≠ 0)
    (h : DifferentiableAt ℝ (natural D q) z)
    (he : slice p z.u z.s =ᶠ[𝓝 (z.x, z.ξ)] -D⁻¹ • H (z.s/D))
    (ht : hTime q (z.s/D) (z.x, z.ξ) +
      hamApply (H (z.s/D)) (q (z.s/D)) (z.x, z.ξ) = 0) :
    along (ray p) (natural D q) z = 0 := by
  let v := hamVF (H (z.s/D)) (z.x, z.ξ)
  have split : ray p z = es + D⁻¹ • (0, 0, v) := by
    simp only [ray, dx, dk, horiz, es]
    rw [he.fderiv_eq, fderiv_const_smul_field]
    ext <;> simp [v, hamVF, ek, ex]
  rw [natural_ds hd h] at ht
  rw [along, split, joint, map_add, map_smul]

  change ds (natural D q) z + D⁻¹ * joint _ (natural D q) z = 0
  rw [← horiz_eq h]
  field_simp
  rw [mul_zero, mul_comm]
  exact ht

structure Inside (n : ℝ) (c : Chart) (U : ℝ) (ξ : X) : Prop where
  pn : 0 < n
  pu : 0 < U
  enc : Encircled n U ξ
  ann : ξ ∈ Wave.ann c n 1
  half : ξ ∈ Wave.ann c n (1/2)

private theorem Inside.lead_slice {n U : ℝ} {c : Chart} (d : Core) (j : ℤ) {z : Z}
    (hz : Inside n c U z.ξ) :
    slice (lead n c d j U) z.u z.s =ᶠ[𝓝 (z.x, z.ξ)] -c.D⁻¹ • c.ham d.g j (z.s/c.D) := by
  let t := z.s/c.D
  have ht : Tendsto (Prod.mk t) (𝓝 (z.x, z.ξ)) (𝓝 (t, z.x, z.ξ)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [continuousAt_snd.eventually (hz.enc.trim_eq hz.pn hz.pu),
    ht.eventually (Wave.phase_germ d.g j t hz.ann)] with w h e
  change Wave.phase _ _ _ _ _ w = _ at e
  change trim _ _ w.2 • (-c.D⁻¹ * Wave.phase c n d.g j t w) = _
  rw [h, one_smul, e]
  rfl

end

theorem Hears.inside (h : Hears c d j S U) :
    Ev (∀ z : Z, z.s ∈ S → loud N c d j z → Inside N c U z.ξ) := by
  filter_upwards [h.when_loud, h.pos, Freq.scale.pos] with _ h u n z hs hl
  obtain ⟨a, b, c⟩ := h z hs hl; exact ⟨n, u, a, b, c⟩

theorem Hears.transport [TransportAPI] (h : Hears c d j S U)
    (a : Hours β c S) :
    Ev (∀ z : Z, z.s ∈ S →
      along (ray (lead N c d j U)) (density N c d j) z = 0) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hs => ?_
  filter_upwards [((h.ring a (u := z.u) hs).full z.x z.ξ).diff oneNZ, h.inside, hs,
    h.singer.transport j, h.singer.pilot.valid.dPos] with _ hd hw hs ht hp
  by_cases hl : loud N c d j z
  · exact natural_ray hp.ne' hd ((hw z hs hl).lead_slice d j) (ht _ _)
  · rw [along, (joint_congr (silence hl) _).eq_of_nhds, joint, fderiv_fun_const]
    rfl

/-! ## The pointwise statement -/

section

omit [Freq]

open Render

def color (c : Chart) (d : Core) (j : ℤ) (y : V 4) (ξ : X) :=
  Wave.oscillate (Wave.polarJet c d j d.g y ξ)

abbrev lampZone (c : Chart) := c.zone (1/10)

private theorem root_scaled {n : ℝ} (hn : 0 < n) (c : Chart) (d : Core) (j : ℤ)
    (y : V 4) (ξ : X) :
    c.root d.g j y (n • ξ) = n * c.root d.g j y ξ := by
  simp only [Chart.root, dotProduct_smul, smul_eq_mul]
  rw [smul_comm c.B⁻¹ n, Bichar.ham_smul _ _ hn.le]
  ring

/-- Horizontal frequency node at a graph point, covector ξ
in normalized frequency. -/
def origin (n : ℝ) (h : X → ℝ) (x ξ : X) : Z :=
  (0, h x, x, n • ξ)

variable {c : Chart} {n U : ℝ} {x ξ : X} {d : Core} {j : ℤ} {h : X → ℝ}

/-- Conditions used at a single spatial point. -/
structure Lit (n : ℝ) (c : Chart) (d : Core) (j : ℤ) (U : ℝ) (h : X → ℝ) (x : X) : Prop where
  pos : 0 < n
  works : c.Works
  zone : point c h x ∈ lampZone c
  inside : ∀ ξ, density n c d j (origin n h x ξ) ≠ 0 → Inside n c U (n • ξ)

namespace Lit
open scoped TangentTactic

variable (a : Lit n c d j U h x)
include a

local notation "src" => origin n h x
local notation "q" => density n c d j
local notation "H" => depict n c d j U
local notation "P" => lead n c d j U
local notation "y" => point c h x
local notation "v" => slope h x
local notation "F" => shift c d j y v

private theorem spec :
    spectrum c d.g d.launch j (y 0) (x, ξ) = q (src ξ) := by
  change _ = spectrum _ _ _ _ _ (x, n⁻¹ • n • ξ)
  rw [inv_smul_smul₀ a.pos.ne']
  rfl

private theorem zone1 : y ∈ c.zone 1 :=
  a.works.zone_mono (show 1/10 ≤ (1:ℝ) by norm_num) a.zone

private theorem depicts (hn : q (src ξ) ≠ 0) :
    H (src ξ) = color c d j y ξ := by
  have i := a.inside ξ hn
  have hz : y ∈ c.zone (3/10) :=
    a.works.zone_mono (show 1/10 ≤ (3:ℝ)/10 by norm_num) a.zone
  have s : Wave.stamp c n y (n • ξ) = 1 := by
    rw [Wave.stamp, a.works.cut_one (by constructor <;> norm_num) hz,
      Wave.band_one zero_lt_one i.half, mul_one]
  change trim n U (n • ξ) • Wave.beam c n d j d.g (h x/c.D) (x, n • ξ) = _
  rw [(i.enc.trim_eq a.pos i.pu).eq_of_nhds, one_smul, Wave.beam,
    Wave.plane_zone (z := (x, n • ξ)) a.works a.zone1]
  change Wave.oscillate (Wave.stamp c n y (n • ξ) • Wave.polarJet c d j d.g y (n⁻¹ • n • ξ)) = _
  rw [s, one_smul, inv_smul_smul₀ a.pos.ne', color]

private theorem pixel :
    spectrum c d.g d.launch j (y 0) (x, ξ) •
      (color c d j y ξ * (color c d j y ξ)ᴴ) = output q H (src ξ) := by
  rw [a.spec, output, eye, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  by_cases hn : q (src ξ) = 0
  · simp [hn]
  · rw [a.depicts hn]

private theorem curve (hn : q (src ξ) ≠ 0) :
    F =ᶠ[𝓝 ξ] fun η => η + (n⁻¹ * P (src η)) • v := by
  have t : Tendsto (fun η => (x, n • η)) (𝓝 ξ) (𝓝 (x, n • ξ)) :=
    continuousAt_const.prodMk (continuousAt_id.const_smul n)
  have hz : y ∈ c.zone (1/2) := a.works.zone_mono
    (show 1/10 ≤ (1:ℝ)/2 by norm_num) a.zone
  have i : Inside n c U (src ξ).ξ := a.inside _ hn
  have g := i.lead_slice d j
  filter_upwards [t.eventually g] with η e
  change P (src η) =
    -c.D⁻¹ * (c.D * c.cut (1/2) (3/4) (Cyl.wrap y) *
      c.root d.g j (Cyl.wrap y) (n • η)) at e
  rw [e, a.works.wrap_eq a.zone1, a.works.cut_one (by constructor <;> norm_num) hz,
    root_scaled a.pos, mul_one, neg_mul, inv_mul_cancel_left₀ a.works.dPos.ne',
    mul_neg, inv_mul_cancel_left₀ a.pos.ne', neg_smul]
  rfl

private theorem follows (hd : DifferentiableAt ℝ h x) (hn : q (src ξ) ≠ 0) :
    front h P (src ξ) 1 = (1, 0, x, n • F ξ) := by
  rw [front_eq, (a.curve hn).eq_of_nhds, n_slope (z := src ξ) hd,
    smul_add, smul_smul, mul_inv_cancel_left₀ a.pos.ne']
  simp only [origin, Z.u, Z.s, Z.x, Z.ξ, space, zero_add, one_mul, sub_self]

omit a in
private theorem det_step (b k : X) :
    (Matrix.of fun i j => (Pi.single j (1:ℝ) : X) i + k j * b i).det =
      1 + ∑ i, b i * k i := by
  simp [Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

private theorem jacobian (hd : DifferentiableAt ℝ h x)
    (hs : Shallow h P) (hn : q (src ξ) ≠ 0) :
    (jacmat F ξ).det = 1 + normal h P (src ξ) := by
  have hu : (src ξ).u = 0 := rfl
  have hj := (hs.initial hu).differentiableAt (by decide)
  let k : X := fun i => dk i P (src ξ)
  have e : jacmat F ξ =
      Matrix.of fun i j => (Pi.single j (1:ℝ) : X) i + k j * v i := by
    ext i j
    change fderiv ℝ F ξ (Pi.single j 1) i = _
    rw [(a.curve hn).fderiv_eq]
    have dt : HasTan ξ (Pi.single j 1) src (n • ek j) := by
      unfold origin
      tangent_deriv
      simp [ek]
    have dv : HasTan ξ (Pi.single j 1) (fun η => n⁻¹ * P (src η)) (k j) := by
      tangent_deriv [dt]
      · dsimp only [k]
        rw [map_smul, smul_eq_mul, inv_mul_cancel_left₀ a.pos.ne', dk_eq hj]
        simp [joint]
      exact hj
    have df : HasTan ξ (Pi.single j 1) (fun η => η + (n⁻¹ * P (src η)) • v)
        (Pi.single j 1 + k j • v) := by
      tangent_deriv [dv]
      simp
    rw [df.2]
    rfl
  rw [e, det_step]
  change _ = 1 + ∑ i, Temporal.n h (src ξ) i * k i
  rw [n_slope (z := src ξ) hd]
  rfl

private theorem no_inverse (hd : DifferentiableAt ℝ h x) {p : Z → ℝ}
    (b : Bend h P p) (hi : Function.Injective F)
    (hz : q (src ξ) = 0) :
    q (back h p (1, 0, x, n • F ξ)) = 0 := by
  let z : Z := (1, 0, x, n • F ξ)
  let η := n⁻¹ • (back h p z).ξ
  have e : back h p z = src η := by
    rw [origin, show n • η = _ from smul_inv_smul₀ a.pos.ne' _]
    rw [back_eq]
    simp [z, Z.u, Z.x, Z.s, space, Z.ξ]
  change q (back h p z) = 0
  rw [e]
  by_contra hn
  have t := (b.good (show Time z by norm_num [Time, z, Z.u])).front_back
  rw [e, show z.u = 1 by rfl, a.follows hd hn] at t
  have en : n • F η = n • F ξ := congrArg Z.ξ t
  have ee := hi (smul_right_injective _ a.pos.ne' en)
  exact hn (by rw [ee, hz])

local notation "endpoint" => ((1, 0, x, n • F ξ) : Z)

theorem angled (hd : DifferentiableAt ℝ h x) {p : Z → ℝ} (hs : Shallow h P)
    (b : Bend h P p) (hi : Function.Injective F) :
    |(jacmat F ξ).det| •
        output (carry h P p q) (fun z => H (back h p z)) endpoint =
      spectrum c d.g d.launch j (y 0) (x, ξ) •
        (color c d j y ξ * (color c d j y ξ)ᴴ) := by
  rw [a.pixel]
  simp only [output, eye, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, carry, jac]
  by_cases hn : q (src ξ) = 0
  · rw [a.no_inverse hd b hi hn, hn]
    simp
  have e : back h p endpoint = src ξ := by
    rw [← a.follows hd hn, b.back_front rfl (by norm_num)]
  have pos : 0 < 1 + normal h P (src ξ) := by
    linarith [(abs_le.mp (hs.slope (z := src ξ) rfl)).1]
  rw [e, a.jacobian hd hs hn, show Z.u endpoint = 1 by rfl, one_mul, abs_of_pos pos,
    smul_eq_mul, smul_smul, mul_inv_cancel_left₀ pos.ne']

end Lit

end

variable {h : Hy (X → ℝ)} {x : Hy X}

private theorem Hears.lit (m : Hears c d j S U)
    (hx : Ev (point c h x ∈ c.zone (1/10))) (hs : Ev (h x ∈ S)) :
    Ev (Lit N c d j U h x) := by
  filter_upwards [m.inside, hx, hs, m.singer.pilot.valid.works, Freq.scale.pos]
    with _ i hx hs hc hp
  exact ⟨hp, hc, hx, fun ξ hn =>
    i (origin _ _ _ ξ) hs (by by_contra ha; exact hn (silence ha).eq_of_nhds)⟩

omit [Freq] in
private theorem flat_shift (c : Chart) (d : Core) (j : ℤ) (y : V 4) (s : ℝ) (x : X) :
    shift c d j y (slope (fun _ => s) x) = id := by
  have hz : slope (fun _ => s) x = 0 := by funext i; simp [slope, pd]
  funext ξ
  simp [hz, shift]

theorem Hears.correct (m : Hears c d j S U) (hs : Ev (s ∈ S)) :
    Correct c d j (fun _ => s) 0 s (density N c d j) (depict N c d j U) := by
  refine ev_forall.mpr fun x => ev_forall.mpr fun ξ => ev_imp.mpr fun _ =>
    ev_imp.mpr fun hx => ?_
  filter_upwards [m.lit hx hs] with _ a
  dsimp only
  rw [flat_shift, jacmat_id, Matrix.det_one, abs_one, one_smul]
  exact a.pixel.symm

theorem Hears.angled {p : Hy (Z → ℝ)} (m : Hears c d j watch U)
    (ctx : Context d) (hh : Near h) (b : Shear sharp h (lead N c d j U) p) :
    Correct c d j h 1 0 (carry h (lead N c d j U) p (density N c d j))
      (fun z => depict N c d j U (back h p z)) := by
  refine ev_forall.mpr fun x => ev_forall.mpr fun ξ => ev_imp.mpr fun _ =>
    ev_imp.mpr fun hx => ?_
  have lit := m.lit (x := x) hx (hh.size.mono fun h => h _)
  have hi := (root_mild ctx m.singer.pilot.valid.works (lit.mono Lit.zone1) j).injective
    (hh.flat x)
  filter_upwards [lit, hh.diff x, b.slight, b.bend, hi] with _ a hd hs hb hi
  exact a.angled hd hs hb hi

end Temporal
end

/-! # The initial estimates and the tilt -/

section
namespace Temporal

open Ultra Micro Stat Stat.D Set Filter
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "G" => knee Freq.N
local notation "K" => capFreq
local notation "wide" => freqBall 3 K
local notation "intv" => Icc (0:ℝ) 1
variable [Freq]

/-! ## Energy -/

omit [Freq] in
theorem intv_gap {t s : Hy ℝ} (ht : Ev (t ∈ intv)) (hs : Ev (s ∈ intv)) :
    |t-s| ≲[sharp] 1 :=
  .of_le (.of_forall (abs_nonneg _)) ((ht.and hs).mono fun ⟨ht, hs⟩ =>
    abs_sub_le_iff.mpr ⟨(sub_le_self _ hs.1).trans ht.2, (sub_le_self _ ht.1).trans hs.2⟩)

theorem Stable.stays {J : Type} {R : Hy (ℝ → FOp 3 J J)} (h : Stable R) :
    Stays sharp wide intv R := by
  obtain ⟨C, b, b0, v⟩ := (opGauge_evValid 1 1).uniform_const (fun t => t ∈ intv)
    (fun t => R t + adj (R t)) 1 (fun _ ht => (h.energy ht).ob)
  refine ⟨h.gen, ⟨h.gen.mono fun g => ⟨_, g⟩, fun t s ht hs => ?_⟩,
    fun _ _ => intv_gap⟩
  refine ⟨Real.exp (C/2 * |t-s|), ?_, sharp_exp (by ugrow [b, intv_gap ht hs])⟩
  filter_upwards [b0, v, h.gen, ht, hs] with _ b0 v g ht hs
  exact g.bd_prop_adj b0 v hs ht

/-! ## Prices -/

theorem gap : Gap N G :=
  ⟨Freq.scale, knee_high.scale, by dgrow [freq_hints]⟩

/-- Allowed error in operator norm (with subpower losses). -/
def risk [UIdx] (δ : ℝ) := N ^ (-δ) + G / N

variable {β : Budget} {δ : ℝ}

theorem bid (hb : β ≤ subpow) (hd : 0 < δ) :
    ∃ L : ℕ, Bid β G (risk δ) L := by
  have q := gap
  obtain ⟨L, dep⟩ := Depth.choose q
  have hs : N ^ (-δ) ≺ₛ 1 := by ugrow [freq_large hd, Freq.scale.pos]
  unfold risk
  exact ⟨L, dep, β.of_bound knee_high.large.strict.bound, hb,
    by ugrow [hs, q.gap], by ugrow [posN (-δ), knee_high.pos, Freq.scale.pos]⟩

theorem Velocity.halo {L : ℕ} {w : Hy Render.Tensor} {R : Hy ℝ} {m : Hy (X → ℝ)}
    (h : Bid sharp G (risk δ) L) (hm : Seeds.Halo w R m) :
    Velocity G (risk δ) m L :=
  ⟨h, ⟨h.slow, sharp.of_bound h.sep.gap.strict.bound, fun x => by ugrow [hm.lower x],
    fun x => by ugrow [hm.lower x, hm.upper x], h.many⟩, hm.cost⟩

/-! ## The covariance hypothesis -/

theorem bank_stack [UIdx] (z : Prompt NoiseSlot) (s D : ℝ)
    (h : OutSupp (portBox K) (stack z (s/D))) :
    bank (fun i => track D (z i) s) = stack z (s/D) := by
  unfold bank
  unfold stack at *
  exact h

variable {c : Hy Chart} {d : Hy Core} {j : Hy ℤ}
  {S : Hy (Set ℝ)} {s : Hy ℝ} {e : Hy Render.Seed}

theorem tune [Later] {z : Family (Prompt NoiseSlot)} {F : Hy Wave.Gen}
    (hc : Chart.Valid c) (h : Shadow c d j δ e z) (res : Resonant c F z)
    (hu : Troupe.Strong δ e) (a : Hours β c S) (hs : Ev (s ∈ S)) :
    TunedBank β (risk δ) 0 s (fun i => track c.D (z i) s) (density N c d j) := by
  have sup : Ev (OutSupp (portBox K) (stack z (s/c.D))) := by
    filter_upwards [res.support, (Wave.box_gate hc Freq.high).sub_cap Freq.high] with _ supp le
    exact (supp _).1.mono le
  have crate : Ev (Crate wide (shadowError c d K N j z (s/c.D))) := by
    filter_upwards [sup] with _ h
    rw [← hatch_wide] at h
    exact Box.sub ⟨h.adjoint.comp _, h.comp _⟩ (crate_op ..)
  refine Price.congr ⟨⟨crate, (h.soft (a.cap hs)).trans ?_⟩,
    ⟨crate, (h.hs hu (a.cap hs)).mono (a.cost hs)⟩⟩ ?_
  · unfold risk; ugrow [posN (-δ), knee_high.pos, Freq.scale.pos]
  filter_upwards [sup] with _ h
  rw [bank_stack z _ _ h]
  rfl

/-! ## Initial equations -/

variable {f : Hy Wave.Frame} {w : Hy Render.Tensor} {R U : Hy ℝ} {m : Hy (X → ℝ)}

section
variable [SymbolAPI]
open Render EAlg

theorem cheap {I : Type} [Fintype I] {g : Hy (MSym 3 SymIx I)} {A : Hy ℝ}
    (h : CompactBand N G A g) (a : Tame A) :
    OBd subpow 1 1 (op K 0 g) A :=
  h.ballSym.left_op Freq.scale knee_high.scale a le_rfl

theorem played {v : Hy Wave.CField} (p : Reel β c d j f w m R U)
    (hb : β ≤ subpow) (hv : Holds U (track c.D v s)) (x : Hy X) :
    ‖track c.D (Wave.send K (f.J w) v) s x -
      act K 0 (slice (play N c.D f w U) 0 s) (track c.D v s) x‖ ≲ₛ N ^ (-550 : ℝ) := by
  simp only [track, Wave.send, tx_zero, sp_tx]
  refine hv.use ((cheap (p.response.J.band _).slice Tame.one).trans Freq.large.bound)
    ((cheap (p.full.compact hb) Tame.one).trans Freq.large.bound) ?_ x
  filter_upwards [Freq.scale.pos, p.width.pos] with _ n u x ξ h
  exact (Encircled.pad_germ (z := (0, s, x, ξ)) h n u (natural c.D (f.J w))).eq_of_nhds.symm

theorem generated {v : Hy Wave.CField} (p : Reel β c d j f w m R U)
    (hb : β ≤ subpow) (hz : Wave.Carried c N (f.F w) v)
    (hs : Ev (s/c.D ∈ propCap)) (hv : Holds U (track c.D v s)) (x : Hy X) :
    ‖track c.D (speed c.D v) s x -
      act K 0 (slice (gen (lead N c d j U) (fin N c d j f w U)) 0 s) (track c.D v s) x‖
        ≲ₛ N ^ (-550 : ℝ) := by
  refine Budget.Bound.norm_gap_trans ?_ (hv.use (f := c.D⁻¹ • f.F w (s/c.D)) ?_
    (cheap (p.playGen.compact hb) Freq.tame) ?_ x)
  · have g := hz.defect (y := tx (s/c.D) x) (by simpa only [tx_zero])
    simp only [Wave.send, tx_zero, sp_tx] at g
    simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, Pi.smul_apply,
      track, speed, ← smul_sub, norm_smul]
    exact (p.slow.abs.mul g).trans (by ugrow [Freq.scale.pos])
  · simp only [LinearMap.map_smul_of_tower]
    exact ((cheap (p.response.F.band _).slice Freq.tame).rsmul p.slow).trans (by ugrow [])
  · filter_upwards [Freq.scale.pos, p.width.pos] with _ n u x ξ h
    exact (Encircled.fin_exact (z := (0, s, x, ξ)) h n u c d j f w).symm

end

/-! ## Putting it together -/

variable {bs : Family (Backstage NoiseSlot)} {fee : Hy Wave.MassSym}

theorem lamp_cost (c : Hy Chart) (y : Hy (V 4)) :
    lamp c y ≲ₛ 1 :=
  .of_le (.of_forall (mul_nonneg (c.cut_nonneg ..) (c.damp_pos _).le))
    (.of_forall ((mul_le_of_le_one_left (c.damp_pos _).le (c.cut_le_one ..)).trans (c.damp_le_one _)))

/-- The fields and estimates for a fixed chart, launch, insertion. -/
structure House (c : Hy Chart) (d : Hy Core) (bs : Family (Backstage NoiseSlot))
    (j : Hy ℤ) (fee : Hy Wave.MassSym) (f : Hy Wave.Frame) (δ : ℝ)
    (e : Hy Render.Seed) : Prop where
  ctx : Context d
  pos : 0 < δ
  valid : Chart.Valid c
  audition : Audition c d j fee f δ e bs
  law : Wave.Law c N d j fee f
  src : Singer c N d.g d.launch
  mark : Seeds.Marked δ e

namespace House

variable (g : House c d bs j fee f δ e)
include g

theorem monitor (h : Hy (X → ℝ)) {y : Family (NoiseSlot → Field JetIx)}
    (matchY : Ev (∀ i x, y i x = track c.D
      (Wave.send K (f.J (Wave.enter c j e.1)) (bs.state e j i)) (h x) x)) :
    Monitor c bs e j h y where
  cost _ := lamp_cost _ _
  obs x i _ := by
    have r := g.audition.slot (c.phys j (point c h x)) i
    refine .trans (.of_ev_eq ?_) (r.trans (by ugrow [freq_hints]))
    filter_upwards [matchY, g.valid.works] with _ m hw
    rw [m, Wave.see, hw.coords_phys]
    rfl

variable [PacketAPI] [BridgeAPI] [Later] [TransportAPI]

theorem reel (a : Hours β c S) :
    ∃ R m U, Reel β c d j f (Wave.enter c j e.1) m R U ∧ Hears c d j S U ∧
      ∀ s : Hy ℝ, Ev (s ∈ S) → ∀ i : Family NoiseSlot,
        Holds U (track c.D (bs.state e j i) s) := by
  obtain ⟨R, m, hm⟩ := g.mark.halo g.pos g.valid j
  obtain ⟨U, w, hu⟩ := packed_width (fun q : ℝ × NoiseSlot => q.1 ∈ S)
    (fun q => track c.D (bs.state e j q.2) q.1)
    (fun q hs => (g.audition.resonant.packed (a.cap hs) q.2).mono_budget (a.cost hs))
  obtain ⟨V, v, music, hv⟩ := exists_hears g.src a j w
  have h := g.law.base a.lower a.upper
  exact ⟨_, _, _, ⟨g.valid.works.mono Chart.Works.dLarge, v, hm, g.law.response hm.fine, h.2, h.1⟩,
      music, fun s hs i => (hu (s, i) hs).mono hv⟩

variable [HardAPI] [SymbolAPI]

theorem level (a : Hours β c S) (hs : Ev (s ∈ S)) :
    Reads β c d bs e j (fun _ => s) := by
  obtain ⟨R, m, U, p, music, stored⟩ := g.reel a
  obtain ⟨L, b⟩ := bid a.upper g.pos
  have sound := g.audition.resonant
  refine Monitor.reads (y := fun i => track c.D
      (Wave.send K (f.J (Wave.enter c j e.1)) (bs.state e j i)) s)
    (g.monitor _ (.of_forall fun _ _ => rfl)) b
    (p.read (music.ring a hs)) (music.correct hs)
    (tune g.valid g.audition.shadow sound g.mark.strong a hs)
    (fun i => (sound.packed (a.cap hs) i).reg) (fun i x => ?_)
  exact (played p a.upper (stored s hs i) x).trans (by ugrow [freq_hints])

theorem tilt {h : Hy (X → ℝ)} (hh : Near h) :
    Reads sharp c d bs e j h := by
  have a := hours_watch g.valid
  obtain ⟨R, m, U, p, music, stored⟩ := g.reel a
  obtain ⟨L, b⟩ := bid a.upper g.pos
  have mo : Motion G L h := ⟨b.toDepth, hh.height, b.slow, hh.size⟩
  have sh := (p.shallow g.ctx g.valid hh).shear
  have sound := g.audition.resonant
  have cheap : N ^ (-550 : ℝ) ≲ₛ N ^ (-470 : ℝ) := by ugrow [freq_hints]
  refine Monitor.tilt (z := fun i => track c.D (bs.state e j i))
    (v := fun i => track c.D (speed c.D (bs.state e j i)))
    (y := fun i => track c.D
      (Wave.send K (f.J (Wave.enter c j e.1)) (bs.state e j i)))
    (g.monitor _ ?_) (Velocity.halo b p.halo) mo sh p.initial p.before
    (fun _ _ hs => p.read (music.ring a hs))
    ((music.transport a).mono fun k z _ => k z)
    (music.angled g.ctx hh sh)
    (tune g.valid g.audition.shadow sound g.mark.strong a
      (.of_forall fun [_] => by show |(0 : ℝ)| ≤ 1; norm_num))
    (fun i => mo.track_moves p.slow (sound.carried i).low (sound.carried i).size)
    ?_ ?_ Stable.stays
  · exact .of_forall fun [_] i x => by simp only [aboard, atGraph, one_mul, zero_add]
  · exact fun i s hs x => (generated p a.upper (sound.carried i)
      (a.cap hs) (stored s hs i) x).trans cheap
  · exact fun i s hs x => (played p a.upper (stored s hs i) x).trans cheap

end House

/-! ## Satisfying the input to the disk preparation -/

variable [Wave.Data] [Wave.API] [PacketAPI] [BridgeAPI] [TransportAPI]
  [HardAPI] [SymbolAPI] [Later]

variable {C : Hy (Set Core)} {P : Hy ℕ} {book : Hy (ℤ → Wave.MassSym)}

theorem reads_all (reg : Regime C P) (ctx : Context d) (hc : Chart.Valid c)
    (scene : D.Scene c d book P δ bs) (hd : 0 < δ)
    (hu : Seeds.Marked δ e) :
    ReadsAll c d bs e := by
  have small := hu.strong.toSmall
  have house (j : Hy ℤ) :
      House c d bs j (book j) (Wave.make c N d j (book j)) δ e :=
    ⟨ctx, hd, hc, scene.audition small j, (scene.ready j).law j, scene.singer, hu⟩
  obtain ⟨n, hn⟩ := scene.exact
  exact
    { exact := (hn.and (reg.apart_window hc)).mono fun ⟨h, a⟩ => ⟨_, _, h, a _⟩
      cont := ev_forall.mpr fun j => (house j).audition.continuous
      wave := scene.wave small
      level := fun j {t} ht => (house j).level (hours_one (t := t) hc ht)
        (.of_forall fun [_] => mem_singleton _)
      tilt := fun j => (house j).tilt }

theorem reads [SliceFeeAPI] {ag : ℝ} (reg : Regime C P) (ctx : Context d) (hc : Chart.Valid c)
    (scene : D.Scene c d book P δ bs) (ha : GoodAg ag) (hd : GoodDelta ag δ) :
    Ri.Reads c d δ (bs.toTroupe N c).wave where
  poly := by
    obtain ⟨n, h⟩ := scene.exact
    use n
    filter_upwards [h, hc.works] with _ h hw using (h.troupe hw N).poly .wave
  reserve := scene.reserve
  slices :=
    ⟨bs, .of_forall rfl,
      reads_all reg ctx hc scene hd.1 .zero,
      fun hp hv t => reads_all reg ctx hc scene hd.1 (.inserted ha hd hp hv t)⟩

end Temporal
end

section

open Stat Stat.D

public theorem makeAPI [Wave.Data] [Wave.API] [PacketAPI] [BridgeAPI] [TransportAPI]
    [HardAPI] [SymbolAPI] [SliceFeeAPI] [Cut] : Ri.API where
  fork reg ha hd mem ctx day std scene quiet anchor :=
    Cut.fork reg ha hd mem ctx day std
      (Temporal.reads reg ctx day.valid scene ha hd) quiet anchor

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Ri.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri
