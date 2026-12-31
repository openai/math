module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Rolling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Band
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Common pictures

Reflecting proof, ADS hcell and angle synthesis.
Ordinary and satellite seam ground profiles. For the ordinary
profile the color sum, normalized by the mass parameter,
integrates to 1 in the uniformly occupied cell.

* `broad` (paint) and `seed` (satellite contribution, in its
  own scaled coordinates).
* Common grounds via the uniform root cell at unit total mass.
* Difference estimates by the upstream comparison calculus.
* Lemmas for obtaining `Clean` profiles relative to these grounds,
  modulo sharp marginal estimates.
* `Front`: registration at actual stations. Includes satellite
  source spill conditions needed for activation estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open ZoomCalc Ultra

open Angle Hart Reel Pack Finset

variable [Request] [Design] [Block] [Selection]

variable {p : Reel}

theorem frac_sum (p : Reel) (f : K → K) :
    ∑ i ∈ active false, f i.σ * Selection.frac p.z i = f 1 + f (-1) := by
  have t (b : Bool) :
      ∑ i ∈ active false with i.side = b, f i.σ * Selection.frac p.z i =
        f (if b then -1 else 1) := by
    have a : ∑ i ∈ active false with i.side = b, Selection.frac p.z i = 1 := by
      simpa only [beq_iff_eq] using Kit.total Selection.kit p.z b
    refine (sum_congr rfl (fun i h => ?_)).trans ((mul_sum _ (Selection.frac p.z) (f (if b then -1 else 1))).symm.trans ?_)
    · rw [Species.σ, (mem_filter.mp h).2]
    · rw [a, mul_one]
  simpa [t] using (sum_filter_add_sum_filter_not (active false)
    (fun i => i.side = false) (fun i => f i.σ * Selection.frac p.z i)).symm

theorem sum_piece (p : Reel) : ∑ i ∈ active false, p.piece i = 1 :=
  (frac_sum p (fun t => (1 + t*p.j)/2)).trans (by karith)

theorem sum_signed (p : Reel) : ∑ i ∈ active false, i.σ * p.piece i = p.j := by
  simp only [piece, part, ← mul_assoc]
  exact (frac_sum p (fun t => t * ((1 + t*p.j)/2))).trans (by karith)

theorem sum_mass (p : Reel) : ∑ i ∈ active false, p.mass i = p.σ := by
  rw [sum_congr rfl (fun i a => mass_eq (p := p) a), ← mul_sum, sum_piece, mul_one]

namespace Good
variable (h : Good p)
include h

theorem cost_nu : cost p ≐ₖ[haze] nu := by
  unfold cost nu
  kgrow [h.Λ_same, K.logSize_pos, h.Λ_pos]

theorem inv_nu : p.k⁻¹ ≲ₖ[haze] nu := h.inv_cost.trans h.cost_nu.1

theorem high_vert (e : p.w = mon (-1+a₀/2)) : High 0 p.k⁻¹ := by
  have t := h.tube
  rw [e] at t
  kgrow [t, show -1+a₀/2 < 0 by price []]

theorem high_end [Limit] [Hart.Theory] {vert} (f : p.Finish vert) (e : vert ≠ 0) :
    High 0 p.k⁻¹ :=
  h.high_vert (f.2.resolve_right (fun s => e s.1)).1

theorem gauge : Gauge mar p.ell :=
  ⟨h.ell_price.price.high (by unfold mar; price [h.r_lo]), h.ell_pos.ne', mar_valid⟩

theorem ts_pos (n : p.ts ≠ 0) : 0 < p.ts := by
  have t := h.ghost_pos
  simpa only [ghost, ite_eq_right n] using t

theorem ts_price : Price 0 p.ts := by
  obtain ⟨_, _, w⟩ := h.widths
  exact w.ts_price.mono (by unfold satGap; price [])

theorem sat_gauge (n : p.ts ≠ 0) : Gauge mar (p.ts * p.ell) :=
  ⟨by kgrow [h.ts_price, h.gauge.high], mul_ne_zero n h.gauge.nz, mar_valid⟩

end Good

end

section
open ZoomCalc Ultra Angle Hart Reel Pack Finset

section
variable [Zoom] {f g : Sheet}

theorem Plain.add (a : Plain f) (d : Plain g) : Plain (f+g) :=
  fun y φ => congrArg₂ (·+·) (a y φ) (d y φ)

theorem Plain.sub (a : Plain f) (d : Plain g) : Plain (f-g) :=
  fun y φ => congrArg₂ (·-·) (a y φ) (d y φ)

theorem Plain.smul (a : Plain f) (c : K) : Plain (c • f) :=
  fun y φ => congrArg (c * ·) (a y φ)

theorem Plain.sum {ι : Type*} {s : Finset ι} {g : ι → Sheet}
    (h : ∀ i ∈ s, Plain (g i)) : Plain (∑ i ∈ s, g i) := by
  intro y φ
  simp only [Finset.sum_apply]
  exact sum_congr rfl fun i a => h i a y φ

theorem Pour.total [ArcTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory]
    {p b n k M} {ι : Type*} {s : Finset ι} {g : ι → Sheet}
    (h : ∀ i ∈ s, Pour p b n k M (g i)) : Pour p b n k M (∑ i ∈ s, g i) :=
  (Pour.sum h).eq fun _ _ => by simp only [Finset.sum_apply]

theorem collect_sub (f g : Sheet) (φ) : collect (f-g) φ = collect f φ - collect g φ :=
  integralZ_sub ..

theorem collect_add (f g : Sheet) (φ) : collect (f+g) φ = collect f φ + collect g φ :=
  integralZ_add ..

theorem collect_smul (c : K) (f : Sheet) (φ) : collect (c • f) φ = c * collect f φ :=
  integralZ_const_mul ..

theorem collect_sum {ι : Type*} (s : Finset ι) (f : ι → Sheet) (φ) :
    collect (∑ i ∈ s, f i) φ = ∑ i ∈ s, collect (f i) φ := by
  simp only [collect, Finset.sum_apply, integralZ_sum]

end

variable [Request] [Design] [Block] [Selection] {x y : Modulation} {i : Species}

def width (i : Species) (x : Modulation) (φ : K) : K := K.sqrt (bell i x φ)

theorem width_zero (i φ) : width i 0 φ = K.sqrt (rounded i) := by rw [width, bell0]

variable [Limit] [Hart.Theory] {p q : Reel} {M : K}

def shine (p : Reel) (x : Modulation) (i : Species) :=
  flash (token p i x) (width i x) (p.U x i) (p.U x i)

def broad (p : Reel) (x : Modulation) : Sheet :=
  ∑ i ∈ active false, ∑ _j : Fin 2, shine p x i

def seed (p : Reel) (x : Modulation) : Sheet :=
  ∑ _j : Fin 2, shine p x .sat

def mount (ell ts) := broad (rootBare ell ts 1) 0

def baseSeed (ell ts) := seed (rootBare ell ts 1) 0

theorem mount_eq (p : Reel) :
    broad (home p) 0 = p.σ • mount p.ell p.ts := by
  rw [mount, broad, broad, smul_sum]
  refine sum_congr rfl fun i a => ?_
  rw [smul_sum]
  let q := rootBare p.ell p.ts 1
  refine sum_congr rfl fun _ _ => ?_
  rw [shine, U_eq (p := home p) (q := q) rfl rfl]
  funext y φ
  have t : token (home p) i 0 φ = p.σ * token q i 0 φ := by
    rw [token0, token0, mass_eq a, mass_eq a]
    change p.σ * q.piece i / 2 = p.σ * (1 * q.piece i / 2)
    karith
  change token (home p) i 0 φ * width i 0 φ * _ = p.σ * (token q i 0 φ * width i 0 φ * _)
  simp only [t, mul_assoc, q]

theorem seed_eq (p : Reel) :
    seed (home p) 0 = baseSeed p.ell p.ts := by
  unfold baseSeed seed shine
  rw [U_eq (p := home p) (q := rootBare p.ell p.ts 1) rfl rfl, funext (token0 _ _), funext (token0 _ _),
    mass_sat, mass_sat]

theorem Upright.band (u : Upright p x i) (φ) : Band 0 (p.U x i φ) :=
  u.orb.web.band φ

theorem Kin.money (t : Kin M p x q y i) :
    TwinW mar haze 2 M (token p i x) (token q i y) :=
  TwinS.wire ⟨t.left.m, t.right.m, t.dm⟩

theorem Kin.body (t : Kin M p x q y i) :
    TwinB mar haze 2 M (p.U x i) (q.U y i) := ⟨t.left.orb, t.right.orb, t.du⟩

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]

omit [ArcTheory] in
theorem Upright.width' (u : Upright p x i) : Spool mar haze 2 (width i x) :=
  u.f.root

theorem Kin.width' (t : Kin M p x q y i) :
    TwinS mar haze 2 M (width i x) (width i y) :=
  TwinS.root ⟨t.left.f, t.right.f, t.df⟩

omit [ArcTheory] in
theorem Upright.collected (u : Upright p x i) (φ) :
    collect (shine p x i) φ = token p i x φ := by
  rw [shine, collect_flash (u.band _) (u.band _) (u.width'.pos _), u.unit, mul_one]

omit [ArcTheory] in
theorem broad_mass (u : ∀ i ∈ active false, Upright p x i) (φ) :
    collect (broad p x) φ = ∑ i ∈ active false, p.mass i * (1+(x i φ).1) := by
  rw [broad, collect_sum]
  refine sum_congr rfl fun i a => ?_
  rw [collect_sum, Fin.sum_univ_two, (u i a).collected, token]
  karith

variable [FilterTheory] [TransferTheory] [RibbonTheory]

theorem Upright.run (u : Upright p x i) : Run mar haze 2 1 (shine p x i) :=
  flash_one u.m.ok u.width' u.orb u.orb mar_valid (by decide)

theorem Kin.twin (t : Kin M p x q y i) : Twin mar haze 2 M (shine p x i) (shine q y i) :=
  flash_twin t.money t.width' t.body t.body mar_valid (by decide)

theorem broad_run (u : ∀ i ∈ active false, Upright p x i) : Run mar haze 2 1 (broad p x) :=
  Pour.total fun i a => .total fun _ _ => (u i a).run

theorem seed_run (u : Upright p x .sat) : Run mar haze 2 1 (seed p x) :=
  Pour.total fun _ _ => u.run

theorem broad_sub (t : ∀ i ∈ active false, Kin M p x q y i) :
    Run mar haze 2 M (broad p x - broad q y) := by
  simp only [broad, ← sum_sub_distrib]
  exact Pour.total fun i a => .total fun _ _ => (t i a).twin.diff

theorem seed_sub (t : Kin M p x q y .sat) :
    Run mar haze 2 M (seed p x - seed q y) := by
  rw [seed, seed, ← sum_sub_distrib]
  exact Pour.total fun _ _ => t.twin.diff

end

section
namespace Good
open ZoomCalc Ultra Angle Hart Reel Pack Finset

variable [Request] [Design] [Block] [Selection] [Loom] [Limit] [Hart.Theory] [Stages]
  {p : Reel} (h : Good p)
include h

theorem road_one : Good (rootBare p.ell p.ts 1) :=
  h.road ⟨by norm_num, by norm_num⟩

theorem state_flat (i φ) : p.U 0 i φ = p.U 0 i 0 := by
  obtain ⟨_, u⟩ := h.uniform
  exact u.const i φ

theorem shine_plain (i) : Plain (shine p 0 i) :=
  fun y φ => flash_here (by rw [token0, token0]) (by rw [width_zero, width_zero])
    (h.state_flat i φ) (h.state_flat i φ) y

theorem broad_plain : Plain (broad p 0) :=
  .sum fun i _ => .sum fun _ _ => h.shine_plain i

theorem seed_plain : Plain (seed p 0) :=
  .sum fun _ _ => h.shine_plain .sat

variable [GenericTheory]

theorem shine_even (i y φ) : shine p 0 i (-y) φ = shine p 0 i y φ :=
  flash_even (parity_sq i)
    (fun x t => ((h.branch valid0).centered i (present_false i) φ (arr2 x t)).2) y

theorem broad_even (y φ) : broad p 0 (-y) φ = broad p 0 y φ := by
  simp only [broad, Finset.sum_apply, h.shine_even]

theorem seed_even (y φ) : seed p 0 (-y) φ = seed p 0 y φ := by
  simp only [seed, Finset.sum_apply, h.shine_even]

variable [IntegrationTheory] [ElemTheory]

theorem broad_collect (φ) : collect (broad p 0) φ = p.σ := by
  simp [broad_mass (fun i _ => h.flat i), sum_mass]

theorem seed_collect (φ) : collect (seed p 0) φ = 1 := by
  rw [seed, collect_sum, Fin.sum_univ_two, (h.flat _).collected, token0, mass_sat]
  norm_num

variable [ArcTheory] [FilterTheory] [TransferTheory] [RibbonTheory]

theorem broad_static : Run mar haze 2 1 (broad p 0) :=
  broad_run fun i _ => h.flat i

theorem seed_static : Run mar haze 2 1 (seed p 0) :=
  seed_run (h.flat _)

theorem broad_ground : Ground p.ell (place p.ell (mount p.ell p.ts)) :=
  let k := h.road_one
  ground h.gauge (k.broad_static.down (by decide)) k.broad_plain
    (k.broad_even · 0) (k.broad_collect 0)

theorem seed_ground (a : p.ts ≠ 0) :
    Ground (p.ts*p.ell) (place (p.ts*p.ell) (baseSeed p.ell p.ts)) :=
  let k := h.road_one
  ground (h.sat_gauge a) (k.seed_static.down (by decide)) k.seed_plain
    (k.seed_even · 0) (k.seed_collect 0)

variable {vert : K} {V : Wire}

theorem static_diff (f : p.Finish vert) :
    Run mar haze 2 nu (p.σ⁻¹ • broad p 0 - mount p.ell p.ts) := by
  have t := h.home_twin (by kgrow [f.1])
  have r : Run mar haze 2 (cost p) (broad p 0 - p.σ • mount p.ell p.ts) := by
    rw [← mount_eq p]
    exact broad_sub fun i _ => t.flat i
  rw [← inv_smul_smul₀ h.sig_ne (mount p.ell p.ts), ← smul_sub]
  intro k
  refine (r.scale p.σ⁻¹).mono ?_
  kgrow [h.cost_nu, h.sig_ok]

variable [KmanTheory] [Tone.Cyl]

theorem seed_clean (f : p.Finish vert) (v : Soft V) (a : p.ts ≠ 0) {ρ}
    (field : Pastiche (p.ts*p.ell) (seed p (p.roll V)) ρ) :
    Clean true (p.ts*p.ell) vert (place (p.ts*p.ell) (baseSeed p.ell p.ts)) ρ := by
  rw [← seed_eq p]
  have t := h.home_twin (by kgrow [f.1])
  refine curtain (h.sat_gauge a) (Run.reg t.right.seed_static) ?_
    (h.seed_plain.sub t.right.seed_plain) ((seed_sub (t.flat _)).mono h.cost_nu.1)
    (seed_sub (h.kin v (Or.inr a))) h.inv_nu (h.high_end f) (by simp) (by simp)
  rw [← add_assoc, add_sub_cancel, add_sub_cancel]
  exact field

/-- A static correction `u` and a modulated contribution `v` added
to the uniformly occupied picture suffice to make a clean
profile, provided only the sharp marginal estimate. -/
theorem broad_clean (f : p.Finish vert) {u v : Sheet}
    (plain : Plain u) (static : Run mar haze 2 nu u)
    (bal : ∀ φ, collect u φ = 0)
    (modulated : Run mar haze 2 p.k⁻¹ v)
    (sharp : vert = 0 → Zyg slot (collect v))
    {ρ} (field : Pastiche p.ell ((p.σ⁻¹ • broad p 0 + u) + v) ρ) :
    Clean false p.ell vert (place p.ell (mount p.ell p.ts)) ρ := by
  refine curtain h.gauge (Run.reg h.road_one.broad_static) ?_
    (((h.broad_plain.smul _).sub h.road_one.broad_plain).add plain)
    ((h.static_diff f).add static) modulated h.inv_nu (h.high_end f) ?_ (fun _ => sharp)
  · rw [mount, ← add_assoc, ← add_assoc, add_sub_cancel]
    exact field
  · intro _ φ
    change collect _ φ = _
    rw [collect_add, collect_sub, collect_smul, h.broad_collect, h.road_one.broad_collect,
      bal, inv_mul_cancel₀ h.sig_ne]
    change (1:K)-1+0=0
    simp

end Good
end

/-! ### Front -/

open ZoomCalc Ultra Angle Hart Reel Pack Finset Tone WGeo

section
variable [Zoom] [ArcTheory] {p : ℝ} {f : Wire}

theorem slope_smul (r : Ribbon p f) (c : K) : slope (c • f) = c • slope f :=
  funext fun x => ((rhas r x).const_smul c).difZ

variable [RibbonTheory]

theorem bend_smul (r : Ribbon p f) (c : K) : bend (c • f) = |c| * bend f := by
  rw [bend, slope_smul r, slope_smul (rslope r)]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, integralZ_const_mul, bend]

variable [IntegrationTheory] [GenericTheory]

theorem Spool.spill (u : Spool p haze 2 f) {c : K} (a : c ≠ 0) : SpillWidth (c • f) := by
  constructor
  · exact ⟨_, (Ribbon.const _).mul u.ribbon⟩
  · exact fun x => mul_ne_zero a (u.pos x).ne'
  · intro x
    change Price 0 (slope (c • f) x / _)
    rw [slope_smul u.ribbon]
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a]
    kgrow [u.fret.speed' u.ribbon (by decide) x, u.lower x]
  · have t : Toll haze 1 (slope (slope f)) :=
      ⟨(rslope (rslope u.ribbon)).lifts, u.fret.bend' u.ribbon le_rfl⟩
    have k := t.mul u.inverse.ribbon.lifts u.inverse.fret.val
    change Price 0 (∫ᶻ x, |slope (slope (c • f)) x / _| ∂circleZ)
    rw [slope_smul u.ribbon, slope_smul (rslope u.ribbon)]
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a]
    simp_rw [div_eq_inv_mul]
    kgrow [k.abs.avg]

end

variable [Request] [Design] [Block] [Selection] [Loom] {p : Reel} {i : Species}

omit [Selection] in
theorem asleep {c : Clr} (a : c ≠ 0) (e : c ∉ (active false).image col) :
    ¬p.Active c := by
  intro h
  have t : shade c ≠ .sat := fun s => a (by rw [← h.col, s]; rfl)
  exact e (mem_image.mpr ⟨_, mem_erase.mpr ⟨t, mem_univ _⟩, h.col⟩)

variable [Book] [Limit] [Hart.Theory] [Prime] {α : K}

def film (p : Reel) := p.roll p.hue

theorem view (p : Reel) (α) : (p.front α).base = p.base p.hue := rfl

theorem fm (i : Species) (a : p.used i) (α j) :
    (p.front α).base.m (col i) j = token p i (film p) :=
  m_eq a p.hue j

theorem ff (a : i ∈ active false) (p : Reel) (α j) :
    (p.front α).base.f (col i) j = bell i (film p) :=
  wide_f a p.hue j

theorem fu (i : Species) (a : p.used i) (α j) :
    (p.front α).base.u (col i) j = p.U (film p) i :=
  u_eq a p.hue j

theorem fb (a : p.used i) (α) : (p.front α).β (col i) = i.σ :=
  wire_col a 1 Species.σ

theorem fs (a : i ∈ active false) (p : Reel) (α j) :
    squint (p.front α).base (col i) j = width i (film p) := by
  unfold squint; rw [ff a]; rfl

theorem shine_eq (a : i ∈ active false) (p : Reel) (α j) :
    glows (p.front α).base (col i) j = shine p (film p) i := by
  rw [glows, fs a, fm i (used p a), fu i (used p a)]
  rfl

namespace Good
variable (h : Good p)
include h

section
variable (s : p.ts ≠ 0)
include s

theorem sat_squint (α j φ) :
    width .sat (film p) φ = p.ts * squint (p.front α).base 0 j φ := by
  rw [width, film, ← thin_f s p.hue j, squint, view, Pi.smul_apply, smul_eq_mul,
    K.sqrt_mul (sq_nonneg _), K.sqrt_sq (h.ts_pos s).le]

theorem sat_glow (α j y φ) :
    p.ts * glows (p.front α).base 0 j (p.ts*y) φ = shine p (film p) .sat y φ := by
  simp only [shine, glows, flash, ray, pluck, wind, duet, Pi.mul_apply, h.sat_squint s α j]
  rw [show (0:Clr) = col .sat from rfl, fm .sat (Or.inr s), fu .sat (Or.inr s),
    mul_left_comm _ p.ts y, mul_assoc p.ts _ y]
  karith

end

variable [Through] [Deck]

theorem here (α) : p.Station α := Deck.station h α

theorem awake (a : p.used i) (α) : (p.front α).Active (col i) :=
  ((h.here _).active _).mpr ((active_col _).mpr a)

theorem not_awake {c : Clr} (a : c ≠ 0) (e : c ∉ (active false).image col) (α) :
    ¬(p.front α).Active c :=
  ((h.here _).active _).not.mpr (asleep a e)

theorem hue_eq : p.hue = p.σ⁻¹ • E p.s := by
  funext φ
  rw [(h.here 0).axial, div_eq_inv_mul]
  rfl

variable [Cusp] [ArcTheory] [RibbonTheory]

theorem hue_variation :
    bend p.hue ≤ p.σ⁻¹ * (K.real (20000*p₀) * |p.s|) := by
  have t := (inv_pos.mpr h.sig_pos).le
  rw [h.hue_eq, bend_smul (Cusp.ribbon h.s_abs), abs_of_nonneg t]
  exact mul_le_mul_of_nonneg_left (Cusp.variation h.s_abs) t

variable [IntegrationTheory] [GenericTheory]

theorem soft : Soft p.hue :=
  let v := (h.here 0).canvas
  ⟨v, (KBound.of_le (bend_nonneg v.ribbon) h.hue_variation).trans
    (by kgrow [h.sig_ok, h.s_abs])⟩

variable [FilterTheory] [TransferTheory] [ElemTheory]
variable [Stages]

theorem reel_kin (a : p.used i) : Kin p.k⁻¹ p (film p) p 0 i := h.kin h.soft a

theorem leaf (a : i ∈ active false) : Upright p (film p) i :=
  (h.reel_kin (used p a)).left

theorem cast (α) : Cast (active false) col (p.front α) where
  inJ := col_injective.injOn
  nz i a t := active_ns a (col_injective t)
  off a e := by rw [view]; unfold Reel.base wire; dsimp only; rw [ite_eq_right (asleep a e)]
  lens i a :=
    ⟨by rw [fb (used p a), sign_abs],
      by intro j; rw [ff a]; exact (h.leaf a).f.pos,
      by intro j; rw [fu i (used p a)]; exact (h.leaf a).band⟩

theorem painted (α) : (p.front α).paint 0 0 = broad p (film p) := by
  rw [(h.cast α).paint, broad]
  exact sum_congr rfl fun i a => sum_congr rfl fun j _ => shine_eq a p α j

theorem bright_run : Run mar haze 2 1 (broad p (film p)) :=
  broad_run fun _ a => h.leaf a

theorem wide_run : Run mar haze 2 p.k⁻¹ (broad p (film p) - broad p 0) :=
  broad_sub fun _ a => h.reel_kin (used p a)

theorem paint_ok (α) : PaintOK p (p.front α) := by
  have r := Run.reg h.bright_run
  constructor <;> rw [h.painted]
  · exact r.lifts
  · intro y φ a
    by_contra e
    exact a (r.off e _)
  · intro y φ
    have t := (Run.tap h.bright_run y 0).val φ
    simp [bag] at t
    kgrow [t]
  · intro φ
    let k := h.cast α
    change collect _ φ = _
    rw [broad, collect_sum, k.broad]
    · refine sum_congr rfl fun i a => ?_
      rw [collect_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [(h.leaf a).collected, fm i (used p a)]
    · intro i a e
      simp [k.off a e]

section
variable (s : p.ts ≠ 0)
include s

theorem sat_leaf : Upright p (film p) .sat :=
  (h.reel_kin (Or.inr s)).left

theorem sat_lens (α) : Lens (p.front α) 0 := by
  change Lens _ (col .sat)
  refine ⟨by rw [fb (Or.inr s), sign_abs], ?_, ?_⟩
  · intro j φ
    refine pos_of_mul_pos_right ?_ (sq_nonneg p.ts)
    rw [view]
    exact ((h.sat_leaf s).f.pos φ).trans_eq (congrFun (thin_f s p.hue j) φ).symm
  · intro j; rw [fu .sat (Or.inr s)]
    exact (h.sat_leaf s).band

theorem spillWidth (α j) :
    SpillWidth ((p.front α).bowl (p.front α).base 0 j).width := by
  have e : ((p.front α).bowl (p.front α).base 0 j).width =
      p.ts • (fun φ => (width .sat (film p) φ)⁻¹) := by
    funext φ
    rw [Pi.smul_apply, smul_eq_mul, h.sat_squint s α j, mul_inv, mul_inv_cancel_left₀ s]
    change |(p.front α).β 0| /
      K.sqrt (|(p.front α).β 0| * (p.front α).base.f 0 j φ) = _
    rw [(h.sat_lens s α).beta, one_mul, one_div, squint]
  rw [e]
  exact (h.sat_leaf s).width'.inverse.spill s

theorem sat_bright (α j) : Brook mar haze 2 1 ((p.front α).base.bright 0 j) := by
  unfold Vars.bright
  rw [show (0:Clr) = col .sat from rfl, fm .sat (Or.inr s), fu .sat (Or.inr s)]
  have t := h.sat_leaf s
  exact (t.orb.smul t.m.root.ribbon t.m.root.fret).mono (by rw [one_mul])

variable [KIPTheory]

theorem spillSource (α j) : SpillSource ((p.front α).base.bright 0 j) := by
  have t := h.sat_bright s α j
  have z := (t.larger (wisp_le _)).mass
  exact ⟨⟨_, t.web⟩, z.1, z.2.1, z.2.2⟩

end

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
