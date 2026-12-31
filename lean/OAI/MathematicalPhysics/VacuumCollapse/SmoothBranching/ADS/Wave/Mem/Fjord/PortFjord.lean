module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Seal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalPrimary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Bridge

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitudeHol

/-!
# Primary chamber: preliminary axial solve

Reflecting proof. (ADS hcell.) Application of the
leading chamber theory at a primary, including detuning via the
occupation equation and poses. Phase coefficients and speed
accuracy are reserved for the unrestricted sector at the actual
primary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Fjord

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

-- Keep helper lemmas in common standing contexts within this construction.

set_option linter.unusedSectionVars false

/-!
## The core pair: comparisons

Geometry of ray-tube pairs and the classical coefficients in the primary
leading problem. Here the pose is still a variable before tuning;
some estimates have specialized counterparts in the stability
analysis.
-/

section
open ZoomCalc

open Pack WGeo

open WGeo.Pose
variable [Request] [Design] [Book] [Block] [Loom] [PoseTheory]

theorem time {p : Pose} (hp : p.Valid) (i) : Shadows (p.T i) (book.T i) :=
  shadows_iff.mpr fun _ h => (hp.time i).trans_lt (PoseTheory.haze_small _ h)

theorem tame {x : K} {r : ℝ} (h : Shadows x r) : x ≲ₖ 1 :=
  kbound_one_iff.mpr (let ⟨_, hr⟩ := h.limited.bound; ⟨_, hr.le⟩)

theorem firm {x : K} {r : ℝ} (h : Shadows x r) (hr : r ≠ 0) : x ≐ₖ 1 := by
  kgrow [tame h, h.ne_zero hr, tame (h.inv hr)]

theorem trim {x δ : K} {r : ℝ} (h : Shadows x r) (g : δ ≺ₖ 1) : Shadows (x + δ) r := by
  rw [kstrict_one_iff, ← shadows_zero_iff] at g
  simpa using h.add g

theorem power : 0 < 1-a₀ := by price []

theorem large : logPlume ≐ₖ K.logSize := by
  rw [PoseTheory.logPlume_eq]
  kgrow [firm (.real _) power.ne']

theorem mass_ne (i) : book.factor * book.m i ≠ 0 := by
  intro h
  simpa [mass, h] using PoseTheory.mass_pos i

theorem weight (i) : mass i ≐ₖ 1 := firm (.real _) (mass_ne i)

theorem mix {p : Pose} (hp : p.Valid) (i) : p.b i ≐ₖ 1 := by
  have pos : 0 < book.lock i / (2 * book.m i) :=
    div_pos (book_good.lock_pos _) (mul_pos (by norm_num) (book_good.m_pos _))
  have firm : targetB i ≐ₖ 1 := firm (.real _) pos.ne'
  have pos : 0 < targetB i := (Shadows.real _).pos pos
  kgrow [firm, pos, hp.lo i, hp.hi i]

variable {p : Pose} (hp : p.Valid)
include hp in
theorem energy_minor (i) : p.energy (minor i) ≐ₖ K.logSize⁻¹ := by
  change mass i * (p.b i / logPlume) ≐ₖ _
  kgrow [mix hp i, weight i, large]

include hp in
theorem energy_major (i) : Shadows (p.energy (major i)) (book.factor * book.m i) := by
  rw [eq_sub_of_add_eq (PoseTheory.energy_total p i), sub_eq_add_neg]
  apply trim (.real _)
  kgrow [energy_minor hp i]

include hp in
theorem portion (i : Side) : p.energy i ≐ₖ (if i.2 then K.logSize⁻¹ else 1) := by
  rcases i with ⟨i, _|_⟩
  · exact firm (energy_major hp i) (mass_ne i)
  · exact energy_minor hp i

def flip (e : Side) : Side := (e.1, !e.2)

theorem beta_flip (e) : beta (flip e) = -beta e := by
  rcases e with ⟨i, _|_⟩ <;> simp [beta, flip]

theorem opp (p : Pose) (i j) : (poseBowl p i).Opp (poseBowl p j) ↔ j = flip i := by
  change (_ ∧ beta i = -beta j) ↔ _
  rw [← neg_eq_iff_eq_neg, eq_comm (a := -beta i), ← beta_flip]
  refine ⟨fun ⟨_, h⟩ => ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  by_contra n
  exact (PoseTheory.beta_apart n).ne_zero (sub_eq_zero.mpr h)

def radius (e : Side) := if e.2 then -book.R e.1 else book.R e.1

theorem radius_eq (e) : beta e = K.real (radius e) := by
  unfold beta radius Pose.R
  split <;> simp

theorem radius_shadow (e) : Shadows (beta e) (radius e) := by
  rw [radius_eq]
  exact .real _

def span (p : Pose) (i j) := (poseBowl p i).span (poseBowl p j)

def distance (i j : Side) :=
  Real.sqrt ((radius i + radius j)^2 + (book.T i.1-book.T j.1)^2)

theorem distance_pos {i j} (h : j ≠ flip i) : 0 < distance i j := by
  apply Real.sqrt_pos.mpr
  have b : radius i + radius j ≠ 0 := by
    intro e
    apply (PoseTheory.beta_apart h).ne_zero
    rw [beta_flip, sub_neg_eq_add, add_comm, radius_eq, radius_eq, ← map_add, e, map_zero]
  positivity

include hp in
theorem span_shadow (i j) : Shadows (span p i j) (distance i j) :=
  ((((radius_shadow i).add (radius_shadow j)).pow _).add
    (((time hp _).sub (time hp _)).pow _)).sqrt

include hp in
theorem span_pos {i j} (h : j ≠ flip i) : 0 < span p i j :=
  (span_shadow hp ..).pos (distance_pos h)

/-- Scalar delay after subtracting the unit through delay. -/
def key (p : Pose) (i j) := flatMean plume (poseBowl p i) (poseBowl p j) - 1/2

theorem key_opp (p : Pose) (i) : key p i (flip i) = logPlume - 1 := by
  rw [key, flatMean, ite_eq_left ((opp ..).mpr rfl), logPlume]
  ring

theorem key_other (p : Pose) {i j} (h : j ≠ flip i) :
    key p i j = -K.log (span p i j) + ((p.T i.1 - p.T j.1)/span p i j)^2 +
      (K.log 2 - 1 - 1/2) := by
  rw [key, flatMean, ite_eq_right (mt (opp ..).mp h), add_sub_assoc]
  rfl

include hp in
theorem key_shadow {i j} (h : j ≠ flip i) :
    Shadows (key p i j) (-Real.log (distance i j) +
      ((book.T i.1 - book.T j.1)/distance i j)^2 + (Real.log 2 - 1 - 1/2)) := by
  rw [key_other _ h]
  have n := (distance_pos h).ne'
  have s := span_shadow hp i j
  have two : Shadows (2:K) 2 := .ofNat _
  exact ((s.log n).neg.add ((((time hp _).sub (time hp _)).div s n).pow _)).add
    (((two.log (by norm_num)).sub .one).sub (.div .one two (by norm_num)))

include hp in
theorem key_bound (i j) : key p i j ≲ₖ K.logSize := by
  by_cases h : j = flip i
  · rw [h, key_opp]
    kgrow [large]
  · kgrow [tame (key_shadow hp h)]

/-! ## Dependence of the classical coefficients -/

section
variable {X A : Type} [Reps X A] {U : Set X} {q : X → Pose}

theorem lift_key (l : LiftsOn q U) (v : ∀ x ∈ U, (q x).Valid) (i j) :
    LiftsOn (fun x => key (q x) i j) U := by
  by_cases h : j = flip i
  · simp only [h, key_opp]
    exact .const _
  simp only [key_other _ h]
  have t : LiftsOn (fun x => (q x).T i.1 - (q x).T j.1) U :=
    (l.fst.apply _).sub (l.fst.apply _)
  have s : LiftsOn (fun x => span (q x) i j) U :=
    ((LiftsOn.const ((beta i + beta j)^2)).add (t.pow 2)).sqrt
  have n := fun x hx => (span_pos (v x hx) h).ne'
  exact ((s.log n).neg.add ((t.div s n).pow 2)).add (.const _)

theorem lift_energy (l : LiftsOn q U) (i) : LiftsOn (fun x => (q x).energy i) U := by
  unfold energy
  dsimp
  apply LiftsOn.mul (.const _)
  simp only [div_eq_mul_inv]
  split
  · exact (l.snd.apply _).mul (.const _)
  · exact .sub (.const _) ((l.snd.apply _).mul (.const _))

end

theorem price_energy {p q : Pose} {d : ℝ} (hp : Price d (p - q)) (i) :
    Price d (p.energy i - q.energy i) := by
  have hl : Price 0 logPlume⁻¹ := by kgrow [large]
  have hb : Price d (p.b i.1 - q.b i.1) := hp.2 _
  unfold energy
  dsimp
  split
  · rw [← mul_sub, ← sub_div]
    kgrow [PoseTheory.mass_price i.1, hl, hb]
  · rw [← mul_sub, sub_sub_sub_cancel_left, ← sub_div, ← neg_sub (p.b i.1)]
    kgrow [PoseTheory.mass_price i.1, hl, hb]

private theorem log_le {x y : K} (hx : 0 < x) (hy : 0 < y) :
    x.log - y.log ≤ (x-y)/y := by
  rw [← K.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  have r := Reads.rep (x/y)
  exact (r.log (div_pos hx hy).ne').le (r.sub .one)
    ((Reads.zero.ev_lt r (div_pos hx hy)).mono fun h => Real.log_le_sub_one_of_pos h)

private theorem price_section {x y c : K} {d : ℝ}
    (hx : Price 0 x) (hy : Price 0 y) (h : Price d (x-y))
    {a b : K} (ha : ExactPrice 0 a) (hb : ExactPrice 0 b)
    (pa : 0 < a) (pb : 0 < b) (qa : a^2 = c^2+x^2) (qb : b^2 = c^2+y^2) :
    Price d ((-a.log + (x/a)^2) - (-b.log + (y/b)^2)) := by
  have ab : Price d (a-b) := by
    rw [← mul_div_cancel_right₀ (a-b) (add_pos pa pb).ne', mul_comm, ← sq_sub_sq, qa, qb,
      add_sub_add_left_eq_sub, sq_sub_sq]
    kgrow [pa, pb, h, ha, hb, hx, hy]
  have l : Price d (a.log - b.log) := by
    have u := log_le pb pa
    rw [← neg_sub a.log, ← neg_sub a] at u
    kgrow [log_le pa pb, u, ab, ha, hb]
  have diff : x/a - y/b = (x-y)/a - y*(a-b)/(a*b) := by field_simp; ring
  rw [add_sub_add_comm, ← neg_sub', sq_sub_sq, diff]
  kgrow [h, hx, hy, ab, ha, hb, l]

theorem span_sq (p : Pose) (i j) :
    span p i j ^ 2 = (beta i + beta j)^2 + (p.T i.1-p.T j.1)^2 :=
  K.sq_sqrt (by positivity)

include hp in
theorem exact_span {i j} (h : j ≠ flip i) : ExactPrice 0 (span p i j) :=
  (span_shadow hp ..).exactPrice (distance_pos h).ne'

include hp in
theorem price_key {q : Pose} (hq : q.Valid) {d} (h : Price d (p-q)) (i j) :
    Price d (key p i j - key q i j) := by
  by_cases e : j = flip i
  · rw [e, key_opp, key_opp, sub_self]; exact .zero
  rw [key_other _ e, key_other _ e, add_sub_add_right_eq_sub]
  refine price_section ((time hp _).price.sub (time hp _).price)
    ((time hq _).price.sub (time hq _).price) ?_
    (exact_span hp e) (exact_span hq e) (span_pos hp e) (span_pos hq e)
    (span_sq ..) (span_sq ..)
  rw [sub_sub_sub_comm]
  exact (h.1 _).sub (h.1 _)

variable {q : K → Pose}

theorem arc_energy (l : Arc q) (i) : Arc (fun t => (q t).energy i) := by
  unfold energy
  dsimp
  apply Arc.mul (.const _)
  simp only [div_eq_mul_inv]
  split
  · exact (l.snd.apply _).mul (.const _)
  · exact .sub (.const _) ((l.snd.apply _).mul (.const _))

theorem arc_key [ArcTheory] [ElemTheory] (l : Arc q) (v : ∀ t ∈ delta, (q t).Valid) (i j) :
    Arc (fun t => key (q t) i j) := by
  by_cases e : j = flip i
  · simp only [e, key_opp]; exact .const _
  simp only [key_other _ e, div_eq_mul_inv]
  have t : Arc (fun z => (q z).T i.1 - (q z).T j.1) :=
    (l.fst.apply _).sub (l.fst.apply _)
  have x := fun z hz => exact_span (v z hz) e
  have y (z) (hz : z ∈ delta) :
      ExactPrice 0 ((beta i + beta j)^2 + ((q z).T i.1 - (q z).T j.1)^2) := by
    rw [← span_sq]
    kgrow [x z hz]
  have a := x _ zero_mem_delta
  have b := y _ zero_mem_delta
  have s : Arc (fun z => span (q z) i j) :=
    ((Arc.const ((beta i + beta j)^2)).add (t.pow 2)).sqrt b.low fun z hz => (y z hz).price.sub b.price
  exact ((s.log a.low fun z hz => (x z hz).price.sub a.price).neg.add
    ((t.mul (s.inv (fun z hz => (x z hz).price) a.low)).pow 2)).add
    (.const (K.log 2 - 1 - 1 * (2 : K)⁻¹))

end

/-!
## Primary pose bounds

Quantitative stability hypotheses for
seats of the primary posed solve.
-/

section
open ZoomCalc

open Pack

open WGeo

section
variable [Zoom] [ArcTheory] [ElemTheory] [KGeom] [KSphCalc] [IntegrationTheory]

theorem edge_price {r p : ℝ} {f : KS2 → K} (hf : RegularZ r f Set.univ)
    (g : Price 0 (KS2.grad f)) {z} (h : Price p z) (hp : 0 < p) :
    Price p (f (KS2.longitude 0 z) - f (KS2.longitude 0 0)) := by
  let n (t : K) := KS2.longitude 0 (t*z)
  let v (t : K) := KS2.lonTan 0 (t*z) 0 z
  have ht (t : K) (ht : t ∈ Set.Ioo 0 1) : High 0 (t*z) := by kgrow [ht.1, ht.2, h, hp]
  have l : Lifts (fun t => f (n t)) :=
    ((LiftsOn.const 0).longitude (LiftsOn.id.mul (.const _))).post (by simpa using hf.lifts)
  have d (t) (h : t ∈ Set.Ioo 0 1) :
      HasDifZ (fun t => f (n t)) t 1 (KS2.grad f (n t) ⬝ᵥ v t) := by
    rw [KS2.grad, kcross3_dot, dotProduct_comm]
    apply (hf.hol _ trivial).hasDifZ_comp_ks2
    apply HasDifZ.longitude (.const _)
    · simpa using (show HasDifZ id t 1 1 from .id).mul (.const z)
    · exact KS2.equator_abs_lt_one (ht t h)
  obtain ⟨t, ht', e⟩ := mean_valueZ zero_lt_one (l.restrict _) d
  simp only [n, one_mul, zero_mul, sub_zero, mul_one] at e
  rw [e]
  have vp (i) : Price p (v t i) := by
    fin_cases i <;> simp [v, KS2.lonTan] <;> kgrow [h, ht t ht']
  exact Price.sum fun i _ => by simpa using (g (n t) i).mul (vp i)

end

section
open Matrix
variable [Zoom]

theorem meridian {f : KS2 → K} (h : KS2.Axial f) (t z) :
    f (KS2.longitude t z) = f (KS2.longitude 0 z) := by
  refine Eq.trans ?_ (h t _)
  apply congrArg f
  apply Subtype.ext
  change _ = (KS3.az t).rotate *ᵥ _
  rw [KS3.az_mulVec, KS2.longitude_val', KS2.longitude_val']
  funext i
  fin_cases i <;> simp [mul_comm]

theorem lon_one (t z) : lon 1 t z = KS2.longitude t z := by
  have a : KS3.az 0 = 1 := by rw [← KS3.exp_az, zero_div, zero_smul, KS3.exp_zero]
  apply Subtype.ext
  change KS3.rotate 1 *ᵥ _ = _
  rw [← a, KS3.az_mulVec]
  funext i
  fin_cases i <;> simp

end

variable [Request] [Design] [Book] [Block] [Loom] [UniformPair] [SpineTheory]
variable [ArcTheory] [ElemTheory] [KGeom] [KSphCalc] [IntegrationTheory]

open Meter

theorem edge {f : KS2 → K} (reg : RegularZ (1-a₀) f Set.univ)
    (g : Price 0 (KS2.grad f)) (h : KS2.Axial f) (b : Price 0 f) : preset.Edge f := by
  have w (t z) : f (lon 1 t z) = f (KS2.longitude 0 z) := by
    rw [lon_one]; exact meridian h t z
  refine ⟨b, fun ψ => ?_, ?_⟩
  · simp only [w, difZ_const]
    exact .zero
  intro n hn d z hz
  dsimp only
  simp only [w, difZ_const]
  refine ⟨fun _ => ?_, fun _ => .zero⟩
  have bounds : 0 < preset.r - 4*n ∧ preset.r - n*c 12 ≤ preset.r - 4*n := by
    rcases hn with rfl|rfl <;> simp [Meter.m, a, preset] <;> price []
  exact (edge_price reg g hz.2 bounds.1).mono bounds.2

theorem sturdy {p : Pose} {V} {ν : Word} (hp : p.Valid) (hv : RawSky V)
    (w : Price 0 ν) (off : ∀ i, p.can.flag i = 0 → ν i = 0) :
    (spine p V ν).Sturdy preset := by
  obtain ⟨s, ⟨z, v, f⟩, a, g⟩ := SpineTheory.sound hp hv w off
  have t : (spine p V ν).w 0 = 0 ∧ (spine p V ν).w 1 = 0 := by simp [spine, axisZ]
  refine ⟨s, preset_good, fun _ => ⟨t, a, (SpineTheory.aligned hp V ν).rest⟩,
    ?_, by simpa [preset] using v 2, by rw [t.1, t.2]; exact ⟨.zero, .zero⟩,
    edge s.field.reg g a f, ?_, ?_⟩
  · exact z.2.2.2.2.1
  · intro i
    refine ⟨1, one_pow _, fun j ψ y => ?_⟩
    rw [one_smul]
    simp only [spine, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro e _
    split
    · apply UniformPair.radial; simp [pairZ_pi]
    · rfl
  · intros
    simp only [spine, difZ_const]
    exact ⟨.zero, .zero, fun _ => .zero⟩

theorem marks {p q : Pose} (hp : p.Valid) (hq : q.Valid) (V W ν κ) :
    (spine p V ν).marks = (spine q W κ).marks := by
  unfold Seat.marks
  rw [(SpineTheory.aligned hp V ν).wind, (SpineTheory.aligned hq W κ).wind]
  rfl

open WGeo.Pose WGeo.PoseTheory

theorem pace [PoseTheory] {p q : Pose} {d} (h : Price d (p-q)) (V W ν κ) :
    Price d ((spine p V ν).pace (spine q W κ)) := by
  unfold Seat.pace
  refine ⟨fun i => ?_, fun i _ _ => ?_, ?_, ?_, fun _ _ _ => ?_⟩
  · simp only [Pi.sub_apply, spine, Pose.can]
    by_cases a : i ∈ Set.range clr
    · obtain ⟨e, rfl⟩ := a
      rw [color_clr, color_clr]; exact h.1 _
    · rw [color_off _ _ a, color_off _ _ a, sub_self]; exact .zero
  · simp only [spine, Pi.sub_apply, ears]
    by_cases a : i ∈ Set.range clr
    · obtain ⟨e, rfl⟩ := a
      rw [color_clr, color_clr, ← sub_div]
      kgrow [price_energy h e]
    · rw [color_off _ _ a, color_off _ _ a, sub_self]; exact .zero
  all_goals simp only [spine, sub_self]; exact .zero

end

/-!
## Axial chambers

Set up the primary
chamber geometry.
-/

section
open ZoomCalc

open Pack

open WGeo Hart Principal
open WGeo.Pose hiding haze

variable [Request] [Design] [Book] [Block] [Loom] [PoseTheory]

private theorem of_side {x} (h : x ∈ active true) : x = Species.main x.side := by
  rcases active_cases h with rfl | rfl | h
  · rfl
  · rfl
  · cases h.1

variable (α : Option Pose)

/-- `none`: no nonconstant modes. `some p`: full solution at pose `p`. -/
def troupe : Troupe where
  primary := true
  C := Chamber
  any := 0
  cast c x := clr (c, x.side)
  players := active true
  lo := le_rfl
  hi := fun _ => present_of_active
  inj hx hy h := by
    obtain ⟨g, k⟩ := Prod.mk.inj (PoseTheory.clr_injective h)
    exact ⟨g, by rw [of_side hx, k, ← of_side hy]⟩
  zero c _ hx := by
    constructor
    · intro h; exact (PoseTheory.clr_ne_zero _ h).elim
    · rintro rfl; exact (sat_inactive _ hx).elim
  R := Pose.R
  noise := α.isSome
  angle i j :=
    let p := α.getD 0
    (poseBowl p i).root (poseBowl p j)

private theorem cast (i : Side) :
    (troupe α).cast i.1 (.main i.2) = clr i := by rcases i with ⟨_, _|_⟩ <;> rfl

theorem play (k) : (troupe α).Play k ↔ k ∈ Set.range clr := by
  constructor
  · rintro ⟨c, x, _, rfl⟩; exact ⟨(c, x.side), rfl⟩
  · rintro ⟨i, rfl⟩
    rw [← cast α]
    exact Troupe.play_cast _ _ (main_active ..)

theorem plays (i) : (troupe α).Play (clr i) := (play ..).mpr ⟨_, rfl⟩

theorem room (i) : (troupe α).room (clr i) = i.1 := by
  rw [← cast α]
  exact Troupe.room_cast _ _ (main_active ..)

theorem role (i) : (troupe α).role (clr i) = .main i.2 := by
  rw [← cast α]
  exact Troupe.role_cast _ _ (main_active ..)

theorem line (i) : (troupe α).line (clr i) = i := by
  rw [Troupe.line, room, role]
  rcases i with ⟨_, _|_⟩ <;> rfl

theorem all_rows {P : Clr → Prop} (h : ∀ i, P (clr i)) :
    ∀ {k}, (troupe α).Play k → P k := by
  intro k hk
  obtain ⟨i, rfl⟩ := (play ..).mp hk
  exact h i

theorem sum_live {X : Type*} [AddCommMonoid X] (f : Clr → X) :
    ∑ k ∈ (troupe α).live, f k = ∑ i, f (clr i) := by
  symm
  refine Finset.sum_bij (fun i _ => clr i)
    (fun i _ => (Troupe.mem_live ..).mpr ⟨plays α _, PoseTheory.clr_ne_zero _⟩)
    (fun _ _ _ _ h => PoseTheory.clr_injective h) ?_ (fun _ _ => rfl)
  intro k hk
  obtain ⟨i, rfl⟩ := (play ..).mp ((Troupe.mem_live ..).mp hk).play
  exact ⟨_, Finset.mem_univ _, rfl⟩

/-- Size of a good diagonal entry. The minority has a logarithmically
large diagonal. -/
def tempo (i : Side) : K := if i.2 then K.logSize else 1

def ClearBeat (d : Side → K) : Prop := ∀ i, d i ≐ₖ tempo i

variable (p : Pose) (d : Side → K)

/-- Parameters of the principal system. `d` is the effective speed
in the critical longitude linearization (unused in preliminary solves). -/
def camp : Camp (troupe α) where
  pair := posePairing
  m i _ := p.energy ((troupe α).line i) / 2
  share := p.energy
  key := key p
  eps := K.logSize⁻¹
  star i := d ((troupe α).line i)
  rest _ _ := 0
  bonus _ := 0

theorem m (i ψ) : (camp α p d).m (clr i) ψ = p.energy i / 2 := by
  simp [camp, line]

theorem freq (i ψ) : (camp α p d).f (clr i) ψ = Pose.f i := by
  rw [Camp.f, room, role]
  rcases i with ⟨c, _|_⟩ <;> simp [camp, posePairing, Species.main, Pairing.doublet,
    major, minor]

theorem scale (i : Side) : (troupe α).scale i = if i.2 then K.logSize⁻¹ else 1 := by
  simp [troupe, Troupe.scale]

set_option backward.isDefEq.respectTransparency.types false in
theorem gap (k) : (camp α p d).gap k = tempo ((troupe α).line k) := by
  rw [Camp.gap, Troupe.pit, scale]
  simp only [Troupe.opp, camp, tempo]
  split <;> split <;> simp_all [K.logSize_pos.ne']

variable [IntegrationTheory]
variable [GenericTheory]

theorem M (k) : (camp α p d).M k = p.energy ((troupe α).line k) / 2 :=
  circleZ_const _

theorem total : (camp α p d).total = K.real p₀ := by
  rw [Camp.total, sum_live, ← PoseTheory.ears_total p, ears, PoseTheory.sum_color]
  apply Finset.sum_congr rfl
  intro i _
  rw [M, line]; ring

variable {α p d} [Selection] [Limit] [Theory]

set_option backward.isDefEq.respectTransparency.types false in
theorem standard (α) (hp : p.Valid) (hd : ClearBeat d) : (camp α p d).Standard where
  allowed i := allowed_pose _ i
  radius _ := rfl
  share_pos i := PoseTheory.energy_pos hp i
  share i := by rw [scale]; exact (portion hp i).mono (by kgrow [])
  match_m := by
    intro k hk ψ
    change _ = _ * (posePairing _).m _ _
    rw [posePairing, Pairing.doublet]
    simp only [ite_eq_left (show (troupe α).role k ∈ active true from hk.role), mul_one]
    rfl
  eps := by simp only [camp]; kgrow []
  eps_ne := inv_ne_zero K.logSize_pos.ne'
  mass := by
    intro k _
    rw [M, Troupe.mat, scale]
    kgrow [portion hp ((troupe α).line k)]
  mass_pos := by intro k _; rw [M]; exact half_pos (PoseTheory.energy_pos hp _)
  m_dev _ _ := by rw [M]; simp only [camp, sub_self]; exact .zero
  f_dev _ _ := by
    simp only [Camp.F, Camp.f, camp, posePairing, Pairing.doublet, circleZ_const, sub_self]
    exact .zero
  m_slow _ := .const _
  total := by rw [total]; exact (firm (.real _) (show 0 < p₀ by price []).ne').mono (by kgrow [])
  star _ := by rw [gap]; exact (hd _).mono (by kgrow [])
  bonus _ := .zero
  key _ _ := (key_bound hp ..).up
  rest _ _ := .zero
  eps_low := .rfl
  rest_slow _ := .const _
  static _ _ _ _ := rfl

theorem flag_room (p : Pose) (i j) :
    |p.can.flag (clr i)| = |p.can.flag (clr j)| ↔ i.1 = j.1 := by
  rw [PoseTheory.flag, PoseTheory.flag, Nat.cast_inj, ← Fin.ext_iff,
    PoseTheory.clr_injective.eq_iff]
  simp [major]

theorem flag_line (p : Pose) (i j) :
    p.can.flag (clr i) = p.can.flag (clr j) ↔ i = j := by
  refine ⟨fun e => ?_, by rintro rfl; rfl⟩
  obtain ⟨x, a⟩ := i
  obtain ⟨y, b⟩ := j
  obtain rfl : x = y := (flag_room ..).mp (congrArg abs e)
  cases a <;> cases b <;>
    simp [Pose.can, PoseTheory.color_clr, PoseTheory.clr_ne_zero] at e ⊢

variable [UniformPair] [Glue]

theorem state (std : (camp α p d).Standard) (i ψ) :
    (camp α p d).u (clr i) ψ = UniformPair.u i := by
  rw [std.static_u rfl (plays ..), Camp.u, room, role]
  rcases i with ⟨c, _|_⟩
  · exact (Glue.major c).symm
  · exact (Glue.minor c).symm

/-- Agreement for static phase offsets. -/
def Docked (α : Option Pose) (p : Pose) : Prop :=
  (troupe α).noise = true → α = some p

theorem all_pairs {P : Clr → Clr → Prop} (h : ∀ i j, P (clr i) (clr j)) :
    ∀ {k l}, (troupe α).Play k → (troupe α).Play l → P k l := by
  intro k l hk hl
  obtain ⟨i, rfl⟩ := (play ..).mp hk
  obtain ⟨j, rfl⟩ := (play ..).mp hl
  exact h i j

variable [SpineTheory]

theorem layout (hp : p.Valid) (hd : ClearBeat d) (ha : Docked α p) (V ν) :
    (camp α p d).Layout (spine p V ν) := by
  have b := SpineTheory.aligned hp V ν
  have std := standard α hp hd
  refine ⟨std, fun i => (PoseTheory.active p i).trans (play ..).symm, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine (PoseTheory.pin p i).trans (exists_congr fun c => eq_comm)
  · apply all_pairs
    intro i j; rw [room, room]; exact flag_room p i j
  · apply all_pairs
    intro i j; rw [line, line]; exact flag_line p i j
  · apply all_pairs
    intro i j; rw [line, line]; rintro rfl; rfl
  · apply all_rows
    intro i
    rw [room, Troupe.σ_role, role]
    simp only [spine, PoseTheory.color_clr]
    rcases i with ⟨c, _|_⟩
    · exact (one_mul _).symm
    · exact (neg_one_mul _).symm
  · apply all_rows
    intro i
    rw [role]
    rcases i with ⟨c, _|_⟩ <;> rfl
  · apply all_rows
    intro i j; funext ψ; rw [m, b.m]
  · apply all_rows
    intro i j; funext ψ; rw [freq, b.f]
  · apply all_rows
    intro i j; funext ψ; rw [state std, b.u]
  · apply all_pairs
    intro i j
    simp only [Camp.front, b.bowl, line]
    exact opp p i j
  · apply all_pairs
    intro i j
    simp only [Camp.front, b.bowl, line]
    rfl
  · apply all_pairs
    intro i j h _
    simp only [Camp.front, b.bowl, line]
    rw [ha h]; rfl

end

/-!
## Primary rates

Explicit formula for
the leading detuning, by the occupancy equation.
-/

open ZoomCalc

open Pack

open WGeo Hart Principal
open WGeo.Pose hiding haze

variable [Request] [Design] [Book] [Block] [Loom] [PoseTheory]

variable [Selection] [Limit] [Theory]

def ticket (i : Side) :=
  (posePairing i.1).cost true (Theory.branch true (posePairing i.1)) (.main i.2) 0

def shift (p : Pose) (i) := ∑ j, p.energy j * key p i j

/-- Net primary speed at pose `p` with sky value `v` on the equator
(including the constant level shift). -/
def speed (p : Pose) (v : K) (i) :=
  v + shift p i - p.energy (flip i) * ticket i - primaryβ * Pose.beta i

variable (α : Option Pose) (p : Pose) (d : Side → K)

theorem fare (i) : (camp α p d).fare (clr i) = ticket i := by
  rw [Camp.fare, room, role]
  rfl

def pole := KS2.longitude 0 0

variable [UniformPair]

theorem rate (V ν i) :
    (camp α p d).rate (spine p V ν) (clr i) = speed p (V pole) i := by
  rw [Camp.rate, fare, Camp.hop, sum_live]
  simp only [line, m]
  have half (x : K) : 2 * (x/2) = x := by ring
  simp [half, camp, Troupe.opp, Menu.rimLight, spine, PoseTheory.color_clr, axisZ,
    speed, pole, shift, flip]
  ring!
variable [IntegrationTheory] [GenericTheory] [Glue] [SpineTheory] [SealTheory]

variable {α p d} {V : KS2 → K}

theorem tempo_clear : ClearBeat tempo := fun _ => .rfl

theorem docked_none : Docked none p := by simp [Docked, troupe]

theorem nu_clr (hp : p.Valid) (V i) :
    primaryNu p V (clr i) = Pose.f i * speed p (V pole) i := by
  change (spine p V 0).base.f _ _ _ * _ = _
  rw [(SpineTheory.aligned hp V 0).f,
    SealTheory.rate (layout hp tempo_clear docked_none V 0) rfl rfl (plays ..), rate]

theorem nu_dark (p V) {k} (hk : k ∉ Set.range clr) : primaryNu p V k = 0 := by
  change color Pose.f k * _ = 0
  rw [PoseTheory.color_off _ _ hk, zero_mul]

theorem ticket_bound (hp : p.Valid) (i) : ticket i ≲ₖ[haze] 1 := by
  rw [← fare none p tempo i]
  exact SealTheory.fare (standard _ hp tempo_clear) (plays ..)

theorem tempo_range (i) : 1 ≲ₖ tempo i ∧ tempo i ≲ₖ K.logSize := by
  unfold tempo; split <;> kgrow []

theorem energy_bound (hp : p.Valid) (i) : p.energy i ≲ₖ 1 := by
  have t := portion hp i
  split at t <;> kgrow [t]

theorem shift_bound (hp : p.Valid) (i) : shift p i ≲ₖ tempo i := by
  apply KBound.sum
  intro j _
  by_cases e : j = flip i
  · subst j
    rcases i with ⟨i, _|_⟩
    · change p.energy (minor i) * key p (major i) (minor i) ≲ₖ 1
      kgrow [energy_minor hp i, key_bound hp (major i) (minor i)]
    · change p.energy (major i) * key p (minor i) (major i) ≲ₖ K.logSize
      kgrow [energy_bound hp (major i), key_bound hp (minor i) (major i)]
  · kgrow [energy_bound hp j, tame (key_shadow hp e), tempo_range i]

theorem spin (i) : primaryβ * beta i ≺ₖ[haze] 1 := by
  unfold primaryβ
  kgrow [tame (radius_shadow i)]

theorem speed_price (hp : p.Valid) (hv : RawSky V) (i) :
    Price 0 (speed p (V pole) i) := by
  unfold speed
  kgrow [hv.price pole, spin i, shift_bound hp i, tempo_range i,
    energy_bound hp (flip i), ticket_bound hp i]
variable [ArcTheory] [ElemTheory] [KGeom] [KSphCalc]

theorem sturdy_primary (hp : p.Valid) (hv : RawSky V) :
    (primarySeat p V).Sturdy Meter.preset := by
  refine sturdy hp hv (fun k => ?_) (fun k g => nu_dark _ _ ?_)
  · by_cases e : k ∈ Set.range clr
    · obtain ⟨i, rfl⟩ := e
      rw [nu_clr hp]
      kgrow [speed_price hp hv i, PoseTheory.f_price i]
    · rw [nu_dark _ _ e]; exact .zero
  · exact fun e => (PoseTheory.active ..).mpr e g

theorem certify (hp : p.Valid) (hv : RawSky V) (hd : ClearBeat d) (ha : Docked α p)
    (hs : (troupe α).noise = true → d = speed p (V pole))
    (hr : (troupe α).noise = true → ∃ g, (camp α p d).RegularStatic g) :
    (camp α p d).Seal (primarySeat p V) where
  toLayout := layout hp hd ha V _
  primary := rfl
  sturdy := sturdy_primary hp hv
  eps := rfl
  static := hr
  nu := by
    apply all_rows; intro i
    rw [freq, primarySeat, rate]
    exact nu_clr hp V i
  speed := by
    apply all_rows; intro i h
    rw [hs h, primarySeat, rate]
    simp [Camp.h, camp, line]

abbrev base (p) := camp none p tempo

theorem base_seal (hp : p.Valid) (hv : RawSky V) :
    (base p).Seal (primarySeat p V) :=
  certify hp hv tempo_clear docked_none (by simp [troupe]) (by simp [troupe])

/-! ## Dependence of the pose solve -/

section

variable {X A : Type} [Reps X A] {U : Set X} {q : X → Pose} {v : X → KS2 → K}

theorem seat_joint (h : ∀ x ∈ U, (q x).Valid ∧ RawSky (v x)) (l : LiftsOn q U)
    (k : LiftsOn (fun x : X × KS2 => v x.1 x.2) {x | x.1 ∈ U}) :
    Seat.Joint (fun x => primarySeat (q x) (v x)) U := by
  refine SpineTheory.joint (fun x hx => (h x hx).2) l k ?_
  refine .pi fun j => ?_
  by_cases e : j ∈ Set.range clr
  · obtain ⟨i, rfl⟩ := e
    suffices t : LiftsOn (fun x => speed (q x) (v x pole) i) U from
      ((LiftsOn.const _).mul t).congr (fun x hx => (nu_clr (h x hx).1 _ i).symm)
    have s : LiftsOn (fun x => shift (q x) i) U :=
      .sum fun j _ => (lift_energy l j).mul (lift_key l (fun x hx => (h x hx).1) i j)
    have b : LiftsOn (fun x => v x pole) U :=
      k.comp (.pair .id (.const _)) (fun _ h => h)
    exact ((b.add s).sub ((lift_energy l _).mul (.const _))).sub (.const _)
  · simp only [nu_dark _ _ e]
    exact .const _

theorem camp_joint (α) (hd : ClearBeat d) (h : ∀ x, (q x).Valid) (l : Lifts q) :
    Camp.Joint (fun x => camp α (q x) d) where
  std x := standard _ (h x) hd
  pair _ := {
    radius := .const _
    freq := fun _ _ => .const _
    mass := fun _ _ => .const _
  }
  m _ := (LiftsOn.id.fst.post (lift_energy l _)).div (.const _) (fun _ _ => two_ne_zero)
  share := lift_energy l
  key := lift_key l (fun _ _ => h _)
  star _ := .const _
  bonus _ := .const _
  rest _ := .const _

end

section
variable {q : K → Pose} {v : K → KS2 → K}

theorem seat_arc (h : ∀ t ∈ delta, (q t).Valid ∧ RawSky (v t)) (l : Arc q) (k : Arc v) :
    Arc (fun t => primarySeat (q t) (v t)) := by
  refine SpineTheory.arc (fun t ht => (h t ht).2) l k ?_
  intro j
  by_cases e : j ∈ Set.range clr
  · obtain ⟨i, rfl⟩ := e
    suffices g : Arc (fun t => speed (q t) (v t pole) i) from
      ((Arc.const _).mul g).congr (fun t ht => (nu_clr (h t ht).1 _ i).symm)
    have s : Arc (fun t => shift (q t) i) :=
      .sum fun j _ => (arc_energy l j).mul (arc_key l (fun t ht => (h t ht).1) i j)
    exact (((k.apply _).add s).sub ((arc_energy l _).mul (.const _))).sub (.const _)
  · simp only [nu_dark _ _ e]
    exact .const _

open Meter

theorem glide (h : ∀ t ∈ delta, (q t).Valid) (l : Arc q)
    (w : ∀ t ∈ delta, Price 0.0001 (q t - q 0)) : Camp.Glide (fun t => base (q t)) where
  fixed _ _ := ⟨rfl, rfl, rfl, rfl⟩
  share := arc_energy l
  key := arc_key l h
  bound t ht :=
    let b := (w t ht).mono (show preset.H ≤ _ by simp [H, a, preset]; price [])
    ⟨price_energy b, price_key (h t ht) (h 0 zero_mem_delta) b⟩

end

/-- Stationary solution theory at posed primary, sufficient on the
rest sector. -/
theorem primarySeedProvider : PrimarySeed where
  head hp hv := SealTheory.head (base_seal hp hv)
  joint h l k := SealTheory.joint
    (fun x hx => base_seal (h x hx).1 (h x hx).2) (seat_joint h l k)
    (fun g => camp_joint _ tempo_clear (fun _ => (h _ (g.maps _)).1)
      (l.comp g.lifts (fun _ _ => g.maps _))) (by simp [troupe])
  arc h l k w :=
    let valid := fun t ht => (h t ht).1
    SealTheory.arc
      (fun t ht => base_seal (h t ht).1 (h t ht).2)
      (fun t ht => marks (valid t ht) (valid _ zero_mem_delta) _ _ _ _)
      (seat_arc h l k)
      (fun t ht => pace ((w t ht).1.mono (by simp [Meter.a, Meter.preset]; price [])) _ _ _ _)
      (glide valid l (fun t ht => (w t ht).1))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Fjord.primarySeedProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Fjord
