module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave

/-!
# Measuring a station

ADS demit, glider modes. We need the pairing of the metric glider with a
density in physical pocket coordinates. A section change of variables
reduces this to the Penrose pairing, with the constant for axialMass and
metric dimensions.

To justify the change of variables in the zoom field we integrate
a curl. All that is needed geometrically is control of exits at two
radial depths, periodicity, and the Jacobian sign in a thin core.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J

namespace Glider.Measure
open Set
omit [Request] [Design] [Forecast]

local notation "τ" => 2 * K.pi
variable {w : ℝ}

/-- Primitive in the first variable. -/
def primitive (a : K) (g : K × K → KC) (p : K × K) :=
  ∫ᶻ x in a..p.1, g (x, p.2)

variable [IntegrationTheory] {a : K} {g : K × K → KC}

lemma primitive_regular (a) (h : Adapted w univ g) :
    Adapted w univ (primitive a g) where
  lifts := liftsOn_boxZ (.const _) (.fst .id)
    ((LiftsOn.id.snd.pair LiftsOn.id.fst.snd).post h.lifts)
  hol p _ _ hq hqp := by
    refine arc_boxZ (.const _) hq.fst (fun _ _ => (.post (.pair .id (.const _)) h.lifts))
      (fun x hx => ?_)
    have hm : Price 0 x := Price.one.of_le (unitZ_set_k ▸ hx).1 (unitZ_set_k ▸ hx).2
    have box (b) : Cart.boxMap a b x = a + (b - a) * x := rfl
    simp only [box]
    refine h.hol (a + (p.1 - a) * x, p.2) trivial
      (((Arc.const _).add ((hq.fst.sub (.const _)).mul (.const _))).pair hq.snd)
      (fun t ht => ?_)
    have z := mem_disc.mp (hqp ht)
    refine mem_disc.mpr (.pair ?_ z.snd)
    dsimp only
    rw [add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right]
    simpa using z.fst.mul_price hm

lemma primitive_deriv (h : Lifts g) (p) :
    difZ (primitive a g) p (1, 0) = g p := by
  have t := hasDifZ_primitive (a := a) (b := p.1)
    ((LiftsOn.id.pair (.const p.2)).post h) (subset_univ _) .univ
  refine Eq.trans ?_ t.difZ
  refine difZ_congr_line (.of_forall fun x => ?_)
  simp [primitive]

variable [ArcTheory]

omit [IntegrationTheory] in
lemma expand {F : K × K → KC} {p} (h : HolAt F p) (x y : K) :
    difZ F p (x, y) = x • difZ F p (1, 0) + y • difZ F p (0, 1) := by
  rw [← h.difZ_dir_smul, ← h.difZ_dir_smul, ← h.difZ_dir_add]
  congr 1
  simp

def flux (S : K4 → K) (Q : K4 → KC) (v : K4) (u : K4) : KC :=
  difZ S u v • Q u

omit [IntegrationTheory] in
lemma curl {X S : K4 → K} {u} (x : HolAt X u) (s : HolAt S u)
    {F : K × K → KC} (h : HolAt F (X u, S u)) (v w) :
    let T := flux S (fun z => F (X z, S z))
    difZ (T w) u v - difZ (T v) u w =
      (difZ X u v * difZ S u w - difZ X u w * difZ S u v) • difZ F (X u, S u) (1, 0) := by
  let p z := (X z, S z)
  have h' : HolAt F (p u) := h
  have q := h'.comp (x.pair s)
  dsimp only
  unfold flux
  rw [(s.holAt_difZ_const w).difZ_smul q, (s.holAt_difZ_const v).difZ_smul q,
    h'.difZ_comp (x.pair s), h'.difZ_comp (x.pair s), x.difZ_pair s, x.difZ_pair s,
    expand h _ (difZ S u v), expand h _ (difZ S u w), s.difZ_comm v w]
  module

local notation "ex" => Pi.single (2 : Fin 4) (1 : K)
local notation "ey" => Pi.single (3 : Fin 4) (1 : K)

section
variable [TransferTheory] [FilterTheory] [GenericAPI.FubiniTheory]

lemma green {U} (wide : WideZ U) {F G : K4 → KC} (xf : Adapted w U F) (yg : Adapted w U G)
    {l r d} (mem : ∀ x ∈ uIcc l r, ∀ y, section4 x y ∈ U)
    (e : ∀ x ∈ uIcc l r, G (section4 x d) = G (section4 x 0)) (right : ∀ y, F (section4 r y) = 0) :
    (∫ᶻ y in (0 : K)..d, ∫ᶻ x in l..r,
      difZ G (section4 x y) ey - difZ F (section4 x y) ex)
      = ∫ᶻ y in (0 : K)..d, F (section4 l y) := by
  have dx := (xf.difZ_along (.const ex) wide).lifts
  have dy := (yg.difZ_along (.const ey) wide).lifts
  have a (y) :
      (∫ᶻ x in l..r, difZ F (section4 x y) ex) = - F (section4 l y) := by
    rw [integralZ_eq_sub (f := fun x => F (section4 x y)), right, zero_sub]
    · exact xf.lifts.comp (liftsOn_section .id (.const _)) (fun x t => mem x t y)
    · exact dx.comp (liftsOn_section .id (.const _)) (fun x t => mem x t y)
    intro x t
    refine ((xf.atZ (mem x (uIoo_subset_uIcc_self t) y)).hasDifZ ex).congr_line
      (.of_forall fun v => congrArg F ?_)
    ext i; fin_cases i <;> simp [section4]
  have b : (∫ᶻ y in (0:K)..d, ∫ᶻ x in l..r, difZ G (section4 x y) ey) = 0 := by
    rw [integralZ_swap_finite (f := fun y x => difZ G (section4 x y) ey)]
    · refine Eq.trans (integralZ_congr (g := fun _ => 0) (fun x t => ?_)) ?_
      · rw [boxZ_set_k] at t
        dsimp only
        rw [integralZ_eq_sub (f := fun y => G (section4 x y)), e x t, sub_self]
        · exact yg.lifts.comp (liftsOn_section (.const _) .id) (fun y _ => mem x t y)
        · exact dy.comp (liftsOn_section (.const _) .id) (fun y _ => mem x t y)
        intro y _
        refine ((yg.atZ (mem x t y)).hasDifZ ey).congr_line
          (.of_forall fun v => congrArg G ?_)
        ext i; fin_cases i <;> simp [section4]
      · rw [integralZ_zero]
    · rw [boxZ_set_k l]
      exact dy.comp (liftsOn_section (.snd .id) (.fst .id)) (fun _ t => mem _ t.2 _)
  simp only [integralZ_sub, a, integralZ_neg, b, zero_sub, neg_neg]

end

/-- One-dimensional oriented substitution. -/
lemma oriented {f : K × K → KC} (hf : Adapted w univ f) {s v : K → K} (l : Lifts s)
    (d : ∀ y, HasDifZ s y 1 (v y))
    {g : K → KC} (lg : Lifts g) (e : ∀ y, g y = v y • f (s y, 0)) (a b : K) :
    (∫ᶻ y in a..b, g y) = ∫ᶻ t in s a..s b, f (t, 0) := by
  have p := primitive_regular (s a) hf
  rw [integralZ_eq_sub (f := fun y => primitive (s a) f (s y, 0))]
  · unfold primitive
    dsimp only
    have h := boxZ_add_k (a := s a) (b := s a) (c := s b)
      ((LiftsOn.id.pair (.const 0)).post hf.lifts)
    rw [add_eq_right] at h
    rw [h, sub_zero]
  · exact ((l.restrict _).pair (.const 0)).post p.lifts
  · exact lg.restrict _
  intro y _
  refine (((d y).pair (.const 0)).comp (g := primitive (s a) f) (p.atZ trivial)).congr_value ?_
  rw [expand (p.atZ trivial), primitive_deriv hf.lifts, zero_smul, add_zero, e]

variable {f : K4 → KC}

/-- A profile enclosed strictly between the two radial exits of a chart. -/
structure Between (f : K4 → KC) (d : K) : Prop extends Profile 0 f where
  gap : 0 ≤ d
  inside (u) : f u ≠ 0 → |u 2| < d

namespace Between

def peel (f : K4 → KC) (p : K × K) := f (section4 p.1 p.2)

def ramp (f : K4 → KC) (d : K) := primitive (-d) (peel f)

variable {d : K} (h : Between f d)

include h
omit [IntegrationTheory] in
lemma peel_reg : ∃ w, 0 ≤ w ∧ Adapted w univ (peel f) := by
  obtain ⟨s, hs⟩ := h.reg
  have a : Adapted s univ f := ⟨hs.lifts, fun u _ => hs.hol u⟩
  have t : ShiftRate 0 univ (fun p : K × K => section4 p.1 p.2) := by
    refine .pi fun i => ?_
    fin_cases i
    · exact .const _
    · exact .const _
    · exact (ShiftRate.id le_rfl).fst
    · exact (ShiftRate.id le_rfl).snd
  exact ⟨_, add_nonneg le_rfl (le_max_left 0 s),
    (a.mono (le_max_right 0 s)).comp_shift t (mapsTo_univ ..) (le_max_left ..)⟩

omit [IntegrationTheory] [ArcTheory] in
lemma ramp_period (x t) : ramp f d (x, t + τ) = ramp f d (x, t) := by
  refine integralZ_congr fun r _ => ?_
  show f (section4 r (t + τ)) = _
  rw [show section4 r (t + τ) = section4 r t + shift4 0 0 1 by
    ext i; fin_cases i <;> simp [section4, shift4]]
  exact h.flo.still _ _ _ _ .one

omit [IntegrationTheory] [ArcTheory] in
lemma bottom {x} (e : x ≤ -d) (t) : ramp f d (x, t) = 0 := by
  refine Eq.trans (integralZ_congr (g := fun _ => 0) (fun r hr => ?_)) (by rw [integralZ_zero])
  show f (section4 r t) = 0
  rw [boxZ_set_k, uIcc_of_ge e] at hr
  by_contra n
  exact (abs_lt.mp (h.inside _ n)).1.not_ge hr.2

omit [ArcTheory] in
lemma top {x} (e : d ≤ x) (t) : ramp f d (x, t) = nint f t := by
  have s : -d ≤ x := le_trans ((neg_nonpos.mpr h.gap).trans h.gap) e
  refine (volumeZ_eq_boxZ ((liftsOn_section .id (.const t)).post h.reg.lifts)
    (a := -d) (b := x) (fun _ => s) (fun r n => ?_)).symm
  rw [boxZ_set_k, uIcc_of_le s]
  have z := abs_lt.mp (h.inside _ n)
  exact ⟨z.1.le, z.2.le.trans e⟩

lemma full : ∃ w, Adapted w univ (fun p : K × K => nint f p.1) := by
  obtain ⟨_, n, a⟩ := h.peel_reg
  have r := (primitive_regular (-d) a).comp_shift
    ((ShiftRate.const d).pair ((ShiftRate.id (w := 0) (U := (univ : Set (K × K))) le_rfl).fst))
    (mapsTo_univ ..) n
  rw [show (fun p : K × K => nint f p.1) = (fun p => ramp f d (d, p.1)) from
    funext fun _ => (h.top le_rfl _).symm]
  exact ⟨_, r⟩

lemma paid (s) : (∫ᶻ y in s..(s + τ), nint f y) = τ • pave f := by
  obtain ⟨_, a⟩ := h.full
  have l : Lifts (nint f) := (LiftsOn.id.pair (.const 0)).post a.lifts
  rw [boxZ_eq_unitZ (l.restrict _), Cart.content_k, add_sub_cancel_left]
  have t := unitZ_translate (s / τ) h.flo.still.nint_periodic
    (((LiftsOn.const _).mul .id).post l)
  refine congrArg _ (Eq.trans (integralZ_congr (fun y _ => congrArg (nint f) ?_)) t)
  show s + ((s + τ) - s) * y = τ * (y + s / τ)
  rw [add_sub_cancel_left, mul_add, mul_div_cancel₀ _ (mul_pos zero_lt_two K.pi_pos).ne',
    add_comm]

local notation "Jac" => T.Glide.jac

variable [TransferTheory] [FilterTheory] [GenericAPI.FubiniTheory]

lemma cylinder {l r b : K} {U} (wide : WideZ U) {q : K4 → K4} (eq : ShiftRate w U q)
    (mem : ∀ x ∈ uIcc l r, ∀ y, section4 x y ∈ U)
    (deck : ∀ x ∈ uIcc l r,
      let u := section4 x 0
      let v := section4 x b
      q v 2 = q u 2 ∧ q v 3 = q u 3 + τ ∧ Jac q v = Jac q u)
    (left : ∀ y, d ≤ q (section4 l y) 2) (right : ∀ y, q (section4 r y) 2 ≤ -d) :
    (∫ᶻ y in (0:K)..b, ∫ᶻ x in l..r,
      -Planted.foot (Jac q (section4 x y)) • f (q (section4 x y))) = τ • pave f := by
  obtain ⟨p, n, a⟩ := h.peel_reg
  let X u := q u 2
  let S u := q u 3
  have sx : ShiftRate w U X := eq.apply 2
  have ss : ShiftRate w U S := eq.apply 3
  have rmp : Adapted p univ (ramp f d) := primitive_regular _ a
  let F := flux S (fun u => ramp f d (X u, S u))
  have reg v : Adapted (w+p) U (F v) :=
    ((ss.toAdapted.difZ_along (.const v) wide).mono (le_add_of_nonneg_right n)).smul
      (rmp.comp_shift (sx.pair ss) (mapsTo_univ ..) n)
  have seam x (m : x ∈ uIcc l r) : F ex (section4 x b) = F ex (section4 x 0) := by
    change Jac q _ 3 2 • ramp f d (q (section4 x b) 2, q (section4 x b) 3) = _
    obtain ⟨g, t, j⟩ := deck x m
    rw [j, g, t, h.ramp_period]
    rfl
  have edge y : F ey (section4 r y) = 0 := by
    unfold F flux
    dsimp only [X]
    rw [h.bottom (right y), smul_zero]
  refine Eq.trans ?_ ((green wide (reg _) (reg _) mem seam edge).trans ?_)
  · refine integralZ_congr fun y _ => integralZ_congr fun x t => ?_
    have m := mem _ (boxZ_set_k _ _ ▸ t) y
    have z := curl (sx.atZ m) (ss.atZ m) (rmp.atZ trivial) ex ey
    dsimp only [ramp] at z
    rw [primitive_deriv a.lifts] at z
    unfold peel at z
    rw [h.flo.still.section_eq (q (section4 x y))] at z
    simpa only [neg_smul, neg_sub] using! congrArg Neg.neg z.symm
  · obtain ⟨_, e⟩ := h.full
    have m := mem l left_mem_uIcc
    have st := ss.lifts.comp (liftsOn_section (.const l) (.id (U := univ))) (fun y _ => m y)
    have der y : HasDifZ (fun y => S (section4 l y)) y 1 (difZ S (section4 l y) ey) := by
      refine ((ss.atZ (m y)).hasDifZ ey).congr_line (.of_forall fun v => congrArg S ?_)
      ext i; fin_cases i <;> simp [section4]
    refine (oriented e st der
      ((reg ey).lifts.comp (liftsOn_section (.const l) .id) (fun y _ => m y))
      (fun y => congrArg _ (h.top (left y) _)) _ _).trans ?_
    show (∫ᶻ t in (q (section4 l 0) 3)..(q (section4 l b) 3), nint f t) = _
    rw [(deck l left_mem_uIcc).2.1, h.paid]

end Between
end Glider.Measure

/-- Length of the chosen angular deck. -/
def Chance.circuit (c : Chance) := c.b.a * (2 * K.pi)

/-- Axial normalization factor. -/
def Kiosk.axialMass (k : Kiosk) (i : k.Stop) :=
  k.size2 * |k.headT i * k.headZ i|

/-- Normalization of pairing (dividing by circuit length). -/
def Kiosk.mass (k : Kiosk) (i : k.Stop) := k.axialMass i / k.c.b.a

def Kiosk.edge (k : Kiosk) (i : k.Stop) (t : K) :=
  k.xSlot i + t * (k.c.b.a * k.c.penScale)

namespace Glider.Planted
open scoped XPay

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

open Set
local notation "save" => -(ω * 0.105)
local notation "w" => -(ω * 0.05)
local notation "cut" => -(ω * 0.01)
local notation "lo" => k.edge i (-mon w)
local notation "hi" => k.edge i (mon w)

include h

lemma edge_across (t) : k.across i (k.edge i t) = t := by
  rw [Kiosk.across, edge, add_sub_cancel_left, mul_div_cancel_right₀ _ h.half_scale.ne_zero]

lemma span : 0 < k.c.b.a * α := mul_pos h.regular.a.pos (mon_pos _)

lemma edge_le : lo ≤ hi := add_le_add (le_refl _)
  (mul_le_mul_of_nonneg_right ((neg_nonpos.mpr (mon_pos _).le).trans (mon_pos _).le) h.span.le)

lemma edge_iff (x) : x ∈ uIcc lo hi ↔ |k.across i x| ≤ mon w := by
  rw [uIcc_of_le (h.edge_le i), abs_le, Kiosk.across, le_div_iff₀ h.span, div_le_iff₀ h.span,
    le_sub_iff_add_le', sub_le_iff_le_add']
  rfl

omit h [Request] [Design] [Forecast] in
lemma smaller {x y : K} {p} (m : High p x) (n : ExactPrice p y) (t : 0 < y) : |x| < y :=
  (m.abs_lt n.low).trans_eq (abs_of_pos t)

lemma edge_wide {x} (m : x ∈ uIcc lo hi) : Price save (k.across i x) :=
  ((Price.mon w).of_abs_le (((h.edge_iff i _).mp m).trans (le_abs_self _))).mono
    (by xpay budget [])

lemma core_boxes {x} (n : Price 0 (k.across i x)) : x ∈ uIcc lo hi ∧ |x| ≤ 1 := by
  have m := (h.edge_iff i x).mpr
    (smaller (n.high (by xpay budget [])) (.mon w) (mon_pos _)).le
  exact ⟨m, (smaller ((h.across_near i (h.edge_wide i m)).high (by xpay budget [])) .one
    zero_lt_one).le⟩

lemma mass_pos : Pos (8 * ω) (k.mass i) := by
  have t := h.drift i
  have a : Pos ω α :=
    ⟨mon_pos _, (Price.mon _).mono (by xpay budget []),
      ((ExactPrice.mon _).inv.price.mono (by xpay budget []))⟩
  have b : Pos γ |(k.slope i).ct| :=
    ⟨abs_pos.mpr t.ct_ne, t.ct_price.abs, by rw [← abs_inv]; exact t.ct_inv_price.abs⟩
  have c : Pos γ |(k.slope i).cu| :=
    ⟨abs_pos.mpr t.cu_ne, t.cu_price.abs, by rw [← abs_inv]; exact t.cu_inv_price.abs⟩
  unfold mass axialMass headT headZ
  simp only [sq, abs_mul, abs_div, abs_of_pos h.clockT.pos, abs_of_pos h.clockZ.pos]
  have v := pos_inv a
  rw [abs_of_pos v.pos]
  exact (pos_div (pos_mul h.size2_pos
    (pos_mul (pos_mul v (pos_div h.clockT b)) (pos_mul (pos_mul v v) (pos_div h.clockZ c))))
    h.regular.a).mono (by xpay budget [])

lemma lift_mass : Lifts k.mass := by
  unfold mass axialMass headT headZ
  refine .div ?_ (.const _) (fun _ _ => h.ann.ne_zero)
  exact .mul (.const _) (.abs (.mul
    (.mul (.const _) (.div (.const _) h.lift_ct (fun i _ => (h.drift i).ct_ne)))
    (.mul (.const _) (.div (.const _) h.lift_cu (fun i _ => (h.drift i).cu_ne)))))

local notation "Jac" => T.Glide.jac

variable [ArcTheory]

lemma see_shift : ShiftRate (2 * ω) k.zone (k.see i) := by
  have p : Price (-ω) α⁻¹ := (ExactPrice.mon _).inv.price.mono (by xpay budget [])
  refine .pi fun j => left (s := ω) (by xpay budget []) (c := dilWeight α⁻¹ j) ?_
    (((h.inward_reg i).apply j).mono (by xpay budget []))
  fin_cases j
  · exact p
  · exact ((ExactPrice.mon _).inv.price.pow 2).mono (by xpay budget [])
  · exact p
  · exact Price.one.mono (by xpay budget [])

lemma seam {u v} (m : u ∈ k.zone) (x : v 2 = u 2) (e : v 3 - u 3 = k.c.circuit) :
    k.see i v 2 = k.see i u 2 ∧ k.see i v 3 = k.see i u 3 + 2 * K.pi ∧
      Jac (k.see i) v = Jac (k.see i) u := by
  have q : (v 3 - u 3) / k.c.b.a = 2 * K.pi := by
    rw [e, Chance.circuit, mul_div_cancel_left₀ _ h.ann.ne_zero]
  have s : Same k u v := ⟨x, by
    rw [h.deckY, q, Turn, div_self (mul_pos zero_lt_two K.pi_pos).ne']; exact .one⟩
  obtain ⟨r,t⟩ := h.see_translate i m s
  rw [q] at t
  exact ⟨r, t, h.see_same i m s⟩

variable [PlaneTheory]

lemma exits (y : K) :
    mon cut ≤ k.see i (section4 lo y) 2 ∧ k.see i (section4 hi y) 2 ≤ -mon cut := by
  let z := (k.base i).ξ (y / k.c.b.a)
  have v {x} (m : x ∈ uIcc lo hi) :
      High w (k.see i (section4 x y) 2 + k.across i x * z) :=
    (h.see_expansion i (h.edge_wide i m)).high (by xpay budget [])
  have b : High w (mon cut) := (Price.mon _).high (by xpay budget [])
  have c : ExactPrice w (mon w * z) :=
    by
      have t : ExactPrice 0 z := ((h.bounds i).ξ_unit _).exactPrice
      simpa only [add_zero] using (ExactPrice.mon w).mul t
  have p : 0 < mon w * z := mul_pos (mon_pos _) ((h.base_valid i).ξ_pos _)
  constructor
  · have r := (abs_lt.mp (smaller (b.sub (v left_mem_uIcc)) c p)).2
    rw [h.edge_across] at r
    linarith only [r]
  · have r := (abs_lt.mp (smaller (b.add (v right_mem_uIcc)) c p)).2
    rw [h.edge_across] at r
    linarith only [r]

section
variable [TransferTheory] [FilterTheory] [GenericAPI.FubiniTheory] [IntegrationTheory]

lemma cylinder {f : K4 → KC} (e : Profile 0 f)
    (n : ∀ X, f X ≠ 0 → Price 0 (X 2)) :
    (∫ᶻ y in (0 : K)..k.c.circuit, ∫ᶻ x in lo..hi,
      -foot (Jac (k.see i) (section4 x y)) • f (k.see i (section4 x y))) =
      (2 * K.pi) • pave f := by
  have g : Measure.Between f (mon cut) :=
    ⟨e, (mon_pos _).le, fun u v =>
      smaller ((n u v).high (by xpay budget [])) (.mon cut) (mon_pos _)⟩
  have m x (a : x ∈ uIcc lo hi) y : section4 x y ∈ k.zone := h.zone_of i (h.edge_wide i a)
  exact g.cylinder h.wide_zone (h.see_shift i) m
    (fun x t => h.seam i (m x t _) rfl (sub_zero _))
    (fun y => (h.exits i y).1) (fun y => (h.exits i y).2)

end

section
open scoped ZoomCalc.ZMove
omit [Request] [Design] [Forecast] [ArcTheory] [PlaneTheory] h

lemma conj_eq_star {W : MF} (s : SymF W) : bar W = star W := by
  funext X; ext i j : 1
  change star (W X i j) = star (W X j i)
  rw [s.apply]

lemma contract_zero (a) : contract 0 a = 0 := by simp [contract]

lemma contract_phase (φ : K) (a b) :
    contract (star (KC.phase φ • a)) (KC.phase φ • b) = contract (star a) b := by
  rw [star_smul, contract_smul, contract_smul_right, star_phase, KC.phase_neg,
    inv_mul_cancel_left₀ (KC.phase_ne_zero _)]

lemma lift_star_pair : Lifts (fun z : KM × KM => contract (star z.1) z.2) := by
  change Lifts (fun z : KM × KM => ∑ i, ∑ j, (starRingEnd KC) (z.1 j i) * z.2 i j)
  zmove

end

variable {i} {l : Label} {W F : MF} {b : Cloth}
variable (p : Tight k l) (e : Band k 0 l W)
variable (lands : ∀ u : K4, k.c.Halo (k.xSlot i) (u 2) →
  k.singing i l b u = k.backDen i u (F (k.see i u)))

local notation "Wk" => k.landing i l false W

include p e

omit [ArcTheory] [PlaneTheory] in
lemma wave_inside {z} (n : Wk z ≠ 0) : Price 0 (k.across i z.1) := by
  simpa using h.landing_core i false (.inr rfl) p e n

include lands

lemma yard_pair {u} (m : u ∈ k.zone) :
    contract (star (Wk (u 2, u 3))) (b (u 2, u 3)) =
      k.axialMass i • -foot (Jac (k.see i) u) •
        contract (star (W (k.see i u))) (F (k.see i u)) := by
  by_cases t : Price 0 (k.across i (u 2))
  · have near := (h.halo_iff i _).mpr (t.mono (by xpay budget []))
    have g : contract (star (k.singing i l Wk u)) (k.singing i l b u) =
        contract (star (Wk (u 2, u 3))) (b (u 2, u 3)) := contract_phase ..
    rw [← g, lands _ near, h.singing_landing i near e.flo]
    unfold mount backDen
    rw [ite_eq_right (by decide), backMetric, ← push_star,
      push_contract _ _ (mul_eq_one_comm.mp (h.see_left i m)), h.see_det i m, abs_mul,
      abs_of_neg (h.orientation i t), axialMass, smul_smul, mul_assoc k.size2, KC.smul_def,
      KC.ofK_mul k.size2]
  · have a : Wk (u 2, u 3) = 0 := by
      by_contra n; exact t (h.wave_inside p e n)
    have v : W (k.see i u) = 0 := by
      by_contra n
      exact t ((h.see_cost i m _).mp (by simpa using core p e n))
    simp only [a, v, star_zero, contract_zero, smul_zero]

variable [TransferTheory] [FilterTheory] [IntegrationTheory]

omit [PlaneTheory] lands in
lemma yard_cut (j : Lifts b) (y) :
    (∫ᶻ x in (-1 : K)..1, contract (star (Wk (x,y))) (b (x,y))) =
      ∫ᶻ x in lo..hi, contract (star (Wk (x,y))) (b (x,y)) := by
  have g : Lifts Wk := h.lift_land_slice _ _ _ e.reg.lifts
  let ψ (x) := contract (star (Wk (x,y))) (b (x,y))
  have q : Lifts ψ := (LiftsOn.id.pair (.const y)).post ((g.pair j).post lift_star_pair)
  have n (x) (v : ψ x ≠ 0) := h.core_boxes i (h.wave_inside p e (z := (x,y)) (fun r => v (by
    unfold ψ; rw [r, star_zero, contract_zero])))
  have le : (-1 : K) ≤ 1 := (neg_nonpos.mpr zero_le_one).trans zero_le_one
  refine (volumeZ_eq_boxZ (a := -1) (b := 1) q (fun _ => le) (fun x v => ?_)).symm.trans
    (volumeZ_eq_boxZ q (fun _ => h.edge_le i) (fun x v => ?_))
  · rw [boxZ_set_k, uIcc_of_le le]
    exact abs_le.mp (n x v).2
  · rw [boxZ_set_k]
    exact (n x v).1

/-- The yard pairing with a glider equals the Penrose pairing,
times a deck length and a normalization factor. -/
theorem yard [GenericAPI.FubiniTheory] (s : SymF W) (g : Profile l F) (j : Lifts b) :
    (∫ᶻ y in (0 : K)..k.c.circuit, ∫ᶻ x in (-1 : K)..1,
      contract (star (Wk (x,y))) (b (x,y))) =
      k.c.circuit * (k.mass i * listen W F) := by
  have r := e.toProfile.bar.eePair g
  rw [neg_add_cancel, conj_eq_star s] at r
  let f (X) := contract (star (W X)) (F X)
  have v : pave f = listen W F := by rw [listen, conj_eq_star s]; rfl
  have cyl := h.cylinder i (f := f) r (fun X n => by
    simpa using core p e (X := X) (fun t => n (by unfold f; rw [t, star_zero, contract_zero])))
  rw [← mul_assoc, ← KC.ofK_mul, show k.c.circuit * k.mass i = k.axialMass i * (2 * K.pi) by
    unfold Chance.circuit mass
    field_simp [h.ann.ne_zero], ← KC.smul_def, ← smul_smul, ← v, ← cyl,
    ← integralZ_smul]
  refine integralZ_congr fun y _ => ?_
  rw [h.yard_cut p e j y, ← integralZ_smul]
  refine integralZ_congr (fun x t =>
    h.yard_pair p e lands (u := section4 x y) (h.zone_of i (h.edge_wide i (boxZ_set_k _ _ ▸ t))))

end Glider.Planted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
