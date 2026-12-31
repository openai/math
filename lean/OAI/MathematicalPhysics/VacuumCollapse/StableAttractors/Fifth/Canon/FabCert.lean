module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.FabHelm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Response and certificate

Using a settled gauge, we deliver the engine response, with its
compatibility and covariance certificate. We propagate high accuracy
of proper coefficients through Bianchi and chart change. We can then
omit proper coefficients at low cost in the certificate equations.

We also give rough and mute estimates, by using per-slot fares for
the entire gauge construction.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open scoped Price Reckon

open ER Finset DualNumber
open scoped Reckon.DualCache

variable {R : Type} [CommRing R] [Algebra ℚ R] {D : Diff (Fin 4) R}
variable {W : Worth R} {ι : Type}

open Nil

namespace Fab
open scoped ER.Tensor

/-! ## Algebra of the correction -/

variable {q : R}

/-- An evaluable dual parameter. -/
structure Infinitesimal (D : Diff (Fin 4) R) (q : R) : Prop where
  sq : q*q = 0
  const (i) : D i q = 0

namespace Infinitesimal

variable (h : Infinitesimal D q)

def eval (h : Infinitesimal D q) : R[ε] →+* R where
  toFun x := x.fst + q*x.snd
  map_add' _ _ := by simp; ring
  map_mul' x y := by simp; linear_combination -(x.snd*y.snd)*h.sq
  map_one' := by simp
  map_zero' := by simp

omit [Algebra ℚ R] in
theorem diff (i x) : h.eval (D.onDual i x) = D i (h.eval x) := by
  change D _ _ + q*D _ _ = D i (_ + _)
  rw [D.add, D.mul, h.const, zero_mul, zero_add]

private theorem extract {w : ι → R[ε]} {x y z : ι → R} {a}
    (f : (RateLink.graph _ h.diff).vec a w z) (e : w = pairVar x y) :
    z = x + q • y := by
  subst w
  exact (funext f).symm

include h in
theorem perturb {x : Sheet R} (g : x.Good) (s : Sheet R) :
    (x + q • s).F D = x.F D + q • x.linF D s ∧
    (x + q • s).C D = x.C D + q • x.linC D s ∧
    (x + q • s).ein D = x.ein D + q • x.linEin D s := by
  have k : Sheet.Good (pairVar x s) := Sheet.good_dual.mpr g
  have f : (RateLink.graph _ h.diff).Fields (pairVar x s) (x + q • s) := k.graph _ _
  exact ⟨h.extract f.F (k.dual_F D), h.extract f.C (k.dual_C D), h.extract f.ein (k.dual_ein D)⟩

end Infinitesimal

/-- Two evaluation paths meeting at the same point. -/
structure Meet (D : Diff (Fin 4) R) (q : R) (x s y t : Sheet R) : Prop where
  tiny : Infinitesimal D q
  good : x.Good
  good' : y.Good
  eq : y + q • t = x + q • s

namespace Meet

variable {x s y t : Sheet R} (m : Meet D q x s y t)
include m

theorem F : y.F D = x.F D + q • (x.linF D s - y.linF D t) := by
  rw [smul_sub, ← add_sub_assoc, eq_sub_iff_add_eq,
    ← (m.tiny.perturb m.good s).1, ← (m.tiny.perturb m.good' t).1, m.eq]

theorem C : y.C D = x.C D + q • (x.linC D s - y.linC D t) := by
  rw [smul_sub, ← add_sub_assoc, eq_sub_iff_add_eq,
    ← (m.tiny.perturb m.good s).2.1, ← (m.tiny.perturb m.good' t).2.1, m.eq]

theorem ein : y.ein D = x.ein D + q • (x.linEin D s - y.linEin D t) := by
  rw [smul_sub, ← add_sub_assoc, eq_sub_iff_add_eq,
    ← (m.tiny.perturb m.good s).2.2, ← (m.tiny.perturb m.good' t).2.2, m.eq]

end Meet

variable {x s : Sheet R} {v : Four R} {l : R}

/-- Covariance of the linear Einstein correction. -/
theorem chart_linEin (g : x.Good) {p r} (scale : x.Scaled D p r)
    (met : s.g = x.act D v l x.g) (z : ∀ i, s.z i = -(half * D i l)) :
    x.linEin D s = lieTen D v (x.ein D) := by
  have h : Sheet.Repositions D (pairVar x 0) (pairVar x s) v l :=
    ⟨rfl, met.trans (zero_add _).symm, fun i => (z i).trans (zero_sub _).symm⟩
  have a : Sheet.Good (pairVar x 0) := Sheet.good_dual.mpr g
  have b : Sheet.Good (pairVar x s) := Sheet.good_dual.mpr g
  have k := h.ein a scale
  rw [a.dual_ein, b.dual_ein] at k
  apply congrArg sndV at k
  change x.linEin D s = x.linEin D 0 + lieTen D v (x.ein D) at k
  rwa [(g.linEin_linear D).zero, zero_add] at k

open ER.Raw
variable (D x)

theorem act_add (v w l) : x.act D v l x.g + x.J D w = x.act D (v+w) l x.g := by
  change J x.g (d4 D x.g) x.z v (d4 D v) + l • x.g + J x.g (d4 D x.g) x.z w (d4 D w) =
    J x.g (d4 D x.g) x.z (v+w) (d4 D (v+w)) + l • x.g
  ein_tensor [J, mv, d4, D.add]

theorem lie_const (h : ∀ i, D i q = 0) (v w) :
    lieTen D (q • v) w = q • lieTen D v w := by
  ein_tensor [lieTen, J, mv, d4, smul_eq_mul, D.mul, h]

end Fab
namespace Fab

variable (w : D.Twist Slot)

def bottom : RateLink 0 w.diff D := RateLink.graph base w.base_diff

theorem bottom_eq {a} {x : ι → Band R} {y} (h : (bottom w).vec a x y) :
    coeffV x ∅ = y := funext h

theorem bottom_fields {x : Sheet (Band R)} (g : x.Good)
    {b : Sheet R} (e : coeffV x ∅ = b) : (bottom w).Fields x b := by
  subst b; exact g.graph base w.base_diff

/-- Changing positive coefficients of the fields is invisible in
operations applied to top-degree inputs. -/
def summitGrades : MidGrades w.diff w.diff where
  p x y := base x = base y
  q x y := ∃ a, Nil.Face univ x a ∧ Nil.Face univ y a
  p_zero := rfl
  q_zero := ⟨_, .zero, .zero⟩
  rat _ := rfl
  p_add f g := by rw [RingHom.map_add, RingHom.map_add, f, g]
  q_add := by
    rintro _ _ _ _ ⟨_, h, k⟩ ⟨_, f, g⟩
    exact ⟨_, h.add f, k.add g⟩
  p_mul f g := by rw [RingHom.map_mul, RingHom.map_mul, f, g]
  q_mul := by
    rintro _ _ _ _ e ⟨_, f, g⟩
    exact ⟨_, f.mul_left _, e.symm ▸ g.mul_left _⟩
  p_diff i f := by rw [w.base_diff, w.base_diff, f]
  q_diff := by
    rintro _ _ i ⟨_, f, g⟩
    exact ⟨_, w.tri.diff i f, w.tri.diff i g⟩

def summit : RateLink 0 w.diff w.diff := (summitGrades w).link

theorem summit_zero {x y} :
    (summit w).rel 0 x y ↔ base x = base y := (summitGrades w).link_zero ..

theorem summit_one {x y} :
    (summit w).rel 1 x y ↔ ∃ a, Nil.Face univ x a ∧ Nil.Face univ y a :=
  (summitGrades w).link_one ..

theorem summit_eq {x y : ι → Band R} (h : (summit w).vec 1 x y) : x = y := by
  funext i
  obtain ⟨_, f, g⟩ := (summit_one w).mp (h i)
  exact f.univ.trans g.univ.symm

open Engine

theorem summit_top (x : ι → R) : (summit w).vec 1 (atTop x) (atTop x) :=
  fun _ => (summit_one w).mpr ⟨_, .single .., .single ..⟩

theorem summit_emb {x : ι → Band R} {v} (e : coeffV x ∅ = v) :
    (summit w).vec 0 x (vecMap Nil.C v) :=
  fun i => (summit_zero w).mpr ((congrFun e i).trans (base_C _).symm)

theorem summit_fields {x : Sheet (Band R)} (g : x.Good) {b : Sheet R} (e : coeffV x ∅ = b) :
    (summit w).Fields x (vecMap Nil.C b) := by
  let y : Sheet (Band R) := vecMap Nil.C b
  have gb : b.Good := e ▸ Sheet.good_nil.mp g
  have ey : coeffV y ∅ = b := funext fun i => base_C (ι := Slot) (b i)
  have f := bottom_fields w g e
  have h := bottom_fields w (gb.map _) ey
  exact (summit_emb w e).increment.complete
    (fun i => (summit_zero w).mpr ((f.u i).trans (h.u i).symm))
    ((summit_zero w).mpr (f.r.trans h.r.symm))

/-- Einstein residual after a Lie change and trimming metric coefficient t. -/
structure ChartLaw (D : Diff (Fin 4) R) (x y : Sheet R) (v : Four R) (t : Ten R) : Prop where
  eq : x.ein D = y.ein D + lieTen D v (y.ein D) - x.linEin D (Sheet.wave t)

/-- Negative residuals at the top. -/
def bill (x : Sheet (Band R)) : Targets R where
  f := -coeffV (x.F w.diff) univ
  p := -coeffV (x.ein w.diff) univ
  g := -coeffV (x.C w.diff) univ

end Fab
open Fab

namespace Engine

variable (u : Engine D) (U : Four (Band R[ε]))

def eps (_ : Engine D) : Band R[ε] := Nil.C ⟨0, 1⟩

/-- Canonical lineup: actual plus final correction times ε, less
its top metric coefficient. See `Ready.meet`. -/
def clean : Sheet (Band R[ε]) :=
  mix u.rig.base (vecMap chop (u.sol.g + u.eps • (u.curr U).g))

/-- Publish the negative top residuals (both gauges) and how much
metric was trimmed. -/
def answer : Response R where
  actual := bill u.rig.high u.sol
  canon := bill u.rig.high (u.clean U)
  lift := fstV (coeffV (u.curr U).g univ)

/-- Correction removed in trimming to clean. -/
def top : Ten (Band R[ε]) := atTop (coeffV (u.curr U).g univ)

def sail : Four (Band R[ε]) := u.eps • (u.gauge + U)

theorem curr_g :
    (u.curr U).g = u.sol.act u.full (u.gauge + U) (embed u.boost) u.sol.g :=
  act_add ..

set_option backward.isDefEq.respectTransparency.types false in
theorem infinitesimal : Infinitesimal u.full u.eps where
  sq := by
    change (Nil.C ε : Band R[ε]) * Nil.C ε = 0
    rw [← RingHom.map_mul]
    simp
  const i := by
    have h : D.onDual i ⟨0, 1⟩ = 0 := by ext <;> simp
    rw [full, eps, u.rig.high.diff_C, h, RingHom.map_zero]

set_option backward.isDefEq.respectTransparency.types false in
theorem eps_coeff (x : Band R[ε]) (s) :
    (u.eps * x).coeff s = ⟨0, (x.coeff s).fst⟩ := by
  rw [eps, coeff_C_mul]
  ext <;> simp

theorem eps_slot (x : ι → Band R[ε]) (s) :
    coeffV (u.eps • x) s = pairVar 0 (fstV (coeffV x s)) :=
  funext fun _ => u.eps_coeff ..

theorem eps_top : u.eps • u.top U = atTop (pairVar 0 (u.answer U).lift) := by
  funext i
  apply Nil.ext
  intro s
  rw [Pi.smul_apply, smul_eq_mul, u.eps_coeff]
  simp only [top, atTop, vecMap, coeff_single]
  split
  · rfl
  · rfl

theorem clean_coeff {s} (hs : s ≠ univ) :
    coeffV (u.clean U).g s =
      coeffV u.sol.g s + pairVar 0 (fstV (coeffV (u.curr U).g s)) := by
  rw [← u.eps_slot]
  funext i; change (chop _).coeff s = _; rw [coeff_chop, ite_eq_right hs]; rfl

theorem nonfull : (∅ : Chord) ≠ univ := by decide

variable [Epoch] {e d : ℝ}

/-- Everything in place. -/
structure Ready (e d : ℝ) : Prop extends u.Scene e d, u.Input, u.Settled U

namespace Ready

variable {u U}
variable (h : u.Ready U e d)
include h

theorem good : u.sol.Good := actual_good h.toScene h.toInput

private theorem curr_empty_g : coeffV (u.curr U).g ∅ =
    u.actual.act D.onDual (vecMap still u.chart) (still u.boost) u.actual.g := by
  let P := bottom u.rig.high
  have gauge : P.vec 0 (u.gauge + U) (vecMap still u.chart) := by
    intro i
    change base (u.gauge i + U i) = still (u.chart i)
    have z : base (U i) = 0 := congrFun h.empty i
    rw [RingHom.map_add, z, add_zero]
    exact base_C _
  have f : P.Fields u.sol u.actual := bottom_fields _ h.good h.lineup.base
  rw [u.curr_g]
  exact funext (f.act gauge (base_C _) f.metric)

private theorem chart_metric :
    u.rig.base.snd.g = u.actual.snd.g + fstV (coeffV (u.curr U).g ∅) := by
  rw [h.repositions.metric, h.curr_empty_g]
  have f := h.actual.toGood.fst_link D
  have p : (RateLink.atFst D).vec 0 (vecMap still u.chart) u.chart := fun _ => rfl
  exact congrArg _ (funext (f.act (l := still u.boost) p rfl f.metric)).symm

theorem clean_lineup : Lineup u.rig.base (u.clean U) := by
  refine ⟨mix_base ?_, rfl, rfl, rfl, ?_⟩
  · change coeffV (u.clean U).g ∅ = _
    rw [u.clean_coeff U nonfull, h.lineup.anchor]
    funext i
    apply TrivSqZeroExt.ext
    · exact (add_zero _).trans (congrFun h.repositions.same (.g i)).symm
    · exact (congrFun h.chart_metric i).symm
  · funext i; change (chop _).coeff univ = 0; rw [coeff_chop, ite_eq_left rfl]

theorem clean_good : (u.clean U).Good := h.clean_lineup.good u.rig.good

set_option backward.isDefEq.respectTransparency.types false in
private theorem reset (k : IdSheet) (hu : u.sol k = Nil.C (u.actual k)) :
    Nil.C (u.rig.base k) + u.eps * 0 =
      u.sol k + u.eps * (embed ((u.rig.base k).snd - (u.actual k).snd) + 0) := by
  rw [mul_zero, add_zero, hu, add_zero, eps, embed, ← RingHom.map_mul, ← RingHom.map_add]
  refine congrArg _ (TrivSqZeroExt.ext ?_ ?_)
  · simpa using! congrFun h.repositions.same k
  · simp [still]

theorem meet :
    Meet u.full u.eps u.sol (u.curr U) (u.clean U) (Sheet.wave (u.top U)) where
  tiny := u.infinitesimal
  good := h.good
  good' := h.clean_good
  eq := by
    funext k
    cases k with
    | g i =>
      change chop _ + u.eps * u.top U i = _
      apply Nil.ext
      intro s
      rw [coeff_add, coeff_chop, u.eps_coeff, top, atTop, vecMap, coeff_single]
      split
      · subst s
        have z : (u.sol (.g i)).coeff univ = 0 := congrFun h.lineup.top i
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_add, z, u.eps_coeff]
        rfl
      · exact add_zero _
    | a i => exact h.reset (.a i) (congrFun h.lineup.aux i)
    | lam => exact h.reset .lam h.lineup.lam
    | f i => exact h.reset (.f i) (congrFun h.lineup.f i)

private theorem chart_scale (i) :
    (u.curr U).z i = -(half * u.full i (embed u.boost)) := by
  have he : (u.curr U).z i = embed (u.rig.base.snd.z i - u.actual.snd.z i) :=
    add_zero _
  rw [he, h.repositions.scale, sub_sub_cancel_left, embed, embed, full, u.rig.high.diff_C]
  let f := algebraMap R R[ε]
  have d : D.onDual i (still u.boost) = f (D i u.boost) :=
    TrivSqZeroExt.ext rfl (D.zero i)
  have hf : f half = half := f.map_rat_algebraMap _
  have hc : (Nil.C half : Band R[ε]) = half := Nil.C.map_rat_algebraMap _
  change Nil.C (f (-(half * D i u.boost))) = _
  rw [d, RingHom.map_neg, RingHom.map_mul, hf, RingHom.map_neg, RingHom.map_mul, hc]

theorem correct_ein :
    ChartLaw u.full (u.clean U) u.sol (u.sail U) (atTop (pairVar 0 (u.answer U).lift)) := by
  constructor
  obtain ⟨_, _, scale⟩ := sol_scale h.toScene h.toInput
  have c := u.infinitesimal.const
  rw [h.meet.ein, chart_linEin h.good scale (u.curr_g U) h.chart_scale,
    smul_sub, ← add_sub_assoc, sail, lie_const _ c, ← u.eps_top,
    (Sheet.wave_linear u.full).smul c, (h.clean_good.linEin_linear _).smul c]

theorem sail_base : coeffV (u.sail U) ∅ = pairVar 0 u.chart := by
  have p : coeffV u.gauge ∅ = vecMap still u.chart :=
    funext fun i => base_C (ι := Slot) (still _)
  rw [sail, u.eps_slot]
  change pairVar 0 (fstV (coeffV u.gauge ∅ + coeffV U ∅)) = _
  rw [h.empty, add_zero, p]
  rfl

omit h [Epoch] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem nom {x y : ι → Band R[ε]} {v} (e : y = x + u.eps • v) :
    fstV (-coeffV y univ) = fstV (-coeffV x univ) := by
  subst y
  funext i
  simp [fstV, coeffV, u.eps_coeff]

omit h [Epoch] in
private theorem keep_eps (x : ι → Band R[ε]) {y z : ι → Band R[ε]} {s}
    (hy : coeffV y s = 0) (hz : coeffV z s = 0) :
    coeffV (x + u.eps • (y-z)) s = coeffV x s := by
  change coeffV x s + coeffV (u.eps • (y-z)) s = _
  rw [u.eps_slot, show coeffV (y-z) s = coeffV y s - coeffV z s from rfl, hy, hz, sub_self]
  exact add_zero _

/-- Settling prevents new constraint errors in proper nonempty degrees. -/
theorem keep [Ladder] {s : Chord} (m : mid s) :
    coeffV ((u.clean U).C u.full) s = coeffV (u.sol.C u.full) s := by
  have face : FaceV univ (u.top U) (coeffV (u.curr U).g univ) := fun _ => .single ..
  have z := (u.rig.high.tri.linC h.clean_good h.clean_lineup.base face.wave).lower s
    (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, m.2⟩)
  have l := h.linC h.toScene h.toInput s m.1 m.2
  rw [h.meet.C]
  exact keep_eps _ l z

end Ready
end Engine

/-! ## Rough prices

The point of allowing arbitrary (including very negative) slot
fares in off-resonant inversion is this application: low values on
a ray segment lower the cost of every response entry. This includes
the nonlocal row gauge and the higher-slot corrections.
-/

namespace Fab

theorem fare_unit (s) : fare 1 s ≤ 4 := by
  have n := card_le_card (subset_univ s)
  rw [card_slot_univ] at n
  simpa [fare] using (show (s.card : ℝ) ≤ 4 by exact_mod_cast n)

theorem restore (r : Rig D) (x : Sheet (Band R)) (j) :
    r.h • r.amp x j = coeffV x.g {j} := by
  rw [Rig.amp, smul_smul, Ring.mul_inverse_cancel _ r.unit_h, one_smul]

theorem amp_to_slot {r : Rig D} {x : Sheet (Band R)} {e d}
    (h : r.Sized e d W) {j p} (c : W.vec p (r.amp x j)) :
    W.vec (p+(e-1)) (coeffV x.g {j}) := by
  rw [← restore r, add_comm]
  exact c.smul h.h

private theorem budget_mk {d c} {g a l f} (hg : W.vec c g) (ha : W.vec (c+d) a)
    (hl : W.pay (c+2*d) l) (hf : W.vec (c+2*d) f) :
    Sheet.Budget W d c (Sheet.mk g a l f) :=
  ⟨hg, ha, hl, hf⟩

end Fab
namespace Engine

variable [Epoch] {e d r : ℝ} {v : Option Bool → Worth R}
variable {u : Engine D} {U : Four (Band R[ε])}

/-- Global assumptions plus a local outlook. -/
structure Visit (u : Engine D) (U : Four (Band R[ε]))
    (e d : ℝ) (v : Option Bool → Worth R) (r : ℝ) : Prop
    extends u.Ready U e d, Desk u e d v r

theorem Ready.visit (h : u.Ready U e d) (k : u.Local e d v r) :
    u.Visit U e d v r := ⟨h, k⟩

theorem Ready.home (h : u.Ready U e d) :
    u.Visit U e d (fun _ => u.cost) 4 := h.visit (globalDesk h.toScene).here

/-- Input amplitude prices, as fares, in a particular outlook region. -/
structure Ticket (u : Engine D) (U : Four (Band R[ε])) (e d : ℝ)
    (v : Option Bool → Worth R) (r : ℝ) (i : Option Bool) (p : Slot → ℝ) : Prop
    extends u.Visit U e d v r where
  fare_ok (j) : ((v i).dual 130).vec (p j) (u.amp j)

variable [Ladder] {i : Option Bool} {p : Slot → ℝ}

namespace Ticket

variable (k : u.Ticket U e d v r i p)
include k

theorem slot (j) : ((v i).dual 130).vec (p j + (e-1)) (coeffV u.sol.g {j}) :=
  amp_to_slot (k.dirty i (by price)).sized (k.fare_ok j)

theorem stage : u.rig.Stage ((v i).dual 256) e d u.actual :=
  k.dirty i (by price)

theorem slope : (((v i).dual 256).nil p).Slope (1-e) u.full := k.stage.twist p

theorem funds : u.sol.Funded (((v i).dual 256).nil p) (1-e) := by
  have t := k.stage
  have m : Dirty u.rig ((v i).dual 256) e d u.actual u.sol p :=
    ⟨t, k.lineup, fun _ => (k.all i 256).vector _,
      fun j => ((Carry.refl _).raise (by price)).same_vec (k.slot j),
      fun s h => by rw [k.mode s ⟨h.nonempty.ne_empty, h.proper⟩]; exact .zero⟩
  exact m.funds.mono (by price [t.lt, t.hi])

omit [Ladder] in
set_option backward.isDefEq.respectTransparency.types false in
theorem gauge : (((v i).dual 256).nil p).vec 0.005 u.gauge := by
  unfold Engine.gauge vecMap embed still
  reckon [(k.inherit_cost i).same_vec k.chart]

omit [Ladder] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem boost_cost : (((v i).dual 256).nil p).pay 0.005 (embed u.boost) := by
  unfold embed still
  reckon [(k.inherit_cost i).same k.boost]

set_option backward.isDefEq.respectTransparency.types false in
theorem first_cost : u.first.Budget (((v i).dual 256).nil p) (1-e) 6 := by
  have a := (Sheet.funded_dual.mp (k.dirty i (a := 5) le_rfl).funded).2
  have b := (Sheet.funded_dual.mp (k.canon i k.toDesk.top).funded).2
  have s := k.stage
  dsimp only [first]
  apply budget_mk
  · reckon [k.funds, k.slope, k.gauge, k.boost_cost, s.hi, s.lt, s.nonneg]
  · unfold vecMap embed still
    reckon [s.hi, s.lt]
  · unfold embed still
    reckon [s.hi, s.lt]
  · unfold vecMap embed still
    reckon [s.hi, s.lt]

theorem request_cost : (((v i).dual 256).nil p).vec 8 u.request := by
  unfold request want vecMap coeffV
  reckon [k.funds, k.slope, k.first_cost, k.stage.lt, k.stage.nonneg,
    show ∑ j ∈ ∅, p j = 0 from sum_empty]

set_option backward.isDefEq.respectTransparency.types false in
theorem debt_cost (j) : ((v i).dual 256).vec (130 + p j) (u.debt j) := by
  have f := pieces.mp k.first_cost.metric {j}
  rw [fare_slot] at f
  unfold debt vecMap still sndV
  reckon [k.slot j, k.stage.hi]

/-- Each single gauge correction on its ray segment. -/
theorem on_ray (j : Slot) (loc : i = some j.1) :
    ((v i).dual 256).vec (130 + p j) (coeffV U {j}) := by
  subst i
  apply (k.track_dirty j).limit
    (k.partner_cost _ _ (by price [k.toDesk.top])) (k.single j) _ (k.debt_cost j)
    ((k.all _ _).vector _)
  have r := pieces.mp k.request_cost {j}
  rw [fare_slot] at r
  exact r.mono (by price)

theorem vector (single : ∀ j, ((v i).dual 256).vec (130 + p j) (coeffV U {j})) :
    (((v i).dual 256).nil p).vec 136 U := by
  have cover := covered_wave k.stage .x (k.all _ _) k.lineup.base k.funds U
    (by rw [k.empty]; exact .zero) single (fun s hs => by
      change ((v i).dual 256).vec _ (coeffV (u.sol.xAux u.full U) s)
      rw [k.higher s hs]
      exact (pieces.mp k.request_cost s).mono (by price))
  apply pieces.mpr
  intro s
  rcases eq_or_ne s univ with rfl|ne
  · rw [k.top]; exact .zero
  exact (cover s ne).mono (by price)

variable (uv : (((v i).dual 256).nil p).vec 136 U)
include uv

omit [Ladder] in
set_option backward.isDefEq.respectTransparency.types false in
theorem sail_cost : (((v i).dual 256).nil p).vec 0 (u.sail U) := by
  unfold sail eps; reckon [k.gauge]

theorem curr_cost : (((v i).dual 256).nil p).vec 140 (u.curr U).g := by
  change (((v i).dual 256).nil p).vec _ (u.first.g + u.sol.J u.full U)
  reckon [k.first_cost, k.funds, k.slope, k.stage.lt, k.stage.nonneg]

set_option backward.isDefEq.respectTransparency.types false in
theorem clean_funds : (u.clean U).Funded (((v i).dual 256).nil p) (1-e) := by
  have b := k.canon i (a := 256) (by price [k.toDesk.top])
  apply k.clean_lineup.funded b.funded_hi
  change (((v i).dual 256).nil p).vec 0 (vecMap chop (u.sol.g + u.eps • (u.curr U).g))
  unfold vecMap eps
  reckon [k.funds, k.curr_cost uv]

theorem paid {a} (le : 300+fare p univ ≤ a) : (u.answer U).Paid (v i) a := by
  have c : Carry ((v i).dual 256) ((v i).dual 0) 256 := (Carry.refl _).dual (by price) (by price)
  have pay {ι : Type} {z : ι → Band R[ε]} (h : (((v i).dual 256).nil p).vec 4 z) :
      ((v i).dual 0).vec a (-coeffV z univ) :=
    (c.vec (pieces.mp h univ).neg).mono (by price)
  have charge {x} (g : Sheet.Funded (((v i).dual 256).nil p) (1-e) x) : Paid (v i) (bill u.rig.high x) a := by
    refine ⟨pay ?_, pay ?_, pay ?_⟩ <;> reckon [k.slope, k.stage.lt, k.stage.nonneg]
  exact ⟨charge k.funds, charge (k.clean_funds uv),
    fun j => (pieces.mp (k.curr_cost uv) univ j).1.mono (by price)⟩

end Ticket

variable (f : u.Visit U e d v r)

omit [Ladder] in
theorem Visit.ticket (f : u.Visit U e d v r) (i) : u.Ticket U e d v r i 1 where
  toVisit := f
  fare_ok j := by
    apply ((f.inherit_cost i).raise le_rfl).same_vec
    rw [Pi.one_apply]
    exact fun i => ⟨(f.nominal j i).mono (by price), (f.variation j i).mono (by price)⟩

variable (h : u.Ready U e d)

include h in
theorem Ready.vector : ((u.cost.dual 256).nil 1).vec 136 U :=
  (h.home.ticket none).vector fun j => (h.home.ticket (some j.1)).on_ray j rfl

include h in
theorem Ready.paid : (u.answer U).Paid u.cost 2000 :=
  (h.home.ticket none).paid h.vector (by price [fare_unit univ])

include f in
theorem Visit.mute (j : Slot)
    (mute : ∀ a, ((v (some j.1)).dual 0).vec a (u.amp j)) (a) :
    (u.answer U).Paid (v none) a := by
  let p k := 1 + if k = j then a-304 else 0
  have kj : u.Ticket U e d v r (some j.1) p := by
    refine ⟨f, fun k => ?_⟩
    rcases eq_or_ne k j with rfl | ne
    · exact ((Carry.refl _).raise (by price)).same_vec (mute _)
    · rw [show p k = 1 by simp [p, ne]]
      exact (f.ticket _).fare_ok k
  have t : u.Ticket U e d v r none p :=
    ⟨f, fun k => ((f.localize _).raise le_rfl).same_vec (kj.fare_ok k)⟩
  have e : fare p univ = 4+(a-304) := by simp [fare, p, sum_add_distrib]
  refine t.paid (t.vector ?_) (by price)
  intro k
  apply ((f.localize k.1).raise le_rfl).same_vec
  rcases eq_or_ne k j with rfl | ne
  · exact kj.on_ray k rfl
  · rw [show p k = 1 by simp [p, ne]]
    exact (f.ticket _).on_ray k rfl

end Engine

/-! ## Proper residuals and certificate -/

namespace Fab

/-- Worth testing proper coefficients only. -/
def lower (W : Worth R) (p : Slot → ℝ) : Worth (Band R) where
  pay a x := ∀ s, s ≠ univ → (W.nil p).pay a (cut s x)
  mono' h e s hs := (h s hs).mono e
  zero' _ _ := by rw [RingHom.map_zero]; exact .zero
  add' h g s hs := by rw [RingHom.map_add]; exact (h s hs).add (g s hs)
  mul' h g s hs := by rw [RingHom.map_mul]; exact (h s hs).mul (g s hs)
  rat' q s _ := by rw [(cut s).map_rat_algebraMap]; exact (W.nil p).rat' _

variable {p : Slot → ℝ} {a b d : ℝ} {w : D.Twist Slot}

theorem lower_iff {x : ι → Band R} :
    (lower W p).vec a x ↔ Covered W p a x := by
  constructor
  · intro h s hs i
    have c := h i s hs s
    rw [coeff_cut, ite_eq_left Subset.rfl] at c
    exact c
  · intro h i s hs t
    rw [coeff_cut]; split
    · next ht =>
        exact h t (by rintro rfl; exact hs (Subset.antisymm (subset_univ _) ht)) i
    · exact .zero

theorem lower_carry : Carry (W.nil p) (lower W p) 0 :=
  .free (fun h s _ => by reckon)

theorem lower_slope (h : (W.nil p).Slope d w.diff) :
    (lower W p).Slope d w.diff := by
  intro _ _ hx i s hs
  rw [← w.diff_cut]
  exact h (hx s hs) _

open Engine

theorem lower_top (x : ι → R) : (lower W p).vec a (atTop x) := by
  apply lower_iff.mpr
  intro s hs i
  rw [coeffV, atTop, vecMap, coeff_single, ite_eq_right hs]
  exact .zero

/-- Unit fares suffice in the certificate. Allow an absolute
slope of 2. -/
structure Jacket (w : D.Twist Slot) (W : Worth R) (x : Sheet (Band R)) (a : ℝ) :
    Prop where
  slope : (W.nil 1).Slope 2 w.diff
  funds : x.Funded (W.nil 1) 2
  bianchi : x.div w.diff (x.ein w.diff) = 0
  lam : (W.nil 1).pay a x.lam
  f : (W.nil 1).vec a x.f

/-- The lineup has small residuals through all proper degrees. -/
structure Seal (w : D.Twist Slot) (W : Worth R) (x : Sheet (Band R)) (a : ℝ) :
    Prop extends Jacket w W x a where
  F : (lower W 1).vec a (x.F w.diff)
  C : (lower W 1).vec a (x.C w.diff)
  ein : (lower W 1).vec a (x.ein w.diff)

variable {x y : Sheet (Band R)}

namespace Jacket

variable (h : Jacket w W x a)
include h

theorem mono (le : a ≤ b) : Jacket w W x b :=
  ⟨h.slope, h.funds, h.bianchi, h.lam.mono le, h.f.mono le⟩

theorem cheap : x.Funded (lower W 1) 2 :=
  lower_carry.funded h.funds

theorem diff : (lower W 1).Slope 2 w.diff :=
  lower_slope h.slope

theorem miss :
    (W.nil 1).vec a (x.ein w.diff + x.B w.diff (x.C w.diff) -
      x.unacc (x.F w.diff)) := by
  rw [h.funds.toGood.unacc_F, add_right_comm (x.ein _) (_ • _), sub_sub_eq_add_sub,
    add_sub_add_left_eq_sub]
  reckon [h.f, h.lam, h.funds]

theorem stress (f : (lower W 1).vec a (x.F w.diff)) :
    (lower W 1).vec a (x.ein w.diff + x.B w.diff (x.C w.diff)) := by
  rw [← sub_add_cancel (_+_) (x.unacc (x.F w.diff))]
  exact (lower_carry.same_vec h.miss).add (by reckon [h.diff, h.cheap])

theorem propagate (f : (lower W 1).vec a (x.F w.diff)) :
    (lower W 1).vec (a+2) (x.cAux w.diff (x.C w.diff)) := by
  rw [h.funds.toGood.cAux_eq, ← zero_add (x.div _ _), ← h.bianchi,
    ← (h.funds.toGood.div_linear _).add]
  reckon [h.stress f, h.diff, h.cheap]

theorem by_F (le : a+2 ≤ b) (f : (lower W 1).vec a (x.F w.diff))
    (c : (lower W 1).vec a (x.C w.diff)) :
    Seal w W x b := by
  have t : a ≤ b := by price
  refine ⟨h.mono t, f.mono t, c.mono t, ?_⟩
  rw [← add_sub_cancel_right (x.ein _) (x.B w.diff (x.C w.diff))]
  reckon [h.stress f, h.diff, h.cheap]

theorem by_ein (le : a+2 ≤ b) (g : (lower W 1).vec a (x.ein w.diff))
    (c : (lower W 1).vec a (x.C w.diff)) :
    Seal w W x b := by
  have t : a ≤ b := by price
  refine ⟨h.mono t, ?_, c.mono t, g.mono t⟩
  have l := lower_carry.same h.lam
  have f := lower_carry.same_vec h.f
  rw [← h.funds.toGood.acc_unacc (x.F _), h.funds.toGood.unacc_F]
  reckon only [l, f, g, c, h.diff, h.cheap, le]

end Jacket

namespace Seal

variable (h : Seal w W x a)
include h

theorem ric : (lower W 1).vec a (x.ric w.diff) := by
  rw [← h.funds.inv.rev_rev (x.ric _)]
  change (lower W 1).vec a (Raw.rev x.g x.u (x.ein w.diff))
  reckon [h.cheap, h.ein]

omit h in
/-- Transfer proper smallness to bill errors in the full ledger.
Each top bill field equals the negative full residual plus its
proper part, already small. -/
theorem rebate {z : ι → Band R} (c : (lower W 1).vec a z) :
    (W.nil 1).vec a (atTop (-coeffV z univ) + z) := by
  have k := Covered.chop.mp (lower_iff.mp c)
  convert k using 1
  funext i
  apply Nil.ext
  intro s
  rw [Pi.add_apply, coeff_add, atTop, vecMap, coeff_single, vecMap, coeff_chop]
  split
  · subst s; exact neg_add_cancel _
  · exact zero_add _

theorem refund :
    (W.nil 1).vec a ((targets (bill w x)).p + x.ein w.diff) :=
  rebate h.ein

variable {u : Sheet R} (e : coeffV x ∅ = u)
include e

theorem divergence :
    (W.nil 1).vec (a+2)
      ((targets (bill w x)).divErr w.diff (vecMap Nil.C u)) := by
  let z := atTop (bill w x).p
  have c : (W.nil 1).vec (a+2) (x.div w.diff (z + x.ein w.diff)) := by
    change (W.nil 1).vec _ (x.div w.diff ((targets (bill w x)).p + x.ein w.diff))
    reckon [h.refund, h.funds, h.slope]
  have eq : x.div w.diff z = Sheet.div (vecMap Nil.C u) w.diff z := by
    apply summit_eq w
    unfold z
    reckon [summit_fields w h.funds.toGood e, summit_top w (bill w x).p]
  have p := ((h.funds.toGood.div_linear w.diff).add z (x.ein w.diff)).trans
    (congrArg₂ (·+·) eq h.bianchi)
  rw [p, add_zero] at c
  exact c

omit h e in
private theorem cancelled {s t : ι → R} (p : W.vec a (s+t)) (q : W.vec a t) : W.vec a s := by
  rw [← add_sub_cancel_right s t]
  exact p.sub q

omit e in
private theorem add_back (t : Targets (Band R))
    (f : (W.nil 1).vec a (t.f + x.F w.diff))
    (p : (W.nil 1).vec a (t.p + x.ein w.diff))
    (g : (W.nil 1).vec a (t.g + x.C w.diff)) :
    (W.nil 1).vec (a+2) (t.matchErr w.diff x) := by
  have c : (W.nil 1).vec (a+2) (t.p + x.ein w.diff + x.B w.diff (t.g + x.C w.diff)
      - x.unacc (t.f + x.F w.diff)) := by reckon [h.funds, h.slope]
  simp only [(h.funds.toGood.B_linear _).add, (h.funds.toGood.unacc_linear w.diff).add] at c
  rw [add_add_add_comm, add_sub_add_comm] at c
  unfold Targets.matchErr
  with_reducible_and_instances exact cancelled c (h.miss.mono (by price))

theorem matching :
    (W.nil 1).vec (a+2)
      ((targets (bill w x)).matchErr w.diff (vecMap Nil.C u)) := by
  let z := bill w x
  have eq : (targets z).matchErr w.diff x =
      (targets z).matchErr w.diff (vecMap Nil.C u) := by
    apply summit_eq w
    unfold Targets.matchErr targets
    dsimp only
    reckon [summit_fields w h.funds.toGood e,
      summit_top w z.f, summit_top w z.p, summit_top w z.g]
  change (W.nil 1).vec _ ((targets z).matchErr w.diff _)
  rw [← eq]
  exact h.add_back _ (rebate h.F) h.refund (rebate h.C)

omit h e in
private theorem restore_cov (s p u v f : Ten R) {d : Four R}
    (eq : u = v + lieTen D d v - f) :
    s - (p + lieTen D d p + f) =
      (s+u) - ((p+v) + lieTen D d (p+v)) := by
  rw [eq, (lieTen_linear ..).add, add_add_add_comm p v,
    add_sub_add_comm, sub_right_comm (v+_), sub_self, zero_sub, ← sub_eq_add_neg,
    sub_sub]

theorem covariance (g : Seal w W y b) (le : b ≤ a)
    {v : Four (Band R)} {q t} (cv : (W.nil 1).vec 0 v)
    (z : coeffV v ∅ = q)
    (eq : ChartLaw w.diff x y v (atTop t)) :
    (W.nil 1).vec (a+2)
      (covErr w.diff (vecMap Nil.C u) (vecMap Nil.C q)
        (targets (bill w y)) (targets (bill w x)) (atTop t)) := by
  let A := targets (bill w y)
  let C := targets (bill w x)
  have move : covErr w.diff x v A C (atTop t) =
      covErr w.diff (vecMap Nil.C u) (vecMap Nil.C q) A C (atTop t) := by
    apply summit_eq w
    have s : (summit w).vec 1 A.p A.p := summit_top _ _
    have l : (summit w).vec 1 C.p C.p := summit_top _ _
    unfold covErr
    reckon [summit_fields w h.funds.toGood e, summit_emb w z, summit_top w t]
  rw [← move, covErr, restore_cov _ _ _ _ _ eq.eq]
  have r : (W.nil 1).vec a (C.p + x.ein w.diff) := h.refund
  have s : (W.nil 1).vec a (A.p + y.ein w.diff) := g.refund.mono le
  reckon [h.slope]

end Seal

theorem release {z : ι → Band R} (c : (W.nil 1).vec a z) (le : a+4 ≤ b) :
    (W.nil 0).vec b z := by
  apply pieces.mpr
  intro s
  have e : fare 0 s = 0 := by simp [fare]
  exact (pieces.mp c s).mono (by price [fare_unit s])

end Fab

namespace Engine

variable [Epoch] [Ladder] {u : Engine D} {U : Four (Band R[ε])} {e d : ℝ}

@[price_unfold] def slack : ℝ := tolIn + 50

namespace Ready
variable (h : u.Ready U e d)
include h

theorem stage : u.rig.Stage u.budget e d u.actual :=
  h.home.dirty none (by price)

theorem slope : (u.budget.nil 1).Slope 2 u.full :=
  (h.stage.twist _).mono (by price [h.stage.lt, h.stage.nonneg])

omit h in
private theorem carry : Carry ((u.cost.dual 256).nil 1) (u.budget.nil (1 : Slot → ℝ)) 0 :=
  ((Carry.refl _).raise (by price)).chords _

theorem sol_funds : u.sol.Funded (u.budget.nil 1) (1-e) :=
  carry.funded (h.home.ticket none).funds

theorem sailor : (u.budget.nil 1).vec 0 (u.sail U) :=
  carry.same_vec ((h.home.ticket none).sail_cost h.vector)

/-- Use Bianchi and off-resonant inversion to propagate small constraints. -/
theorem actual_seal : Seal u.rig.high u.budget u.sol (tolIn+20) := by
  obtain ⟨_, _, scale⟩ := sol_scale h.toScene h.toInput
  have jacket : Jacket u.rig.high u.budget u.sol tolIn := {
    slope := h.slope
    funds := h.sol_funds.mono (by price [h.stage.lt, h.stage.nonneg])
    bianchi := h.good.div_ein scale
    lam := by rw [h.lineup.lam]; exact h.lam.embed _
    f := by rw [h.lineup.f]; exact fun i => (h.f i).embed _
  }
  have base := bottom_fields u.rig.high h.good h.lineup.base
  have f : (lower u.budget 1).vec tolIn (u.sol.F u.full) := by
    apply lower_iff.mpr
    intro s hs
    rcases eq_or_ne s ∅ with rfl|ne
    · have e : coeffV (u.sol.F u.full) ∅ = u.actual.F D.onDual := bottom_eq _ base.F
      rw [fare_empty, add_zero, e]
      exact h.F
    · rw [h.mode s ⟨ne, hs⟩]
      exact .zero
  have force := lower_iff.mp (jacket.propagate f)
  have c := covered_wave (a := tolIn+2) h.stage .c (h.home.toDesk.all none _)
    h.lineup.base h.sol_funds (u.sol.C u.full)
    (by rw [bottom_eq _ base.C]; exact h.C.mono (by price))
    (fun j => (h.constraint j).mono (by rw [Pi.one_apply]; price))
    (fun s hs => force s hs.proper)
  exact (jacket.mono (by price)).by_F (by price) (f.mono (by price)) (lower_iff.mpr c)

omit h [Ladder] in
private theorem canonical_pay {x y} (p : u.budget.pay tolIn x)
    (s : y.fst = x.fst) (z : y.snd = 0) : u.budget.pay tolIn y :=
  ⟨s.symm ▸ p.1, z.symm ▸ u.cost.zero'⟩

omit [Ladder] in
theorem lam_rig : u.budget.pay tolIn u.rig.base.lam :=
  canonical_pay h.lam (congrFun h.repositions.same _) h.canonical.1

omit [Ladder] in
theorem f_rig : u.budget.vec tolIn u.rig.base.f :=
  fun i => canonical_pay (h.f i) (congrFun h.repositions.same _) (congrFun h.canonical.2.1 i)

omit [Ladder] in
theorem C_rig : u.budget.vec tolIn (u.rig.base.C D.onDual) := by
  intro i
  apply canonical_pay (h.C i) _ (congrFun h.canonical.2.2 i)
  have c : (u.rig.base.C D.onDual i).fst = u.rig.base.fst.C D i :=
    (u.rig.good.fst_link D).C i
  rw [c, h.repositions.same]
  symm
  exact (h.actual.toGood.fst_link D).C i

theorem clean_C : (lower u.budget 1).vec (tolIn+20) ((u.clean U).C u.full) := by
  apply lower_iff.mpr
  intro s hs
  rcases eq_or_ne s ∅ with rfl|ne
  · have base := bottom_fields u.rig.high h.clean_good h.clean_lineup.base
    rw [bottom_eq _ base.C, fare_empty]
    exact h.C_rig.mono (by price)
  rw [h.keep ⟨ne, hs⟩]
  exact lower_iff.mp h.actual_seal.C s hs

theorem clean_jacket : Jacket u.rig.high u.budget (u.clean U) tolIn where
  slope := h.slope
  funds := (carry.funded ((h.home.ticket none).clean_funds h.vector)).mono
    (by price [h.stage.lt, h.stage.nonneg])
  bianchi := h.clean_good.div_ein (h.clean_lineup.scaled h.scaled u.rig.high.diff_C)
  lam := by rw [h.clean_lineup.lam]; exact h.lam_rig.embed _
  f := by rw [h.clean_lineup.f]; exact fun i => (h.f_rig i).embed _

omit h [Ladder] in
private theorem send {x : Sheet R} {t A v}
    (s : W.Slope 2 D) (g : x.Funded W 2)
    (e : W.vec (tolIn+20) A) (cv : W.vec 0 v) (ct : W.vec tolIn t) :
    W.vec (tolIn+30) (A + lieTen D v A - x.linEin D (Sheet.wave t)) := by reckon

private theorem clean_ein : (lower u.budget 1).vec (tolIn+30) ((u.clean U).ein u.full) := by
  rw [h.correct_ein.eq]
  have c : (lower u.budget 1).vec 0 (u.sail U) := lower_carry.same_vec h.sailor
  have t : (lower u.budget 1).vec tolIn (atTop (pairVar 0 (u.answer U).lift)) := lower_top _
  with_reducible_and_instances
    exact send h.clean_jacket.diff h.clean_jacket.cheap h.actual_seal.ein c t

/-- Covariance and the constraint preservation then give the clean seal. -/
theorem clean_seal : Seal u.rig.high u.budget (u.clean U) slack :=
  (h.clean_jacket.mono (by price)).by_ein (by price) h.clean_ein
    (h.clean_C.mono (by price))

omit h in
private theorem equations {a} {b : Sheet R[ε]} {x}
    (s : Seal u.rig.high u.budget x a) (z : coeffV x ∅ = b) (le : a ≤ slack) :
    u.Equations b (bill u.rig.high x) :=
  ⟨release (s.matching z) (by price), release (s.divergence z) (by price)⟩

/-- Correctness certificate conditional on the sharp estimate. -/
theorem correct
    (sharp : ∀ {v r q}, u.Local e d v r → u.Clear e v r q →
      Weather.Report e (u.view v r) q.leadPair q.shiftPair (u.rig.force (u.clean U))) :
    u.Correct e d (u.answer U) where
  cost := h.paid
  force := rfl
  sameF := by dsimp only [answer, bill]; exact nom (u := u) h.meet.F
  sameP := by dsimp only [answer, bill]; exact nom (u := u) h.meet.ein
  sameG := by dsimp only [answer, bill]; exact nom (u := u) h.meet.C
  actual := equations h.actual_seal h.lineup.base (by price)
  canon := equations h.clean_seal h.clean_lineup.base le_rfl
  covariance := by
    have p := h.clean_seal.covariance (t := pairVar 0 (u.answer U).lift)
      h.clean_lineup.base h.actual_seal (by price)
      h.sailor h.sail_base h.correct_ein
    exact release p (by price)
  mute {_ _ _} l := (h.visit l).mute _
  sharp := sharp

end Ready

/-! ## Local smallness of proper coefficients -/

namespace Visit

variable {v : Option Bool → Worth R} {r : ℝ}
variable (k : u.Visit U e d v r) (i : Option Bool)
include k

theorem from_budget : Carry u.budget ((v i).dual (lid r)) variationGap :=
  (k.inherit_cost i).dual (by price) (by price)

theorem tiny_lam : ((v i).dual (lid r)).pay (-200) u.rig.base.lam :=
  ((k.from_budget i).pay k.lam_rig).mono (by price)

theorem tiny_f : ((v i).dual (lid r)).vec (-200) u.rig.base.f :=
  ((k.from_budget i).vec k.f_rig).mono (by price)

variable {s : Chord}

private theorem tiny {z : ι → Band R[ε]} (h : (lower u.budget 1).vec slack z)
    (hs : s ≠ univ) :
    ((v i).dual (lid r)).vec (-200) (coeffV z s) :=
  ((k.from_budget i).vec (lower_iff.mp h _ hs)).mono (by price [fare_unit s])

theorem tiny_F (hs : s ≠ univ) :
    ((v i).dual (lid r)).vec (-200) (coeffV ((u.clean U).F u.full) s) :=
  k.tiny i k.clean_seal.F hs

theorem tiny_C (hs : s ≠ univ) :
    ((v i).dual (lid r)).vec (-200) (coeffV ((u.clean U).C u.full) s) :=
  k.tiny i k.clean_seal.C hs

theorem tiny_ric (hs : s ≠ univ) :
    ((v i).dual (lid r)).vec (-200) (coeffV ((u.clean U).ric u.full) s) :=
  k.tiny i k.clean_seal.ric hs

/-- The amplitudes may be expensive away from their own ray. -/
theorem rough (j : Slot) :
    ((v i).dual (lid r)).vec 300 (u.rig.amp (u.clean U) j) := by
  have c := pieces.mp ((k.home.ticket none).clean_funds k.toReady.vector).metric {j}
  rw [fare_slot, Pi.one_apply, zero_add] at c
  have b : Carry (u.cost.dual 256) ((v i).dual (lid r)) 256 :=
    (k.inherit_cost i).dual (by price) (by price)
  have s := k.canon i le_rfl
  exact ((b.vec c).smul s.sized.inv_h).mono (by price [s.lt, s.nonneg])

end Visit
end Engine

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
