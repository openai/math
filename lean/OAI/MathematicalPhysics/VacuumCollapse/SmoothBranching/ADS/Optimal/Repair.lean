module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.OptimalAPITurn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.APIAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Window
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Recovering gauge-dependent fields

We prove `RepairAPI`: bootstrap gain for the phase (given gain for
curvature), and approximate linear parity of the connection (given
that of curvature). Both use the exact recovery formulas in the
retarded gauge.

The first is a direct specialization of the graded estimates in Action.
For the second we can shorten the recovery chain and don't need the
full phase parity, at the expense of losing a derivative relative to
the bootstrap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Repair

set_option autoImplicit false

noncomputable section

section
open scoped PolyFamily RealLinear Ultra.Grow

open Set Ultra Action Action.Energy CEFE Reflection
open scoped FastInstances FastInstances.Normed ContDiff NoPump

variable {d : ℕ} {r t T : Hy ℝ} {f : Hy Script}

abbrev day (t : Hy ℝ) : Box := ⟨t, t+1⟩

lemma day_sub : (day t).Sub (back 1 (t+1)) := .of_forall ⟨(add_sub_cancel_right ..).le,le_rfl⟩

lemma four {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (ESU → E)} {σ : Strength}
    (h : ∀ s : Hy ℝ, Ev (Fits (t-3) (t+1) s) → Cost σ (day s) d u r) :
    Cost σ (long (t+1)) d u r := by
  have z (m : ℝ) (a : 0 ≤ m) (b : m ≤ 3) :
      Cost σ ⟨t+1-(m+1),t+1-m⟩ d u r := by
    apply (h (t-m) (.of_forall ⟨sub_le_sub_left b _, add_le_add_left (sub_le_self _ a) 1⟩)).shrink
    apply Ev.of_forall; intro
    simp only; constructor <;> rlinear []
  have a := z 0 le_rfl (by norm_num)
  have b := z 1 (by norm_num) (by norm_num)
  have c := z 2 (by norm_num) (by norm_num)
  have e := z 3 (by norm_num) le_rfl
  norm_num at a b c e
  exact ((e.glue c).glue b).glue a

section

variable [RM.Period] [RM.Primitive] [StillAPI] [Recovery]

lemma pairing {T : ℝ} {f : Script} (h : Solo T f) : BoundPair T f 0 :=
  have v := phase_variation_of_book background_zero h.toBook
  ⟨fun p hp => ⟨h.good p hp, background_zero.good p⟩, v,
    (gauged_iff v.smooth).mp h.gauged⟩

variable [RM.LocalPWAPI] [Height.System] [Height.API] [Adapter.SplitAPI]

/-- Full-order recovery in the single-scale regime. -/
lemma improve (hd : 12 ≤ d) (pos : Ev (0 < (r : ℝ))) (tiny : r ≺ 1)
    (solo : Ev (Solo T f)) (fit : Ev (Fits 200 T t))
    (curve : ∀ s : Hy ℝ, Ev (Fits (t-100) (t+1) s) → core d s f ≺ r)
    (bound : ∀ s : Hy ℝ, Ev (Fits (t-100) (t+1) s) → silk d s f ≲ r) :
    silk d t f ≺ r := by
  let w := long (t+1)
  have sm : Smooth f := solo.mono fun h => h.smooth
  have wk {s : Hy ℝ} (h : Ev (Fits (t-3) (t+1) s)) : Ev (Fits (t-100) (t+1) s) :=
    h.mono fun e => e.mono (sub_le_sub_left (by norm_num) _) le_rfl
  have m : Mild d r := ⟨hd, pos, by ugrow [tiny]⟩
  have p : Ambient (m.plain r) w f 0 := by
    have hi : Big w (d+1) (paper f) r := four fun s h =>
      ⟨sm.mono cm_paper, bound s (wk h)⟩
    have wide : w.Wide := back_wide (by norm_num)
    have cap := hi.cap wide (by omega)
    refine ⟨wide, back_short, .zero, hi, (hi.down (Nat.zero_le _)).pay ?_, cap,
      (cap.clm vals).clm av⟩
    change r ≲ r * (r / (r * 1^(d+1)) * 1^0)
    simp only [one_pow, mul_one]; ugrow [pos]
  have price : Tiny w d (Height.W f - Height.W 0) r := by
    have s : Smooth (weyl (toRaw f)) :=
      solo.mono fun h => cm_weyl (live_of_book h.toBook).smooth
    have c : Tiny w d (weyl (toRaw f)) r :=
      four fun s' h => ⟨s, (curve s' (wk h)).little⟩
    apply c.congr
    apply Ev.of_forall; intro
    change _ = _ - weyl (toRaw 0)
    rw [toRaw_zero, show weyl still = 0 from rfl, sub_zero]; rfl
  have pair' : Ev (BoundPair (t+1) f 0) :=
    (solo.and fit).mono fun g => (pairing g.1).earlier g.2.2
  have a : silk d t f ≺₀ r := by
    refine ((p.recover tiny (.inr tiny) pair' ?_ price).shrink day_sub).small
    rw [residual_zero]
    simp only [sub_zero]
    apply Cost.zero.eqOn (sm.mono residual_cm)
    filter_upwards [solo,fit] with i hi ht x hx
    have lo : 1 ≤ t+1-4 := by rlinear [ht.1]
    exact (hi.actual x ⟨⟨lo.trans hx.1.1, hx.1.2.trans ht.2⟩, hx.2⟩).symm
  ugrow [a,pos]

end

/-! ## Parity algebra -/

open Action.ReflectionAPI

def over (p : ESU) := ahead (inversion.map p)

lemma z_over (p : ESU) : ESU.z (over p) = ESU.z p := ESU.z_inversion p

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def defect (A : S3 → E → E) (u : ESU → E) (p : ESU) :=
  u p + A p.2 (u (over p))

abbrev TA := turnOne turnAlg
abbrev TB := turnTwo turnAlg
abbrev TC := turnOne turnLor
abbrev TW := turnTwo turnLor

section

variable {A : S3 → E → E}

lemma defect_sub (hA : Action.Turns A d) (u v) :
    defect A (u-v) = defect A u - defect A v := by
  funext p
  simp only [defect, Pi.sub_apply, (hA.lin p.2).map_sub]
  exact sub_add_sub_comm ..

variable [ReflectionAPI]

lemma turnsA : Action.Turns TA 4 := turnOne_turns turnAlg_unit.toTurns
lemma turnsB : Action.Turns TB 6 := turnTwo_turns turnAlg_unit.toTurns
lemma turnsC : Action.Turns TC 4 := turnOne_turns turnLor_unit.toTurns
lemma turnsW : Action.Turns TW 6 := turnTwo_turns turnLor_unit.toTurns

variable [FiniteDimensional ℝ E]

lemma cm_defect (hA : Action.Turns A d) {u} (hu : Cm ESU ∞ u) : Cm ESU ∞ (defect A u) :=
  hu.add (show Cm ESU ∞ (inversion.pull A (u ∘ ahead)) from fun _ =>
    pull_smooth le_rfl hA _ (hu.comp (ESU.cd_shift _) _))

end

/-! ## Retarded gauges respect inversion

Doubling may include a sign. Across the equator, inversion commutes
with the doubling reflection. It continues to the one-sided gauge
formula since it preserves the physical side.
-/

section
variable [ReflectionAPI] [FiniteDimensional ℝ E] {A S : S3 → E → E}

lemma pw_double (hA : Action.Turns A d) (hs : S = A ∨ S = -A) {u} (hu : Cm ESU ∞ u) :
    PW univ (doubled S u) := by
  have h : Cm ESU ∞ (wall.pull A u) := fun _ => pull_smooth le_rfl hA _ (hu _)
  have g : Cm ESU ∞ (wall.pull S u) := by rcases hs with rfl|rfl; exact h; exact h.neg
  exact Twin.pw (a := u) (b := wall.pull S u)
    ⟨fun _ hp => ite_eq_left (le_of_lt hp.2), fun _ hp => ite_eq_right (not_le.mpr hp.2),
      fun _ _ => .of_forall hu, fun _ _ => .of_forall g⟩

omit [FiniteDimensional ℝ E] in
lemma double_pull (hA : Action.Turns A d) (hs : S = A ∨ S = -A) (u) :
    doubled S (inversion.pull A u) = inversion.pull A (doubled S u) := by
  funext p
  simp only [doubled, Reflection.pull]
  rw [show ESU.z (inversion.map p) = _ from ESU.z_inversion p]
  split
  · rfl
  rw [map_comm inversion]
  change S p.2 (A (wall.space _) _) = A p.2 (S (inversion.space _) _)
  rcases hs with rfl|rfl
  · rw [hA.inv, hA.inv]
  · simp only [Pi.neg_apply, (hA.lin p.2).map_neg, hA.inv]

lemma oneSide_defect {H : RM.PhysicalOp E F} {B : S3 → F → F}
    (hg : HalfGain (oneSide H S)) (hH : RM.Retarded H) (he : RM.Reflects H A B)
    (hA : Action.Turns A d) (hs : S = A ∨ S = -A)
    {u} (hu : Cm ESU ∞ u) {p} (hp : p ∈ ESU.half) :
    oneSide H S (defect A u) p = defect B (oneSide H S u) p := by
  have hp' : over p ∈ ESU.half := show 0 ≤ ESU.z (over p) by rw [z_over]; exact hp
  have sm : Cm ESU ∞ (u ∘ ahead) := hu.comp (ESU.cd_shift _)
  have shift : H (doubled S (u ∘ ahead)) (inversion.map p) =
      H (doubled S u) (over p) := hH.shift (pw_double hA hs hu) Real.pi _
  change oneSide H S (u + inversion.pull A (u ∘ ahead)) p = _ + _
  rw [hg.add, Pi.add_apply]
  congr 1
  unfold oneSide
  rw [halfExt_half hp, halfExt_half hp', double_pull hA hs,
    he (pw_double hA hs sm), Reflection.pull, shift]

end

section
variable [RM.Period] [RM.Primitive] [StillAPI] [Recovery]
    [RM.PrimitivePhysical] [ReflectionAPI]

lemma defect_recover {T : ℝ} {f : Script} (h : Solo T f)
    {p} (hp : p ∈ iSlab (Iic T)) (hp' : over p ∈ iSlab (Iic T)) :
    halfC₂ (defect TW (high f)) p = defect TC (pot ∘ f) p ∧
    halfA₂ (defect TB (connDiff (a f))) p = defect TA (a f) p := by
  have v := (pairing h).variation
  have g := (pairing h).gauge
  rw [sub_zero] at v g
  constructor
  · have hC : EqOn (pot ∘ f) (halfC₂ (high f)) (iSlab (Iic T)) := g.potential
    calc
      _ = defect TC (halfC₂ (high f)) p :=
        oneSide_defect gain_halfC₂ RM.retarded_hc₂ RM.reflects_hc₂
          turnsW (.inl rfl) (high_cm h.smooth) hp.2
      _ = _ := by rw [defect, ← hC hp, ← hC hp', defect]
  · have ha : EqOn (a f) (halfA₂ (connDiff (a f))) (iSlab (Iic T)) := recover_conn v g
    calc
      _ = defect TA (halfA₂ (connDiff (a f))) p :=
        oneSide_defect gain_halfA₂ RM.retarded_ha₂ RM.reflects_ha₂
          turnsB (.inr rfl) (connDiff_cm (h.smooth.postcomp av.contDiff)) hp.2
      _ = _ := by rw [defect, ← ha hp, ← ha hp', defect]

end

/-! ## Linear differential and insertions -/

open Action.Height (Gap)
open Action.Adapter (NL)

def curl : NL (Gap × Frm Gap) (Two TAlg) :=
  linear (fun x => d₁ (fun i j =>
    x.2 i j - sum4 fun k => ESU.gamma i j k • x.1 k) +
      w11 TAlg.br ESU.A₀ x.1) (by poly_fam)

lemma linear_apply [FiniteDimensional ℝ E] (L : E → F) (h) (x) :
    linear L h x = L x := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma curl_eq (A : ESU → Gap) (p) :
    connDiff A p = curl (A p, Ed A p) := by
  rewrite [connDiff, Ed₁, curl, linear_apply]
  apply congrArg₂ HAdd.hAdd
  · apply congrArg d₁; rfl
  · rfl

lemma curl_add [GeoExterior] {A B} (ha : Cm ESU ∞ A) (hb : Cm ESU ∞ B) :
    connDiff (A + B) = connDiff A + connDiff B := by
  funext p
  rw [Pi.add_apply, curl_eq, curl_eq, curl_eq,
    Ed_add ((ha p).of_le (by decide)) ((hb p).of_le (by decide)), Pi.add_apply,
    ← map_add, Prod.mk_add_mk]

lemma curl_shift (A) :
    connDiff (A ∘ ahead) = connDiff A ∘ ahead := by
  funext p
  have e : Ed (A ∘ ahead) p = Ed A (ahead p) :=
    funext fun i => Ederiv_shift Real.pi i A p
  rw [Function.comp_apply, curl_eq, curl_eq, e, Function.comp_apply]

omit [NormedSpace ℝ E] in
lemma defect_eq (A : S3 → E → E) (u) : defect A u = u + inversion.pull A (u ∘ ahead) := rfl

lemma curl_defect [GeoExterior] [ReflectionAPI] {A} (ha : Cm ESU ∞ A) :
    defect TB (connDiff A) = connDiff (defect TA A) := by
  have sm : Cm ESU ∞ (A ∘ ahead) := ha.comp (ESU.cd_shift _)
  have st : Cm ESU ∞ (inversion.pull TA (A ∘ ahead)) :=
    fun _ => pull_smooth le_rfl turnsA _ (sm _)
  rewrite [defect_eq, defect_eq, curl_add ha st]
  apply congrArg (_ + ·)
  rw [← curl_shift]
  exact funext fun p => (connDiff_reflect _ ((sm _).of_le (by decide))).symm

def oneOp (I : Tcr) : NL Pot Gap :=
  linear (insertJ₁ I) (by poly_fam)

def twoOp (I : Tcr) : NL Curv (Two TAlg) :=
  linear (map₂ (insertJ I)) (by poly_fam)

lemma one_smooth [GeoExterior] :
    Cm S3 ∞ (fun q => oneOp (ESU.I₀ (0,q))) := by
  refine cm_I₀_snd.postcomp (show ContDiff ℝ ∞ oneOp from ?_)
  refine contDiff_clm_apply_iff.mpr fun x => ?_
  change ContDiff ℝ ∞ (fun I => insertJ₁ I x)
  poly_fam

lemma two_smooth [GeoExterior] :
    Cm S3 ∞ (fun q => twoOp (ESU.I₀ (0,q))) := by
  refine cm_I₀_snd.postcomp (show ContDiff ℝ ∞ twoOp from ?_)
  refine contDiff_clm_apply_iff.mpr fun x => ?_
  change ContDiff ℝ ∞ (fun I => map₂ (insertJ I) x)
  poly_fam

def insertOne (c : ESU → Pot) (p : ESU) :=
  oneOp (ESU.I₀ p) (c p)
def insertTwo (w : ESU → Curv) (p : ESU) :=
  twoOp (ESU.I₀ p) (w p)

section
variable [CovarianceAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma one_turn (p : ESU) (x) :
    oneOp (ESU.I₀ p) (TC p.2 x) = TA p.2 (oneOp (ESU.I₀ (over p)) x) := by
  rw [show ESU.I₀ (over p) = ESU.I₀ (inversion.map p) from rfl,
    oneOp, oneOp, linear_apply, linear_apply, TC, TA,
    CovarianceAPI.insertJ_one_turn inversion, show connSign inversion = 1 from rfl, one_smul]

set_option backward.isDefEq.respectTransparency.types false in
lemma two_turn (p : ESU) (x) :
    twoOp (ESU.I₀ p) (TW p.2 x) = TB p.2 (twoOp (ESU.I₀ (over p)) x) := by
  rw [show ESU.I₀ (over p) = ESU.I₀ (inversion.map p) from rfl,
    twoOp, twoOp, linear_apply, linear_apply, TW, TB,
    CovarianceAPI.insertJ_two_turn inversion, show connSign inversion = 1 from rfl, one_smul]

lemma insertOne_defect (c) :
    defect TA (insertOne c) = insertOne (defect TC c) := by
  funext p
  rw [defect, insertOne, insertOne, insertOne, defect, map_add, one_turn]

lemma insertTwo_defect (w) :
    defect TB (insertTwo w) = insertTwo (defect TW w) := by
  funext p
  rw [defect, insertTwo, insertTwo, insertTwo, defect, map_add, two_turn]

end

/-! ## Connection decompositions

Split the exterior derivative of the phase connection using the
raw equation and the insertion. We do not commute through a nonlinear
connection coefficient.
-/

lemma conn_split (f : Script) :
    a f = conn (toRaw f) - insertOne (pot ∘ f) := by
  funext p
  rw [Pi.sub_apply, conn, Adapter.diff, raw_A, add_sub_cancel_left]
  exact (add_sub_cancel_right _ _).symm

omit [NormedSpace ℝ E] in
lemma defect_congr {A : S3 → E → E} {u v : ESU → E} {p : ESU} (h : u p = v p)
    (g : u (over p) = v (over p)) : defect A u p = defect A v p := by
  rw [defect, defect, h, g]

section
variable [CovarianceAPI] [ReflectionAPI]

lemma defect_conn_split (f : Script) :
    defect TA (a f) + insertOne (defect TC (pot ∘ f)) = Δconn (toRaw f) := by
  rw [conn_split, defect_sub turnsA, insertOne_defect, sub_add_cancel, defect_eq, Δconn]

variable [GeoExterior]

-- Wrapper giving subtraction a stable head symbol across cost estimates.

def minus (u v : ESU → Two TAlg) := u-v

lemma exterior_split {f : Script} (h : Cm ESU ∞ f) :
    defect TB (connDiff (a f)) = minus (defect TB (connDiff (conn (toRaw f))))
      (connDiff (insertOne (defect TC (pot ∘ f)))) := by
  have ha : Cm ESU ∞ (a f) := h.postcomp av.contDiff
  have hc : Cm ESU ∞ (insertOne (pot ∘ f)) :=
    (one_smooth.comp (cd_snd S3.reg)).clm_apply (h.postcomp pot.contDiff)
  have e := curl_add ha hc
  rw [eq_sub_iff_add_eq.mp (conn_split f)] at e
  rw [minus, eq_sub_iff_add_eq.mpr e.symm, defect_sub turnsB, curl_defect hc, insertOne_defect]

variable [StillAPI]

lemma raw_defect {s T : ℝ} {g : Reel} (h : Live s T g)
    {p} (hp : p ∈ iSlab (Icc s T)) (hq : over p ∈ iSlab (Icc s T)) :
    defect TB (connDiff (conn g)) p =
      minus (insertTwo (defect TW (weyl g))) (defect TB (tSquare ∘ conn g)) p := by
  rewrite [minus, ← insertTwo_defect, ← defect_sub turnsB]
  exact defect_congr (h.connDiff hp) (h.connDiff hq)

end

/-! ## Quadratic bills -/

variable {w : Box} {ε : Hy ℝ}

section
variable [Height.System] [Height.API]

lemma quadratic [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {u : Hy (ESU → E)}
    (h : Big w d u ε) (wide : w.Wide) (hd : 6 ≤ d)
    (B : E → E → F) (l : ∀ y, IsLinearMap ℝ (fun x => B x y))
    (r : ∀ x, IsLinearMap ℝ (B x)) :
    Big w d (fun p => B (u p) (u p)) (ε^2) := by
  let L : NL E (NL E F) := linear (fun x => linear (B x) (r x))
    ⟨fun _ _ => ContinuousLinearMap.ext (fun y => (l y).map_add ..),
     fun _ _ => ContinuousLinearMap.ext (fun y => (l y).map_smul ..)⟩
  exact (h.mult h wide hd le_rfl L).pay (by ugrow [])

lemma square_bill {A : Hy (ESU → Gap)} (h : Big w d A ε) (wide : w.Wide) (hd : 6 ≤ d) :
    Big w d (tSquare ∘ A) (ε^2) :=
  quadratic h wide hd (fun x y => two (fun i j => (x i).br (y j)))
    (fun _ => by poly_fam) (fun _ => by poly_fam)

lemma bend_bill [Adapter.SplitAPI] (h : Big w d (paper f) ε) (wide : w.Wide) (short : w.Short)
    (hd : 6 ≤ d) :
    Big w d (bend f) (ε^2) := by
  have hp : Big w d f ε := (h.congr (.of_forall (paper_eq _))).vals'
  have hl := coeff short d grade.smooth_B₀
  exact ((hl.act (hp.clm red) wide hd le_rfl).act (hp.clm pair) wide hd le_rfl).pay (by ugrow [])

end

lemma defect_bill [FiniteDimensional ℝ E] {u : Hy (ESU → E)} {A : S3 → E → E} {n : ℕ}
    (h : Big (day t) d u ε) (h' : Big (day (t+Real.pi)) d u ε)
    (z : Action.Turns A n) :
    Big (day t) d (defect A u) ε :=
  (h.add (h'.around z)).congr (.of_forall (defect_eq _ _).symm)

lemma curl_formula (A) : curl ∘ (fun p => (A p, Ed A p)) = connDiff A := by
  funext p
  rw [Function.comp_apply, curl_eq]

lemma curl_bill {A : Hy (ESU → Gap)} (h : Big w (d+1) A ε) :
    Big w d (connDiff A) ε := by
  apply (((h.down (Nat.le_succ _)).prod h.grad).clm curl).congr
  exact .of_forall (curl_formula _)

section
variable [GeoExterior]

lemma one_bill {c : Hy (ESU → Pot)} (h : Big w d c ε) :
    Big w d (insertOne c) ε :=
  h.stationary_clm one_smooth

lemma two_bill {c : Hy (ESU → Curv)} (h : Big w d c ε) :
    Big w d (insertTwo c) ε :=
  h.stationary_clm two_smooth

end

-- Specialize once to keep definitional equality of subtraction cheap.

lemma sub_forms {u v : Hy (ESU → Two TAlg)}
    (h : Big w d u ε) (g : Big w d v ε) : Big w d (minus u v) ε :=
  h.sub g

/-! ## The parity window -/

lemma margin {t T : ℝ} (h : Fits 10 (T-5) t) {p} (hp : p ∈ iSlab (Icc (t+1-4) (t+1))) :
    p ∈ iSlab (Icc 1 T) ∧ over p ∈ iSlab (Icc 1 T) := by
  have z : (over p).1 = p.1 + Real.pi := rfl
  refine ⟨⟨⟨?_,?_⟩,hp.2⟩, ⟨?_,?_⟩,?_⟩
  · rlinear [hp.1.1,h.1]
  · rlinear [hp.1.2,h.2]
  · rlinear [hp.1.1,h.1,z,Real.pi_pos]
  · rlinear [hp.1.2,h.2,z,Real.pi_le_four]
  · change 0 ≤ ESU.z _
    rw [z_over]
    exact hp.2

variable [Adapter.SplitAPI] [ReflectionAPI]

lemma defect_high (f : Script) :
    defect TW (weyl (toRaw f)) - defect TW (bend f) = defect TW (high f) := by
  rw [show weyl (toRaw f) = _ from W_eq f, ← defect_sub turnsW, add_sub_cancel_right]

variable [CovarianceAPI] [GeoExterior] [StillAPI]
    [RM.Period] [RM.Primitive] [RM.PrimitivePhysical] [Recovery]

/-- Linear recovery through the parity defect. -/
lemma recover
    (solo : Ev (Solo T f))
    (fit : Ev (Fits 10 (T-5) t))
    (curve : Big (long (t+1)) d (defect TW (weyl (toRaw f))) r)
    (bent : Big (long (t+1)) d (defect TW (bend f)) r)
    (sq : Big (long (t+1)) d (defect TB (tSquare ∘ conn (toRaw f))) r) :
    Big (day t) (d+1) (Δconn (toRaw f)) r := by
  have sm : Smooth f := solo.mono fun h => h.smooth
  have both := solo.and fit
  -- Potential from the perturbed raw curvature.
  have u := (curve.sub bent).congr (.of_forall (defect_high _))
  have pot3 : Big (back 3 (t+1)) (d+1) (defect TC (pot ∘ f)) r := by
    apply (u.memory gain_halfC₂ (by norm_num) (by norm_num)).eqOn
    · exact sm.mono fun h => cm_defect turnsC (h.postcomp pot.contDiff)
    filter_upwards [both] with i hi p hp
    obtain ⟨hp,hq⟩ := margin hi.2 (p := p)
      ⟨⟨(sub_le_sub_left (by norm_num) _).trans hp.1.1,hp.1.2⟩,hp.2⟩
    exact (defect_recover hi.1 ⟨hp.1.2,hp.2⟩ ⟨hq.1.2,hq.2⟩).1
  -- Exterior connection equation, then subtract insertion.
  have curl4 : Big (long (t+1)) d (defect TB (connDiff (conn (toRaw f)))) r := by
    apply (sub_forms (two_bill curve) sq).eqOn
    · exact solo.mono fun h => cm_defect turnsB
        (connDiff_cm (cm_conn (live_of_book h.toBook).smooth))
    filter_upwards [both] with i hi p hp
    obtain ⟨hp,hq⟩ := margin hi.2 hp
    exact (raw_defect (live_of_book hi.1.toBook) hp hq).symm
  have ins := one_bill pot3
  have curl3 : Big (back 3 (t+1)) d (defect TB (connDiff (a f))) r :=
    (sub_forms (curl4.shrink (back_sub (by norm_num))) (curl_bill ins)).congr
      (sm.mono fun h => (exterior_split h).symm)
  -- Phase connection, then raw connection.
  have a2 : Big (back 2 (t+1)) (d+1) (defect TA (a f)) r := by
    apply (curl3.memory gain_halfA₂ (by norm_num) (by norm_num)).eqOn
    · exact sm.mono fun h => cm_defect turnsA (h.postcomp av.contDiff)
    filter_upwards [both] with i hi p hp
    obtain ⟨hp,hq⟩ := margin hi.2 (p := p)
      ⟨⟨(sub_le_sub_left (by norm_num) _).trans hp.1.1,hp.1.2⟩,hp.2⟩
    exact (defect_recover hi.1 ⟨hp.1.2,hp.2⟩ ⟨hq.1.2,hq.2⟩).2
  apply Cost.shrink _ day_sub
  exact ((a2.shrink (back_sub (by norm_num))).add
    (ins.shrink (back_sub (by norm_num)))).congr (.of_forall (defect_conn_split _))

variable [Height.System] [Height.API]

lemma turns (hd : 1000 ≤ d) {a : Hy ℝ}
    (start : Ev (10 ≤ (a : ℝ))) (solo : Ev (Solo T f))
    (bound : ∀ s : Hy ℝ, Ev (Fits a T s) → silk d s f ≲ ε)
    (cool : Cool d ε a T (toRaw f)) :
    Optimal.Turns d ε a T (toRaw f) := by
  intro t fit curv
  have wide {s} : (day s).Wide := by unfold Box.Wide day; apply Ev.of_forall; intro; simp; rlinear []
  have short {s} : (day s).Short := by unfold Box.Short day; simp only [add_sub_cancel_left]; ugrow []
  have near {s : Hy ℝ} (h : Ev (Fits (t-3) (t+1) s)) :
      Ev (Fits a T s) ∧ Ev (Fits a T (s+Real.pi)) := by
    rw [← ev_and]
    filter_upwards [fit,h] with i hi hj
    exact ⟨hj.mono (by rlinear [hi.1]) (by rlinear [hi.2]),
      ⟨by rlinear [hi.1,hj.1,Real.pi_pos], by rlinear [hi.2,hj.2,Real.pi_le_four]⟩⟩
  have live := solo.mono fun h => live_of_book h.toBook
  have cv : Big (long (t+1)) (d-1) (defect TW (weyl (toRaw f))) (ε^2) :=
    four fun s h => by
      refine ⟨live.mono (fun g => cm_defect turnsW (cm_weyl g.smooth)), ?_⟩
      simp only [defect_eq, TW]
      exact curv s (h.mono fun e => e.mono (by rlinear []) (by rlinear []))
  have b {s : Hy ℝ} (h : Ev (Fits a T s)) : Big (day s) (d-1) (bend f) (ε^2) := by
    have hp : Big (day s) (d+1) (paper f) ε :=
      ⟨solo.mono (fun g => cm_paper g.smooth), bound s h⟩
    exact bend_bill (hp.down (by omega)) wide short (by omega)
  have q {s : Hy ℝ} (h : Ev (Fits a T s)) :
      Big (day s) (d-1) (tSquare ∘ conn (toRaw f)) (ε^2) := by
    have ha : Big (day s) (d+1) (conn (toRaw f)) ε :=
      ⟨live.mono (fun g => cm_conn g.smooth), cool.connection s h⟩
    exact square_bill (ha.down (by omega)) wide (by omega)
  have ft : Ev (Fits 10 (T-5) t) :=
    (start.and fit).mono fun h => h.2.mono (by rlinear [h.1]) (by rlinear [])
  have got := recover solo ft cv
    (four fun _ h => defect_bill (b (near h).1) (b (near h).2) turnsW)
    (four fun _ h => defect_bill (q (near h).1) (q (near h).2) turnsB)
  exact (got.down (by omega : d ≤ _)).ample

variable [RM.LocalPWAPI]

omit [RM.Period] in
public theorem provider : RepairAPI := by
  -- Any period suffices for these recovery estimates.
  let : RM.Period := ⟨1, le_rfl⟩
  exact {
    improve hd := improve (by omega)
    turns hd _ _ _ _ _ _ := turns hd }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Optimal.Repair.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Repair
