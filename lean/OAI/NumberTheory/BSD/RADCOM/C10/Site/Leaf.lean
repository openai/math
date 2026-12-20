module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Helm
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Comparison
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Pivot
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Pair leaves and their deterministic track
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle.Dial
open C09
open scoped RealInnerProductSpace

variable (d : Dial) (s : Kit)

/-- Full length; equals effective width plus all background fees. -/
def width (j : Leaves s.a) :=
  s.a * wish.diagonal j.1 + (wind s.a d.n).fee j

theorem width_pos (j : Leaves s.a) : 0 < d.width s j :=
  add_pos_of_pos_of_nonneg
    (mul_pos (by exact_mod_cast s.pos) (wish_pd.diagonal_pos _))
    (Edges.fee_nonneg _ _)

/-- Individuals on two sites with centering background. -/
def pair : Individuals (anc Bool) (Leaves s.a) where
  ink := code s.a
  bg := wind s.a d.n
  ind j := {
    ask := fun i =>
      if i.2 = false ∧ j.1 = Sum.inl i.1 then .std 1 else 0
    b := d.width s j
    h := d.width s j
    nonneg := (d.width_pos s j).le
    fits := le_rfl }

abbrev raw := (d.pair s).term s (P Bool)

private theorem pair_asks : (d.pair s).asks = E Bool * mask s.a := by
  apply QMat.ext
  rintro ⟨i,b⟩ j
  change (if b = false ∧ j.1 = Sum.inl i then Signal.std 1 else 0).q = _
  simp [E, QMat.mul_apply, QMat.select_apply, finsum_eq_sum_of_fintype,
    mask_apply, eq_comm]
  cases i <;> cases b <;> simp <;> split <;> simp

private theorem pair_indD : (d.pair s).atom.indD s.a = board s.a := by
  have ha : (s.a : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  refine congrArg HMat.diag (funext fun i => ?_)
  change (d.width s i - (wind s.a d.n).fee i) / s.a = _
  simp [width, ha]

private theorem pair_res (S : Mat) :
    (d.pair s).res s.a (X S) = installed s.a := by
  rw [Individuals.res, pair_indD, pair_asks, HMat.pull_mul, E_pull, installed]
  hmat

theorem raw_steady [s.Law] : (d.raw s).steady := by
  intro U V hu hv
  rw [raw, Individuals.rk_term _ _ hu, Individuals.rk_term _ _ hv, pair_res, pair_res]

private theorem pair_early {S} (h : S ∈ region Bool) :
    (d.pair s).res s.a ((P Bool).before (X S)) = early s.a S := by
  have hx : (X S).PosDef := Pins.Legal.pos h
  rw [early, ← pair_res d s S, Individuals.res, Individuals.res, pair_asks,
    Pins.before_eq _ hx, P_inv h]
  hmat [EP S, R_mul Bool]

private theorem pre {S} (h : S ∈ region Bool) :
    (P Bool).res ((P Bool).before (X S)) = S⁻¹.pull (R Bool) := by
  rw [Pins.res_before_eq _ (Pins.Legal.pos h), P_inv h]

private theorem toll {S} (h : S ∈ region Bool) :
    (P Bool).toll s d.η (X S) = d.weight s * S.det ^ s.a := by
  rw [Pins.toll, pre h, R, HMat.pull_adj]
  change _ / (S⁻¹.select (places Bool)).det ^ s.a = _
  rw [HMat.det_select, HMat.det_inv, inv_pow, div_inv_eq_mul,
    Fintype.card_congr (places Bool), Fintype.card_bool, ← pow_mul, mul_comm s.a]
  rfl

def meter (S : Mat) : ℝ := (d.raw s).swell d.η S / d.factor s

variable [s.Law]

private theorem edge : d.meter s d.corner * d.weight s = volStart s d.n := by
  have h := mem_region d.corner_base
  have h1 : (P Bool).res ((P Bool).before (X d.corner)) = d.η • 1 := by
    have hi : d.corner⁻¹ = d.η • 1 := by
      apply HMat.ext; rw [HMat.mat_inv]; apply QMat.inv_eq_of_mul_eq_one
      simp [corner, smul_smul, d.pos.ne']
    rw [pre h, hi]
    hmat [Radj_mul Bool]
  have hx := Pins.Legal.pos h
  have hz := (d.raw s).rk_ker_critical (.all _) (P Bool).key
    ((PinSplit.all _).legal_before h) ((P Bool).res_before_pos hx)
  rw [Pins.after_before _ hx, h1, funext (pivots_smul_one d.pos.le)] at hz
  rw [meter, Term.swell, Term.leak, Term.erode, hz, sub_zero,
    raw, Individuals.rk_term _ _ h, pair_res, factor, volStart]
  change s.indVol (wind s.a d.n) _ / _ * _ = _
  rw [mul_comm (d.weight s), div_mul_eq_div_div,
    div_mul_cancel₀ _ (d.rate s).ne']

private theorem cap {S} (h : S ∈ region Bool) : d.meter s S ≤ volCap s d.n S := by
  rw [meter, div_le_iff₀ (d.factor_pos s)]
  have hb := (PinSplit.all _).legal_before h
  have he := ((d.pair s).term s (.empty _)).leak_lift h d.pos d.le_one
  rw [Individuals.lift_term _ _ _ rfl,
    Individuals.rk_term _ _ hb, pair_early _ _ h, toll _ _ h] at he
  refine he.trans_eq ?_
  rw [volCap, factor, mul_comm (d.weight s) (scale _), ← mul_assoc (_ / _),
    div_mul_cancel₀ _ (scale_pos s.a).ne', mul_comm _ (d.weight s), mul_assoc]
  rfl

variable [s.OfSky] [s.Calib]

theorem bound {S} (h : S ∈ region Bool)
    (x : QCol Bool) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    let F := ((d.raw s).erode d.η).F (X S) (B Bool * x) t
    F u - F ((drift s.a S).quad x) ≤ volErr s d.n S x * d.factor s := by
  have hz : (d.pair s).asks.adj * (B Bool * x) = 0 := by
    hmat [pair_asks d s, E_B Bool]
  have hr := HMat.nonneg_iff.mp (drift_nonneg (region_pd h) s.a) x
  refine ((d.pair s).F_erode_border d.pos d.le_one h ht hr hu hz).trans_eq ?_
  have hc : (d.pair s).asks.adj * (P Bool).recoil (X S) (B Bool * x) =
      (mask s.a).adj * S⁻¹.mat * x := by
    rw [Pins.recoil, P_inv h, pair_asks]
    hmat [P_B Bool, EP S, R_mul Bool]
  rw [toll _ _ h, pair_early _ _ h, hc, P_drop h, volErr, factor,
    mul_comm (d.weight s) (scale _), ← mul_assoc (_ / _),
    div_mul_cancel₀ _ (scale_pos s.a).ne', mul_comm _ (d.weight s), mul_assoc]
  rfl

theorem track [s.FirstVar] : d.Track s (d.meter s) where
  regular := by
    refine LipAt.locallyLipschitzOn fun S h => ?_
    unfold meter; simp only [div_eq_mul_inv]
    exact ((d.raw s).swell_lip d.η |>.lipAt (isOpen_region.mem_nhds h)).mul (.const _)
  edge := d.edge s
  cap := d.cap s
  slope {S} h := by
    let Z := S - base Bool
    have hz : base Bool + Z = S := add_sub_cancel ..
    have hc : base Bool + Z ∈ region Bool := hz.symm ▸ h
    have hd := (dry.dom ((d.pair s).tray s) Z).mpr hc
    have e := dry.atHelm (d.raw_steady s) d.pos d.le_one hd
    refine ⟨(d.factor s)⁻¹ • dry.helm (d.raw s) d.η Z, ?_, ?_⟩
    · intro Y hY
      have := (e.deriv hY).div_const (d.factor s)
      simp only [Term.dry_mass, ← add_assoc, hz] at this
      rwa [real_inner_smul_left, inv_mul_eq_div]
    · intro x
      have hr := HMat.nonneg_iff.mp (drift_nonneg (region_pd h) s.a) x
      have he := e.cap hd (Term.erode_le _ _) x hr
        (error := volErr s d.n S x * d.factor s)
        (fun t ht => by
          rw [Term.dry_F _ hc x ht ht, Term.dry_F _ hc x ht hr, hz]
          exact d.bound s h x ht ht)
      rw [Term.dry_mass, hz] at he
      rw [meter, HMat.smul_quad, inv_mul_eq_div, div_le_iff₀ (d.factor_pos s),
        add_mul, mul_right_comm (_ / _), div_mul_cancel₀ _ (d.factor_pos s).ne']
      exact he

end OAI.NumberTheory.BSD.RADCOM.C10.Isle.Dial
