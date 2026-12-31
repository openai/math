module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Mass

/-!
# Label rotation and node geometry

Geometry, volume factors, and scale accounting for the nodes on a
folding route.

## The angular variable in folding

Revolution of meridian placements. The conventions (area before z,
eigendirections as the coordinate frame in the covering torus,
angles measured in turns) combine to give a particularly simple
signed Jacobian.
-/

open OAI.Analysis.AsymptoticField.ConormalBounds OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FoldingLayer
open Analysis.AsymptoticField Meridian Long Set Filter
open scoped FastCol

variable [Scale]

private lemma half {x : 𝓡} (h : 1 / 2 ≤ x) : 1 ≤ ‖x‖ := by
  simpa only [norm_div, norm_one, norm_ofNat_col, div_one] using norm_mono one_half_pos.le h

lemma revolve_eq (p : Plane) (θ : 𝓡) :
    revolve p θ = polar p.2 (2 * cpi * θ) p.1 := rfl

lemma area_revolve {p : Plane} (hp : 0 ≤ p.1) (θ : 𝓡) :
    area (revolve p θ) = p.1 := area_polar _ _ hp

@[simp] lemma revolve_two (p : Plane) (θ : 𝓡) : revolve p θ 2 = p.2 := rfl

lemma revolve_eq_iff {p q : Plane} {θ φ : 𝓡} (hp : 0 < p.1) (hq : 0 < q.1) :
    revolve p θ = revolve q φ ↔ p = q ∧ θ - φ ∈ cInt := by
  rw [revolve_eq, revolve_eq, polar_eq hp hq, wave_eq_wave, ← mul_sub,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero cpi_ne_zero)]
  constructor
  · exact fun ⟨hz, h, hx⟩ => ⟨Prod.ext hx hz, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h, rfl⟩

lemma revolve_act (g : O2) (p : Plane) (θ : 𝓡) :
    revolve p (g.turn + g.sign * θ) = g.act (revolve p θ) := by
  let x : AsymptoticVector3 := ![csqrt (2 * p.1), 0, p.2]
  have key (k : O2) : revolve p k.turn = k.act x := by
    funext i
    fin_cases i <;>
      simp [revolve, O2.act_apply, O2.act2_zero, O2.act2_one, x,
        O2.cos, O2.sin, mul_comm]
  change revolve p (g * O2.proper θ).turn = g.act (revolve p (O2.proper θ).turn)
  rw [key, key, O2.mul_act]

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {P : X → Plane} {θ : X → 𝓡} {S : Set X}

lemma ni_revolve (hp : NearlyInternalOn P S) (ht : NearlyInternalOn θ S) :
    NearlyInternalOn (fun x => revolve (P x) (θ x)) S := by
  have hr := ((NearlyInternalOn.const 2).mul hp.fst).csqrt
  have ha := (NearlyInternalOn.const (2 * cpi)).mul ht
  refine NearlyInternalOn.pi fun i => ?_
  fin_cases i
  · exact hr.mul ha.ccos
  · exact hr.mul ha.csin
  · exact hp.snd

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {x dx : X}

lemma reg_revolve (hp : RegularOn P S) (ht : RegularOn θ S)
    (ha : ∀ x ∈ S, 0 < (P x).1) :
    RegularOn (fun x => revolve (P x) (θ x)) S :=
  Asymptotic.RegOn.polar hp.snd ((RegularOn.const _).mul ht) hp.fst ha

lemma cd_revolve {dp dt} (hp : HasRegularDerivAlongAt x dx P dp)
    (ht : HasRegularDerivAlongAt x dx θ dt)
    (ha : 0 < (P x).1) :
    HasRegularDerivAlongAt x dx (fun y => revolve (P y) (θ y))
      (polarVec (revolve (P x) (θ x)) dp.2 (2 * cpi * dt) (dp.1 / (2 * (P x).1))) :=
  Asymptotic.CDAt.polar hp.snd (by jets; ring) hp.fst ha

lemma jet_revolve (hp : JetBound S P x 1) (ht : PositiveOrderJetBound S θ x {v | ‖v‖ ≤ 1})
    (ha : 0 < (P x).1) (hn : 1 ≤ ‖(P x).1‖) :
    JetBound S (fun y => revolve (P y) (θ y)) x 1 := by
  have h : PositiveOrderJetBound S (fun y => 2 * cpi * θ y) x {v | ‖v‖ ≤ 1} :=
    ht.const_smul (2 * cpi) fun v hv => by
      change ‖2 * cpi * v‖ ≤ 1
      simpa only [norm_mul, norm_ofNat_col, norm_cpi, one_mul, mem_ofPred] using hv
  have hxy := Polar.cjet_xy (z := fun y => (P y).2) (hp.fst.mono hn) ha h
  rw [le_antisymm hp.fst.norm hn, Real.sqrt_one] at hxy
  refine JetBound.pi zero_le_one fun i => ?_
  fin_cases i
  · exact hxy.1
  · exact hxy.2
  · exact hp.snd

end

lemma det_revolve {P : Lab → Plane} {x : Lab} (h : RegularAt P x) (ha : 0 < (P x).1) :
    (jacobianWithin univ (fun y => revolve (P y) (y 1)) x).det =
    2 * cpi * wedge (dirDerivWithin univ (asymptoticUnitVec 0) P x)
      (dirDerivWithin univ (asymptoticUnitVec 2) P x) := by
  let F : Lab → AsymptoticVector3 := fun y => ![(P y).2, 2 * cpi * y 1, (P y).1]
  have d (v : Lab) : HasRegularDerivAlongAt x v F ![(dirDerivWithin univ v P x).2,
    2 * cpi * v 1, (dirDerivWithin univ v P x).1] := by
    unfold F
    jets [h.cdat v]
    rw [zero_mul, zero_add]
  have g : RegularAt polarize (F x) := Asymptotic.RegAt.polarize RegularAt.id ha
  change (jacobianWithin univ (polarize ∘ F) x).det = _
  rw [jacobianWithin_comp g.diff (d 0).reg.diff, Matrix.det_mul, Polar.det_jacobianWithin_polarize ha,
      Matrix.det_fin_three]
  simp [jacobianWithin_apply, (d _).eqn, wedge, asymptoticUnitVec]
  ring

lemma det_revolve_comp {P : Lab → Plane} {x : Lab} (h : RegularAt P x)
    {g : Plane → Plane} (hg : RegularAt g (P x)) (ha : 0 < (g (P x)).1) :
    (jacobianWithin univ (fun y => revolve (g (P y)) (y 1)) x).det =
    2 * cpi * (jac g (P x) * wedge (dirDerivWithin univ (asymptoticUnitVec 0) P x)
      (dirDerivWithin univ (asymptoticUnitVec 2) P x)) := by
  have key (v) := ((h.cdat v).after g hg).eqn
  rw [det_revolve (hg.comp h) ha, key, key]
  simp only [dirDerivWithin_univ, wedge_fderiv]

/-! ## Placements -/

/-- Label action rotating or reflecting the angle. -/
def turn (g : O2) (x : Lab) : Lab :=
  loc (foot x) (g.turn + g.sign * x 1)

@[simp] lemma foot_turn (g : O2) (x) : foot (turn g x) = foot x :=
  foot_loc ..

@[simp] lemma angle_turn (g : O2) (x) :
    turn g x 1 = g.turn + g.sign * x 1 := rfl

namespace Route
variable {r : Route} {i : 𝓡}

def volume (r : Route) (i : 𝓡) : 𝓡 := 2 * cpi * (r.J * r.lam i)

namespace Good
variable (hr : r.Good)

include hr

lemma ni_place : NearlyInternalOn (Function.uncurry r.place) (r.nodes ×ˢ univ) :=
  ni_revolve (hr.Y_ni.comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.clm foot))
    (fun _ hx => ⟨hx.1, trivial⟩)) (NearlyInternalOn.id.snd.apply 1)

lemma ni_level : NearlyInternalOn (Function.uncurry r.level) (r.nodes ×ˢ univ) :=
  hr.score_ni.comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.clm foot))
    (fun _ hx => ⟨hx.1, trivial⟩)

end Good

lemma turn_place (r : Route) (i) (g : O2) (x) :
    r.place i (turn g x) = g.act (r.place i x) := by
  unfold place
  rw [foot_turn, angle_turn, revolve_act]

lemma axis_level (r : Route) (i) : Axisym (r.level i) :=
  fun _ _ => congrArg (r.score i) (by simp)

lemma jet_foot (x : Lab) :
    PositiveOrderJetBound {v | ‖v‖ ≤ 1} foot x {v | ‖v‖ ≤ 1} :=
  PositiveOrderJetBound.of_clm foot (by simp) fun v hv => (norm_foot_le v).trans hv

namespace At
variable (h : r.At i)
include h

lemma regular_level : Regular (r.level i) :=
  h.score_regular.after (RegularOn.id.clm foot)

lemma per_level : Per (r.level i) := by
  intro x k hk
  unfold level
  rw [map_add, h.score_deck _ hk.1]

lemma even_level (x) : r.level i (blink x) = r.level i x := by
  unfold level; rw [foot_blink, h.score_even]

lemma jet_level (x) : JetBound {v | ‖v‖ ≤ 1} (r.level i) x 1 :=
  (h.score_jet _).comp (jet_foot _)

lemma area_pos (p) : 0 < (r.Y i p).1 :=
  one_half_pos.trans (h.Y_right p)

lemma regular_place : Regular (r.place i) :=
  reg_revolve (h.Y_regular.after (RegularOn.id.clm foot))
    (RegularOn.id.apply 1) (fun _ _ => h.area_pos _)

lemma jet_place_angle {x : Lab} {θ}
    (ht : PositiveOrderJetBound {v | ‖v‖ ≤ 1} θ x {v | ‖v‖ ≤ 1}) :
    JetBound {v | ‖v‖ ≤ 1} (fun y => revolve (r.Y i (foot y)) (θ y)) x 1 :=
  jet_revolve ((h.Y_jet _).comp (jet_foot _)) ht (h.area_pos _) (half (h.Y_right _).le)

lemma jet_place (x) : JetBound {v | ‖v‖ ≤ 1} (r.place i) x 1 :=
  h.jet_place_angle
    (PositiveOrderJetBound.of_clm (.proj 1 : Lab →L[𝓡] 𝓡)
      (by simp) (fun v hv => (norm_le_pi_norm v 1).trans hv))

lemma per_place : Per (r.place i) := by
  intro x k hk
  exact (revolve_eq_iff (h.area_pos _) (h.area_pos _)).mpr
    ⟨by rw [map_add, h.Y_deck _ hk.1], by simpa using hk.2⟩

lemma even_place (x) : r.place i (blink x) = r.place i x := by
  unfold place; rw [foot_blink, h.Y_even, blink_1]

lemma clear_iff {x} : 1 ≤ r.level i x ↔ r.clear i 1 (foot x) :=
  h.score_iff ⟨le_rfl, by norm_num⟩

lemma inj_place {x y} (hx : 1 ≤ r.level i x) (hy : 1 ≤ r.level i y)
    (he : r.place i x = r.place i y) :
    Period (x - y) ∨ Period (x - blink y) := by
  obtain ⟨hY, hθ⟩ := (revolve_eq_iff (h.area_pos _) (h.area_pos _)).mp he
  rcases h.Y_inj (h.clear_iff.mp hx) (h.clear_iff.mp hy) hY with g | g
  · exact .inl ⟨by simpa, hθ⟩
  · exact .inr ⟨by simpa, hθ⟩

lemma det_place {x} (hx : 1 ≤ r.level i x) :
    (jacobianWithin univ (r.place i) x).det = r.volume i := by
  have g : RegularAt (r.Y i) (foot x) := h.Y_regular.regAt univ_mem
  unfold place
  rw [det_revolve_comp (RegularAt.id.clm foot) g (h.area_pos _),
      h.Y_jac (h.clear_iff.mp hx)]
  simp only [dirDerivWithin_univ, foot.fderiv, foot_ce0, foot_ce2, wedge_eu_ev,
    mul_one, volume]

lemma dirDerivWithin_place (x v) :
    let p := foot x
    let d := dirDerivWithin univ (foot v) (r.Y i) p
    dirDerivWithin univ v (r.place i) x =
      polarVec (r.place i x) d.2 (2 * cpi * v 1) (d.1 / (2 * (r.Y i p).1)) :=
  (cd_revolve
    ((HasRegularDerivAlongAt.id.clm foot).after (r.Y i) (h.Y_regular.regAt univ_mem))
    (HasRegularDerivAlongAt.id.apply 1) (h.area_pos _)).eqn

lemma dirDerivWithin_place_spin (x) :
    dirDerivWithin univ (asymptoticUnitVec 1) (r.place i) x = (2 * cpi) • O2.spin (r.place i x) := by
  rw [h.dirDerivWithin_place, foot_ce1, dirDerivWithin_univ, map_zero]
  funext j
  fin_cases j <;> simp [polarVec_zero, polarVec_one, asymptoticUnitVec]

end At
end Route

/-!
## Symmetry in fold labels

Rotation/reflection acts in label coordinates by an affine map. It preserves
the deck action (up to reflecting angular periods), the conormal fields (up
to sign), and volume and meridional averaging.
-/

/-- Linear part of `turn`. -/
def turnL (g : O2) : Lab →L[𝓡] Lab :=
  locL.comp (foot.prod (g.sign • .proj 1))

section
variable (g : O2) (x y : Lab)

@[simp] lemma turnL_foot : foot (turnL g x) = foot x := by
  simp [turnL, locL_apply]

@[simp] lemma turnL_angle : turnL g x 1 = g.sign * x 1 := by
  simp [turnL, locL_apply]

@[simp] lemma turnL_ce0 : turnL g (asymptoticUnitVec 0) = asymptoticUnitVec 0 :=
  lab_ext (by simp) (by simp [asymptoticUnitVec])

@[simp] lemma turnL_ce1 : turnL g (asymptoticUnitVec 1) = g.sign • asymptoticUnitVec 1 :=
  lab_ext (by simp) (by simp [asymptoticUnitVec])

@[simp] lemma turnL_ce2 : turnL g (asymptoticUnitVec 2) = asymptoticUnitVec 2 :=
  lab_ext (by simp) (by simp [asymptoticUnitVec])

@[simp] lemma norm_turnL : ‖turnL g x‖ = ‖x‖ := by
  simp [turnL, locL_apply, norm_loc]
  conv_rhs => rw [← loc_foot x, norm_loc]

lemma turn_add : turn g (x + y) = turn g x + turnL g y :=
  lab_ext (by simp) (by simp [mul_add, add_assoc])

lemma turn_eq : turn g x = turn g 0 + turnL g x := by
  simpa only [zero_add] using turn_add g 0 x

@[simp] lemma turn_blink : turn g (blink x) = blink (turn g x) :=
  lab_ext (by simp) (by simp)

lemma turn_mul (g h : O2) (x) : turn (g * h) x = turn g (turn h x) :=
  lab_ext (by simp) (by simp [mul_add, add_assoc, mul_assoc])

@[simp] lemma turn_one : turn 1 x = x := lab_ext (by simp) (by simp)

@[simp] lemma turn_inv : turn g (turn g⁻¹ x) = x := by rw [← turn_mul]; simp

@[simp] lemma inv_turn : turn g⁻¹ (turn g x) = x := by rw [← turn_mul]; simp

lemma turn_proper (θ : 𝓡) (x) : turn (O2.proper θ) x = x + θ • asymptoticUnitVec 1 :=
  lab_ext (by simp) (by simp [asymptoticUnitVec, add_comm])

end

lemma turn_loc (g : O2) (p) (θ) :
    turn g (loc p θ) = loc p (g.turn + g.sign * θ) := by simp [turn]

lemma Period.turnL {x} (hx : Period x) (g : O2) : Period (turnL g x) := by
  constructor
  · simpa using hx.1
  · rw [turnL_angle]
    rcases g.sign_cases with h | h
    · simpa [h] using hx.2
    · rw [h, neg_one_mul]; exact neg_mem hx.2

lemma Per.turn {Z : Type} {f : Lab → Z} (hp : Per f) (g : O2) :
    Per (fun x => f (turn g x)) := by
  intro x h hh
  dsimp only; rw [turn_add]; exact hp _ _ (hh.turnL g)

lemma Axisym.turn {Z : Type} {f : Lab → Z} (hf : Axisym f) (g : O2) (x) :
    f (turn g x) = f x :=
  hf.foot_eq (foot_turn ..)

@[simp] lemma Route.turn_level (r : Route) (i) (g : O2) (x) :
    r.level i (turn g x) = r.level i x :=
  (r.axis_level i).turn ..

@[fun_prop] lemma ni_turn {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {D : Set X} {g : X → O2} {f : X → Lab} (hg : NearlyInternalOn g D) (hf : NearlyInternalOn f D) :
    NearlyInternalOn (fun x => turn (g x) (f x)) D :=
  niOn_loc (hf.clm foot)
    ((NearlyInternalOn.turn hg).add ((NearlyInternalOn.sign_o2 hg).mul (hf.apply 1)))

lemma regular_turn (g : O2) : Regular (turn g) := by
  rw [funext (turn_eq g)]
  exact (RegularOn.const _).add (RegularOn.id.clm _)

lemma fderiv_turn (g : O2) (x) : fderiv 𝓡 (turn g) x = turnL g := by
  rw [funext (turn_eq g), fderiv_const_add, ContinuousLinearMap.fderiv]

lemma jet_turn (g : O2) (x) :
    PositiveOrderJetBound {d | ‖d‖ ≤ 1} (turn g) x {d | ‖d‖ ≤ 1} := by
  rw [funext (turn_eq g)]
  simp_rw [add_comm (turn g 0)]
  exact PositiveOrderJetBound.affine (turnL g) _ (by simp) fun v hv => by simpa

section

variable {b : Lab → 𝓡}

lemma turnL_leaf (h : Axisym b) (g : O2) (x) :
    turnL g (leaf b x) = leaf b (turn g x) := by
  unfold leaf
  rw [h.turn]
  exact lab_ext (turnL_foot ..) (by rw [turnL_angle]; exact mul_zero _)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {f : Lab → Y} (hf : Regular f) (g : O2)
include hf

lemma fderiv_comp_turn (x v) :
    fderiv 𝓡 (fun x => f (turn g x)) x v =
      fderiv 𝓡 f (turn g x) (turnL g v) := by
  rw [fderiv_fun_comp _ (hf.regAt univ_mem).diff ((regular_turn g).regAt univ_mem).diff,
      fderiv_turn]
  rfl

lemma vv_turn (x) :
    vv (fun x => f (turn g x)) x = vv f (turn g x) := by
  unfold vv cv
  rw [fderiv_comp_turn hf, turnL_ce2]

omit hf

private lemma turn_letters (hb : Axisym b) (K : 𝓡) {w} (hw : w ∈ alf b K) :
    ∃ a : 𝓡, ‖a‖ ≤ 1 ∧ ∀ y, turnL g (w y) = a • w (turn g y) := by
  simp only [alf, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨1, by simp, by simp [turnL_leaf hb]⟩
  · exact ⟨g.sign, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩

lemma turn_coMap (hb : Axisym b) (K : 𝓡) (x) :
    CoMap (alf b K) (alf b K) (turn g) x where
  reg := (regular_turn g).regAt univ_mem
  map w hw := by
    obtain ⟨a, ha, h⟩ := turn_letters g hb K hw
    have e : cv w (turn g) = fun y => a • w (turn g y) := by
      funext y
      rw [cv, fderiv_turn, h]
    rw [e]; exact .smul (coAt_const ha) (.of_mem ⟨w, hw, rfl⟩)

lemma Con.turn [ModelVectorSpace Y Y₀] {K A} (hf : Con b K f A) (hb : Axisym b) (g : O2) :
    Con b K (fun x => f (turn g x)) A where
  reg := hf.reg.after (regular_turn g)
  per := hf.per.turn g
  co x := (hf.co _).comp (turn_coMap g hb K x)

end

lemma av_turn (f : Lab → 𝓡) (g : O2) (θ) :
    av (fun x => f (turn g x)) θ = av f (g.turn + g.sign * θ) := by
  simp [av, turn_loc]

private lemma intervalIntegral_orient (g : O2) {f : 𝓡 → 𝓡}
    (hf : NearlyInternal f) (hp : Function.Periodic f 1) :
    intervalIntegral 0 1 (fun θ => f (g.turn + g.sign * θ)) = intervalIntegral 0 1 f := by
  have h := intervalIntegral_affine (c := g.turn) (d := g.sign) (a := 0) (b := 1)
    (hf.mono (subset_univ _))
  rw [zero_mul, add_zero, one_mul] at h
  simp_rw [mul_comm g.sign]
  rcases g.sign_cases with e | e
  · rw [e] at h ⊢
    rwa [one_smul, intervalIntegral_period hf hp] at h
  · rw [e] at h ⊢
    have z := intervalIntegral_period hf hp (g.turn + -1)
    rw [neg_one_smul, intervalIntegral_symm (a := g.turn + -1)
      (hf.mono (subset_univ _)), neg_inj] at h
    rw [h]
    simpa using z

lemma torus_turn {f : Lab → 𝓡} (hf : NearlyInternal f) (hp : Per f) (g : O2) :
    torus.intR (fun x => f (turn g x)) = torus.intR f := by
  rw [torus_eq, torus_eq, unit_int (ni_av (hf.after (regular_turn g).ni)).onSet,
    unit_int (ni_av hf).onSet, funext (av_turn f g)]
  exact intervalIntegral_orient g (ni_av hf) hp.av_periodic

lemma mass_turn {f : Lab → 𝓡} (hf : NearlyInternal f) (hp : Per f) (g : O2) :
    mass (fun x => f (turn g x)) = mass f :=
  congrArg (fun x => Real.sqrt ‖x‖) (torus_turn (hf.pow 2) (hp.map (· ^ 2)) g)

/-!
## Node scales through folding

Cost bookkeeping not specific to the choice of exponents.
-/

namespace Route

lemma src {r : Route} {i} (hi : i ∈ r.steps) : i ∈ r.nodes :=
  ⟨hi.1, hi.2.1, hi.2.2.trans (sub_le_self _ zero_le_one)⟩

lemma dst {r : Route} {i} (hi : i ∈ r.steps) : i + 1 ∈ r.nodes :=
  ⟨add_mem hi.1 (one_mem _), add_nonneg hi.2.1 zero_le_one, le_sub_iff_add_le.mp hi.2.2⟩

variable {r : Route} {i : 𝓡}

namespace At

variable (h : r.At i)
include h

lemma lam_pos : 0 < r.lam i := one_half_pos.trans_le h.lam_bounds.1

lemma norm_lam : ‖r.lam i‖ = 1 :=
  le_antisymm ((norm_mono h.lam_pos.le h.lam_bounds.2).trans_eq (norm_ofNat_col _))
    (half h.lam_bounds.1)

lemma q_pos : 0 < r.q i := zero_lt_one.trans_le h.q_lb

lemma q_ne : r.q i ≠ 0 := h.q_pos.ne'

lemma norm_q_lb : 1 ≤ ‖r.q i‖ := by simpa using norm_mono zero_le_one h.q_lb

lemma norm_q_pos : 0 < ‖r.q i‖ := norm_pos_iff.mpr h.q_ne

lemma norm_q_inv_le : ‖r.q i‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.norm_q_lb

lemma rate_ne {P : 𝓡} (hP : P ≠ 0) : r.rate P i ≠ 0 :=
  mul_ne_zero (mul_ne_zero h.q_ne h.lam_pos.ne') hP

lemma norm_rate (P : 𝓡) : ‖r.rate P i‖ = ‖r.q i‖ * ‖P‖ := by
  rw [rate, norm_mul, norm_mul, h.norm_lam, mul_one]

end At

lemma mono_of_step {w : 𝓡 → 𝓡} (n : NearlyInternalOn w r.nodes)
    (step : ∀ i ∈ r.steps, w i ≤ w (i + 1)) : MonotoneOn w r.nodes := by
  intro i hi j hj hij
  have s : irange i (j - 1) ⊆ r.steps := fun _ hk =>
    ⟨hk.1, hi.2.1.trans hk.2.1, hk.2.2.trans (sub_le_sub_right hj.2.2 _)⟩
  have q := isum_half_open_of_primitive hi.1 hj.1 hij
    (n.mono (fun _ hk => ⟨hk.1, hi.2.1.trans hk.2.1, hk.2.2.trans hj.2.2⟩))
    (f := fun k => w (k + 1) - w k) (fun _ _ => rfl)
  rw [← sub_nonneg, ← q]
  exact isum_nonneg
    ((n.comp (NearlyInternalOn.id.add (NearlyInternalOn.const _)) (fun _ hk => Route.dst (s hk))).sub
      (n.mono fun _ hk => Route.src (s hk)))
    (fun _ hk => sub_nonneg.mpr (step _ (s hk)))

lemma Leg.B_lb' (h : r.Leg i) : 1 ≤ r.B i :=
  le_trans (by norm_num) h.B_lb

lemma Leg.norm_B (h : r.Leg i) : ‖r.B i‖ = 1 :=
  le_antisymm
    (by simpa using VScale.le.norm (v := .poly) h.B_poly)
    (by simpa using norm_mono zero_le_one h.B_lb')

namespace Good

variable (hr : r.Good)
include hr

lemma zero_node : 0 ∈ r.nodes := ⟨zero_mem _, le_rfl, hr.N_pos.le⟩
lemma N_node : r.N ∈ r.nodes := ⟨hr.N_int, hr.N_pos.le, le_rfl⟩

lemma step_of_lt (hi : i ∈ r.nodes) (h : i < r.N) : i ∈ r.steps :=
  ⟨hi.1, hi.2.1, le_sub_iff_add_le.mpr ((cInt_succ_le_iff hi.1 hr.N_int).mpr h)⟩

lemma zero_step : 0 ∈ r.steps := hr.step_of_lt hr.zero_node hr.N_pos

lemma one_le_N : 1 ≤ r.N := sub_nonneg.mp hr.zero_step.2.2

lemma last_step : r.N - 1 ∈ r.steps :=
  ⟨sub_mem hr.N_int (one_mem _), sub_nonneg.mpr hr.one_le_N, le_rfl⟩

lemma norm_N : ‖r.N‖ = 1 := by
  have h : 1 ≤ clog clogN := by
    have he : 0 < fixed (Real.exp 1) := by simpa using fixed_lt.mpr (Real.exp_pos 1)
    simpa [clog_fixed] using (clog_lt_clog he (fixed_lt_clogN _)).le
  refine le_antisymm ((norm_mono hr.N_pos.le
    (le_mul_of_one_le_right hr.N_pos.le h)).trans ?_) ?_
  · simpa using VScale.le.norm (v := .arch) hr.N_size
  · simpa using norm_mono zero_le_one hr.one_le_N

lemma norm_J : ‖r.J‖ = 1 :=
  le_antisymm
    (by simpa using VScale.le.norm (v := .arch) hr.J_small)
    (by simpa using VScale.le.norm (v := .arch) hr.J_fat)

lemma norm_volume (hi : i ∈ r.nodes) : ‖r.volume i‖ = 1 := by
  simp only [volume, norm_mul, norm_ofNat_col, norm_cpi, hr.norm_J, (hr.node hi).norm_lam, one_mul]

lemma ni_volume : NearlyInternalOn r.volume r.nodes :=
  (NearlyInternalOn.const _).mul ((NearlyInternalOn.const _).mul hr.lam_ni)

lemma ni_rate (P : 𝓡) : NearlyInternalOn (r.rate P) r.nodes :=
  (hr.q_ni.mul hr.lam_ni).mul (NearlyInternalOn.const _)

lemma q_mono : MonotoneOn r.q r.nodes :=
  mono_of_step hr.q_ni fun _ hi =>
    (one_le_div (hr.node (src hi)).q_pos).mp (hr.step hi).B_lb'

lemma norm_q_mono : MonotoneOn (fun i => ‖r.q i‖) r.nodes :=
  fun _ hi _ hj hij => norm_mono (hr.node hi).q_pos.le (hr.q_mono hi hj hij)

lemma norm_q_le (hi : i ∈ r.nodes) : ‖r.q i‖ ≤ ‖r.q r.N‖ :=
  hr.norm_q_mono hi hr.N_node hi.2.2

end Good
end Route
end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
