module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Relay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSMark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Tableau
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedGaugeProof

/-!
# The relative-motion integral

Paying the radial weights under integration. The toll converges,
is linear, respects turns and lifts, and is zero for decaying Einstein
variations once it is zero at a suitable finite radius for compact
variations.

On a shell, pair a stationary divergence-free field with a stationary
Lie variation. This gives twice the flux of their boundary current.
We apply this to the Einstein image and to the gauge columns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

open Filter

variable {w : ℝ}

/-! ## Radial price

A bound on r times a radial integrand transfers to the integral.
No price cost even on long ranges: partition according to radial
cost, with arbitrarily fine finite partitions.
-/

def coffer (a b : K) (f : KV 4 → K) : K :=
  ∫ᶻ r in a..b, r^2 * (∫ᶻ n, f (ring r n) ∂kArea2)

theorem ring_radius {r : K} (hr : 0 ≤ r) (n : KS2) : srad (ring r n) = r := by
  rw [ring, srad, ksp_ktx, smul_dotProduct, dotProduct_smul, n.property,
    smul_eq_mul, smul_eq_mul, mul_one, ← pow_two, K.sqrt_sq hr]

theorem ring_zone {r : K} (hr : 3 ≤ r) (n : KS2) : ring r n ∈ extAF w :=
  .inl (by rw [ring_radius (by linarith)]; exact hr)

section
variable {a b : K} {q : ℝ}

theorem box_set (h : a ≤ b) : (boxZ a b).set = Set.Icc a b := by
  rw [boxZ_set_k, Set.uIcc_of_le h]

theorem radius_low (h : mon q ≤ a) : Low q a :=
  (ExactPrice.mon q).low.of_abs_le
    (by rw [abs_of_pos (mon_pos _)]; exact h.trans (le_abs_self a))

theorem radial [GenericTheory] [IntegrationTheory] (ha : 1 ≤ a) (le : a ≤ b)
    {f : K → K} (l : LiftsOn f (Set.Icc a b)) (h : ∀ r ∈ Set.Icc a b, Price q (r*f r)) :
    Price q (integralZ (boxZ a b) f) := by
  apply Price.close
  intro p hp
  let c (j : ℕ) : ℝ := -(j*(q-p))
  have slice (i k : ℕ) (cost : p ≤ c i + (q - c k)) ⦃x z : K⦄
      (hx : a ≤ x) (hz : z ≤ b) (r : x ≤ z)
      (m : mon (c k) ≤ x) (vz : Price (c i) z) :
      Price p (integralZ (boxZ x z) f) := by
    have sub : (boxZ x z).set ⊆ Set.Icc a b := by
      rw [box_set r]; exact Set.Icc_subset_Icc hx hz
    refine (price_integralZ_finite ?_ (l.mono sub) ?_).mono cost
    · rw [boxZ_mass_k]; exact vz.sub (vz.of_le (by linarith) r)
    · intro t ht
      have g := h t (sub ht)
      rw [box_set r] at ht
      have pos := (mon_pos _).trans_le (m.trans ht.1)
      simpa only [mul_div_cancel_left₀ _ pos.ne'] using g.div (radius_low (m.trans ht.1))
  have all j y (hy : a ≤ y) (le : y ≤ b) (v : Price (c j) y) :
      Price p (integralZ (boxZ a y) f) := by
    induction j generalizing y with
    | zero =>
      exact slice 0 0 (by linarith) le_rfl le hy (by simpa [c, mon_zero]) v
    | succ j ih =>
      let x := mon (c j)
      have s := slice (j+1) j (by unfold c; push_cast; linarith)
      rcases le_total x a with xa|xa
      · exact s le_rfl le hy xa v
      rcases le_total y x with yx|xy
      · exact ih _ hy le ((Price.mon _).of_le (by linarith) yx)
      have sub : Set.uIcc a x ∪ Set.uIcc x y ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le xa, Set.uIcc_of_le xy]
        exact Set.union_subset (Set.Icc_subset_Icc le_rfl (xy.trans le)) (Set.Icc_subset_Icc xa le)
      rw [← boxZ_add_k (l.mono sub)]
      exact (ih _ xa (xy.trans le) (.mon _)).add (s xa le xy le_rfl v)
  obtain ⟨t, v⟩ := exists_price b
  obtain ⟨j, r⟩ := exists_nat_gt ((-t)/(q-p))
  exact all j b le le_rfl (v.mono (by unfold c; linarith [(div_lt_iff₀ (by linarith)).mp r]))

variable {f g : KV 4 → K}

theorem coffer_congr (le : a ≤ b)
    (e : ∀ r ∈ Set.Icc a b, ∀ n, f (ring r n) = g (ring r n)) :
    coffer a b f = coffer a b g := by
  apply integralZ_congr
  rw [box_set le]
  exact fun r hr => congrArg (r^2 * ·) (integralZ_congr (fun n _ => e _ hr n))

theorem coffer_zone (ha : 3 ≤ a) (le : a ≤ b) (e : Set.EqOn f g (extAF w)) :
    coffer a b f = coffer a b g :=
  coffer_congr le (fun _ hr n => e (ring_zone (ha.trans hr.1) n))

theorem coffer_linear (a b : K) : IsLinearMap K (coffer a b) where
  map_add _ _ := by simp only [coffer, Pi.add_apply, integralZ_add, mul_add]
  map_smul c _ := by
    simp only [coffer, Pi.smul_apply, smul_eq_mul, integralZ_const_mul]
    rw [← integralZ_const_mul]
    exact integralZ_congr (fun _ _ => mul_left_comm _ c _)

variable [KGeom] [GenericTheory] [KAreaRender]

omit [KGeom] in
private theorem coffer_lifts_aux {I R : Type} [Reps I R] {s : Set I} {F : I → KV 4 → K}
    {t : I → K} (lt : LiftsOn t s)
    (l : LiftsOn (fun a => F a.1 (ring (t a.1) a.2)) (s ×ˢ Set.univ)) :
    LiftsOn (fun i => t i^2 * (∫ᶻ n, F i (ring (t i) n) ∂kArea2)) s :=
  (lt.pow 2).mul (.integralZ_finite (by rw [kArea_set]; exact l))

theorem shell_lifts (l : LiftsOn f (extAF w)) :
    LiftsOn (fun r => r^2 * (∫ᶻ n, f (ring r n) ∂kArea2)) (Set.Ici 3) :=
  coffer_lifts_aux .id (l.comp (ring_lifts.mono (Set.subset_univ _)) (fun _ h => ring_zone h.1 _))

variable [IntegrationTheory]

theorem coffer_lifts {I R : Type} [Reps I R] {s : Set I} {F : I → KV 4 → K}
    (le : 3 ≤ b) (l : LiftsOn (Function.uncurry F) (s ×ˢ extAF w)) :
    LiftsOn (fun i => coffer 3 b (F i)) s := by
  apply LiftsOn.integralZ_finite
  rw [box_set le]
  refine coffer_lifts_aux (F := fun j => F j.1) (.snd .id) ?_
  exact l.comp
    (LiftsOn.id.fst.fst.pair ((LiftsOn.id.fst.snd.pair (.snd .id)).post ring_lifts))
    (fun _ h => ⟨h.1.1, ring_zone h.1.2.1 _⟩)

theorem coffer_sub (ha : 3 ≤ a) (le : a ≤ b) (l : LiftsOn f (extAF w)) :
    coffer 3 b f - coffer 3 a f = coffer a b f :=
  sub_eq_of_eq_add' (boxZ_add_k ((shell_lifts l).mono (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le le]
    exact Set.union_subset (fun _ h => h.1) (fun _ h => ha.trans h.1)))).symm

theorem coffer_price (ha : 3 ≤ a) (le : a ≤ b) (l : LiftsOn f (extAF w))
    (h : ∀ r ∈ Set.Icc a b, ∀ n, Price q (r^3 * f (ring r n))) :
    Price q (coffer a b f) := by
  refine radial (by linarith) le ((shell_lifts l).mono (fun _ e => ha.trans e.1)) (fun r hr => ?_)
  rw [← mul_assoc, ← pow_succ', ← integralZ_const_mul]
  exact sphere_price ((LiftsOn.const _).mul
    (l.comp (((LiftsOn.const r).pair .id).post ring_lifts)
      (fun _ _ => ring_zone (ha.trans hr.1) _))) (h _ hr)

end

/-! ## Convergence of integrable tails -/

def stake (q p : ℝ) : K := max 3 (mon (q-p))

theorem stake_le (q p) : 3 ≤ stake q p := le_max_left ..

section
variable {q p : ℝ}

theorem far_rad {r : K} (h : stake q p ≤ r) {z} (b : Price q (r*z)) : Price p z := by
  have l := radius_low ((le_max_right ..).trans h)
  have pos : 0 < r := lt_of_lt_of_le (by norm_num) ((stake_le ..).trans h)
  simpa only [mul_div_cancel_left₀ _ pos.ne', sub_sub_cancel] using b.div l

structure Tail (w q : ℝ) (f : KV 4 → K) : Prop where
  lifts : LiftsOn f (extAF w)
  price : ∀ r : K, 3 ≤ r → ∀ n, Price q (r^4 * f (ring r n))

variable [KGeom] [GenericTheory] [KAreaRender] [IntegrationTheory]
  {f : KV 4 → K}

theorem Tail.bound (h : Tail w q f) {a b : K} (ha : stake q p ≤ a) (le : a ≤ b) :
    Price p (coffer a b f) :=
  have g := (stake_le ..).trans ha
  coffer_price g le h.lifts (fun r hr n => far_rad (ha.trans hr.1) (by
    rw [← mul_assoc, ← pow_succ']
    exact h.price _ (g.trans hr.1) n))

theorem Tail.approx (h : Tail w q f) (p : ℝ) :
    ∀ᶠ R in atTop, Price p (coffer 3 R f - coffer 3 (stake q p) f) := by
  filter_upwards [eventually_ge_atTop (stake q p)] with R le
  rw [coffer_sub (stake_le ..) le h.lifts]
  exact h.bound le_rfl le

theorem Tail.limit (h : Tail w q f) : ∃ v, LimZ atTop (coffer 3 · f) v := by
  have near p t (le : p ≤ t) : Price p (coffer 3 (stake q p) f - coffer 3 (stake q t) f) :=
    let ⟨_, a, b⟩ := ((h.approx p).and (h.approx t)).exists
    a.sub_symm.sub_trans (b.mono le)
  obtain ⟨v, l⟩ := priced_limit near
  exact ⟨v, fun p => (h.approx p).mono (fun _ b =>
    b.sub_trans (l.sub_price ((eventually_ge_atTop p).mono
      (fun _ e => (near _ _ e).sub_symm))).sub_symm)⟩

end

/-! ## Charge density -/

variable {P : Pilot} {f g : Ten} {q p : ℝ}

theorem charge_left (P : Pilot) (g : Ten) : IsLinearMap K (charge P · g) where
  map_add _ _ := by funext x; simp only [charge, Pi.add_apply, EE.raise_add, EE.add_pair, mul_add]
  map_smul c _ := by
    funext x
    simp only [charge, Pi.smul_apply, EE.raise_smul, EE.smul_pair, smul_eq_mul]
    exact mul_left_comm _ c _

theorem charge_right (P : Pilot) (f : Ten) : IsLinearMap K (charge P f) where
  map_add _ _ := by funext x; simp only [charge, Pi.add_apply, EE.pair_add, mul_add]
  map_smul c _ := by
    funext x
    simp only [charge, Pi.smul_apply, EE.pair_smul, smul_eq_mul]
    exact mul_left_comm _ c _

theorem charge_congr {x : KV 4} {f' g' : Ten}
    (e : f x = f' x) (d : g x = g' x) :
    charge P f g x = charge P f' g' x := by rw [charge, e, d]; rfl

theorem pair_price {a b : KMat 4 4} (h : Price p a) (k : Price q b) :
    Price (p+q) (EE.pair a b) :=
  .sum fun i _ => .sum fun j _ => (h i j).mul (k i j)

section
variable [ToolsTheory]

private theorem charge_lifts_aux {I R : Type} [Reps I R] {s : Set I} {z : I → KV 4}
    {F G : I → Ten} (hp : Okay P w) (l : LiftsOn z s) (m : Set.MapsTo z s (extAF w))
    (h : LiftsOn (fun i => F i (z i)) s) (k : LiftsOn (fun i => G i (z i)) s) :
    LiftsOn (fun i => charge P (F i) (G i) (z i)) s :=
  have v := hp.facts.inv_reg.lifts.comp l m
  (hp.facts.vol_reg.lifts.comp l m).mul
    (.sum fun i _ => .sum fun j _ => (((v.mul h).mul v).entry i j).mul (k.entry i j))

theorem charge_lifts (hp : Okay P w)
    (h : LiftsOn f (extAF w)) (k : LiftsOn g (extAF w)) :
    LiftsOn (charge P f g) (extAF w) :=
  charge_lifts_aux (F := fun _ => f) (G := fun _ => g) hp .id (fun _ => id) h k

variable [AFTheory]

theorem charge_price (hp : Okay P w) {x} (hx : x ∈ extAF w)
    (h : Price p (f x)) (k : Price q (g x)) : Price (p+q) (charge P f g x) := by
  obtain ⟨_, _, r⟩ := exists_cost hp.facts.width hx
  have v := hp.facts.inv.val hx r
  unfold charge EE.raise
  simpa using (hp.facts.vol.val hx r).mul (pair_price ((v.mul h).mul v) k)

theorem charge_tail (hp : Okay P w)
    (l : RegAF w f) (m : RegAF w g)
    (h : BoundAF w 0 2 p f) (k : BoundAF w 0 2 q g) :
    Tail w (p+q) (charge P f g) where
  lifts := charge_lifts hp l.lifts m.lifts
  price r hr n := by
    obtain ⟨s, _, e⟩ := exists_cost hp.facts.width (ring_zone hr n)
    have b := charge_price hp (ring_zone hr n)
      (h.val (ring_zone hr n) e) (k.val (ring_zone hr n) e)
    rw [ring_radius (by linarith)] at e
    exact ((e.price.pow 4).mul b).mono (by push_cast; linarith)

end

section
open Matrix

variable [AxK.Theory] [AFTheory]

theorem charge_turn (hp : Okay P w) {x} (hx : x ∈ extAF w) (z) :
    charge P (turnTen z f) (turnTen z g) x = charge P f g (rot z x) := by
  have e : (rotM z)ᵀ * rotM z = 1 := Kin.Rock.moveM_orth false z
  have j : (rotM z * P.g x * (rotM z)ᵀ).det = (P.g x).det := by
    rw [det_mul_comm, ← Matrix.mul_assoc, e, Matrix.one_mul]
  rw [charge, charge, turnTen, turnTen, EE.Spot.vol, EE.Spot.vol,
    (hp.good.toric _ (extAF_mono hp.width hx)).axial z, j,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_left_inv e]
  simp only [EE.raise, EE.pair_eq_trace, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [← Matrix.mul_assoc]

omit [AFTheory] in
theorem turn_Y (v z) : turnVec z (Y (rot z v)) = Y v := by
  funext x
  rw [turnVec, Y, Y, Matrix.mulVec_smul, yCut, srad_rot, kill_rot, transpose_rotM,
    rotM_mulVec, rot_neg_rot]
  rfl

end

/-! ## Relative-motion pairing -/

/-- Inputs on rigid and cutoff fields, supplied from estimates and expansions. -/
structure Strings (P : Pilot) (w : ℝ) : Prop where
  hp : Okay P w
  motion (v) : VecOK w (Y v)
  lie (v) : ∃ q, BoundAF w 0 2 q (L P (Y v))
  quiet {x} : x ∈ extAF w → srad x < 7 → ∀ v, L P (Y v) x = 0

/-- Tensor in the pairing domain. -/
structure Plays (w : ℝ) (f : Ten) : Prop where
  reg : RegAF w f
  decay : ∃ p, BoundAF w 0 2 p f

theorem toll_left (P : Pilot) (v : KV 4) (R : K) : IsLinearMap K (toll P · v R) where
  map_add f g := by
    change coffer 3 R (charge P (f+g) _) = _
    rw [(charge_left _ _).map_add, (coffer_linear ..).map_add]
    rfl
  map_smul c f := by
    change coffer 3 R (charge P (c • f) _) = _
    rw [(charge_left _ _).map_smul, (coffer_linear ..).map_smul]
    rfl

theorem mark_congr (P : Pilot) (e : Set.EqOn f g (extAF w)) : mark P f = mark P g := by
  funext v
  have h : toll P f v =ᶠ[atTop] toll P g v :=
    (eventually_ge_atTop 3).mono fun _ hr =>
      coffer_zone le_rfl hr (fun _ hx => charge_congr (e hx) rfl)
  unfold mark
  exact congrArg Classical.epsilon (funext fun _ =>
    propext ⟨fun l => l.congr h, fun l => l.congr h.symm⟩)

namespace Strings

section
variable [LinearTheory]

theorem toll_right (s : Strings P w) (f : Ten) {R : K} (h : 3 ≤ R) :
    IsLinearMap K (toll P f · R) where
  map_add u v := by
    have e : Y (u+v) = Y u + Y v := by
      funext; simp only [Y, kill_linear.map_add, Pi.add_apply, smul_add]
    change coffer 3 R (charge P f (L P (Y (u+v)))) =
      coffer 3 R (charge P f _) + coffer 3 R (charge P f _)
    rw [e, ← (coffer_linear ..).map_add, ← (charge_right ..).map_add]
    exact coffer_zone le_rfl h fun _ hx => charge_congr rfl
      (s.hp.linear.L.add (s.motion u).toRegAF (s.motion v).toRegAF hx)
  map_smul c u := by
    have e : Y (c • u) = c • Y u := by
      funext; simp only [Y, kill_linear.map_smul, Pi.smul_apply]; exact smul_comm ..
    change coffer 3 R (charge P f (L P (Y (c • u)))) = c • coffer 3 R (charge P f _)
    rw [e, ← (coffer_linear ..).map_smul, ← (charge_right ..).map_smul]
    exact coffer_zone le_rfl h fun _ hx => charge_congr rfl
      (s.hp.linear.L.smul (s.motion u).toRegAF c hx)

end

theorem mark_of_limit {v a} (h : LimZ atTop (toll P f v) a) : mark P f v = a :=
  (Classical.epsilon_spec ⟨a, h⟩ : LimZ atTop (toll P f v) (mark P f v)).uniq h

variable [AFTheory] [ToolsTheory] [KGeom] [GenericTheory] [KAreaRender] [IntegrationTheory]
  (s : Strings P w)
include s

theorem limit (g : Plays w f) (v) : LimZ atTop (toll P f v) (mark P f v) :=
  let ⟨_, j⟩ := g.decay
  let ⟨_, k⟩ := s.lie v
  Classical.epsilon_spec
    (charge_tail s.hp g.reg (s.hp.facts.L_reg (s.motion v).toRegAF) j k).limit

theorem price (g : Plays w f) {v}
    (h : ∀ r : K, 7 ≤ r → ∀ n, Price q (r^3 * charge P f (L P (Y v)) (ring r n))) :
    Price q (mark P f v) := by
  refine (s.limit g v).price ((eventually_ge_atTop 3).mono fun R hr =>
    coffer_price le_rfl hr (charge_lifts s.hp g.reg.lifts
      (s.hp.facts.L_reg (s.motion v).toRegAF).lifts) ?_)
  intro r rr n
  rcases lt_or_ge r 7 with l|l
  · have a := rr.1
    rw [charge, s.quiet (ring_zone a n) (by rwa [ring_radius (by linarith)]),
      EE.pair_zero, mul_zero, mul_zero]
    exact .zero
  · exact h r l n

theorem add (i : Plays w f) (j : Plays w g) : mark P (f+g) = mark P f + mark P g :=
  funext fun v => mark_of_limit (((s.limit i v).add (s.limit j v)).congr
    (.of_forall fun _ => ((toll_left ..).map_add f g).symm))

theorem smul (i : Plays w f) (c : K) : mark P (c • f) = c • mark P f :=
  funext fun v => mark_of_limit (((s.limit i v).const_smul c).congr
    (.of_forall fun _ => ((toll_left ..).map_smul c f).symm))

variable [LinearTheory]

theorem linear (g : Plays w f) : IsLinearMap K (mark P f) where
  map_add u v := mark_of_limit (((s.limit g u).add (s.limit g v)).congr
    ((eventually_ge_atTop 3).mono fun _ h => ((s.toll_right f h).map_add u v).symm))
  map_smul c u := mark_of_limit (((s.limit g u).const_smul c).congr
    ((eventually_ge_atTop 3).mono fun _ h => ((s.toll_right f h).map_smul c u).symm))

theorem turn [AxK.Theory] [KAreaSym] (g : Plays w f) (z v) :
    mark P (turnTen z f) v = mark P f (rot z v) := by
  let V := Y (rot z v)
  have m := (s.motion (rot z v)).toRegAF
  have e : Set.EqOn (L P (Y v)) (turnTen z (L P V)) (extAF w) := by
    rw [← turn_Y v z]; exact s.hp.linear.turn_L m z
  have l := charge_lifts s.hp g.reg.lifts (s.hp.facts.L_reg m).lifts
  refine mark_of_limit ((s.limit g (rot z v)).congr
    ((eventually_ge_atTop 3).mono fun R h => ?_))
  unfold toll
  apply integralZ_congr
  rw [box_set h]
  intro r hr
  apply congrArg (r^2 * ·)
  have lr : Lifts (fun n => charge P f (L P V) (ring r n)) :=
    l.comp (((LiftsOn.const r).pair .id).post ring_lifts) (fun _ _ => ring_zone hr.1 _)
  refine (Kin.Rock.kArea_move false z lr).symm.trans (integralZ_congr (fun n _ => ?_))
  have a : rot z (ring r n) = ring r (Kin.move false z n) := by
    rw [← rotM_mulVec]
    exact Kin.Rock.moveM_ray false z 0 n r
  rw [← a, ← charge_turn s.hp (ring_zone hr.1 n)]
  exact charge_congr rfl (e (ring_zone hr.1 n)).symm

theorem lifts {I R : Type} [Reps I R] {S : Set I} {F : I → Ten}
    (b : ∀ i ∈ S, RegAF w (F i) ∧ BoundAF w 0 2 q (F i))
    (l : LiftsOn (Function.uncurry F) (S ×ˢ extAF w)) :
    LiftsOn (Function.uncurry (fun i => mark P (F i))) (S ×ˢ Set.univ) := by
  have g i (h : i ∈ S) : Plays w (F i) := ⟨(b i h).1, _, (b i h).2⟩
  have k (v) : LiftsOn (fun i => mark P (F i) v) S := by
    have r := s.hp.facts.L_reg (s.motion v).toRegAF
    obtain ⟨p, d⟩ := s.lie v
    refine .limit fun t => ⟨fun i => toll P (F i) v (stake (q+p) t),
      coffer_lifts (F := fun i => charge P (F i) (L P (Y v))) (w := w)
        (stake_le (q+p) t) (charge_lifts_aux (s := S ×ˢ extAF w) (z := Prod.snd)
        (F := fun a => F a.1) (G := fun _ => L P (Y v)) s.hp
        (.snd .id) (fun _ h => h.2) l (r.lifts.comp (.snd .id) (fun _ h => h.2))),
      fun i h => ((s.limit (g i h) v).sub_price ?_).sub_symm⟩
    exact (charge_tail s.hp (g i h).reg r (b i h).2 d).approx t
  have chosen v : LiftsOn (fun a : I × KV 4 => mark P (F a.1) v) (S ×ˢ Set.univ) :=
    (k v).comp (.fst .id) (fun _ h => h.1)
  refine (LiftsOn.sum (s := Finset.univ)
    (fun j _ => ((LiftsOn.id.snd).apply j).smul (chosen (Pi.single j 1)))).congr ?_
  rintro ⟨i, v⟩ h
  let T := (s.linear (g i h.1)).mk' _
  change ∑ j, v j • T (Pi.single j 1) = T v
  simp only [← map_smul, ← map_sum]
  exact congrArg T (by funext; simp [Pi.single_apply])

end Strings

/-! ## Cutoff argument -/

theorem srad_near [AxK.Theory] {ε : K} (e : 0 < ε) (x : KV 4) :
    ∀ᶠ y in nhdsZ x, |srad y - srad x| < ε := by
  obtain ⟨p, l⟩ := exists_low e.ne'
  filter_upwards [eventually_high_nhdsZ p] with y hy
  have h : High p (srad y - srad x) :=
    let ⟨_, a, b⟩ := hy; ⟨_, a, price_srad_sub b⟩
  simpa only [abs_of_pos e] using h.abs_lt l

theorem A_germ [ToolsTheory] [LinearTheory] [AFTheory] (hp : Okay P w)
    (i : RegAF w f) (j : RegAF w g) {x} (hx : x ∈ extAF w)
    (e : f =ᶠ[nhdsZ x] g) : A P f x = A P g x := by
  obtain ⟨s, _, r⟩ := exists_cost hp.facts.width hx
  have e' : (f-g) =ᶠ[nhdsZ x] (fun _ => 0) :=
    e.mono fun _ h => sub_eq_zero.mpr h
  have z q : AFJet 2 s q (f-g) x := by
    intro n _ v _
    rw [iterZ_congr e', iterZ_const_zero]; exact .zero
  exact eq_of_price fun p => by
    have b := (hp.facts.jetA hx r ((i.sub j).holAt hx) (z (p-2*s))).1
    rwa [sub_add_cancel, hp.linear.A.sub i j hx, Pi.sub_apply] at b

/-- The compact annulus calculation needed to kill mark. -/
def LastChord (P : Pilot) (w : ℝ) : Prop :=
  ∀ {h : Ten} {R}, TenOK w h → 3 ≤ R →
    (∀ n, A P h (ring R n) = 0) → ∀ v, toll P (A P h) v R = 0

namespace Curtain

def mask (R : K) (x : KV 4) : K :=
  K.smoothTransition (3 - srad x / R)

def clip (R : K) (h : Ten) : Ten := fun x => mask R x • h x

variable [AxK.Theory] [AFTheory] [ElemTheory] {R : K}

theorem mask_ok (hw : 0 ≤ w) (r : 0 < R) :
    RegAF w (mask R) where
  lifts := by
    unfold mask
    simp only [div_eq_mul_inv]
    exact ((LiftsOn.const _).sub
      ((model_srad.lifts.mono (Set.subset_univ _)).mul (.const _))).smoothTransition
  hol x hx u a m := by
    obtain ⟨s, _, e⟩ := exists_cost hw hx
    by_cases l : Low (-s) R
    · have b : Hol srad (discAF w x) := by
        rw [discAF_eq e]; exact hol_srad (e.low.mono (by linarith))
      have d : Arc (fun t => 3 - srad (u t)/R) := by
        simp only [div_eq_mul_inv]
        exact .sub (.const _) ((b a m).mul (.const _))
      have p t (h : t ∈ delta) : Price 0 (3 - srad (u t)/R) :=
        (Price.ofNat 3).sub (by simpa using (cost_discAF e hw (m h)).price.div l)
      exact d.smoothTransition fun _ h => (p _ h).sub (p 0 zero_mem_delta)
    · apply (Arc.const 0).congr
      intro t h
      have high : High (-s) R := not_not.mp l
      have high' : High (-s) (3*R) := by simpa using (Price.ofNat 3).mul_high high
      have k := high'.abs_lt (cost_discAF e hw (m h)).low
      rw [abs_of_nonneg (srad_nonneg _)] at k
      exact (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
        ((le_div_iff₀ r).mpr ((le_abs_self _).trans k.le)))).symm

theorem clip_ok (hw : 0 ≤ w) (r : 0 < R) (i : TenOK w f) : TenOK w (clip R f) where
  toRegAF := (mask_ok hw r).smul i.toRegAF
  sta x hx t := by rw [clip, clip, i.sta x hx t, mask, mask, srad_shiftT]
  symm x hx := (i.symm x hx).smul _
  even x hx := by
    rw [EvenAt, clip, clip, i.even x hx, Matrix.mul_smul, Matrix.smul_mul, mask, mask, srad_parity]

omit [AxK.Theory] [ElemTheory] in
theorem clip_bound {d} (b : BoundAF w 0 d q f) : BoundAF w 0 d q (clip R f) := by
  apply BoundAF.of_val
  intro x hx _ r
  have k : Price 0 (mask R x) := Price.smoothTransition _
  simpa [clip] using k.smul (b.val hx r)

variable [ToolsTheory] [LinearTheory]

theorem on_low (hp : Okay P w) (r : 0 < R) (i : TenOK w f) {t}
    (a : 3 ≤ t) (b : t ≤ R) (n) :
    A P (clip R f) (ring t n) = A P f (ring t n) := by
  refine A_germ hp (clip_ok hp.facts.width r i).toRegAF i.toRegAF (ring_zone a n) ?_
  filter_upwards [srad_near r (ring t n)] with y h
  rw [ring_radius (by linarith), abs_lt] at h
  rw [clip, mask, K.smoothTransition.one_of_one_le, one_smul]
  have j : srad y / R ≤ 2 := (div_le_iff₀ r).mpr (by linarith)
  linarith

theorem on_far (hp : Okay P w) (r : 3 ≤ R) (i : TenOK w f) (n) :
    A P (clip R f) (ring (4*R) n) = 0 := by
  have pos : 0 < R := by linarith
  have hx : ring (4*R) n ∈ extAF w := ring_zone (by linarith) n
  refine (A_germ hp (clip_ok hp.facts.width pos i).toRegAF .zero hx ?_).trans
    (hp.linear.A.zero hx)
  filter_upwards [srad_near pos (ring (4*R) n)] with y h
  rw [ring_radius (by linarith), abs_lt] at h
  rw [clip, mask, K.smoothTransition.zero_of_nonpos, zero_smul, Pi.zero_apply]
  exact sub_nonpos.mpr ((le_div_iff₀ pos).mpr (by linarith))

end Curtain

namespace Strings

variable [AFTheory] [ToolsTheory]

theorem a_bound (hp : Okay P w) (r : RegAF w f) (b : BoundAF w 0 0.8 q f) :
    BoundAF w 0 2 (q-(2:ℕ)*w) (A P f) :=
  (hp.facts.A_bound r (b.more r hp.facts.width 2)).decay hp.facts.width (by norm_num)

variable [KGeom] [GenericTheory] [KAreaRender] [IntegrationTheory] [LinearTheory]
  [AxK.Theory] [ElemTheory]

open Curtain

/-- At finite radius a cut-off variation gives zero pairing (compact calculation).
Take R large; up to R the fields agree, and the integral beyond R in either
calculation is small. -/
theorem annuls (s : Strings P w) (last : LastChord P w)
    (i : TenOK w f) (b : BoundAF w 0 0.8 q f) (v) : mark P (A P f) v = 0 := by
  have g : Plays w (A P f) :=
    ⟨s.hp.facts.A_reg i.toRegAF, _, a_bound s.hp i.toRegAF b⟩
  refine eq_of_price (fun p => ?_)
  rw [sub_zero]
  obtain ⟨t, d⟩ := s.lie v
  refine (s.limit g v).price ?_
  filter_upwards [eventually_ge_atTop (stake ((q-(2:ℕ)*w)+t) p)] with R high
  have r := (stake_le ..).trans high
  have pos : 0 < R := by linarith
  have j := clip_ok s.hp.facts.width pos i
  have zero := last j (by linarith) (on_far s.hp r i) v
  have tail := charge_tail s.hp (s.hp.facts.A_reg j.toRegAF)
    (s.hp.facts.L_reg (s.motion v).toRegAF) (a_bound s.hp j.toRegAF (clip_bound b)) d
  have e : Price p (toll P (A P (clip R f)) v (4*R) - toll P (A P (clip R f)) v R) := by
    have le : R ≤ 4*R := by linarith
    exact (coffer_sub r le tail.lifts) ▸ tail.bound high le
  have k : toll P (A P (clip R f)) v R = toll P (A P f) v R :=
    coffer_congr r (fun _ h n => charge_congr (on_low s.hp pos i h.1 h.2 n) rfl)
  simpa only [zero, k, sub_zero] using e.sub_symm

theorem works [KAreaSym] (s : Strings P w) (last : LastChord P w) :
    MarkWorks P w where
  converges r b := s.limit ⟨r, _, b⟩
  price r b := s.price ⟨r, _, b⟩
  annuls := s.annuls last
  lifts := s.lifts
  congr := mark_congr P
  add r b r' b' := s.add ⟨r, _, b⟩ ⟨r', _, b'⟩
  linear {f _} r b :=
    have g : Plays w f := ⟨r, _, b⟩
    ⟨s.smul g, (s.linear g).map_add, (s.linear g).map_smul⟩
  turn r b := s.turn ⟨r, _, b⟩

end Strings

open Matrix

variable {X : Vec}

/-! ## Annulus divergence for stationary currents -/

def spatial (X : Vec) (x : KV 3) : KV 3 := ksp (X (ktx 0 x))

def bill (X : Vec) (R : K) : K :=
  R^2 * (∫ᶻ n, ktx 0 n.val ⬝ᵥ X (ring R n) ∂kArea2)

section

theorem spatial_reg [AFTheory] (hw : 0 ≤ w) (h : RegAF w X) (R : K) :
    RegularZ w (spatial X) (krad ⁻¹' Set.Icc 3 R) := by
  have m : Set.MapsTo (ktx 0) (krad ⁻¹' Set.Icc 3 R) (extAF w) := by
    intro x hx; left; rw [srad, ksp_ktx, ← krad_def]; exact hx.1
  have m' {x} (hx : x ∈ krad ⁻¹' Set.Icc 3 R) :
      Set.MapsTo (ktx 0) (kBall w x) (discAF w (ktx 0 x)) := by
    obtain ⟨s, hs, r⟩ := exists_cost hw (m hx)
    rw [discAF_eq r]
    intro y hy
    change High (w-s) (ktx 0 y - ktx 0 x)
    rw [← ktx_sub, sub_zero]
    exact (High.zero.ktx hy).mono (by linarith)
  constructor
  · have g : LiftsOn (fun x => X (ktx 0 x)) (kThick w (krad ⁻¹' Set.Icc 3 R)) := by
      refine h.lifts.comp (.pi ?_) (fun _ ⟨_, hx, hy⟩ => discAF_subset hw (m hx) (m' hx hy))
      exact Fin.cases (.const _) (fun i => .apply .id i)
    exact .pi fun i => g.apply i.succ
  · exact fun _ hx _ a b => (h.hol _ (m hx) (.ktx (.const _) a) (fun _ t => m' hx (b t))).ksp

theorem spatial_div [ArcTheory] {x : KV 3} (h : HolAt (spatial X) x)
    (sta : StationaryAt X (ktx 0 x)) :
    EE.Spot.div X (ktx 0 x) = ∑ i, difZ (spatial X) x (Pi.single i 1) i := by
  have z : EE.Spot.dv X (ktx 0 x) 0 0 = 0 := by
    change difZ (fun y => X y 0) (ktx 0 x) (Pi.single 0 1) = 0
    refine (difZ_congr_line ?_).trans (difZ_const (X (ktx 0 x) 0) (0:K) 0)
    refine .of_forall fun t => ?_
    have e : ktx 0 x + t • Pi.single 0 1 = shiftT t (ktx 0 x) := by
      funext j
      cases j using Fin.cases <;> simp [shiftT]
    rw [e, sta t]
  rw [EE.Spot.div, Fin.sum_univ_succ, z, zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← h.difZ_apply]
  change difZ (fun y => X y i.succ) (ktx 0 x) (Pi.single i.succ 1) = _
  refine difZ_congr_line (.of_forall fun t => ?_)
  have e : ktx 0 x + t • Pi.single i.succ 1 = ktx 0 (x + t • Pi.single i 1) := by
    funext j
    cases j using Fin.cases <;> simp [Pi.single_apply]
  rw [e]; rfl

theorem bill_spatial (X : Vec) (R : K) : bill X R =
    R^2 • ∫ᶻ n, ∑ i, n.val i • spatial X (R • n.val) i ∂kArea2 := by
  refine congrArg (R^2 * ·) (integralZ_congr fun n _ => ?_)
  rw [dotProduct, Fin.sum_univ_succ, ktx_zero, zero_mul, zero_add]
  rfl

theorem coffer_div [ArcTheory] [AFTheory] [KAnnulus]
    (hw : 0 ≤ w) (h : RegAF w X) (sta : ∀ x ∈ extAF w, StationaryAt X x) {R} (hr : 3 ≤ R) :
    coffer 3 R (EE.Spot.div X) = bill X R - bill X 3 := by
  have s := spatial_reg hw h R
  rw [bill_spatial, bill_spatial, ← kAnnulus_div ⟨_, s⟩ (by norm_num) hr]
  apply integralZ_congr
  rw [box_set hr]
  intro r rr
  refine congrArg (r^2 * ·) (integralZ_congr fun n _ => spatial_div ⟨w, s.hol _ ?_⟩
    (sta _ (ring_zone rr.1 n)))
  have e : krad (r • n.val) = r := by
    simpa only [krad_def, ring, srad, ksp_ktx] using
      ring_radius (show 0 ≤ r by linarith [rr.1]) n
  exact Set.mem_preimage.mpr (e.symm ▸ rr)

theorem bill_zero {R} (h : ∀ n, X (ring R n) = 0) : bill X R = 0 := by
  simp only [bill, h, dotProduct_zero, integralZ_zero, mul_zero]

end

/-! ## Boundary current -/

open Ext.EE.Spot

theorem reg_mv (h : RegAF w f) (k : RegAF w X) : RegAF w (fun x => f x *ᵥ X x) where
  lifts := h.lifts.mulVec k.lifts
  hol _ hx _ a b := (h.hol _ hx a b).mulVecZ (k.hol _ hx a b)

private theorem reg_product {g : Ten} (h : RegAF w f) (k : RegAF w g) :
    RegAF w (fun x => f x * g x) :=
  ⟨h.lifts.mul k.lifts, fun _ hx => (h.hol _ hx).mul (k.hol _ hx)⟩

def densityOf (P : Pilot) (f : Ten) : Ten :=
  fun x => vol P.g x • EE.raise (P.g x)⁻¹ (f x)

def float (P : Pilot) (f : Ten) (X : Vec) : Vec :=
  fun x => densityOf P f x *ᵥ (P.g x *ᵥ X x)

theorem float_zero {x} (h : f x = 0 ∨ X x = 0) : float P f X x = 0 := by
  rcases h with h|h
  · rw [float, densityOf, h, EE.raise_zero, smul_zero, zero_mulVec]
  · rw [float, h, mulVec_zero, mulVec_zero]

section
variable [AFTheory]

private theorem symmAt (hw : 0 ≤ w) (h : RegAF w f)
    (k : ∀ x ∈ extAF w, (f x).IsSymm) {x} (hx : x ∈ extAF w) :
    IsSymmAt f x :=
  ⟨Cal.niceM_zoom.mpr (h.holAt hx), mem_of_superset (extAF_mem hw hx) (fun y => k y)⟩

variable [ToolsTheory]

theorem density_reg (hp : Okay P w) (h : RegAF w f) : RegAF w (densityOf P f) :=
  hp.facts.vol_reg.smul (reg_product (reg_product hp.facts.inv_reg h) hp.facts.inv_reg)

variable [Cal.ZoomTheory] [EE.Theory]

theorem charge_div (hp : Okay P w) (h : TenOK w f) (j : Set.EqOn (D P f) 0 (extAF w))
    (i : RegAF w X) :
    Set.EqOn (charge P f (L P X)) ((2:K) • div (float P f X)) (extAF w) := by
  intro x hx
  have g := hp.facts.metric hx
  have n := (symmAt hp.facts.width h.toRegAF h.symm hx).nice
  have d : IsSymmAt (densityOf P f) x :=
    symmAt hp.facts.width (density_reg hp h.toRegAF)
      (fun y hy => (EE.raise_isSymm (hp.facts.metric hy).isMetric.inv_isSymm
        (h.symm y hy)).smul _) hx
  have z : divDen P.g (densityOf P f) x = 0 :=
    (g.divDen_raise g.isVolumeAt n).trans (by
      rw [show divCov P.g f x = 0 from j hx, mulVec_zero, smul_zero])
  rw [charge, ← EE.smul_pair]
  change EE.pair (densityOf P f x) (lieCov X P.g x) = _
  rw [g.pair_lieCov d (Cal.niceV_zoom.mpr (i.holAt hx)), z, zero_dotProduct, sub_zero]
  rfl

theorem div_variation (hp : Okay P w) (h : TenOK w f) :
    Set.EqOn (D P (A P f)) 0 (extAF w) := by
  intro x hx
  have z : ricci P.g =ᶠ[Cal.hood x] 0 :=
    mem_of_superset (extAF_mem hp.facts.width hx)
      (fun y hy => hp.good.ricci y (extAF_mono hp.width hy))
  exact Reduced.div_lin_vac (hp.facts.metric hx)
    (symmAt hp.facts.width h.toRegAF h.symm hx) z

variable [ArcTheory] [KAnnulus]

theorem conservation (hp : Okay P w) (h : TenOK w f) (j : Set.EqOn (D P f) 0 (extAF w))
    (i : VecOK w X) {R} (hr : 3 ≤ R) :
    coffer 3 R (charge P f (L P X)) = 2 * (bill (float P f X) R - bill (float P f X) 3) := by
  have r : RegAF w (float P f X) :=
    reg_mv (density_reg hp h.toRegAF) (reg_mv hp.facts.reg i.toRegAF)
  have sta x (hx : x ∈ extAF w) : StationaryAt (float P f X) x := by
    intro t
    unfold float densityOf vol
    rw [i.sta x hx t, h.sta x hx t, (hp.good.toric x (extAF_mono hp.width hx)).time t]
  rw [coffer_zone le_rfl hr (charge_div hp h j i.toRegAF), (coffer_linear ..).map_smul,
    coffer_div hp.facts.width r sta hr, smul_eq_mul]

end

/-! ## Y -/

theorem Y_zero (c) {x} (h : srad x ≤ 7) : Y c x = 0 := by
  rw [Y, yCut, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_smul]

theorem Y_face (c n) : Y c (ring 3 n) = 0 :=
  Y_zero _ (by rw [ring_radius (by norm_num)]; norm_num)

theorem Y_far (c) {x} (h : 8 ≤ srad x) : Y c x = kill c x := by
  rw [Y, yCut, K.smoothTransition.one_of_one_le (by linarith), one_smul]

theorem quiet [Cal.ZoomTheory] [AxK.Theory] [LinearTheory]
    (hp : Okay P w) {x} (hx : x ∈ extAF w) (h : srad x < 7) (c) : L P (Y c) x = 0 := by
  have e : (0 : Vec) =ᶠ[Cal.hood x] Y c :=
    (srad_near (sub_pos.mpr h) x).mono fun y hy => (Y_zero _ (by rw [abs_lt] at hy; linarith)).symm
  refine Eq.trans ?_ (hp.linear.L.zero hx)
  unfold L lieCov
  rw [← Cal.hood_self e, ← dv_congr ((Cal.niceV_zoom.mpr (.const _) : Cal.niceV (0 : Vec) x)) e]

theorem Strings.last [Cal.ZoomTheory] [EE.Theory] [AFTheory] [ToolsTheory]
    [ArcTheory] [KAnnulus] (s : Strings P w) : LastChord P w := by
  intro h R i hr van c
  refine (conservation s.hp (s.hp.facts.A_ok i) (div_variation s.hp i) (s.motion c) hr).trans ?_
  rw [bill_zero (fun n => float_zero (.inl (van n))),
    bill_zero (fun n => float_zero (.inr (Y_face c n))), sub_zero, mul_zero]

/-! ## Schwarzschild. Converting the obstruction integral into dial -/

section
variable [ToolsTheory] [KerrK.Theory]

theorem vol_face (n) : vol schwarzPilot.g (ring 3 n) = 1 := by
  have e := ring_radius (show (0:K) ≤ 3 by norm_num) n
  have h : 2 < srad (ring 3 n) := by rw [e]; norm_num
  have j : (0, ring 3 n) ∈ KerrK.outer := ⟨by norm_num, (KerrK.rplus_le _).trans_lt h⟩
  rw [vol, schwarz_eq h, KerrK.det_bl j, KerrK.sigma, e]
  norm_num
  change (K.sqrt |-1|) = 1
  rw [abs_neg, abs_one, K.sqrt_one]

variable [Cal.ZoomTheory] [AxK.Theory]

theorem bill_face (f : Ten) (c) :
    bill (float schwarzPilot f (Y c - kill c)) 3 = -3 * (c ⬝ᵥ dial f) := by
  rw [bill, dot_dial, ← integralZ_const_mul, ← integralZ_const_mul]
  apply integralZ_congr
  intro n _
  have hp := schwarz_okay (show (0:ℝ) ≤ 0 from le_rfl)
  have g := (hp.facts.metric (ring_mem n)).isMetric
  dsimp only
  rw [float, densityOf, vol_face, one_smul, EE.raise, mulVec_mulVec, mul_assoc, g.inv_mul,
    Matrix.mul_one, ← mulVec_mulVec, dotProduct_mulVec, radial_up,
    smul_dotProduct, smul_eq_mul, Pi.sub_apply, Y_face, zero_sub, mulVec_neg, dotProduct_neg,
    tinkle, Kin.Rock.normal]
  ring

variable [EE.Theory] [AFTheory] [LinearTheory] [ArcTheory] [KAnnulus]

theorem schwarz_toll (s : Strings schwarzPilot w)
    (h : TenOK w f) (j : Set.EqOn (D schwarzPilot f) 0 (extAF w))
    {c} (k : VecOK w (kill c)) (e : Set.EqOn (L schwarzPilot (kill c)) 0 (extAF w))
    {R} (hr : 8 ≤ R) :
    toll schwarzPilot f c R = 6 * (c ⬝ᵥ dial f) := by
  have x : VecOK w (Y c - kill c) := Good.sub (k := .v) (s.motion c) k
  have z : bill (float schwarzPilot f (Y c - kill c)) R = 0 :=
    bill_zero fun n => float_zero (.inr (sub_eq_zero.mpr
      (Y_far _ (by rwa [ring_radius (by linarith)]))))
  have le : 3 ≤ R := by linarith
  have a := conservation s.hp h j x le
  change coffer 3 R (charge schwarzPilot f (L schwarzPilot (Y c))) = _
  refine (coffer_zone (w := w) le_rfl le ?_).trans (a.trans ?_)
  · intro y hy
    exact charge_congr rfl (by
      rw [s.hp.linear.L.sub (s.motion c).toRegAF k.toRegAF hy, Pi.sub_apply, e hy,
        Pi.zero_apply, sub_zero])
  · rw [z, bill_face]; ring

end

/-! ## Covectors and variations -/

def liftV (P : Pilot) (X : Vec) : Vec := fun x => (P.g x)⁻¹ *ᵥ X x

section
variable [ToolsTheory]

theorem lift_reg (hp : Okay P w) (h : RegAF w X) : RegAF w (liftV P X) :=
  reg_mv hp.facts.inv_reg h

variable [Cal.ZoomTheory] [EE.Theory] [AFTheory]

theorem lift_lie (hp : Okay P w) (h : RegAF w X) :
    Set.EqOn (L P (liftV P X)) ((2:K) • DeT.symD P.g X) (extAF w) := by
  intro x hx
  have e : X =ᶠ[Cal.hood x] (fun y => P.g y *ᵥ liftV P X y) := by
    refine mem_of_superset (extAF_mem hp.facts.width hx) ?_
    intro y hy
    change X y = P.g y *ᵥ liftV P X y
    rw [liftV, mulVec_mulVec, (hp.facts.metric hy).isMetric.mul_inv, one_mulVec]
  rw [L, (hp.facts.metric hx).lieCov_eq (Cal.niceV_zoom.mpr ((lift_reg hp h).holAt hx))]
  have t : (2:K) * EE.half = 1 := EE.two_mul_half
  ext i j
  simp only [deform, Pi.smul_apply, DeT.symD, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    ← mul_assoc, t, one_mul, nablaCov]
  rw [← dv_congr (Cal.niceV_zoom.mpr (h.holAt hx)) e, Cal.hood_self e]

theorem lift_rev (hp : Okay P w) (h : RegAF w X) :
    Set.EqOn (reverse P (L P (liftV P X))) ((-2:K) • Bstar P X) (extAF w) := by
  intro x hx
  rw [reverse, lift_lie hp h hx, Pi.smul_apply, EE.rev_smul, Bstar, neg_smul_neg]
  rfl

theorem lift_rough [LinearTheory] (hp : Okay P w) (h : RegAF w X) :
    Set.EqOn (B P (L P (liftV P X))) (rough P X) (extAF w) :=
  (hp.linear.D.congr (lift_rev hp h)).trans
    (hp.linear.D.smul (hp.facts.Bstar_reg h) _)

end

open Kin Kin.Rock

theorem dial_reverse [AxK.Theory] (h : Ten) :
    dial (reverse schwarzPilot h) = dial h := by
  funext i
  unfold dial
  apply integralZ_congr
  intro n _
  have e : normal n ᵥ* schwarzPilot.g (ring 3 n) = (3:K) • normal n := by
    rw [bg_eq, ← mulVec_transpose, blk_t, blk_n]
  dsimp only
  rw [reverse, EE.rev, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    show ktx 0 n.val = normal n from rfl,
    dotProduct_mulVec (normal n) (schwarzPilot.g (ring 3 n)), e, smul_dotProduct,
    kill_radial, smul_zero, smul_zero, sub_zero]

end

/-!
# The obstruction estimate

The four harmonic Dirichlet columns and their flux identity at Schwarzschild.
Positive-price comparison of the gauge equation and the compatibility toll.
This gives control of the gauge by the two compatibility defects
(divergence and mark).

* `reed`: combine the four columns; they have an invertible dial matrix.
* `contrast`: if the gauge equation forces a harmonic at leading order,
  that harmonic must vanish at leading order by the toll.
* `show_price`, `obstruction`: control of the gauge and its screen knob.

Comparison is done **on finite annuli**. For a given target price we
go sufficiently far out, where the two compatibility tests on the
right hand side already give control of the toll. For Schwarzschild
the harmonic toll has stabilized exactly. In between, the fields are
compared by estimates only.
-/

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Zoom]

open Filter Matrix

variable {P : Pilot} {w η b q : ℝ} {c : KV 4} {v : Vec}

local notation "S" => schwarzPilot

/-! ## The columns at the base pilot -/

section
variable [AxK.Theory] [AFTheory] [LinearTheory] {f g : Vec} {m n} {u : Vec}

theorem vector_smul (hp : Okay P w) (h : Dirichlet P w f m u) (a : K) :
    Dirichlet P w (a • f) (a • m) (a • u) where
  toVecOK := Good.smul (k := .v) h.toVecOK a
  decay :=
    let ⟨_, t⟩ := h.decay; let ⟨_, i⟩ := exists_price a
    ⟨_, t.const_smul i h.toRegAF⟩
  eq_bulk := (hp.linear.rough.smul h.toRegAF a).trans
    (fun _ hx => congrArg (a • ·) (h.eq_bulk hx))
  eq_trace z := congrArg (a • ·) (h.eq_trace z)

theorem vector_add (hp : Okay P w) (h : Dirichlet P w f m u) (j : Dirichlet P w g n v) :
    Dirichlet P w (f+g) (m+n) (u+v) := by
  simpa using vector_sub hp h (vector_smul hp j (-1))

end

def echoDial (v : Vec) : KV 4 := (-2:K) • dial (Bstar S v)

variable {H : Fin 4 → Bundle .v}

/-- A harmonic with the given trace, reading off its dial. -/
structure Reed (w : ℝ) (H : Fin 4 → Bundle .v) (c : KV 4) (v : Vec) : Prop where
  sol : Dirichlet S w 0 (post c) v
  echo : echoDial v = Flux H *ᵥ c

theorem echo_eq [AxK.Theory] (v : Vec) :
    echoDial v = dial ((2:K) • DeT.symD schwarzPilot.g v) := by
  rw [echoDial, Bstar, dial_linear.map_neg, dial_reverse, neg_smul_neg, dial_linear.map_smul]

/-- Combine columns. -/
theorem reed [AxK.Theory] [AFTheory] [ToolsTheory] [LinearTheory]
    (hw : 0 ≤ w) (h : Card w H) (c : KV 4) : ∃ v, Reed w H c v := by
  have p := schwarz_okay hw
  let prop x := ∃ v, Reed w H x v
  have add {x y} : prop x → prop y → prop (x+y) := by
    rintro ⟨v, i⟩ ⟨u, j⟩
    refine ⟨v+u, ?_, ?_⟩
    · rw [post_linear.map_add]
      simpa only [add_zero] using vector_add p i.sol j.sol
    · rw [mulVec_add, ← i.echo, ← j.echo, echoDial,
        dial_congr (p.linear.Bstar.add i.sol.toRegAF j.sol.toRegAF),
        dial_linear.map_add, smul_add]; rfl
  have smul {x} (a : K) : prop x → prop (a • x) := by
    rintro ⟨v, i⟩
    refine ⟨a • v, ?_, ?_⟩
    · rw [post_linear.map_smul]; simpa using vector_smul p i.sol a
    · rw [mulVec_smul, ← i.echo, echoDial, dial_congr (p.linear.Bstar.smul i.sol.toRegAF a),
        dial_linear.map_smul]; exact smul_comm ..
  have one i : prop (Pi.single i 1) :=
    ⟨H i, ⟨h.ok i, ⟨_, (h.decay i).order (by decide)⟩, h.rough i, h.trace i⟩,
      by rw [echo_eq, mulVec_single_one]; rfl⟩
  have zero : prop 0 := by simpa using smul 0 (one 0)
  change prop c
  rw [show c = ∑ i, c i • Pi.single i 1 by funext; simp [Pi.single_apply]]
  exact Finset.sum_induction _ prop (fun _ _ => add) zero (fun i _ => smul _ (one i))

theorem Reed.recover (h : Reed w H c v) (j : Card w H) (e : Price q (echoDial v)) :
    Price q c := by
  have a : Price 0 (Flux H)⁻¹ := by simpa using j.flux.matrix_invZ j.det.low
  rw [h.echo] at e
  simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr j.det.ne_zero),
    one_mulVec, zero_add] using a.mulVec e

/-! ## Compare any inhomogeneous harmonic problem with the columns -/

structure Close (P : Pilot) (w η : ℝ) : Prop where
  hp : Okay P w
  pos : 0 < η
  metric : BoundAF w 2 0 η (P.g - schwarzPilot.g)

section
variable [AFTheory]

theorem af0_sub {f g : KV 4 → KV 4} {d} (h : BoundAF w 0 d q f) (j : BoundAF w 0 d q g) :
    BoundAF w 0 d q (f-g) :=
  .of_val (fun _ hx _ r => (h.val hx r).sub (j.val hx r))

variable [ToolsTheory] [KinToolsTheory] [KGeom] [DirichletTheory]

theorem Reed.bound (hw : 0 ≤ w) (r : Reed w H c v) (h : Price b c) :
    BoundAF w 2 0.8 b v :=
  (DirichletTheory.works (schwarz_okay hw)).estimate r.sol .zero (post_bound h 2)

variable [LinearTheory] [AxK.Theory]

/-- Suppose the forcing costs q and the trace agrees with the c-column
trace up to cost q. If c costs b and q ≤ b+η then the solution agrees
with the Schwarzschild harmonic up to cost q, with full Dirichlet estimates. -/
theorem Close.contrast (z : Close P w η) (r : Reed w H c v) (h : Price b c)
    {f u : Vec} {a} (j : Dirichlet P w f a u)
    (le : q ≤ b+η) (k : BoundAF w 0 2.8 q f) (g : BoundS 2 q (a - post c)) :
    BoundAF w 2 0.8 q (u-v) := by
  have hw := z.hp.facts.width
  have j' : Dirichlet P w (rough P v - rough S v) (post c) v :=
    ⟨r.sol.toVecOK, r.sol.decay, (fun _ hx => by rw [Pi.sub_apply, r.sol.eq_bulk hx,
      Pi.zero_apply, sub_zero]), r.sol.eq_trace⟩
  have diff := (z.hp.compare (schwarz_okay hw) z.metric).rough_diff
    r.sol.toRegAF (r.bound hw h)
  rw [show (0.8:ℝ)+2+0 = 2.8 by norm_num] at diff
  exact (DirichletTheory.works z.hp).estimate (vector_sub z.hp j j') (af0_sub k (diff.mono le)) g

end

/-! ## Positive-price comparison of obstruction readings -/

private theorem cost_pay {A B C D E E' : KMat 4 4} {s : ℝ} {t t' : K}
    (le : q ≤ b+η) (h : Price b B) (k : Price q (A-B))
    (g : Price s C) (j : Price (η+s) (C-D))
    (l : Price 0 E) (l' : Price 0 E') (m : Price η (E-E'))
    (n : Price 0 t) (n' : Price 0 t') (i : Price η (t-t')) :
    Price (q+s) (t * EE.pair (EE.raise E A) C - t' * EE.pair (EE.raise E' B) D) := by
  have d : Price q (EE.raise E A - EE.raise E' B) := by
    unfold EE.raise
    refine Price.sub_trans (b := E * B * E) ?_ (Price.sub_trans (b := E' * B * E) ?_ ?_)
    · rw [← sub_mul, ← mul_sub]; simpa using (l.mul k).mul l
    · rw [← sub_mul, ← sub_mul]; exact ((m.mul h).mul l).mono (by linarith)
    · rw [← mul_sub]; exact ((l'.mul h).mul m).mono (by linarith)
  have b' : Price b (EE.raise E' B) := by simpa [EE.raise] using (l'.mul h).mul l'
  refine Price.sub_trans (b := t * EE.pair (EE.raise E' B) C) ?_
    (Price.sub_trans (b := t' * EE.pair (EE.raise E' B) C) ?_ ?_)
  · rw [← mul_sub, ← EE.sub_pair]
    simpa using n.mul (pair_price d g)
  · rw [← sub_mul]
    exact (i.mul (pair_price b' g)).mono (by linarith)
  · rw [← mul_sub, ← EE.pair_sub]
    exact (n'.mul (pair_price b' j)).mono (by linarith)

/-- The rigid Killing and cutoff estimates we use. -/
structure Tone (P : Pilot) (w η : ℝ) : Prop extends Close P w η where
  sub : Strings P w
  base : Strings S w
  rep (c : KV 4) : VecOK w (kill c)
  killing (c : KV 4) : Set.EqOn (L S (kill c)) 0 (extAF w)
  lie {c : KV 4} : Price 0 c → BoundAF w 0 2 0 (L P (Y c))
  fee {c : KV 4} : Price 0 c → BoundAF w 0 2 η (L P (Y c) - L S (Y c))

section
variable [ToolsTheory] [LinearTheory] [AFTheory]
    [KGeom] [GenericTheory] [KAreaRender] [IntegrationTheory]

theorem Tone.toll_fee (z : Tone P w η) {f g : Ten}
    (r : RegAF w f) (s : RegAF w g)
    (le : q ≤ b+η) (h : BoundAF w 0 1.8 b g) (j : BoundAF w 0 1.8 q (f-g))
    (k : Price 0 c) {R} (hr : 3 ≤ R) :
    Price q (toll P f c R - toll S g c R) := by
  have hp := z.hp.facts
  have hs := z.base.hp.facts
  have a := z.hp.compare_extra z.base.hp z.metric
  change Price _ (coffer _ _ (charge _ _ _) - coffer _ _ (charge _ _ _))
  rw [← (coffer_linear ..).map_sub]
  have y := (z.base.motion c).toRegAF
  refine coffer_price le_rfl hr ((charge_lifts z.hp r.lifts (hp.L_reg y).lifts).sub
    (charge_lifts z.base.hp s.lifts (hs.L_reg y).lifts)) ?_
  intro t ht n
  have hx : ring t n ∈ extAF w := ring_zone ht.1 n
  obtain ⟨p, l, e⟩ := exists_cost hp.width hx
  have cost : Price (q+1.8*p+2*p)
      (charge P f (L P (Y c)) (ring t n) - charge S g (L S (Y c)) (ring t n)) :=
    cost_pay (by rw [add_right_comm b]; exact add_le_add_left le _)
    (h.val hx e) (j.val hx e)
    (by simpa using (z.lie k).val hx e) ((z.fee k).val hx e)
    (by simpa using hp.inv.val hx e) (by simpa using hs.inv.val hx e)
    (by simpa using a.inv_diff.val hx e)
    (by simpa using hp.vol.val hx e) (by simpa using hs.vol.val hx e)
    (by simpa using a.vol_diff.val hx e)
  have pos : 0 ≤ t := le_trans (by norm_num) ht.1
  rw [ring_radius pos] at e
  exact ((e.price.pow 3).mul cost).mono (by push_cast; linarith)
end

section
variable [ToolsTheory] [AFTheory]

theorem cost_star (hp : Okay P w) (r : RegAF w v) (h : BoundAF w 2 0.8 q v) :
    BoundAF w 0 1.8 q (Bstar P v) := by
  rw [show (1.8:ℝ)=0.8+1 by norm_num]
  exact hp.facts.Bstar_bound r (h.order (by decide)) (by decide)

variable [LinearTheory] {u : Vec}

theorem Tone.star_fee (z : Tone P w η) (ru : RegAF w u) (rv : RegAF w v)
    (le : q ≤ b+η) (h : BoundAF w 2 0.8 b v) (k : BoundAF w 2 0.8 q (u-v)) :
    BoundAF w 0 1.8 q (Bstar P u - Bstar S v) := by
  have i := cost_star z.hp (ru.sub rv) k
  have j := ((z.hp.compare_extra z.base.hp z.metric).Bstar_diff (k := 0) rv
    (h.order (by decide)) (by decide)).mono le
  rw [show (0.8:ℝ)+1+0=1.8 by norm_num] at j
  apply BoundAF.of_val
  intro x hx _ r
  have l := i.val hx r
  rw [z.hp.linear.Bstar.sub ru rv hx, Pi.sub_apply] at l
  exact l.sub_trans (j.val hx r)

variable [KinToolsTheory] [DirichletTheory] [AxisTheory]
  [KGeom] [GenericTheory] [KAreaRender] [IntegrationTheory]
  [Cal.ZoomTheory] [EE.Theory] [AxK.Theory] [ArcTheory] [KAnnulus] [KerrK.Theory]

theorem Tone.show_price (z : Tone P w η)
    {f : Vec} (j : Dirichlet P w f (post c) u)
    (h : BoundAF w 0 2.8 q f)
    (k : ∀ a, Price 0 a → ∃ R ≥ (8:K), Price q (toll P (Bstar P u) a R)) :
    Price q c := by
  have hw := z.hp.facts.width
  obtain ⟨H, card⟩ := AxisTheory.card hw
  obtain ⟨v, r⟩ := reed hw card c
  have base := z.base.hp.facts.Bstar_ok r.sol.toVecOK
  have div : Set.EqOn (D S (Bstar S v)) 0 (extAF w) := fun x hx =>
    have e : (-2:K) • D S (Bstar S v) x = 0 := r.sol.eq_bulk hx
    (smul_eq_zero.mp e).resolve_left (by norm_num)
  obtain ⟨_, seed⟩ := exists_price c
  refine boost (H := (Price · c)) z.pos seed Price.mono (fun {b} p _ _ => ?_)
  let t := min q (b+η)
  have le : t ≤ b+η := min_le_right ..
  have le' : t ≤ q := min_le_left ..
  have s := r.bound hw p
  have near := z.star_fee j.toRegAF r.sol.toRegAF le s
    (z.toClose.contrast r p j le (h.mono le') (by rw [sub_self]; exact sphere_zero))
  have d : Price t (dial (Bstar S v)) := by
    intro i
    obtain ⟨R, hr, l⟩ := k _ (slot_price i)
    have fee := z.toll_fee (z.hp.facts.Bstar_reg j.toRegAF) base.toRegAF le
      (cost_star z.base.hp r.sol.toRegAF s) near (slot_price i)
      (le_trans (by norm_num) hr)
    have g := (l.mono le').sub fee
    rw [sub_sub_cancel, schwarz_toll z.base base div (z.rep _) (z.killing _) hr,
      single_dotProduct, one_mul] at g
    have low : Low 0 (6:K) := radius_low (by rw [mon_zero]; norm_num)
    simpa only [sub_zero, mul_div_cancel_left₀ _ (show (6:K) ≠ 0 by norm_num)] using g.div low
  apply r.recover card
  simpa [echoDial] using (Price.ofNat 2 (A := K)).neg.smul d

end

/-! ## Applying to square solutions -/

section
variable {f : Load} {u : Shot}

theorem residual (h : Solves P w f u) :
    Set.EqOn (Bstar P (B P u.h)) (f.bulk - A P u.h) (extAF w) :=
  fun _ hx => eq_sub_of_add_eq' (h.eq_bulk hx)

variable [AFTheory] [ToolsTheory] [LinearTheory]
  [Cal.ZoomTheory] [EE.Theory]

theorem equation (hp : Okay P w) (fok : f.OK w) (h : Solves P w f u)
    (e : f.gauge = 0) :
    Dirichlet P w ((-2:K) • D P f.bulk) (post u.c) (B P u.h) where
  toVecOK := hp.facts.B_ok h.h
  eq_trace n := sub_eq_zero.mp (by rw [h.eq_gauge n, e]; rfl)
  eq_bulk x hx := by
    simp only [rough, Pi.smul_apply,
      hp.linear.D.congr (residual h) hx,
      hp.linear.D.sub fok.bulk.toRegAF (hp.facts.A_reg h.h.toRegAF) hx,
      Pi.sub_apply, div_variation hp h.h hx, Pi.zero_apply, sub_zero]
  decay := by
    obtain ⟨_, b⟩ := h.decay
    have k := hp.facts.B_bound h.h.toRegAF (b.more h.h.toRegAF hp.facts.width 1)
      (by decide)
    exact ⟨_, k.decay hp.facts.width (by norm_num)⟩

variable [AxK.Theory] [ArcTheory] [KAnnulus] [ElemTheory]
  [KGeom] [GenericTheory] [IntegrationTheory] [KAreaRender]

theorem toll_limit (s : Strings P w) (fok : f.OK w) (h : Solves P w f u) (a) :
    LimZ atTop (toll P (Bstar P (B P u.h)) a) (mark P f.bulk a) := by
  obtain ⟨_, g⟩ := fok.decay
  obtain ⟨_, d⟩ := h.decay
  have i : Plays w f.bulk :=
    ⟨fok.bulk.toRegAF, _, g.decay s.hp.facts.width (by norm_num)⟩
  have j : Plays w (A P u.h) :=
    ⟨s.hp.facts.A_reg h.h.toRegAF, _, Strings.a_bound s.hp h.h.toRegAF d⟩
  have l := (s.limit i a).sub (s.limit j a)
  rw [s.annuls s.last h.h d, sub_zero] at l
  apply l.congr
  filter_upwards [eventually_ge_atTop 3] with R hr
  rw [← (toll_left ..).map_sub]
  exact coffer_zone le_rfl hr (fun _ hx => charge_congr (residual h hx).symm rfl)

variable [KerrK.Theory] [DirichletTheory] [KinToolsTheory] [AxisTheory]

theorem Tone.obstruction (z : Tone P w η) : ObstructionTest P w := by
  intro f u q fok h e b k
  have j := equation z.hp fok h e
  have y : BoundAF w 0 2.8 q ((-2:K) • D P f.bulk) := by
    simpa only [zero_add] using b.const_smul (Price.ofNat 2).neg (z.hp.facts.D_reg fok.bulk.toRegAF)
  have p : Price q u.c := by
    refine z.show_price j y (fun a pa => ?_)
    obtain ⟨R, hr, g⟩ := ((eventually_ge_atTop 8).and (toll_limit z.sub fok h a q)).exists
    exact ⟨R, hr, by simpa using g.add (k a pa)⟩
  have a := (DirichletTheory.works z.hp).estimate j y (post_bound p 2)
  refine ⟨p, a, .of_val fun _ hx _ r => ?_⟩
  have t := (cost_star z.hp j.toRegAF a).val hx r
  rw [residual h hx, Pi.sub_apply] at t
  exact t.sub_symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth
