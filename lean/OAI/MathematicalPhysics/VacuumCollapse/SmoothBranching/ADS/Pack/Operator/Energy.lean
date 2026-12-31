module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBroad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APITube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreOscillator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Energy and installation

The compact energy is a suitably scaled harmonic oscillator. We give its
linear and symmetry properties and quantitative continuity in the packet
spaces. Invertibility away from zero radiation frequency follows by price
contraction about the inverse of the leading (multiplication) term.

We then study the installation into the wall oscillator. The main analytic
property is asymmetric exact orthogonality and isometry, proved by cap
partition and Wigner covariance. Algebraically we have exact intertwining
relations, including spatial parity and angular momentum.

See ADS qpack.

* `energyLaws` (including `inv_rEnergy`)
* `detector`: normalized test against an annular packet
* `UPair`, `pair_winst`: unitary operators on oscillators
* `isometry`, `orthogonal`
* `across_winst`: how an action in the wall space and an action on spinors
  relate, in terms of a commutative diagram on twistor space
* `inst_ang`: differentiate rotation intertwining
* `installTheory`: the assembled API
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator

set_option autoImplicit false

@[expose] public section

noncomputable section
section

open Ultra ZoomCalc
open scoped ComplexConjugate

open scoped FastAdd

variable [Zoom]

/-- One-component energy. In terms of oscillator number it's an interpolation
between a multiplication operator and the shifted number. -/
def oneEnergy (u : K) (x : WallOsc) : WallOsc :=
  (1-u^2) • (fun z => erg z • x z) + u^2 • ((1/2 : K) • kNumber x + x)

theorem oneEnergy_apply (u : K) (x : WallOsc) (z : Sp) :
    oneEnergy u x z =
      erg z • x z - (u^2 / 4) •
        ∑ i : Fin 4, difZ (fun w => difZ x w (Pi.single i 1)) z (Pi.single i 1) := by
  simp only [oneEnergy, Pi.add_apply, Pi.smul_apply, kNumber_pi, Fintype.card_fin, erg]
  norm_num
  module

theorem oneEnergy_one : oneEnergy 1 = wEnergy := by
  funext x z
  rw [oneEnergy_apply, one_pow]
  rfl

theorem rEnergy_apply [ArcTheory] [IntegrationTheory] [GenericTheory]
    {x : Rad} (hx : SoftZ x) (u : K) (z : Sp) (j : Fin 2) :
    rEnergy u x z j = oneEnergy u (fun w => x w j) z := by
  simp only [rEnergy, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, oneEnergy_apply,
    fun z v => ((hx.hasDifZ z v).apply j).difZ,
    fun v => (((hx.difZ v).hasDifZ z v).apply j).difZ]

theorem erg_pair (z : Sp) : erg z = pairZ z z * 4⁻¹ := by
  rw [erg, ← pairZ_eq_dot, div_eq_mul_inv]

theorem lifts_erg : Lifts erg := by
  rw [show erg = _ from funext erg_pair]
  exact (.mul (.pairZ .id .id) (.const _))

theorem hol_erg {s : Set Sp} : Hol erg s := by
  rw [show erg = _ from funext erg_pair]
  exact (.mul (.bilinear .id .id pairZLinear) (.const _))

section
variable [RotateTheory]

section OneEnergy

variable {p : ℝ} {x y : WallOsc}

theorem band_oneEnergy (hx : Band p x) (u : K) :
    Band p (oneEnergy u x) :=
  ((hx.smul_of_right lifts_erg (fun _ => hol_erg)).const_smul (1-u^2)).add
    (((hx.kNumber.const_smul (1/2 : K)).add hx).const_smul (u^2))

theorem soft_oneEnergy (hx : SoftZ x) (u : K) :
    SoftZ (oneEnergy u x) :=
  let ⟨_, h⟩ := hx
  (band_oneEnergy h u).softZ

theorem adj_oneEnergy (hx : SoftZ x) (hy : SoftZ y) (u : K) :
    kip2 y (oneEnergy u x) = kip2 (oneEnergy u y) x := by
  have e : kip2 y (fun z => erg z • x z) = kip2 (fun z => erg z • y z) x := by
    simp only [kip2, kip_real_left, kip_real_right]
  simp only [oneEnergy, kip2_add_right, kip2_real_right, kip2_add_left, kip2_real_left, e,
    hy.kip2_kNumber hx]

theorem op_oneEnergy (u : K) : PacketOp (oneEnergy u) where
  soft hx := soft_oneEnergy hx u
  tester hy := ⟨_, soft_oneEnergy hy u, fun hx => adj_oneEnergy hx hy u⟩

theorem kRotate_comp_eq (hx : SoftZ x) {f : Sp → Sp} (hf : KOrth f) :
    kRotate (Prod.map (Function.invFun f) (Function.invFun f)) x = x ∘ f := by
  funext z
  rw [Function.comp_apply, ← hx.kRotate_prod_map hf.invFun (f z),
    Function.leftInverse_invFun hf.bijective.1 z]

theorem oneEnergy_comp (hx : SoftZ x) {f : Sp → Sp} (hf : KOrth f) (u : K) (z : Sp) :
    oneEnergy u (fun z => x (f z)) z = oneEnergy u x (f z) := by
  have e : kNumber (fun z => x (f z)) z = kNumber x (f z) := by
    change kNumber (x ∘ f) z = _
    rw [← kRotate_comp_eq hx hf, ← hx.kRotate_kNumber hf.invFun.kUnitary,
      kRotate_comp_eq hx.kNumber hf]
    rfl
  simp only [oneEnergy, Pi.add_apply, Pi.smul_apply, KOrth.erg hf, e]

end OneEnergy

variable [ArcTheory] [IntegrationTheory] [GenericTheory]
variable {p : ℝ} {x y : Rad}

theorem band_rEnergy (hx : Band p x) (u : K) :
    Band p (rEnergy u x) := by
  refine PhaseBand.pi fun j => ?_
  simp only [rEnergy_apply hx.softZ]
  exact band_oneEnergy (hx.apply j) u

theorem soft_rEnergy (hx : SoftZ x) (u : K) : SoftZ (rEnergy u x) :=
  let ⟨_, h⟩ := hx
  (band_rEnergy h u).softZ

theorem adj_rEnergy (hx : SoftZ x) (hy : SoftZ y) (u : K) :
    kip2 y (rEnergy u x) = kip2 (rEnergy u y) x := by
  simp only [kip2_pi, rEnergy_apply hx, rEnergy_apply hy,
    fun j => adj_oneEnergy (hx.apply j) (hy.apply j) u]

theorem op_rEnergy (u : K) : PacketOp (rEnergy u) where
  soft hx := soft_rEnergy hx u
  tester hy := ⟨_, soft_rEnergy hy u, fun hx => adj_rEnergy hx hy u⟩

end

/-! ## Passing packet derivatives through operators -/

section

variable [KIPTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]
variable {D U : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D U] [AddCommGroup U] [Module ℝ U] [RepsCart D U]
variable {C V : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C V] [AddCommGroup V] [Module ℝ V] [RepsCart C V]
  [Module KC C] [IsScalarTower K KC C] [UnitaryCart C]

variable {T : (A → B) → D → C}

theorem op_lin (h : PacketOp T) : CLinOn SoftZ T where
  zero := h.map_zero
  combo hx hy c d :=
    (h.map_add (hx.const_smul c) (hy.const_smul d)).trans
      (congrArg₂ (· + ·) (h.map_smul hx c) (h.map_smul hy d))

theorem op_derivative {p : ℝ} (h : PacketOp T)
    (cont : ∀ a, ∃ b, ∀ x, Band p x → Price b x → Price a (T x))
    {f : K → A → B} {d : A → B} {t v : K} (hf : ∀ s, Band p (f s)) (hd : Band p d)
    (hdif : HasDifZ f t v d) :
    HasDifZ (fun s => T (f s)) t v (T d) := by
  intro a
  obtain ⟨b, hb⟩ := cont a
  obtain ⟨r, hr⟩ := hdif b
  refine ⟨r, fun c hc hn => ?_⟩
  have h₁ := hf (t+c • v)
  have h₂ : Band p (f (t+c • v) - f t) := h₁.sub (hf t)
  have h₃ : Band p (c⁻¹ • (f (t+c • v) - f t)) := h₂.const_smul _
  rw [← h.map_sub h₁.softZ (hf t).softZ, ← h.map_real h₂.softZ, ← h.map_sub h₃.softZ hd.softZ]
  exact hb _ (h₃.sub hd) (hr c hc hn)

end

/-! ## The principal term and price estimates -/

variable {p : ℝ} {x y : Rad}

/-- The principal part of `rEnergy`. -/
def E0 (x : Rad) : Rad := fun z => erg z • x z

theorem E0_eq_rEnergy : E0 = rEnergy 0 := by
  funext x z; simp [E0, rEnergy]

theorem E0_eq_mADens : E0 = mADens 1 := by
  funext x z; simp [E0, mADens]

theorem price_E0 (hx : Band p x) {a : ℝ} (px : Price a x) :
    Price (a-2*p) (E0 x) := by
  intro z
  rw [E0, erg]
  by_cases hn : x z = 0
  · rw [hn, smul_zero]; exact .zero
  zprice [hx.support z hn, px z]

theorem price_sub_rEnergy [ArcTheory] [IntegrationTheory] [GenericTheory]
    (hx : Band p x) {a U : ℝ} (px : Price a x) {u : K} (pu : Price U u) :
    Price (a + 2*U - 2*p) (rEnergy u x - E0 x) := by
  intro z
  rw [Pi.sub_apply, rEnergy, E0, sub_sub_cancel_left]
  have hd (i : Fin 4) : Price (a+0-p+0-p)
      (difZ (fun w => difZ x w (Pi.single i 1)) z (Pi.single i 1)) := by
    have h : Price 0 (Pi.single i 1 : Sp) := by
      intro j; rw [Pi.single_apply]; split <;> zprice []
    exact (hx.difZ _).price_difZ (hx.price_difZ px h) h z
  have pu' : Price (2*U) (u^2/4) := by zprice [pu]
  exact (pu'.smul (.sum (s := Finset.univ) (fun i _ => hd i))).neg.mono (by linarith)

section

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem price_rEnergy (hx : Band p x) {a U : ℝ} (hU : U ≤ 0) (px : Price a x)
    {u : K} (pu : Price U u) :
    Price (a + 2*U - 2*p) (rEnergy u x) := by
  zprice [price_sub_rEnergy hx px pu, price_E0 hx px, hU]

theorem cont_rEnergy (u : K) (p a : ℝ) :
    ∃ b, ∀ x, Band p x → Price b x → Price a (rEnergy u x) := by
  obtain ⟨c, h⟩ := exists_price u
  use a - 2*min c 0 + 2*p
  intro x hx px
  exact (price_rEnergy hx (min_le_right c 0) px (h.mono (min_le_left ..))).mono (by linarith)

end

section Families

variable [RotateTheory]

theorem lifts_oneEnergy {X S : Type} [Reps X S] {s : Set X} {u : X → K} {x : X → WallOsc}
    (hx : ∀ t ∈ s, Band p (x t)) (au : LiftsOn u s) (ax : LiftPacket x s) :
    LiftPacket (fun t => oneEnergy (u t) (x t)) s := by
  have u2 : LiftsOn (fun v : X × Sp => u v.1 ^ 2) (Prod.fst ⁻¹' s) :=
    (au.comp (.fst .id) (fun _ h => h)).pow 2
  have n : LiftPacket (fun t => kNumber (x t)) s := by
    rw [LiftPacket, ← Set.prod_univ]
    exact liftsOn_kNumber (by rw [Set.prod_univ]; exact ax) hx
  have m : LiftsOn (fun v : X × Sp => erg v.2) (Prod.fst ⁻¹' s) :=
    lifts_erg.comp (.snd .id) (Set.mapsTo_univ ..)
  exact (((LiftsOn.const 1).sub u2).smul (m.smul ax)).add
    (u2.smul (((LiftsOn.const (1/2 : K)).smul n).add ax))

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem lifts_rEnergy {X S : Type} [Reps X S] {s : Set X} {u : X → K} {x : X → Rad}
    (hx : ∀ t ∈ s, Band p (x t)) (au : LiftsOn u s) (ax : LiftPacket x s) :
    LiftPacket (fun t => rEnergy (u t) (x t)) s := by
  refine LiftsOn.pi fun j => ?_
  exact (lifts_oneEnergy (fun t h => (hx t h).apply j) au (ax.apply j)).congr
    (fun v h => (rEnergy_apply (hx v.1 h).softZ _ v.2 j).symm)

theorem arc_rEnergy [KIPTheory] [FourierTheory] [ElemTheory]
    {u : K → K} {x : K → Rad} (hx : ∀ t ∈ delta, SoftZ (x t)) (au : Arc u) (ax : Arc x) :
    Arc (fun t => rEnergy (u t) (x t)) := by
  intro z
  have a (s : K) := ((op_rEnergy s).arc ax hx).apply z
  refine ((a 0).add ((au.pow 2).smul ((a 1).sub (a 0)))).congr ?_
  intro t _
  simp only [rEnergy]
  module

end Families

/-! ## Dilation -/

theorem erg_smul (z : Sp) (a : K) : erg (a • z) = a^2 * erg z := by
  rw [erg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, erg]; ring

section Dilation

variable [ArcTheory] {a : K}

theorem hasDifZ_wsqueeze {w : WallOsc} (hw : SoftZ w) (a : K) (z v : Sp) :
    HasDifZ (wsqueeze a w) z v (a.sqrt • wsqueeze a (fun q => difZ w q v) z) := by
  have h : HasDifZ (fun q => a.sqrt • q) z v (a.sqrt • v) :=
    HasDifZ.id.const_smul _
  have g := h.comp (hw.holAt _)
  rw [(hw.holAt _).difZ_dir_smul] at g
  unfold wsqueeze
  rw [smul_comm]
  exact g.const_smul _

variable [IntegrationTheory] [GenericTheory]

theorem wsqueeze_oneEnergy {w : WallOsc} (hw : SoftZ w) (u : K) (ha : 0 ≤ a) :
    wsqueeze a (oneEnergy (a*u) w) = a • oneEnergy u (wsqueeze a w) := by
  funext z
  have d (v : Sp) :
      difZ (fun q => difZ (wsqueeze a w) q v) z v =
        a^2 • difZ (fun q => difZ w q v) (a.sqrt • z) v := by
    simp only [fun q => (hasDifZ_wsqueeze hw a q v).difZ,
      ((hasDifZ_wsqueeze (hw.difZ v) a z v).const_smul a.sqrt).difZ]
    rw [smul_smul, ← pow_two, K.sq_sqrt ha, wsqueeze, smul_smul, pow_two]
  rw [Pi.smul_apply, oneEnergy_apply]
  simp only [d, ← Finset.smul_sum, wsqueeze, oneEnergy_apply, erg_smul, K.sq_sqrt ha]
  module

theorem rEnergy_rdil [TubeTheory] (hx : SoftZ x) (u : K) (ha : 0 < a) :
    rEnergy u (rdil a x) = a⁻¹ • rdil a (rEnergy (a*u) x) := by
  rw [eq_inv_smul_iff₀ ha.ne']
  funext z j
  rw [Pi.smul_apply, Pi.smul_apply, rEnergy_apply ((rdil_laws ha).soft hx)]
  conv => rhs; rw [rdil, Pi.smul_apply, rEnergy_apply hx]
  exact congrFun (wsqueeze_oneEnergy (hx.apply j) u ha.le).symm z

end Dilation

/-! ## Symmetries -/

section

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [RotateTheory]

theorem rEnergy_rspin [TubeTheory] (hx : SoftZ x) (u : K) (r : KS3) :
    rEnergy u (rspin r x) = rspin r (rEnergy u x) := by
  funext z j
  rw [rEnergy_apply ((rspin_laws r).soft hx), rspin, rEnergy_apply hx]
  exact oneEnergy_comp (hx.apply j) (kOrth_spin _) _ _

theorem rEnergy_rflip [TubeTheory] (hx : SoftZ x) (u : K) :
    rEnergy u (rflip x) = rflip (rEnergy u x) := by
  funext z j
  rw [rEnergy_apply (rflip_laws.soft hx), rflip, rEnergy_apply hx]
  exact oneEnergy_comp (hx.apply j.rev) kOrth_antip _ _

variable [KIPTheory]

theorem ess_rEnergy (hx : ess x) (u : K) : ess (rEnergy u x) := by
  refine ⟨soft_rEnergy hx.1 u, fun θ z j => ?_⟩
  rw [rEnergy_apply hx.1, rEnergy_apply hx.1, ← oneEnergy_comp (hx.1.apply j) (kOrth_phase θ)]
  have e : (fun z => x (KSpin.phase θ z) j) = KC.phase (winding j * θ) • fun z => x z j :=
    funext fun z => hx.2 θ z j
  rw [e, (op_oneEnergy u).map_smul (hx.1.apply j)]
  rfl

theorem rEnergy_rang [TubeTheory] [MomentTheory] (hx : SoftZ x) (u : K) (b : Fin 3 → K) :
    rEnergy u (rang b x) = rang b (rEnergy u x) := by
  obtain ⟨p, hp, h⟩ := ((Filter.eventually_ge_atTop 0).and hx.bands).exists
  have d := op_derivative (op_rEnergy u) (cont_rEnergy u p)
    (f := fun t : K => rspin (KS3.exp ((t/2) • b)) x) (d := -KC.I • rang b x)
    (fun _ => (rspin_laws _).band hp h) ((ang_laws.band h b).const_smul (-KC.I))
    (hasDifZ_rspin hx b)
  simp only [rEnergy_rspin hx, (op_rEnergy u).map_smul (ang_laws.band h b).softZ] at d
  exact smul_right_injective _ (neg_ne_zero.mpr KC.I_ne_zero)
    (d.difZ.symm.trans (hasDifZ_rspin (soft_rEnergy hx _) b).difZ)

end

/-! ## Staying on the annulus and in tubes -/

theorem tube_rEnergy [TubeTheory] [MomentTheory] {s : RayRow} (hs : RowGood p s)
    (hx : Tube p s x) (u : K) :
    Tube p s (rEnergy u x) := by
  have h : Tube p s (E0 x) :=
    E0_eq_mADens.symm ▸ dens_laws.act_tube hs (.const 1) hx
  exact h.sub ((hs.tubeRules.lap hx).smulK (u^2/4))

theorem rEnergy_zero_of_high (hx : RadBand p x) (u : K) {z : Sp} (hz : High p z) :
    rEnergy u x z = 0 := by
  have g (q : Sp) (hq : q ∈ disc p z) : x q = 0 := by
    by_contra n
    zprice [hz, hq, hx.annular q n]
  have d (v : Sp) (q : Sp) (hq : q ∈ disc p z) : difZ x q v = 0 :=
    (difZ_congr (((WideZ.disc p z).near hq).mono g) v).trans (difZ_const ..)
  have e (v : Sp) : difZ (fun q => difZ x q v) z v = 0 :=
    (difZ_congr (((WideZ.disc p z).near mem_disc_self).mono (d v)) v).trans (difZ_const ..)
  simp [rEnergy, e, g z mem_disc_self]

theorem rad_rEnergy [ArcTheory] [IntegrationTheory] [GenericTheory] [RotateTheory]
    [KIPTheory] (hx : RadBand p x) (u : K) :
    RadBand p (rEnergy u x) :=
  ⟨band_rEnergy hx.band _, (ess_rEnergy hx.ess _).2,
    fun _ hn => by_contra fun h => hn (rEnergy_zero_of_high hx u (by zprice [h]))⟩

/-! ## Inverting the principal part -/

/-- Parametrix. The reciprocal is only really used on the annulus. -/
def param (x : Rad) : Rad := fun z => (erg z)⁻¹ • x z

theorem erg_exact {z : Sp} (hz : ExactPrice p z) : ExactPrice (2*p) (erg z) := by
  rw [erg_pair]
  zprice [low_pairZ_self.mpr hz.low, price_pairZ_self.mpr hz.price]

theorem lifts_param (hx : RadBand p x) : Lifts (param x) := by
  let c := mon (2*p+1)
  have g := (lifts_erg.max (.const c)).inv
    (fun _ _ => ((mon_pos _).trans_le (le_max_right _ c)).ne')
  refine (g.smul hx.band.lifts).congr ?_
  intro z _
  by_cases h : x z = 0
  · simp [param, h]
  have : c ≤ erg z := by
    unfold c
    zprice +sign [low_erg.mpr (hx.annular z h), erg_nonneg z]
  simp only [param, max_eq_left this]

theorem hol_param [ArcTheory] (hx : RadBand p x) (z : Sp) : Hol (param x) (disc p z) := by
  by_cases h : Low p z
  · obtain ⟨q, hq⟩ := exists_exact h.ne_zero
    have e (w : Sp) (hw : w ∈ disc p z) : ExactPrice (2*q) (erg w) :=
      erg_exact (by zprice [hw, hq, h])
    exact (hol_erg.inv e).smul (hx.band.hol z)
  · refine (Hol.const 0).congr fun w hw => ?_
    have g : x w = 0 := by_contra fun n => h (by zprice [hx.annular w n, hw])
    rw [param, g, smul_zero]

theorem rad_param [ArcTheory] (hx : RadBand p x) : RadBand p (param x) := by
  have g (z : Sp) (hz : param x z ≠ 0) : x z ≠ 0 :=
    fun h => hz (by rw [param, h, smul_zero])
  refine ⟨{ lifts := lifts_param hx
            hol := hol_param hx
            support := fun z h => hx.band.support z (g z h) },
    ?_, fun z h => hx.annular z (g z h)⟩
  intro θ z j
  simp only [param, KOrth.erg (kOrth_phase θ), Pi.smul_apply, hx.helic θ, mul_smul_comm]

theorem price_param (hx : RadBand p x) {a : ℝ} (px : Price a x) :
    Price (a-2*p) (param x) := by
  intro z
  rw [param]
  by_cases h : x z = 0
  · rw [h, smul_zero]; exact .zero
  zprice [low_erg.mpr (hx.annular z h), px z]

theorem param_sub (x y : Rad) : param (x-y) = param x - param y :=
  funext fun _ => smul_sub ..

theorem principal_invert (hx : RadBand p x) :
    param (E0 x) = x ∧ E0 (param x) = x := by
  constructor <;> funext z <;> by_cases h : x z = 0
  · simp [param, E0, h]
  · exact inv_smul_smul₀ (low_erg.mpr (hx.annular z h)).ne_zero _
  · simp [param, E0, h]
  · exact smul_inv_smul₀ (low_erg.mpr (hx.annular z h)).ne_zero _

/-! ## Exact inverse by contraction -/

section

private def small (u δ : K) (y : Rad) : Rad :=
  rEnergy u y - E0 y + δ • y

private def iter (u δ : K) (x y : Rad) : Rad :=
  param (x - small u δ y)

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [RotateTheory]
  [KIPTheory] {u δ : K}

private theorem small_rad (hy : RadBand p y) : RadBand p (small u δ y) := by
  rw [small, E0_eq_rEnergy]
  exact ((rad_rEnergy hy u).sub (rad_rEnergy hy 0)).add (hy.smulK δ)

private theorem small_sub (hx : SoftZ x) (hy : SoftZ y) :
    small u δ (x-y) = small u δ x - small u δ y := by
  simp only [small, E0_eq_rEnergy, fun u => (op_rEnergy u).map_sub hx hy, smul_sub]
  abel

private theorem iter_fixed_iff (hx : RadBand p x) (hy : RadBand p y) :
    iter u δ x y = y ↔ rEnergy u y + δ • y = x := by
  have e : x - small u δ y = E0 y ↔ rEnergy u y + δ • y = x := by
    rw [small, sub_add_eq_add_sub, sub_sub_eq_add_sub, add_sub_right_comm, add_eq_right,
      sub_eq_zero, eq_comm]
  rw [← e, iter]
  exact ⟨fun h => ((principal_invert (hx.sub (small_rad hy))).2.symm.trans (congrArg E0 h)),
    fun h => h.symm ▸ (principal_invert hy).1⟩

private theorem basin (hu : High (2*p) u) (hd : High (2*p) δ) (hx : RadBand p x) :
    BasinZ (iter u δ x) {y | RadBand p y} where
  nonempty := ⟨0, RadBand.zero⟩
  complete := .of_closed fun _ _ hm hc => closed_radBand.limZ (.of_forall hm) hc.limZ
  finite _ hy _ hz := (RadBand.sub hy hz).band.exists_price
  mapsTo _ hy := rad_param (hx.sub (small_rad hy))
  contraction := by
    obtain ⟨b, hb, pb⟩ := hu
    obtain ⟨c, hc, pc⟩ := hd
    refine ⟨min b c - 2*p, sub_pos.mpr (lt_min hb hc), fun y hy z hz a h => ?_⟩
    change RadBand _ _ at hy hz
    rw [iter, iter, ← param_sub, sub_sub_sub_cancel_left,
      ← small_sub hz.ess.1 hy.ess.1, ← add_sub_assoc]
    refine price_param (small_rad (hz.sub hy)) ?_
    rw [small]
    exact ((price_sub_rEnergy (hz.sub hy).band h.sub_symm pb).mono
      (by linarith [min_le_left b c])).add
        ((pc.smul h.sub_symm).mono (by linarith [min_le_right b c]))

theorem ker_rEnergy (hu : High (2*p) u) (hd : High (2*p) δ) (hx : RadBand p x)
    (h : rEnergy u x + δ • x = 0) : x = 0 :=
  (basin hu hd .zero).uniq hx RadBand.zero
    ((iter_fixed_iff .zero hx).mpr h)
    ((iter_fixed_iff (.zero (p := p)) .zero).mpr
      (by rw [(op_rEnergy u).map_zero, smul_zero, add_zero]))

theorem inv_rEnergy [TubeTheory] [MomentTheory] (hp : 0 ≤ p)
    (hu : High (2*p) u) (hd : High (2*p) δ) (hx : RadBand p x) :
    ∃ y, RadBand p y ∧ rEnergy u y + δ • y = x ∧
      (rflip x = x → rflip y = y) ∧
      (∀ a, Price a x → Price (a-2*p) y) ∧
      (∀ s, RowGood p s → Tube p s x → Tube p s y) := by
  have B := basin hu hd hx
  let y := fixedZ (iter u δ x) {z | RadBand p z}
  have hy : RadBand p y := B.mem
  have he := (iter_fixed_iff hx hy).mp B.fixed
  refine ⟨y, hy, he, fun h => ?_, fun a px => ?_, fun s hs t => ?_⟩
  · have hf := rflip_laws.rad hp hy
    refine (B.eq hf ((iter_fixed_iff hx hf).mpr ?_)).symm
    rw [rEnergy_rflip hy.ess.1]
    exact (congrArg rflip he).trans h
  · have iff := B.price_fixed_iff (p := a-2*p) RadBand.zero
    rw [sub_zero, sub_zero, iter, small, E0_eq_rEnergy, (op_rEnergy u).map_zero,
      (op_rEnergy 0).map_zero, smul_zero, sub_self, add_zero, sub_zero] at iff
    exact iff.mpr (price_param hx px)
  · have g : Set.MapsTo (iter u δ x) {z | Tube p s z} {z | Tube p s z} := by
      intro z hz
      apply hs.tubeRules.inv_energy
      rw [small, E0_eq_rEnergy]
      exact t.sub (((tube_rEnergy hs hz u).sub (tube_rEnergy hs hz 0)).add (Tube.smulK hz δ))
    exact hs.tubeRules.closed.limZ (.of_forall (fun n => g.iterate n Tube.zero))
      (B.convs RadBand.zero).limZ

end

/-- Energy laws in radiation variables. -/
theorem energyLaws [ArcTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]
    [ElemTheory] [RotateTheory] [TubeTheory] [MomentTheory] [KIPTheory] :
    EnergyLaws where
  lin u := op_lin (op_rEnergy u)
  adj := adj_rEnergy
  rspin := rEnergy_rspin
  rang := rEnergy_rang
  rflip := rEnergy_rflip
  rdil hx u _ ha := rEnergy_rdil hx u ha
  tube hs _ hx := tube_rEnergy hs hx
  band := band_rEnergy
  ess := ess_rEnergy
  rad := rad_rEnergy
  price hx _ _ pu px := by
    simpa only [mul_zero, add_zero] using price_rEnergy hx le_rfl px pu
  price_error hx _ _ _ pu px := E0_eq_mADens ▸ price_sub_rEnergy hx px pu
  lifts hx := lifts_rEnergy hx
  arc hx := arc_rEnergy (fun t h => (hx t h).softZ)
  inv := fun hp hu hd _ hx => inv_rEnergy hp hu hd hx
  ker := fun _ hu hd _ hx => ker_rEnergy hu hd hx

/-! ## Detection by annular packets -/

/-- A smooth high-pass radial cutoff at spinor width `p`. -/
def highCut (p : ℝ) (z : Sp) : K :=
  K.smoothTransition (mon (-2*p) * erg z)

theorem highCut_near {z : Sp} (h : High p z) : highCut p z = 0 := by
  apply K.smoothTransition.zero_of_small
  rw [erg_pair]
  zprice [high_pairZ_self.mpr h]

theorem highCut_far {z : Sp} (h : ¬ Price p z) : highCut p z = 1 := by
  apply K.smoothTransition.one_of_one_le
  have h' : ¬ Price (2*p) (erg z) := by
    rw [erg_pair]
    zprice [mt price_pairZ_self.mp h]
  zprice +sign [h', erg_nonneg z]

theorem lifts_highCut (p : ℝ) : Lifts (highCut p) :=
  .smoothTransition (.mul (.const _) lifts_erg)

theorem hol_highCut [ElemTheory] (p : ℝ) (z : Sp) : Hol (highCut p) (disc p z) := by
  by_cases h : Price p z
  · refine (hol_smoothTransition (mon (-2*p) * erg z)).comp
      (.mul (.const _) hol_erg) ?_
    intro w hw
    change mon (-2*p) * erg w ∈ _
    have e : erg w - erg z = ((w-z) ⬝ᵥ (w+z))/4 := by
      simp only [erg, sub_dotProduct, dotProduct_add, dotProduct_comm z w]
      ring
    unfold disc
    change High 0 _
    rw [← mul_sub, e]
    zprice [hw, h]
  · exact (Hol.const 1).congr fun _ hw => (highCut_far (by zprice [hw, h])).symm

/-- Cut away the origin. -/
def cutRad (p : ℝ) (x : Rad) : Rad := fun z => highCut p z • x z

theorem price_cutRad {a : ℝ} (px : Price a x) (p : ℝ) : Price a (cutRad p x) := by
  intro z
  exact ((Price.smoothTransition _).smul (px z)).mono (by linarith)

theorem flip_cutRad (p : ℝ) (x : Rad) :
    rflip (cutRad p x) = cutRad p (rflip x) := by
  funext z j
  simp only [rflip, cutRad, highCut, Pi.smul_apply, KOrth.erg kOrth_antip]

section

variable [ElemTheory]

theorem band_cutRad (hx : Band p x) : Band p (cutRad p x) :=
  hx.smul_of_right (lifts_highCut _) (hol_highCut _)

theorem rad_cutRad (hx : Band p x) (he : helic x) :
    RadBand p (cutRad p x) := by
  refine ⟨band_cutRad hx, fun θ z j => ?_, fun z hz => by_contra fun h => hz ?_⟩
  · simp only [cutRad, highCut, Pi.smul_apply, KOrth.erg (kOrth_phase θ), he θ, mul_smul_comm]
  · rw [cutRad, highCut_near (by zprice [h]), zero_smul]

theorem band_cutRad_error (hx : Band p x) : PhaseBand (-p) p (cutRad p x - x) := by
  have h := (band_cutRad hx).sub hx
  refine ⟨h.lifts, ?_, h.hol⟩
  intro z hz
  rw [neg_neg]
  exact by_contra fun h => hz (by rw [Pi.sub_apply, cutRad, highCut_far h, one_smul, sub_self])

end

section NormPrices

variable [KIPTheory] {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]
variable {q a : ℝ} {f : Sp → B}

theorem price_norm (h : PhaseBand p q f) (pf : Price a f) :
    Price (a-2*p) (knorm2 f) := by
  apply (h.price_knorm2 pf).mono
  rw [card_index_pi_k, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num; linarith

theorem price_of_norm (h : PhaseBand p q f) (pf : Price a (knorm2 f)) :
    Price (a-2*q) f := by
  apply (h.price_of_price_knorm2 pf).mono
  rw [card_index_pi_k, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num; linarith

end NormPrices

section

variable [KIPTheory] [ElemTheory]

theorem price_cutRad_error (hx : Band p x) {a q : ℝ} (hq : p ≤ q) (h : Price a (knorm2 x)) :
    Price (a + 2*(q-p)) (knorm2 (cutRad q x - x)) :=
  let px := price_of_norm hx h
  (price_norm (band_cutRad_error (hx.mono hq hq)) ((price_cutRad px q).sub px)).mono
    (by linarith)

variable [IntegrationTheory]

theorem exact_cutRad (hx : Band p x) {a q : ℝ} (hq : p < q) (h : ExactPrice a (knorm2 x)) :
    ExactPrice (2*a) (kip2 (cutRad q x) x) := by
  have g := (band_cutRad_error (hx.mono hq.le hq.le)).integrableZ.price_kip2 hx.integrableZ
    (price_cutRad_error hx hq.le h.price) h.price
  rw [kip2_sub_left, hx.integrableZ.kip2_self] at g
  zprice [h, hq, g]

/-- Test against an annular small packet to recover the norm. -/
theorem detector (hp : 0 < p) (hx : Band p x) (he : helic x) :
    ∃ y, RadSmall (10*p) y ∧ (rflip x = x → rflip y = y) ∧ kip2 y x = (knorm2 x : KC) := by
  by_cases h : knorm2 x = 0
  · exact ⟨0, ⟨.zero, .zero⟩, fun _ => rfl, by simp [h]⟩
  obtain ⟨a, ha⟩ := exists_exact h
  have hp' : p < 10*p := by linarith
  have e := exact_cutRad hx hp' ha
  let c := conj ((knorm2 x : KC) / kip2 (cutRad (10*p) x) x)
  refine ⟨c • cutRad (10*p) x, ⟨(rad_cutRad (hx.mono hp'.le hp'.le) he).smul c, ?_⟩, ?_, ?_⟩
  · unfold c
    zprice [ha, hp, e, price_cutRad (price_of_norm hx ha.price) (10*p)]
  · intro g
    change c • rflip (cutRad _ _) = _
    rw [flip_cutRad, g]
  · rw [kip2_smul_left, show conj c = _ from starRingEnd_self_apply _, div_mul_cancel₀ _ e.ne_zero]

end

/-- Integrate liftable families in the annulus. -/
theorem rad_integral [IntegrationTheory] [GenericTheory]
    {X R : Type} [Reps X R] (μ : MeasureZ X) [μ.Finite] {x : X → Rad}
    (hx : ∀ t ∈ μ.set, RadBand p (x t)) (lx : LiftPacket x μ.set) :
    RadBand p (fun z => ∫ᶻ t, x t z ∂μ) := by
  refine ⟨phaseBand_integralZ (fun t h => (hx t h).band)
      (by rw [Set.prod_univ]; exact lx) (.of_compact μ.compact_set _ _), ?_, ?_⟩
  · intro θ z j
    simp only [integralZ_apply]
    exact (integralZ_congr fun t h => (hx t h).helic θ z j).trans
      (integralZ_csmul μ _ (fun t => x t z j))
  · intro z hz
    by_contra h
    apply hz
    exact (integralZ_congr fun t ht =>
      show x t z = 0 from by_contra fun n => h ((hx t ht).annular z n)).trans (integralZ_zero ..)

/-! ## Unitaries on soft oscillators -/

section

variable {F G : WallOsc → WallOsc}

/-- Isomorphism of oscillator spaces preserving inner product. -/
structure UPair (F G : WallOsc → WallOsc) : Prop where
  soft {a} : SoftZ a → SoftZ (F a)
  invSoft {a} : SoftZ a → SoftZ (G a)
  left {a} : SoftZ a → G (F a) = a
  right {a} : SoftZ a → F (G a) = a
  kip {a b} : SoftZ a → SoftZ b → kip2 (F a) (F b) = kip2 a b

namespace UPair

theorem symm (h : UPair F G) : UPair G F :=
  ⟨h.invSoft, h.soft, h.right, h.left, fun ha hb => by
    rw [← h.kip (h.invSoft ha) (h.invSoft hb), h.right ha, h.right hb]⟩

theorem comp {F' G' : WallOsc → WallOsc} (h : UPair F G) (k : UPair F' G') :
    UPair (F ∘ F') (G' ∘ G) where
  soft ha := h.soft (k.soft ha)
  invSoft ha := k.invSoft (h.invSoft ha)
  left ha := (congrArg G' (h.left (k.soft ha))).trans (k.left ha)
  right ha := (congrArg F (k.right (h.invSoft ha))).trans (h.right ha)
  kip ha hb := (h.kip (k.soft ha) (k.soft hb)).trans (k.kip ha hb)

variable {a b : WallOsc}

theorem adj (h : UPair F G) (ha : SoftZ a) (hb : SoftZ b) :
    kip2 a (F b) = kip2 (G a) b := by
  rw [← h.kip (h.invSoft ha) hb, h.right ha]

theorem op (h : UPair F G) : PacketOp F :=
  ⟨h.soft, fun ha => ⟨_, h.invSoft ha, h.adj ha⟩⟩

theorem motion [KIPTheory] (h : UPair F G) : OscMotion F :=
  ⟨op_lin h.op, h.soft, h.kip⟩

theorem norm (h : UPair F G) (ha : SoftZ a) : knorm2 (F a) = knorm2 a := by
  rw [knorm2, knorm2, ← kip2_re, ← kip2_re, h.kip ha ha]

end UPair

theorem uniWall : KUnitary twWall := ⟨kOrth_twWall, kSympl_twWall⟩

theorem uniCenter : KUnitary twCenter := ⟨kOrth_twCenter, kSympl_twCenter⟩

theorem wflip_wflip (a : WallOsc) : wflip (wflip a) = a :=
  funext fun z => congrArg a (KSpin.flip_flip z)

variable [RotateTheory]

theorem pair_rotate {M N : Zond → Zond} (h : KUnitary M) (g : KUnitary N)
    (l : Function.LeftInverse N M) (r : Function.RightInverse N M) :
    UPair (kRotate M) (kRotate N) :=
  ⟨fun ha => ha.kRotate h, fun ha => ha.kRotate g, fun ha => ha.kRotate_cancel h l,
    fun ha => ha.kRotate_cancel g r, fun ha hb => ha.kip2_kRotate hb h⟩

theorem pair_jump : UPair (kJump twWall) (kJump twCenter) := by
  rw [kJump_eq]
  exact pair_rotate uniWall uniCenter twCenter_twWall twWall_twCenter

theorem flip_rotate {a : WallOsc} (ha : SoftZ a) :
    wflip a = kRotate twFlip a := by
  funext z
  have e := ha.kRotate_prod_map kOrth_flip (KSpin.flip z)
  rw [KSpin.flip_flip] at e
  exact e.symm

theorem pair_flip : UPair wflip wflip where
  soft ha := kOrth_flip.soft_comp ha
  invSoft ha := kOrth_flip.soft_comp ha
  left _ := wflip_wflip _
  right _ := wflip_wflip _
  kip ha hb := by
    rw [flip_rotate ha, flip_rotate hb]
    exact ha.kip2_kRotate hb kOrth_flip.kUnitary

theorem pair_time (t : K) : UPair (wtime t) (wtime (-t)) where
  soft ha := ha.wtime _
  invSoft ha := ha.wtime _
  left ha := by rw [← ha.wtime_add, neg_add_cancel, ha.wtime_zero]
  right ha := by rw [← ha.wtime_add, add_neg_cancel, ha.wtime_zero]
  kip ha hb := ha.kip2_wtime hb _

end

/-- Duplicate an oscillator as a two-component packet. -/
def both (a : WallOsc) : Rad := fun z _ => a z

theorem both_band {a : WallOsc} (ha : Band p a) : Band p (both a) :=
  .pi fun _ => ha

theorem both_soft {a : WallOsc} (ha : SoftZ a) : SoftZ (both a) :=
  let ⟨_, h⟩ := ha
  (both_band h).softZ

theorem kip_both (a b : WallOsc) : kip2 (both a) (both b) = 2 * kip2 a b := by
  rw [kip2_pi, Fin.sum_univ_two, two_mul]
  rfl

variable {u v : K}

theorem squeeze_mul (hu : 0 < u) (v : K) (a : WallOsc) :
    wsqueeze (u*v) a = wsqueeze v (wsqueeze u a) := by
  funext z
  simp only [wsqueeze, K.sqrt_mul hu.le, smul_smul, mul_comm v u]

theorem squeeze_one (a : WallOsc) : wsqueeze 1 a = a := by
  funext z; simp only [wsqueeze, K.sqrt_one, one_smul]

theorem pair_squeeze [TubeTheory] (hu : 0 < u) : UPair (wsqueeze u) (wsqueeze u⁻¹) where
  soft ha := soft_wsqueeze ha hu
  invSoft ha := soft_wsqueeze ha (inv_pos.mpr hu)
  left _ := by rw [← squeeze_mul hu, mul_inv_cancel₀ hu.ne', squeeze_one]
  right _ := by rw [← squeeze_mul (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne', squeeze_one]
  kip ha hb := by
    apply mul_left_cancel₀ (show (2 : KC) ≠ 0 by norm_num)
    rw [← kip_both, ← kip_both]
    exact (rdil_laws hu).kip (both_soft ha) (both_soft hb)

theorem pair_winst [TubeTheory] [RotateTheory] (q : K) (hu : 0 < u) :
    UPair (winst q u) (winstAdj q u) :=
  pair_jump.comp ((pair_time q).comp (pair_squeeze hu))

/-! ## Separation by Wigner support

A nonzero overlap with an annular leg forces an intersection with that
leg's broad tube, away from the origin. To avoid midpoint cancellation
in this inference we split that leg into caps *before* taking the
diagonal Wigner transform. For two different widths we use the same
intersection argument, priced asymmetrically.
-/

variable {a b : WallOsc} {q q' : K} {U V : ℝ}

section

variable [PhaseTheory] [RotateTheory] [ElemTheory]

theorem broad_winst (ha : Band p a) (hu : 0 < u) (pu : ExactPrice U u)
    {Z : Zond} (h : kwig (winst q u a) (winst q u a) Z ≠ 0) :
    BroadTube q false (U/2-p) Z := by
  obtain ⟨Z, rfl⟩ := (kSympl_twChart hu q).bijective.2 Z
  rw [kwig_winst ha.softZ ha.softZ _ hu] at h
  exact broadTube_twChart hu.le pu ((ha.kwig ha).support _ h).2 _

variable [TubeTheory]

theorem broad_flip (ha : Band p a) (hu : 0 < u) (pu : ExactPrice U u)
    {Z : Zond} (h : kwig (wflip (winst q u a)) (wflip (winst q u a)) Z ≠ 0) :
    BroadTube q true (U/2-p) Z := by
  have hs := (pair_winst q hu).soft ha.softZ
  rw [kwig_wflip hs hs] at h
  rw [← twFlip_twFlip Z]
  exact (broad_winst ha hu pu h).flip

theorem witness (hp : 0 < p) (hy : RadBand p y) (j : Fin 2)
    (hv : 0 < v) (pv : ExactPrice V v)
    (hb : SoftZ b) (h : kip2 (winst q' v (fun z => y z j)) b ≠ 0) :
    ∃ Z, kwig b b Z ≠ 0 ∧ BroadTube q' false (V/2-2*p) Z ∧ Low (2*p - V/2) Z := by
  have hj := hy.band.apply j
  obtain ⟨a, ha, ba, la⟩ := exists_cap_sum hp hj
    (fun z n => hy.annular z (fun e => n (congrFun e j)))
  have u := pair_winst q' hv
  rw [← u.symm.adj hj.softZ hb, ← ha, kip2_sum_left] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hs := (ba i).softZ
  rw [u.symm.adj hs hb] at hi
  obtain ⟨Z, hZ, hZ'⟩ := (u.soft hs).overlap_kwig hb hi
  refine ⟨_, hZ', broad_winst (ba i) hv pv hZ, ?_⟩
  obtain ⟨Z, rfl⟩ := (kSympl_twChart hv q').bijective.2 Z
  rw [kwig_winst hs hs _ hv] at hZ
  exact low_twChart hv.le pv (la _ _ hZ) _

omit [PhaseTheory] [ElemTheory] in
theorem kip_install (hx : SoftZ x) (hy : SoftZ y) (hu : 0 < u) (hv : 0 < v) (q q' : K) :
    kip2 (inst q' v y) (inst q u x) =
      let X := fun j => winst q u (fun z => x z j)
      let Y := fun j => winst q' v (fun z => y z j)
      kip2 (Y 0) (X 0) + kip2 (Y 0) (wflip (X 1)) +
        (kip2 (Y 1) (wflip (X 0)) + kip2 (Y 1) (X 1)) := by
  have h := fun j => (pair_winst q hu).soft (hx.apply j)
  have g := (pair_winst q' hv).soft (hy.apply 1)
  rw [inst, inst, kip2_add_left, kip2_add_right, kip2_add_right,
    pair_flip.kip g (h 1), ← pair_flip.adj g (h 0)]

/-- Annular isometry against wider packets. -/
theorem isometry (hp : 0 < p) (hu : Narrow (10^6*p) U u) (q : K)
    (hx : Band (U-10*p) x) (hy : RadBand p y) :
    kip2 (inst q u y) (inst q u x) = kip2 y x := by
  have u' := pair_winst q hu.pos
  have off (j k) : kip2 (winst q u (fun z => y z j))
      (wflip (winst q u (fun z => x z k))) = 0 := by
    by_contra n
    obtain ⟨Z, h, b, l⟩ := witness hp hy j hu.pos hu.exactPrice
      (pair_flip.soft (u'.soft (hx.apply k).softZ)) n
    have g := broad_flip (hx.apply k) hu.pos hu.exactPrice h
    exact l (((b.mono (by linarith [hu.width])).opp g).high (by linarith))
  rw [kip_install hx.softZ hy.band.softZ hu.pos hu.pos]
  simp only [off, add_zero, zero_add,
    fun j => u'.kip (hy.band.apply j).softZ (hx.apply j).softZ]
  rw [kip2_pi y, Fin.sum_univ_two]

/-- Orthogonality also for two different cell widths. -/
theorem orthogonal (hp : 0 < p)
    (hu : Narrow (10^6*p) U u) (hv : Narrow (10^6*p) V v)
    {r : ℝ} (hr : r ≤ V/2) (ha : Across r q q')
    (hx : Band ((U+V)/2-r-10*p) x) (hy : RadBand p y) :
    kip2 (inst q' v y) (inst q u x) = 0 := by
  have off (j : Fin 2) {a : WallOsc} (hs : SoftZ a) {b : Bool}
      (hb : ∀ Z, kwig a a Z ≠ 0 → BroadTube q b (U/2-((U+V)/2-r-10*p)) Z) :
      kip2 (winst q' v (fun z => y z j)) a = 0 := by
    by_contra n
    obtain ⟨Z, h, g, l⟩ := witness hp hy j hv.pos hv.exactPrice hs n
    exact l (((hb Z h).across (g.mono (by linarith [hv.width])) ha).high (by linarith))
  have h := fun j => (pair_winst q hu.pos).soft (hx.apply j).softZ
  rw [kip_install hx.softZ hy.band.softZ hu.pos hv.pos]
  simp only [
    fun j k => off j (h k) (fun _ => broad_winst (hx.apply k) hu.pos hu.exactPrice),
    fun j k => off j (pair_flip.soft (h k)) (fun _ => broad_flip (hx.apply k) hu.pos hu.exactPrice),
    add_zero]

end

/-! ## The folded operator and its adjoint -/

section

variable [RotateTheory] [TubeTheory]

theorem soft_inst (hx : SoftZ x) (q : K) (hu : 0 < u) : SoftZ (inst q u x) :=
  let g := fun j => (pair_winst q hu).soft (hx.apply j)
  (g 0).add (pair_flip.soft (g 1))

theorem soft_instAdj (ha : SoftZ a) (q : K) (hu : 0 < u) : SoftZ (instAdj q u a) := by
  apply SoftZ.pi
  intro j
  fin_cases j
  · exact (pair_winst q hu).invSoft ha
  · exact (pair_winst q hu).invSoft (pair_flip.soft ha)

theorem adj_inst (ha : SoftZ a) (hx : SoftZ x) (q : K) (hu : 0 < u) :
    kip2 a (inst q u x) = kip2 (instAdj q u a) x := by
  have h := pair_winst q hu
  rw [inst, kip2_add_right, pair_flip.adj ha (h.soft (hx.apply 1)),
    h.adj ha (hx.apply 0), h.adj (pair_flip.soft ha) (hx.apply 1), kip2_pi (instAdj q u a),
    Fin.sum_univ_two]
  rfl

theorem op_inst (q : K) (hu : 0 < u) : PacketOp (inst q u) :=
  ⟨fun hx => soft_inst hx q hu, fun ha =>
    ⟨_, soft_instAdj ha q hu, fun hx => adj_inst ha hx q hu⟩⟩

theorem op_instAdj (q : K) (hu : 0 < u) : PacketOp (instAdj q u) :=
  ⟨fun ha => soft_instAdj ha q hu, fun hx =>
    ⟨_, soft_inst hx q hu, fun ha => by
      rw [← kip2_conj_symm, ← adj_inst ha hx q hu, kip2_conj_symm]⟩⟩

theorem inst_adj (ha : SoftZ a) (q : K) (hu : 0 < u) :
    inst q u (instAdj q u a) = a+a := by
  have h := pair_winst q hu
  change winst q u (winstAdj q u a) + wflip (winst q u (winstAdj q u (wflip a))) = _
  rw [h.right ha, h.right (pair_flip.soft ha), wflip_wflip]

theorem norm_instAdj (ha : SoftZ a) (q : K) (hu : 0 < u) :
    knorm2 (instAdj q u a) = K.sqrt 2 * knorm2 a := by
  rw [knorm2, knorm2, ← kip2_re, ← adj_inst ha (soft_instAdj ha q hu) q hu,
    inst_adj ha q hu, kip2_add_right, KC.add_re, kip2_re, ← two_mul, K.sqrt_mul zero_le_two]

theorem norm_inst [IntegrationTheory] [KIPTheory] (hx : SoftZ x) (q : K) (hu : 0 < u) :
    knorm2 (inst q u x) ≤ 2 * knorm2 x := by
  have h := soft_inst hx q hu
  have g := (soft_instAdj h q hu).integrableZ.kip2_abs_le hx.integrableZ
  rw [← adj_inst h hx q hu, h.integrableZ.kip2_self, KC.abs_ofK, abs_of_nonneg (sq_nonneg _),
    norm_instAdj h q hu, mul_comm (K.sqrt 2), mul_assoc, sq] at g
  rcases (knorm2_nonneg (inst q u x)).eq_or_lt with n|n
  · rw [← n]; exact mul_nonneg zero_le_two (knorm2_nonneg _)
  · have l : K.sqrt 2 ≤ 2 := by nlinarith only [K.sq_sqrt zero_le_two]
    exact ((mul_le_mul_iff_right₀ n).mp g).trans
      (mul_le_mul_of_nonneg_right l (knorm2_nonneg x))

end

/-! ## Bandwidth and prices -/

theorem band_squeeze (ha : Band p a) (hu : 0 < u) (pu : ExactPrice U u) :
    Band (p + |U|/2) (wsqueeze u a) :=
  ((ha.dilate (pu.sqrt hu.le)).const_smul u).mono
    (by linarith [le_abs_self U]) (by linarith [neg_le_abs U])

theorem band_squeeze' (ha : Band p a) (hu : 0 < u) (pu : Price (-U) u) (iu : Price (-U) u⁻¹) :
    Band (p + U/2) (wsqueeze u a) :=
  let ⟨r, hr⟩ := exists_exact hu.ne'
  have l : p + |r|/2 ≤ p + U/2 := by zprice [pu, iu, hr]
  (band_squeeze ha hu hr).mono l l

theorem band_flip (ha : Band p a) : Band p (wflip a) :=
  kOrth_flip.band_comp ha

variable [RotateTheory]

theorem band_winst (ha : Band p a) (hp : 0 ≤ p) (q : K) (hu : 0 < u) (pu : ExactPrice U u) :
    Band (p + |U|/2) (winst q u a) := by
  have h : 0 ≤ p + |U|/2 := by positivity
  rw [winst, kJump_eq]
  exact ((band_squeeze ha hu pu).wtime h _).kRotate h uniWall

theorem band_inst (hx : Band p x) (hp : 0 ≤ p) (q : K) (hu : 0 < u) (pu : ExactPrice U u) :
    Band (p + |U|/2) (inst q u x) :=
  let h := fun j => band_winst (hx.apply j) hp q hu pu
  (h 0).add (band_flip (h 1))

theorem band_winstAdj (ha : Band p a) (hp : 0 ≤ p) (q : K) (hu : 0 < u) (pu : ExactPrice U u) :
    Band (p + |U|/2) (winstAdj q u a) := by
  rw [winstAdj, kJump_eq, ← abs_neg U]
  exact band_squeeze ((ha.kRotate hp uniCenter).wtime hp _) (inv_pos.mpr hu) pu.inv

theorem band_instAdj (ha : Band p a) (hp : 0 ≤ p) (q : K) (hu : 0 < u) (pu : ExactPrice U u) :
    Band (p + |U|/2) (instAdj q u a) := by
  apply PhaseBand.pi
  intro j
  fin_cases j
  · exact band_winstAdj ha hp q hu pu
  · exact band_winstAdj (band_flip ha) hp q hu pu

theorem price_inst [IntegrationTheory] [TubeTheory] [KIPTheory] (hx : Band p x)
    (hp : 0 ≤ p) (q : K) (hu : 0 < u) (pu : ExactPrice U u) {c : ℝ} (px : Price c x) :
    Price (c-4*p-|U|) (inst q u x) := by
  have pc : Price (c-2*p) (2 * knorm2 x) := by zprice [price_norm hx px]
  exact (price_of_norm (band_inst hx hp q hu pu)
    (pc.of_le (knorm2_nonneg _) (norm_inst hx.softZ q hu))).mono (by linarith)

/-! ## Families and integration -/

section

variable {X R : Type} [Reps X R] {s : Set X} {q u : X → K} {a : X → WallOsc}

omit [RotateTheory] in
theorem lifts_squeeze (lu : LiftsOn u s) (la : LiftPacket a s) :
    LiftPacket (fun t => wsqueeze (u t) (a t)) s :=
  let h : LiftsOn (fun v : X × Sp => u v.1) (Prod.fst ⁻¹' s) :=
    lu.comp (.fst .id) (fun _ h => h)
  h.smul (la.comp ((LiftsOn.id.fst).pair (h.sqrt.smul (.snd .id))) (fun _ h => h))

omit [RotateTheory] in
theorem lifts_flip (la : LiftPacket a s) : LiftPacket (fun t => wflip (a t)) s :=
  la.comp ((LiftsOn.id.fst).pair (LiftsOn.id.snd.linear kOrth_flip.equiv.toLinearMap))
    (fun _ h => h)

theorem lifts_rotate {M : Zond → Zond} (m : KUnitary M)
    (ha : ∀ t ∈ s, Band p (a t)) (la : LiftPacket a s) :
    LiftPacket (fun t => kRotate M (a t)) s := by
  rw [LiftPacket, ← Set.prod_univ] at la ⊢
  exact liftsOn_kRotate (M := fun _ => M) (LiftsOn.id.snd.linear m.orth.equiv.toLinearMap) la ha

theorem lifts_winst
    (hu : ∀ t ∈ s, 0 < u t ∧ Price (-U) (u t) ∧ Price (-U) (u t)⁻¹)
    (ha : ∀ t ∈ s, Band p (a t))
    (lq : LiftsOn q s) (lu : LiftsOn u s) (la : LiftPacket a s) :
    LiftPacket (fun t => winst (q t) (u t) (a t)) s := by
  have h := fun t ht => (band_squeeze' (ha t ht) (hu t ht).1
    (hu t ht).2.1 (hu t ht).2.2).mono (le_max_left _ 0) (le_max_left _ 0)
  unfold winst
  rw [kJump_eq]
  apply lifts_rotate uniWall (fun t ht => (h t ht).wtime (le_max_right ..) _)
  rw [LiftPacket, ← Set.prod_univ]
  exact liftsOn_wtime lq (by rw [Set.prod_univ]; exact lifts_squeeze lu la) h

theorem lifts_fold {x : X → Rad}
    (hu : ∀ t ∈ s, 0 < u t ∧ Price (-U) (u t) ∧ Price (-U) (u t)⁻¹)
    (hx : ∀ t ∈ s, Band p (x t))
    (lq : LiftsOn q s) (lu : LiftsOn u s) (lx : LiftPacket x s) :
    LiftPacket (fun t => inst (q t) (u t) (x t)) s :=
  let h := fun j => lifts_winst hu (fun t ht => (hx t ht).apply j) lq lu (lx.apply j)
  (h 0).add (lifts_flip (h 1))

end

theorem integral_inst [TubeTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]
    {X R : Type} [Reps X R] (μ : MeasureZ X) [μ.Finite] {x : X → Rad}
    (hx : ∀ t ∈ μ.set, Band p (x t)) (lx : LiftPacket x μ.set)
    (q : K) (hu : 0 < u) :
    inst q u (fun z => ∫ᶻ t, x t z ∂μ) =
      fun z => ∫ᶻ t, inst q u (x t) z ∂μ := by
  obtain ⟨U, pu⟩ := exists_exact hu.ne'
  refine (op_inst q hu).integralZ hx (by rw [Set.prod_univ]; exact lx)
    (.of_compact μ.compact_set _ _)
    (fun t ht => band_inst ((hx t ht).mono (le_max_left p 0) (le_max_left p 0))
      (le_max_right ..) q hu pu) ?_
  rw [Set.prod_univ]
  have p1 : Price (-|U|) u := by zprice [pu]
  have p2 : Price (-|U|) u⁻¹ := by zprice [pu]
  exact lifts_fold (fun _ _ => ⟨hu, p1, p2⟩) hx (.const q) (.const u) lx

section

variable [TubeTheory] {q u : K → K}

omit [RotateTheory] in
theorem arc_squeeze (hp : 0 ≤ p) (hu : 0 < u 0)
    (du : ∀ t ∈ delta, High (2*p) (u t / u 0 - 1))
    {a : K → WallOsc} (ha : ∀ t ∈ delta, Band p (a t)) (au : Arc u) (aa : Arc a) :
    Arc (fun t => wsqueeze (u t) (a t)) :=
  fun z => arc_rdil hp (fun t h => both_band (ha t h)) hu du au
    (fun w _ => aa w) z 0

theorem arc_winst [ElemTheory] (hp : 0 ≤ p) (hu : 0 < u 0) (pu : ExactPrice U (u 0))
    (du : ∀ t ∈ delta, High (2*p) (u t / u 0 - 1))
    (dq : ∀ t ∈ delta, High (2*p+|U|) (q t - q 0))
    {a : K → WallOsc} (ha : ∀ t ∈ delta, Band p (a t)) (aq : Arc q) (au : Arc u) (aa : Arc a) :
    Arc (fun t => winst (q t) (u t) (a t)) := by
  have h t (ht : t ∈ delta) : Band (p + |U|/2) (wsqueeze (u t) (a t)) := by
    apply band_squeeze (ha t ht)
    · zprice +sign [hu, du t ht, hp]
    · zprice [pu, du t ht, hp]
  have pp : 0 ≤ p + |U|/2 := by positivity
  have ar := arc_wtime aq (arc_squeeze hp hu du ha au aa) pp h
    (fun t ht => (dq t ht).price.mono (by linarith))
  unfold winst
  rw [kJump_eq]
  exact arc_kRotate (.const _) ar pp (fun t ht => (h t ht).wtime pp _) (fun _ _ => uniWall)
    (fun _ _ _ _ => by rw [sub_self]; exact .zero)

theorem arc_fold [ElemTheory] (hp : 0 ≤ p) (hu : 0 < u 0) (pu : ExactPrice U (u 0))
    (du : ∀ t ∈ delta, High (2*p) (u t / u 0 - 1))
    (dq : ∀ t ∈ delta, High (2*p+|U|) (q t - q 0))
    {x : K → Rad} (hx : ∀ t ∈ delta, Band p (x t))
    (aq : Arc q) (au : Arc u) (ax : Arc x) :
    Arc (fun t => inst (q t) (u t) (x t)) :=
  let h := fun j => arc_winst hp hu pu du dq (fun t ht => (hx t ht).apply j)
    aq au (fun z => ax z j)
  fun z => (h 0 z).add (h 1 (KSpin.flip z))

end

/-! ## Helicity (charge) -/

/-- Soft oscillator in a specified phase mode. `Charge 0` is `Pos`. -/
def Charge (j : Fin 2) (a : WallOsc) : Prop :=
  SoftZ a ∧ ∀ θ z, a (KSpin.phase θ z) = KC.phase (winding j * θ) * a z

omit [RotateTheory] in
theorem uniPhase (θ : K) : KUnitary (twPhase θ) := (kOrth_phase θ).kUnitary

theorem phase_rotate (ha : SoftZ a) (θ : K) :
    kRotate (twPhase (-θ)) a = a ∘ KSpin.phase θ := by
  funext z
  have e := ha.kRotate_prod_map (kOrth_phase (-θ)) (KSpin.phase θ z)
  rw [← KSpin.phase_add, neg_add_cancel, KSpin.phase_zero] at e
  exact e

namespace Charge

variable {j : Fin 2}

theorem iff_rotate (ha : SoftZ a) :
    Charge j a ↔ ∀ θ, kRotate (twPhase (-θ)) a = KC.phase (winding j * θ) • a := by
  simp only [phase_rotate ha]
  exact ⟨fun h θ => funext (h.2 θ), fun h => ⟨ha, fun θ z => congrFun (h θ) z⟩⟩

theorem rotate (h : Charge j a) {M : Zond → Zond} (m : KUnitary M)
    (comm : ∀ θ Z, twPhase θ (M Z) = M (twPhase θ Z)) :
    Charge j (kRotate M a) := by
  refine (iff_rotate (h.1.kRotate m)).mpr fun θ => ?_
  rw [← h.1.kRotate_comp (uniPhase _) m,
    show twPhase (-θ) ∘ M = M ∘ twPhase (-θ) from funext (comm _),
    h.1.kRotate_comp m (uniPhase _), (iff_rotate h.1).mp h, kRotate_smul]

theorem wall (h : Charge j a) : Charge j (kJump twWall a) := by
  rw [kJump_eq]; exact h.rotate uniWall twPhase_twWall

theorem center (h : Charge j a) : Charge j (kJump twCenter a) := by
  rw [kJump_eq]
  refine h.rotate uniCenter fun θ Z => kOrth_twWall.bijective.1 ?_
  rw [← twPhase_twWall, twWall_twCenter, twWall_twCenter]

theorem time (h : Charge j a) (t : K) : Charge j (wtime t a) := by
  refine (iff_rotate (h.1.wtime t)).mpr fun θ => ?_
  rw [h.1.kRotate_wtime (uniPhase _), (iff_rotate h.1).mp h, wtime_smul]

omit [RotateTheory] in
theorem squeeze (h : Charge j a) (hu : 0 < u) : Charge j (wsqueeze u a) :=
  ⟨soft_wsqueeze h.1 hu, fun θ z => by
    rw [wsqueeze, wsqueeze, ← (kOrth_phase θ).linear.map_smul, h.2, mul_smul_comm]⟩

theorem install (h : Charge j a) (q : K) (hu : 0 < u) : Charge j (winst q u a) :=
  ((h.squeeze hu).time q).wall

theorem uninstall (h : Charge j a) (q : K) (hu : 0 < u) : Charge j (winstAdj q u a) :=
  (h.center.time _).squeeze (inv_pos.mpr hu)

theorem flip (h : Charge j a) : Charge j.rev (wflip a) :=
  ⟨pair_flip.soft h.1, fun θ z => by
    simp only [wflip, Function.comp_apply, KSpin.flip_phase, h.2, winding_rev, neg_mul, mul_neg]⟩

theorem energy [KIPTheory] (h : Charge j a) : Charge j (wEnergy a) := by
  refine (iff_rotate h.1.wEnergy).mpr fun θ => ?_
  rw [h.1.kRotate_wEnergy (uniPhase _), (iff_rotate h.1).mp h,
    packetOp_wEnergy.map_smul h.1]

end Charge

omit [RotateTheory] in
theorem ess_iff_charge (x : Rad) : ess x ↔ ∀ j, Charge j (fun z => x z j) :=
  ⟨fun h j => ⟨h.1.apply j, fun θ z => h.2 θ z j⟩,
    fun h => ⟨.pi (fun j => (h j).1), fun θ z j => (h j).2 θ z⟩⟩

theorem pos_inst (hx : ess x) (q : K) (hu : 0 < u) : Pos (inst q u x) :=
  let g := fun j => ((ess_iff_charge x).mp hx j).install q hu
  Pos.add (g 0) (g 1).flip

theorem ess_instAdj (ha : Pos a) (q : K) (hu : 0 < u) : ess (instAdj q u a) := by
  change Charge 0 a at ha
  rw [ess_iff_charge]
  intro j; fin_cases j
  · exact ha.uninstall q hu
  · exact ha.flip.uninstall q hu

/-! ## Time translation and energy -/

theorem time_tight [KIPTheory] (t : K) : OscTight (wtime t) where
  toOscMotion := (pair_time t).motion
  pos ha := Charge.time (j := 0) ha t
  band hp ha := ha.wtime hp t

theorem energy_gen [KIPTheory] : OscGen wEnergy where
  lin := op_lin packetOp_wEnergy
  soft ha := ha.wEnergy
  adj ha hb := (hb.kip2_wEnergy ha).symm
  pos ha := Charge.energy (j := 0) ha
  band _ ha := ha.wEnergy

omit [RotateTheory] in
theorem uniFlip : KUnitary twFlip := kOrth_flip.kUnitary

theorem time_flip (ha : SoftZ a) (t : K) : wtime t (wflip a) = wflip (wtime t a) := by
  rw [flip_rotate ha, flip_rotate (ha.wtime t), ha.kRotate_wtime uniFlip]

theorem time_winst (ha : SoftZ a) (q : K) (hu : 0 < u) (t : K) :
    wtime t (winst q u a) = winst (q+t) u a := by
  have h := soft_wsqueeze ha hu
  rw [winst, winst, kJump_eq, ← (h.wtime q).kRotate_wtime uniWall, ← h.wtime_add, add_comm]

theorem time_inst [TubeTheory] (hx : SoftZ x) (q : K) (hu : 0 < u) (t : K) :
    wtime t (inst q u x) = inst (q+t) u x := by
  rw [inst, inst, wtime_add_right, time_flip ((pair_winst q hu).soft (hx.apply 1)),
    time_winst (hx.apply 0) q hu, time_winst (hx.apply 1) q hu]

omit [RotateTheory] in
theorem inst_dilate (x : Rad) (q u : K) {v : K} (hv : 0 < v) :
    inst q u (rdil v x) = inst q (v*u) x := by
  simp only [inst, winst, squeeze_mul hv]
  rfl

section

variable [KIPTheory]

theorem time_energy (ha : SoftZ a) (t : K) :
    wtime t (wEnergy a) = wEnergy (wtime t a) := by
  have m := kUnitary_twRot t
  rw [wtime, wtime, kJump_eq, ha.kRotate_wEnergy m, packetOp_wEnergy.map_smul (ha.kRotate m)]

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem winst_energy (ha : SoftZ a) (q : K) (hu : 0 < u) :
    winst q u (oneEnergy u a) = u • wEnergy (winst q u a) := by
  have h := wsqueeze_oneEnergy ha 1 hu.le
  rw [mul_one, oneEnergy_one] at h
  have hs := soft_wsqueeze ha hu
  rw [winst, winst, kJump_eq, h, (pair_time q).op.map_real hs.wEnergy, kRotate_real,
    time_energy hs, (hs.wtime q).kRotate_wEnergy uniWall]

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem flip_energy (ha : SoftZ a) (u : K) :
    wflip (u • wEnergy a) = u • wEnergy (wflip a) := by
  rw [pair_flip.op.map_real ha.wEnergy, flip_rotate ha.wEnergy, flip_rotate ha,
    ha.kRotate_wEnergy uniFlip]

theorem inst_energy [TubeTheory] (hx : SoftZ x) (q : K) (hu : 0 < u) :
    inst q u (rEnergy u x) = u • wEnergy (inst q u x) := by
  simp only [inst, rEnergy_apply hx, fun j => winst_energy (hx.apply j) q hu]
  have h := fun j => (pair_winst q hu).soft (hx.apply j)
  rw [flip_energy (h 1), packetOp_wEnergy.map_add (h 0) (pair_flip.soft (h 1)), smul_add]

end

/-! ## Moving a transformation across the installation -/

/-- If centered actions differ by an orthogonal spinor map. -/
theorem across_winst {M N : Zond → Zond} {f g : Sp → Sp}
    (m : KUnitary M) (n : KUnitary N) (hf : KOrth f) (fg : Function.LeftInverse g f)
    (e : ∀ Z, M (twWall Z) = N (twWall (Prod.map f f Z)))
    (ha : SoftZ a) (q : K) (hu : 0 < u) :
    kRotate M (winst q u a) = kRotate N (winst q u (a ∘ g)) := by
  have hs := soft_wsqueeze ha hu
  have sq : kRotate (Prod.map f f) (wsqueeze u a) = wsqueeze u (a ∘ g) := by
    funext z
    obtain ⟨z, rfl⟩ := hf.bijective.2 z
    rw [hs.kRotate_prod_map hf, wsqueeze, wsqueeze, Function.comp_apply,
      ← hf.linear.map_smul, fg]
  have m' := n.comp uniWall
  have h := hs.wtime q
  rw [winst, winst, kJump_eq, ← h.kRotate_comp m uniWall,
    show M ∘ twWall = (N ∘ twWall) ∘ Prod.map f f from funext e,
    h.kRotate_comp m' hf.kUnitary, (h.kRotate hf.kUnitary).kRotate_comp n uniWall,
    hs.kRotate_wtime hf.kUnitary, sq]

/-! ## Spatial parity -/

omit [RotateTheory] in
theorem flip_center (Z : Zond) :
    twFlip (twWall Z) =
      twRot K.pi (twWall (Prod.map (spK ∘ KSpin.flip) (spK ∘ KSpin.flip) Z)) := by
  rw [twFlip_twWall, twRot_eq_phaseRot, uniWall.phaseRot, phaseRot_pi_div_two]
  rfl

omit [RotateTheory] in
theorem antip_half :
    Function.LeftInverse (KSpin.phase (K.pi/2) ∘ antip) (spK ∘ KSpin.flip) := by
  intro z
  rw [Function.comp_apply, Function.comp_apply, spK_flip, antip_phase, antip_antip,
    neg_neg, ← KSpin.phase_add, add_halves, KSpin.phase_pi, neg_neg]

theorem flip_winst [TubeTheory] (ha : SoftZ a) (q : K) (hu : 0 < u) :
    wflip (winst q u a) = winvert (winst q u (a ∘ KSpin.phase (K.pi / 2) ∘ antip)) := by
  rw [flip_rotate ((pair_winst q hu).soft ha), winvert, kJump_eq]
  exact across_winst uniFlip (kUnitary_twRot _) (kOrth_spK.comp kOrth_flip)
    antip_half flip_center ha q hu

theorem commute_rot {M : Zond → Zond} (m : KUnitary M) (ha : SoftZ a) (q : K) :
    kRotate M (kRotate (twRot q) a) = kRotate (twRot q) (kRotate M a) := by
  have r := kUnitary_twRot q
  have e : twRot q ∘ M = M ∘ twRot q := funext (m.phaseRot _)
  rw [← ha.kRotate_comp m r, ← ha.kRotate_comp r m, e]

theorem flip_invert (ha : SoftZ a) : wflip (winvert a) = winvert (wflip a) := by
  rw [winvert, kJump_eq, flip_rotate ha, flip_rotate (ha.kRotate (kUnitary_twRot _))]
  exact commute_rot uniFlip ha _

omit [RotateTheory] in
theorem half_helic (hx : helic x) (z : Sp) : x (KSpin.phase (K.pi/2) z) = x z := by
  funext j
  rw [hx, show winding j * (K.pi/2) = 2 * K.pi * (winding j / 4) by ring]
  have h : IntK (winding j / 4) := by
    fin_cases j <;> norm_num
    · exact IntK.one.neg
  rw [← KC.wave, h.wave_eq_one, one_mul]

theorem parity [TubeTheory] (hx : ess x) (q : K) (hu : 0 < u) :
    inst q u (rflip x) = winvert (inst q u x) := by
  have hy := rflip_laws.toMotionLaws.ess hx
  have h (j) : wflip (winst q u (fun z => rflip x z j)) =
      winvert (winst q u (fun z => x z j.rev)) := by
    rw [flip_winst (hy.1.apply j) q hu]
    have e : (fun z => rflip x z j) ∘ KSpin.phase (K.pi / 2) ∘ antip =
        fun z => x z j.rev := by
      funext z
      rw [Function.comp_apply, Function.comp_apply, half_helic hy.2,
        rflip, antip_antip, hx.2.even]
    rw [e]
  rw [inst, inst, h 1, ← wflip_wflip (winst q u (fun z => rflip x z 0)), h 0,
    flip_invert ((pair_winst q hu).soft (hx.1.apply _)), add_comm, winvert, kJump_eq, kRotate_add]
  rfl

theorem tight_jump [KIPTheory] {M : Zond → Zond} (m : KUnitary M)
    (comm : ∀ θ Z, twPhase θ (M Z) = M (twPhase θ Z)) : OscTight (kJump M) := by
  rw [kJump_eq]
  exact ⟨(pair_rotate m m.invFun (Function.leftInverse_invFun m.bijective.1)
      (Function.rightInverse_invFun m.bijective.2)).motion,
    fun ha => Charge.rotate (j := 0) ha m comm,
    fun hp ha => ha.kRotate hp m⟩

theorem tight_invert [KIPTheory] : OscTight winvert :=
  tight_jump (kUnitary_twRot _) (fun θ Z => ((uniPhase θ).phaseRot _ Z).symm)

/-! ## Angular momentum -/

/-- Centered spin generator. -/
def cayAng (b : Fin 3 → K) (a : WallOsc) : WallOsc :=
  fun z => -KC.I * difZ a z (spinGen b z)

omit [RotateTheory] in
theorem wall_angle (b : Fin 3 → K) (a : WallOsc) :
    wAng b a = kJump twWall (cayAng b (kJump twCenter a)) := rfl

section

variable [ArcTheory]

omit [RotateTheory] in
theorem cayAng_eq (hx : SoftZ x) (v : Fin 3 → K) (j : Fin 2) :
    cayAng v (fun z => x z j) = fun z => rang v x z j := by
  funext z
  rw [cayAng, ((hx.hasDifZ _ _).apply j).difZ]
  rfl

omit [RotateTheory] in
theorem both_cayAng (ha : SoftZ a) (v : Fin 3 → K) :
    both (cayAng v a) = rang v (both a) :=
  funext fun z => funext fun j => congrFun (cayAng_eq (both_soft ha) v j) z

variable [MomentTheory]

omit [RotateTheory] in
theorem cayAng_band (ha : Band p a) (v : Fin 3 → K) : Band p (cayAng v a) :=
  have h : Band p (both (cayAng v a)) :=
    (both_cayAng ha.softZ v).symm ▸ ang_laws.band (both_band ha) v
  h.apply 0

omit [RotateTheory] in
theorem cayAng_soft (ha : SoftZ a) (v : Fin 3 → K) : SoftZ (cayAng v a) :=
  let ⟨_, h⟩ := ha
  (cayAng_band h v).softZ

omit [RotateTheory] in
theorem cayAng_adj (ha : SoftZ a) (hb : SoftZ b) (v : Fin 3 → K) :
    kip2 b (cayAng v a) = kip2 (cayAng v b) a := by
  apply mul_left_cancel₀ (show (2 : KC) ≠ 0 by norm_num)
  rw [← kip_both, ← kip_both, both_cayAng ha, both_cayAng hb]
  exact ang_laws.adj (both_soft ha) (both_soft hb) v

omit [RotateTheory] in
theorem cayAng_pos (ha : Pos a) (v : Fin 3 → K) : Pos (cayAng v a) := by
  let x : Rad := fun z => arr2 (a z) 0
  have h : ess x := by
    rw [ess_iff_charge]
    intro j; fin_cases j
    · exact ha
    · exact (ess_iff_charge 0).mp .zero 1
  rw [show a = fun z => x z 0 from rfl, cayAng_eq h.1]
  exact (ess_iff_charge _).mp (ang_laws.ess h v) 0

theorem ang_gen [KIPTheory] (v : Fin 3 → K) : OscGen (wAng v) := by
  have g {a} (ha : SoftZ a) := cayAng_soft (pair_jump.invSoft ha) v
  have s {a} (ha : SoftZ a) : SoftZ (wAng v a) := pair_jump.soft (g ha)
  have e {a b} (ha : SoftZ a) (hb : SoftZ b) : kip2 b (wAng v a) = kip2 (wAng v b) a := by
    rw [wall_angle, wall_angle, pair_jump.adj hb (g ha),
      cayAng_adj (pair_jump.invSoft ha) (pair_jump.invSoft hb), pair_jump.symm.adj (g hb) ha]
  have h : PacketOp (wAng v) := ⟨s, fun hb => ⟨_, s hb, fun ha => e ha hb⟩⟩
  refine ⟨op_lin h, s, e, fun ha => ?_, fun hp ha => ?_⟩
  · exact Charge.wall (j := 0) (cayAng_pos (Charge.center (j := 0) ha) v)
  · rw [wall_angle, kJump_eq]
    exact (cayAng_band (ha.kRotate hp uniCenter) v).kRotate hp uniWall

omit [RotateTheory] in
theorem cayAng_derivative (ha : SoftZ a) (v : Fin 3 → K) :
    HasDifZ (fun t : K => a ∘ spin (KS3.exp ((t/2) • v))⁻¹) 0 1 (-KC.I • cayAng v a) := by
  have h := hasDifZ_rspin (both_soft ha) v
  rw [← both_cayAng ha] at h
  intro p
  obtain ⟨r, hr⟩ := h p
  exact ⟨r, fun t ht hn z => hr t ht hn z 0⟩

end

/-! ## Spatial rotations -/

section

variable (r : KS3)

omit [RotateTheory] in
theorem uniSpin : KUnitary (twSpin r) := (kOrth_spin r).kUnitary

/-- Spatial rotation in wall coordinates. -/
def wallSpin := twWall ∘ twSpin r ∘ twCenter

omit [RotateTheory] in
theorem uniWallSpin : KUnitary (wallSpin r) :=
  uniWall.comp ((uniSpin r).comp uniCenter)

omit [RotateTheory] in
theorem wallSpin_wall (Z : Zond) : wallSpin r (twWall Z) = twWall (twSpin r Z) := by
  simp only [wallSpin, Function.comp_apply, twCenter_twWall]

theorem tight_spin [KIPTheory] : OscTight (wspin r) := by
  apply tight_jump (uniWallSpin r)
  intro θ Z
  obtain ⟨Z, rfl⟩ := uniWall.bijective.2 Z
  rw [wallSpin_wall, twPhase_twWall, twPhase_twWall, wallSpin_wall]
  simp only [twSpin, twPhase, spin_phase]

theorem spin_time (ha : SoftZ a) (t : K) :
    wspin r (wtime t a) = wtime t (wspin r a) := by
  rw [wspin, kJump_eq]
  exact ha.kRotate_wtime (uniWallSpin r) _

theorem spin_one' (ha : SoftZ a) : wspin 1 a = a := by
  have e : wallSpin 1 = id := by
    funext Z
    simp [wallSpin, twSpin, twWall_twCenter]
  change kJump (wallSpin 1) a = _
  rw [e, kJump_eq, ha.kRotate_id]

theorem spin_mul' (ha : SoftZ a) (s : KS3) :
    wspin (r*s) a = wspin r (wspin s a) := by
  have e : wallSpin (r*s) = wallSpin r ∘ wallSpin s := by
    funext Z
    simp only [wallSpin, Function.comp_apply, twCenter_twWall, twSpin, spin_mul]
  change kJump (wallSpin _) a = kJump (wallSpin r) (kJump (wallSpin s) a)
  rw [e, kJump_eq, ha.kRotate_comp (uniWallSpin r) (uniWallSpin s)]

omit [RotateTheory] in
theorem wallSpin_flip (Z : Zond) :
    wallSpin r (twFlip Z) = twFlip (wallSpin r Z) := by
  obtain ⟨Z, rfl⟩ := uniWall.bijective.2 Z
  rw [wallSpin_wall, twFlip_twWall, twFlip_twWall, wallSpin_wall]
  simp only [twSpin, spK_flip, (kOrth_spin r).linear.map_neg, spin_phase, spin_antip]

theorem spin_flip (ha : SoftZ a) :
    wspin r (wflip a) = wflip (wspin r a) := by
  change kJump (wallSpin r) _ = wflip (kJump (wallSpin r) _)
  have m := uniWallSpin r
  rw [kJump_eq, flip_rotate ha, flip_rotate (ha.kRotate m),
    ← ha.kRotate_comp m uniFlip, ← ha.kRotate_comp uniFlip m,
    show wallSpin r ∘ twFlip = twFlip ∘ wallSpin r from funext (wallSpin_flip r)]

theorem spin_winst [TubeTheory] (ha : SoftZ a) (q : K) (hu : 0 < u) :
    wspin r (winst q u a) = winst q u (a ∘ spin r⁻¹) := by
  have hs := (pair_winst q hu).soft ((kOrth_spin r⁻¹).soft_comp ha)
  rw [wspin, kJump_eq]
  exact (across_winst (uniWallSpin r) .id (kOrth_spin r)
    (spin_inv_spin r) (wallSpin_wall r) ha q hu).trans hs.kRotate_id

theorem inst_spin [TubeTheory] (hx : SoftZ x) (q : K) (hu : 0 < u) :
    inst q u (rspin r x) = wspin r (inst q u x) := by
  have e (a b) : wspin r (a+b) = wspin r a + wspin r b := by
    rw [wspin, kJump_eq, kRotate_add]
  rw [inst, inst, e, spin_flip r ((pair_winst q hu).soft (hx.apply 1)),
    spin_winst r (hx.apply 0) q hu, spin_winst r (hx.apply 1) q hu]
  rfl

theorem spin_eq_center (ha : SoftZ a) :
    wspin r a = kJump twWall ((kJump twCenter a) ∘ spin r⁻¹) := by
  rw [wspin, kJump_eq, ha.kRotate_comp uniWall ((uniSpin r).comp uniCenter),
    ha.kRotate_comp (uniSpin r) uniCenter]
  congr 1
  funext z
  have e := (ha.kRotate uniCenter).kRotate_prod_map (kOrth_spin r) (spin r⁻¹ z)
  rw [spin_spin_inv] at e
  exact e

end

section

variable [KIPTheory]

omit [KIPTheory] in
theorem band_jump {M : Zond → Zond} (m : KUnitary M) (hp : 0 ≤ p) (ha : Band p a) :
    Band p (kJump M a) := by rw [kJump_eq]; exact ha.kRotate hp m

theorem cont_jump (hp : 0 ≤ p) (c : ℝ) :
    ∃ d, ∀ a, Band p a → Price d a → Price c (kJump twWall a) := by
  refine ⟨c+4*p, fun a ha pa => ?_⟩
  have h : Price (c+4*p-2*p) (knorm2 (kJump twWall a)) := by
    rw [pair_jump.norm ha.softZ]
    exact price_norm ha pa
  exact (price_of_norm (band_jump uniWall hp ha) h).mono (by linarith)

theorem dif_spin [ArcTheory] [MomentTheory] (ha : SoftZ a) (v : Fin 3 → K) :
    HasDifZ (fun t : K => wspin (KS3.exp ((t/2) • v)) a) 0 1 (-KC.I • wAng v a) := by
  obtain ⟨p, hp, h⟩ := ((Filter.eventually_ge_atTop 0).and ha.bands).exists
  have c := band_jump uniCenter hp h
  have d := cayAng_band c v
  simp only [fun r => spin_eq_center r ha, wall_angle]
  rw [← pair_jump.op.map_smul d.softZ]
  exact op_derivative pair_jump.op (cont_jump hp)
    (fun _ => (kOrth_spin _).band_comp c) (d.const_smul (-KC.I))
    (cayAng_derivative c.softZ v)

omit [KIPTheory] in
theorem arc_jump {M : Zond → Zond} (m : KUnitary M) (hp : 0 ≤ p)
    {a : K → WallOsc} (ha : ∀ t ∈ delta, Band p (a t)) (aa : Arc a) :
    Arc (fun t => kJump M (a t)) := by
  rw [kJump_eq]
  exact arc_kRotate (.const _) aa hp ha (fun _ _ => m) (fun _ _ _ _ => by simp)

omit [KIPTheory] in
theorem arc_spin [TubeTheory] (hp : 0 ≤ p) {r : K → KS3} {a : K → WallOsc}
    (ha : ∀ t ∈ delta, Band p (a t))
    (dr : ∀ t ∈ delta, High (2*p) ((r t).1 - (r 0).1))
    (ar : Arc r) (aa : Arc a) :
    Arc (fun t => wspin (r t) (a t)) := by
  have h := fun t ht => band_jump uniCenter hp (ha t ht)
  have g := arc_jump uniCenter hp ha aa
  have ar' : Arc (fun t => kJump twCenter (a t) ∘ spin (r t)⁻¹) :=
    fun z => arc_rspin (fun t ht => both_band (h t ht)) dr ar (fun w _ => g w) z 0
  exact (arc_jump uniWall hp (fun t ht => (kOrth_spin _).band_comp (h t ht)) ar').congr
    (fun t ht => (spin_eq_center _ (ha t ht).softZ).symm)

variable [IntegrationTheory] [TubeTheory]

theorem cont_inst (hp : 0 ≤ p) (q : K) (hu : 0 < u) (c : ℝ) :
    ∃ d, ∀ x, Band p x → Price d x → Price c (inst q u x) := by
  obtain ⟨U, pu⟩ := exists_exact hu.ne'
  exact ⟨c+4*p+|U|, fun _ hx px => (price_inst hx hp q hu pu px).mono (by linarith)⟩

theorem inst_ang [ArcTheory] [MomentTheory] (hx : SoftZ x)
    (v : Fin 3 → K) (q : K) (hu : 0 < u) :
    inst q u (rang v x) = wAng v (inst q u x) := by
  obtain ⟨p, hp, h⟩ := ((Filter.eventually_ge_atTop 0).and hx.bands).exists
  have d := op_derivative (op_inst q hu) (cont_inst hp q hu)
    (f := fun t => rspin (KS3.exp ((t/2) • v)) x) (d := -KC.I • rang v x)
    (fun _ => (rspin_laws _).band hp h) ((ang_laws.band h v).const_smul (-KC.I))
    (hasDifZ_rspin hx v)
  simp only [fun r => inst_spin r hx q hu, (op_inst q hu).map_smul (ang_laws.band h v).softZ] at d
  exact smul_right_injective _ (neg_ne_zero.mpr KC.I_ne_zero)
    (d.difZ.symm.trans (dif_spin (soft_inst hx q hu) v).difZ)

end

/-! ## Assembly -/

variable [KIPTheory] [TubeTheory] [MomentTheory] [ArcTheory]

theorem oscLaws : OscLaws where
  time := time_tight
  spin r := tight_spin r
  inversion := tight_invert
  flip := pair_flip.motion
  energy := energy_gen
  ang := ang_gen
  wspin_one := spin_one'
  wspin_mul ha r s := spin_mul' r ha s
  wspin_wtime ha r := spin_time r ha
  wtime_wflip := time_flip
  wspin_wflip ha r := spin_flip r ha
  arc_wspin hp _ _ := arc_spin hp
  hasDifZ_wspin := dif_spin

theorem installLaws [IntegrationTheory] [GenericTheory] (q : K) (hu : 0 < u) : Install q u where
  lin := op_lin (op_inst q hu)
  soft hx := soft_inst hx q hu
  pos hx := pos_inst hx q hu
  norm_le hx := norm_inst hx q hu
  adj hx _ ha := adj_inst ha hx q hu
  adj_lin := op_lin (op_instAdj q hu)
  adj_soft ha := soft_instAdj ha q hu
  adj_ess ha := ess_instAdj ha q hu
  adj_norm ha := norm_instAdj ha q hu
  inst_adj ha := inst_adj ha q hu
  band hp pu _ hx := band_inst hx hp q hu pu
  price hp pu _ hx _ px := price_inst hx hp q hu pu px
  adj_band hp pu _ ha := band_instAdj ha hp q hu pu
  inst_rEnergy hx := inst_energy hx q hu
  inst_rang hx v := inst_ang hx v q hu
  inst_rspin hx r := inst_spin r hx q hu
  inst_rflip hx := parity hx q hu
  wtime_inst hx := time_inst hx q hu
  inst_rdil _ _ hv := inst_dilate _ _ _ hv
  pre := (pair_winst q hu).motion
  pre_pos ha := Charge.install (j := 0) ha q hu
  pre_band hp pu _ ha := band_winst ha hp q hu pu
  pre_rev := (pair_winst q hu).symm.motion
  left_inv := (pair_winst q hu).left
  right_inv := (pair_winst q hu).right
  wflip_winst ha := flip_winst ha q hu
  wtime_winst ha := time_winst ha q hu
  wspin_winst ha r := spin_winst r ha q hu

end

open ZoomCalc

/-- The installation calculus. -/
theorem installTheory [RotateTheory] [PhaseTheory] [KIPTheory] [TubeTheory] [MomentTheory]
    [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] [FourierTheory] :
    InstallTheory where
  energy_laws := energyLaws
  osc_laws := oscLaws
  install q _ hu := installLaws q hu
  kip2_inst_wide hp _ _ hu q _ _ hx hy := isometry hp hu q hx hy
  kip2_inst_across_wide hp _ _ _ _ hu hv _ _ _ hr ha _ _ hx hy :=
    orthogonal hp hu hv hr ha hx hy
  detect_band hp _ hx he := detector hp hx he
  integral_radBand μ _ _ _ hx lx := rad_integral μ hx lx
  inst_integral μ _ _ _ hx lx q _ hu := integral_inst μ hx lx q hu
  lifts_inst hu hx lq lu lx := lifts_fold hu hx lq lu lx
  arc_inst hp h pu du dq hx aq au ax := arc_fold hp h pu du dq hx aq au ax

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Operator.installTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Operator
