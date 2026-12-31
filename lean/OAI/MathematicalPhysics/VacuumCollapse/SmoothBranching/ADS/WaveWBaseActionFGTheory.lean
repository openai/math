module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionCorrect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin.WaveWBaseActionSkin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoAmbient

/-!
# Einstein variations at the wall

Interface. See `Action.FG` for definitions. All hypotheses are local.
These results are useful for representing the free data and
obstructions in periodic inversion, and deriving identities for the
latter; see ADS qecho, qres. Use `[FG.Theory]`.

* `Theory.order_iff`: in radial gauge (even just through third
  order), the compact equation is divisible by the fourth power of the
  defining function iff the wall jet is clean; likewise the linearized
  version `order_var_iff`. In particular `res` and `dres` are then smooth.
* `Theory.lead_order`: indicial result for perturbations of order
  three with tangential tracefree leading term. Its hypotheses allow
  some flexibility in the gauge. We also give other graded estimates,
  in particular for higher variations.
* `Theory.finite_part`: the finite part (constant Laurent coefficient)
  in the boundary flux for the linearized Green identity is the
  drive-momentum pairing, for variations with certain parities in the
  jet. In particular, when one side is quiet (starts at the cubic),
  the pairing is between its cubic and the wall value of the other.
* `Theory.outer`: explicit boundary momentum contribution, after the
  area counterterm, for surfaces near infinity.

The hypotheses `MetricSide` and `SymSide` (see `Action.Strip`) require
smooth extensions to both sides of the wall but only symmetry on
the inside.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace FG

open Collar Cal Filter Ext WAction
open Ext.EE.Spot
open scoped Matrix

section

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F]

/-- Outward conormal, differential of spatial radius. -/
def dr (x : V4 F) : V4 F :=
  put 0 (unit (tail x))

/-- Compact background volume density. -/
def baseVol (E : Type) [Field E] [Algebra F E] (x : V4 F) : E :=
  algebraMap F E (factor (tail x)^3)

variable {E : Type} [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]

def sharpZ (k : Disk F E) (x : V4 F) : V4 E :=
  (k x)⁻¹ *ᵥ dz E z x

def UnitNormal (k : Disk F E) (x : V4 F) : Prop :=
  dz E z x ⬝ᵥ sharpZ k x = 1

/-- Of order three, with tangential tracefree leading term.
Recall `OrderM` includes smoothness. No symmetry imposed here. -/
structure LeadTF (k h : Disk F E) (x : V4 F) : Prop where
  order : OrderM 3 h x
  lead : ∀ᶠ q in hood x, z q = 0 →
    stripM 3 h q *ᵥ sharpZ k q = 0 ∧ EE.pair (k q)⁻¹ (stripM 3 h q) = 0

/-- Outgoing flux per solid angle of the physical Green current,
multiplied by `y^3`. -/
def outW (h j : Disk F E) (t : F) (w : V3 F) (y : F) : E :=
  (rad y ^ 2 * co y ^ 3) •
    ((algebraMap F E ∘ put 0 w) ⬝ᵥ W z (baseVol E) (base E) h j (pt y t w))

/-- Raised, trace-adjusted. -/
def stress (b c : M3 E) : M3 E :=
  EE.raise b⁻¹ c - EE.pair b⁻¹ c • b⁻¹

structure FinitePart (h j : Disk F E) (t : F) (w : V3 F) : Prop where
  zero : outW h j t w 0 = 0
  one : coeff 1 (outW h j t w) 0 = 0
  three :
    coeff 3 (outW h j t w) 0 =
      let b := wall (base E) t w
      (-3 : E) * (EE.pair (stress b (coef 3 h t w)) (wall j t w)
          - EE.pair (stress b (coef 3 j t w)) (wall h t w))

structure Outer (k : Disk F F) (y t : F) (w : V3 F) : Prop where
  good : Skin.Good (phys z k) dr (pt y t w)
  area :
    let g := phys z k
    let b := gamma k y t w
    rad y ^ 2 * Skin.area (vol g) g dr (pt y t w) = rt b.det / y^3
  mom (h : Disk F F) :
    let x := pt y t w
    let g := phys z k
    let b := gamma k y t w
    let b' := dotM (fun y => gamma k y t w) y
    rad y ^ 2 *
        (EE.pair (Skin.mom (vol g) g dr x) (phys z h x) +
          8 * Skin.dArea (vol g) g dr (phys z h) x) =
      -rt b.det / y^2 * EE.pair (stress b b') (gamma h y t w)

end

local macro "∀ʷ " F:ident ppSpace E:ident ppSpace bs:bracketedBinder* ", " t:term : term =>
  `(∀ {$F : Type} [Field $F] [LinearOrder $F] [IsStrictOrderedRing $F]
     [Streets $F] [Spots $F $F] [City $F] [Laws $F $F]
     {$E : Type} [Field $E] [Algebra $F $E] [Algebra ℚ $E]
     [Spots $F $E] [Laws $F $E] [Factor $F $E]
     $bs:bracketedBinder*, $t)

class Theory : Prop where
  order_iff : ∀ʷ F E {k : Disk F E} {t w} (_hw : w ⬝ᵥ w = 1)
    (_hk : MetricSide k (put t w)) (_rk : Here t w (Radial3 k))
    (o : Kind) {μ} (_hμ : nice μ (put t w))
    (_hne : o = .den → μ (put t w) ≠ 0),
    OrderM 4 (T o z μ k) (put t w) ↔ Here t w (Clean k)
  order_var_iff : ∀ʷ F E {k h : Disk F E} {t w} (_hw : w ⬝ᵥ w = 1)
    (_hk : MetricSide k (put t w)) (_rk : Here t w (Radial3 k))
    (_ck : Here t w (Clean k))
    (_hh : SymSide h (put t w)) (_rh : Here t w (RadialVar3 h))
    (o : Kind) {μ} (_hμ : nice μ (put t w))
    (_hne : o = .den → μ (put t w) ≠ 0),
    OrderM 4 (dT o z μ k h) (put t w) ↔ Here t w (CleanVar k h)
  lead_order : ∀ʷ F E {k h : Disk F E} {x} (_hx : z x = 0)
    (_hk : MetricSide k x) (_hu : ∀ᶠ q in hood x, z q = 0 → UnitNormal k q)
    (_hh : SymSide h x) (_hl : LeadTF k h x) (o : Kind) {μ} (_hμ : nice μ x),
    OrderM 4 (dT o z μ k h) x ∧
    OrderM 4 (T o z μ (k+h) - T o z μ k) x
  lead_lie : ∀ʷ F E {k h : Disk F E} {x} (_hx : z x = 0)
    (_hk : MetricSide k x)
    (_hh : SymSide h x) (_hl : LeadTF k h x)
    {X : V4 F → V4 E} {a : V4 F → E}
    (_hX : niceV X x) (_ha : nice a x)
    (_he : ∀ᶠ q in hood x, X q ⬝ᵥ dz E z q = z q • a q)
    (_hK : ∀ᶠ q in hood x, z q = 0 → wLie .ric X a k q = 0),
    LeadTF k (wLie .ric X a h) x
  lead_pull : ∀ʷ F E {k h : Disk F E} {x}
    {f : V4 F → V4 F} {ρ : V4 F → F}
    (_hf : niceV f x) (_hj : (Jac f x).det ≠ 0)
    (_hρ : nice ρ x) (_hr : ρ x ≠ 0)
    (_he : ∀ᶠ q in hood x, z q = ρ q * z (f q))
    (_hk : MetricSide k (f x)) (_hl : LeadTF k h (f x)),
    LeadTF (pull f ρ k) (pull f ρ h) x
  finite_part : ∀ʷ F E {h j : Disk F E} {t w} (_hw : w ⬝ᵥ w = 1)
    (_hh : SymSide h (put t w)) (_hj : SymSide j (put t w))
    (_sh : Here t w (Soft h)) (_sj : Here t w (Soft j)),
    FinitePart h j t w
  outer {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Streets F] [Spots F F] [City F] [Laws F F]
    {k : Disk F F} {y t w} (hy : 0 < y) (hy' : y < 2) (hw : w ⬝ᵥ w = 1)
    (hk : IsMetricAt k (pt y t w))
    (rk : ∀ᶠ q in hood (pt y t w), Radial k q) :
    Outer k y t w
  N_base : ∀ʷ F E [Cal.Circle F] [CircleLaw F] (x : V4 F),
    N z (base E) x = 0
  volume_base : ∀ʷ F E (x : V4 F), IsVolumeAt (base E) (baseVol E) x
  negSch_symm : ∀ʷ F E {b : V3 F → M3 E} {v} (_hb : IsMetricAt b v),
    (negSch b v).IsSymm
  dNegSch_symm : ∀ʷ F E {b c : V3 F → M3 E} {v}
    (_hb : IsMetricAt b v) (_hc : SymAt c v),
    (dNegSch b c v).IsSymm

/-! ## Wall normal and `LeadTF` -/

variable {F E : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F] [Laws F F]
  [Field E] [Algebra F E]
  {k h j : Disk F E} {t : F} {w : V3 F} {x : V4 F}

local notation "φ" => algebraMap F E

theorem D_wall (hx : z x = 0) (i : Fin 4) :
    D i z x = -put 0 (tail x) i := by
  have ha := z_eq_zero.mp hx
  have hd : nice (fun y => tail y ⬝ᵥ tail y) x :=
    nice_sum fun j => (nice_tail j).mul (nice_tail j)
  have hp := (nice_const 1).add hd
  have hn : 1 + tail x ⬝ᵥ tail x ≠ 0 := by rw [ha]; positivity
  have he : dv tail x i ⬝ᵥ tail x = put 0 (tail x) i := by
    cases i using Fin.cases <;>
      simp [dotProduct, dv, tail, D_proj, Ne.symm (Fin.succ_ne_zero _), put_succ]
  unfold z factor
  rw [D_sub ((nice_const 2).div hp hn) (nice_const _),
    D_div (nice_const _) hp hn, D_add (nice_const _) hd, D_dotProduct nice_tail nice_tail,
    dotProduct_comm (tail x) (dv tail x i), he, ha, D_const, D_const]
  ring

variable [Spots F E] [Laws F E] [Collar.Theory]

theorem dz_wall (hx : z x = 0) : dz E z x = -(φ ∘ put 0 (tail x)) := by
  funext i
  rw [dz, D_map (nice_z _), D_wall hx, map_neg]
  rfl

theorem Radial.sharp (rk : Radial k x) (hx : z x = 0) (hk : (k x).det ≠ 0) :
    sharpZ k x = -(φ ∘ put 0 (tail x)) := by
  let n := put 0 (tail x)
  have hg : g x *ᵥ n = n := by
    have hf : factor (tail x) = 1 := sub_eq_zero.mp hx
    funext i
    by_cases hi : i = 0 <;> simp [n, g, Matrix.mulVec_diagonal, hi, hf]
  have he : k x *ᵥ (φ ∘ n) = φ ∘ n := by
    rw [Radial, RadialVar, Pi.sub_apply, Matrix.sub_mulVec, sub_eq_zero] at rk
    rw [rk, base]
    funext i
    rw [← RingHom.map_mulVec, hg]; rfl
  rw [sharpZ, dz_wall hx, Matrix.mulVec_neg, neg_inj]
  exact (congrArg _ he.symm).trans (by rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk), Matrix.one_mulVec])

theorem Radial.unitNormal (rk : Radial k x) (hx : z x = 0) (hk : (k x).det ≠ 0) :
    UnitNormal k x := by
  rw [UnitNormal, dz_wall hx, rk.sharp hx hk, neg_dotProduct, dotProduct_neg, neg_neg,
    ← RingHom.map_dotProduct, dot_put, z_eq_zero.mp hx, zero_mul, zero_add, map_one]

theorem LeadTF.quiet (hl : LeadTF k h (put t w)) (hw : w ⬝ᵥ w = 1)
    (hk : MetricSide k (put t w)) (rk : Radial k (put t w)) :
    Quiet h t w ∧ CubicTF k h t w := by
  have hz : z (put t w) = 0 := z_put hw
  have e := hood_self hl.lead hz
  rw [rk.sharp hz hk.det_ne, tail_put, Matrix.mulVec_neg, neg_eq_zero,
    stripM_put hw] at e
  have q := (quiet_iff hw hl.order.nice).mpr ⟨hl.order.vanish hw, e.1⟩
  exact ⟨q, (q.cubicTF hw hl.order.nice rk (hk.isSymm hz.ge) hk.det_ne).mpr e.2⟩

variable [Factor F E]

theorem Here.leadTF (hq : Here t w (Quiet h)) (ht : Here t w (CubicTF k h))
    (hk : MetricSide k (put t w)) (rk : Here t w (fun t w => Radial k (put t w)))
    (hh : niceM h (put t w)) : LeadTF k h (put t w) := by
  refine ⟨hq.order_quiet hh, ?_⟩
  filter_upwards [Here.disk.mp (hq.and (ht.and rk)), hk.eventually, hh.eventually]
    with x hx hk hh hz
  obtain ⟨q, qt, rk⟩ := hx hz
  rw [put_tail] at rk
  rw [rk.sharp hz hk.det_ne, stripM_of_zero hz, Matrix.mulVec_neg, neg_eq_zero]
  have hw := z_eq_zero.mp hz
  have hs := hk.isSymm hz.ge
  have hd := hk.det_ne
  nth_rw 1 [← put_tail x] at hh rk hs hd
  refine ⟨((quiet_iff hw hh).mp q).2, ?_⟩
  simpa only [put_tail] using (q.cubicTF hw hh rk hs hd).mp qt

/-! ## Some consequences -/

section
omit [Factor F E]

theorem sym_patch (hw : w ⬝ᵥ w = 1) {b : Wall F E} (hb : niceJointM b t w)
    (hs : Here t w (fun t w => (b t w).IsSymm)) : SymAt (patch b t) w := by
  refine ⟨(nice_patch hw hb).space, (hs.patch hw).mono fun v e => ?_⟩
  unfold patch
  dsimp only
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, e, Matrix.mul_assoc]

theorem SymSide.sym_patch (hk : SymSide k (put t w)) (hw : w ⬝ᵥ w = 1) :
    SymAt (patch (FG.wall k) t) w := by
  refine FG.sym_patch hw (nice_wall hk.nice) (Here.disk.mpr ?_)
  filter_upwards [hk.eventually] with x hx hz
  nth_rw 1 [← put_tail x] at hx
  exact hx.wall (z_eq_zero.mp hz)

theorem SymSide.metric_patch (hk : SymSide k (put t w)) (hw : w ⬝ᵥ w = 1)
    (hd : (FG.wall k t w).det ≠ 0) : IsMetricAt (patch (FG.wall k) t) w := by
  have hb := hk.sym_patch hw
  exact ⟨hb.nice, hb.symm, by rwa [patch_center hw]⟩

end

variable [Algebra ℚ E] [Theory]

theorem target_symm (hw : w ⬝ᵥ w = 1) (hk : SymSide k (put t w))
    (hd : (wall k t w).det ≠ 0) : (target (wall k) t w).IsSymm :=
  Theory.negSch_symm (hk.metric_patch hw hd)

theorem dTarget_symm (hw : w ⬝ᵥ w = 1) (hk : SymSide k (put t w))
    (hd : (wall k t w).det ≠ 0) (hh : SymSide h (put t w)) :
    (dTarget (wall k) (wall h) t w).IsSymm :=
  Theory.dNegSch_symm (hk.metric_patch hw hd) (hh.sym_patch hw)

omit [Collar.Theory] in
theorem order_N (hw : w ⬝ᵥ w = 1) (hk : MetricSide k (put t w))
    (rk : Here t w (Radial3 k)) :
    OrderM 4 (N z k) (put t w) ↔ Here t w (Clean k) :=
  Theory.order_iff hw hk rk .ric (nice_const 0) (by simp)

omit [Collar.Theory] in
theorem order_dN (hw : w ⬝ᵥ w = 1) (hk : MetricSide k (put t w))
    (rk : Here t w (Radial3 k)) (ck : Here t w (Clean k))
    (hh : SymSide h (put t w)) (rh : Here t w (RadialVar3 h)) :
    OrderM 4 (dN z k h) (put t w) ↔ Here t w (CleanVar k h) :=
  Theory.order_var_iff hw hk rk ck hh rh .ric (nice_const 0) (by simp)

omit [Collar.Theory] in
theorem order_B (hw : w ⬝ᵥ w = 1) (hk : MetricSide k (put t w))
    (rk : Here t w (Radial3 k)) :
    OrderM 4 (B z k) (put t w) ↔ Here t w (Clean k) :=
  Theory.order_iff hw hk rk .ein (nice_const 0) (by simp)

omit [Collar.Theory] in
theorem order_dB (hw : w ⬝ᵥ w = 1) (hk : MetricSide k (put t w))
    (rk : Here t w (Radial3 k)) (ck : Here t w (Clean k))
    (hh : SymSide h (put t w)) (rh : Here t w (RadialVar3 h)) :
    OrderM 4 (dB z k h) (put t w) ↔ Here t w (CleanVar k h) :=
  Theory.order_var_iff hw hk rk ck hh rh .ein (nice_const 0) (by simp)

omit [Laws F F] [Collar.Theory] [Theory] in
theorem baseVol_eq_vol : baseVol F = vol (base (F := F) F) := by
  funext x
  unfold baseVol vol
  rw [det_base, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply,
    rt_neg, show 6 = 3 * 2 from rfl, pow_mul, rt_sq_abs,
    abs_of_pos (pow_pos (pos_factor _) _)]

omit [Streets F] [Spots F F] [City F] [Laws F F] [Spots F E] [Laws F E]
  [Collar.Theory] [Factor F E] [Algebra ℚ E] [Theory] in
theorem baseVol_ne (x : V4 F) : baseVol E x ≠ 0 :=
  (map_ne_zero φ).mpr (pow_ne_zero _ (pos_factor _).ne')

section
variable [Cal.Circle F] [CircleLaw F]

theorem T_base (o) (μ) : T o z μ (base (F := F) E) = 0 := by
  funext x
  rw [convert_T _ _ _ (Fintype.card_fin _) metric_base.isMetric,
    Theory.N_base, Raw.convertOut_zero]
  rfl

theorem B_base : B z (base (F := F) E) = 0 := T_base .ein 0

theorem clean_base (hw : w ⬝ᵥ w = 1) : Clean (base E) t w := by
  refine Here.self ((order_N hw side_base ?_).mp ?_) hw
  · exact Here.of_forall fun _ _ hv => radial3_base hv
  · rw [show N z (base E) = _ from T_base .ric 0]
    exact fun _ _ => Order.zero ..

end

theorem nice_outW (hh : niceM h (put t w)) (hj : niceM j (put t w)) :
    niceAt (outW h j t w) 0 := by
  have hv := nice_rayV (nice_W (nice_z _) (Theory.volume_base _).nice
    nice_base det_base_ne hh hj)
  unfold outW
  simp only [Algebra.smul_def]
  refine niceAt.mul ?_ (niceAt_sum fun i => (niceAt.const _).mul (hv i))
  exact nice_map (((nice_rad zero_abs).pow 2).mul (nice_co.pow 3)).toNice

omit [Factor F E] [Theory]

theorem dTarget_zero (hw : w ⬝ᵥ w = 1) {b c : Wall F E}
    (hb : niceJointM b t w) (hd : (b t w).det ≠ 0)
    (hc : Here t w (fun p v => c p v = 0)) : dTarget b c t w = 0 := by
  rw [← dotM_target (niceWall.const (s := 0) hb) hw hd, dotM_const]
  exact hc.mono fun p v _ e => ⟨fun _ _ => niceAt.const _, (dotM_const _).trans e.symm⟩

theorem cleanVar_quiet (hw : w ⬝ᵥ w = 1) (hk : niceM k (put t w))
    (hd : (wall k t w).det ≠ 0) (hh : SymSide h (put t w))
    (rh : RadialVar3 h t w) (hz : Here t w (fun p v => wall h p v = 0)) :
    CleanVar k h t w ↔ Quiet h t w ∧ CubicTF k h t w := by
  have hz' := hz.self hw
  have ee : EE.pair (EE.linInv (wall k t w)⁻¹ (wall h t w)) (coef 3 k t w) = 0 := by
    rw [hz']
    simp [EE.linInv, EE.raise, EE.pair]
  have tt := dTarget_zero hw (nice_wall hk) hd hz
  constructor
  · rintro ⟨ho, ht, he⟩
    rw [ee, add_zero] at he
    refine ⟨rh.quiet hw hh fun n hn => ?_, he⟩
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
    · exact coef_zero.trans hz'
    · exact ho
    · exact ht.trans tt
  · rintro ⟨q, qt⟩
    exact ⟨q.coef 1 (by decide), (q.coef 2 le_rfl).trans tt.symm,
      by rw [ee, add_zero]; exact qt⟩

end FG
end

open Cal Filter Collar Ext WAction
open Ext.EE.Spot
open scoped Matrix

variable {F E : Type} [Field F] [Field E] [Algebra F E]
  [Streets F] [Spots F F] [Spots F E]

namespace WAction

/-! ## Shifting the weight -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (z : (ι → F) → F)

local notation "φ" => algebraMap F E

/-- Like `wjet`, but weight `a` instead of `-2` (as if differentiating
after multiplication by `z^a`). -/
def jetWt (a : E) (h : Tensor ι F E) (x : ι → F) : Raw.MJ ι E :=
  let t := φ (z x)
  let v := dz E z x
  let h₁ := dm h x
  (h x,
    fun i => t • h₁ i + (a * v i) • h x,
    fun i j => t^2 • ddm h x i j +
      (a*t) • (ddz E z x i j • h x + v j • h₁ i + v i • h₁ j) +
      (a * (a-1) * v i * v j) • h x)

variable {x : ι → F} {h : Tensor ι F E}

omit [Streets F] [Spots F F] in
theorem jetWt_negTwo : jetWt z (-2) h x = wjet z h x := by
  rw [jetWt, wjet, Raw.weight, jet]
  simp only [show (-2 : E) * (-2 - 1) = 6 by ring, neg_mul, neg_smul, ← sub_eq_add_neg]

variable [Laws F E]

theorem nice_jetWt [Algebra ℚ E] (a : E) (hz : nice z x) (hh : niceM h x) :
    Raw.NiceJet (jetWt z a h) x :=
  have ht : nice (fun y => φ (z y)) x := nice_map hz
  have hv : niceV (dz E z) x := nice_dz hz
  have hd : niceM (ddz E z) x := nice_ddz hz
  ⟨hh, fun i =>
    ((nice_dm hh i).smul ht).add (hh.smul ((nice_const a).mul (hv i))),
   fun i j =>
    ((((nice_ddm hh i j).smul (ht.pow 2)).add
        ((((hh.smul (hd i j)).add ((nice_dm hh i).smul (hv j))).add
          ((nice_dm hh j).smul (hv i))).smul ((nice_const a).mul ht)))).add
      (hh.smul (((nice_const _).mul (hv i)).mul (hv j)))⟩

theorem DD_mul {f g : (ι → F) → E} (hf : nice f x) (hg : nice g x) (i j : ι) :
    D i (D j (fun y => f y * g y)) x =
      (D i (D j f) x * g x + D j f x * D i g x) +
      (D i f x * D j g x + f x * D i (D j g) x) := by
  rw [D_congr ((hf.mul hg).diff j)
    (show _ =ᶠ[hood x] fun y => D j f y * g y + f y * D j g y from
      (hf.eventually.and hg.eventually).mono fun y h => D_mul h.1 h.2 j),
    D_add ((hf.diff j).mul hg) (hf.mul (hg.diff j)), D_mul (hf.diff j) hg,
    D_mul hf (hg.diff j)]

theorem jetWt_step (a : E) (hz : nice z x) (hh : niceM h x) :
    jetWt z a (fun y => φ (z y) • h y) x = φ (z x) • jetWt z (a+1) h x := by
  have ht : nice (fun y => φ (z y)) x := nice_map hz
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    ext p q
    simp [jetWt, dm, dz, D_mul ht (hh p q)]
    simp only [Algebra.smul_def (z x)]
    ring
  · funext i j
    ext p q
    simp [jetWt, dm, dz, ddm, ddz, DD_mul ht (hh p q), D_mul ht (hh p q)]
    simp only [Algebra.smul_def (z x)]
    ring

theorem jetWt_shift (a : E) (n : ℕ) (hz : nice z x) (hh : niceM h x) :
    jetWt z a (fun y => φ (z y)^n • h y) x =
      φ (z x)^n • jetWt z (a + n) h x := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_smul]
    rw [jetWt_step _ _ hz (hh.smul ((nice_map hz).pow n)), ih,
      Nat.cast_succ, add_right_comm a 1, add_assoc]

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem wjet_shift {k : Tensor ι F E} (n : ℕ) (hz : nice z x) (hh : niceM h x)
    (e : k =ᶠ[hood x] fun y => (z y)^n • h y) :
    wjet z k x = φ ((z x)^n) • jetWt z (-2 + (n : E)) h x := by
  have e' : k =ᶠ[hood x] fun y => φ (z y)^n • h y := by
    filter_upwards [e] with y hy
    rw [hy, ← map_pow, algebraMap_smul]
  rw [map_pow, ← jetWt_shift z (-2) n hz hh, jetWt_negTwo]
  exact ((wjet_slot z x).congr (hh.smul ((nice_map hz).pow n)) e'.symm).symm

end WAction

namespace FG

/-! ## Graded estimates -/

variable [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F]
  [City F] [Laws F F] [Laws F E] [Collar.Theory]
  {k h j l m : Disk F E} {μ : V4 F → E} {x : V4 F} {p q r s : ℕ}

local notation "φ" => algebraMap F E

def stripJet (n : ℕ) (h : Disk F E) :=
  jetWt z (-2 + (n : E)) (stripM n h)

omit [Algebra ℚ E] in
theorem OrderM.wjet (hh : OrderM p h x) :
    wjet z h x = φ ((z x)^p) • stripJet p h x :=
  wjet_shift z p (nice_z _) hh.strip hh.eqn

theorem OrderM.stripJet (hh : OrderM p h x) :
    Raw.NiceJet (stripJet p h) x :=
  nice_jetWt z _ (nice_z _) hh.strip

omit [Algebra ℚ E] in
private theorem gradedM {f g : V4 F → M4 E} (hg : niceM g x)
    (e : f =ᶠ[hood x] fun y => z y ^ p • g y) :
    OrderM p f x ∧ stripM p f x = g x :=
  ⟨.of_factor hg e, stripM_factor hg e⟩

omit [Algebra ℚ E] in
private theorem gradedV {f g : V4 F → V4 E} (hg : niceV g x)
    (e : f =ᶠ[hood x] fun y => z y ^ p • g y) :
    OrderV p f x ∧ stripV p f x = g x :=
  ⟨.of_factor hg e, stripV_factor hg e⟩

section

variable (o : Kind) (hk : niceM k x) (hd : (k x).det ≠ 0) (hμ : nice μ x)
include hk hd hμ

theorem graded_dT_strip
    (hh : OrderM p h x) :
    OrderM p (dT o z μ k h) x ∧
    stripM p (dT o z μ k h) x =
      Raw.dT o (data z μ k x)
        (stripJet p h x) := by
  refine gradedM (Raw.nice_dT o (nice_data (nice_z _) hμ hk hd)
    hh.stripJet) ?_
  filter_upwards [hh.eventually]
    with y hh
  rw [dT, hh.wjet,
    (Raw.dT_linear o _).map_smul]
  simp only [algebraMap_smul]

theorem graded_dT
    (hh : OrderM p h x) :
    OrderM p (dT o z μ k h) x :=
  (graded_dT_strip o hk hd hμ hh).1

theorem graded_d2T_strip
    (hh : OrderM p h x) (hj : OrderM q j x) :
    OrderM (p+q) (d2T o z μ k h j) x ∧
    stripM (p+q) (d2T o z μ k h j) x =
      Raw.d2T o (data z μ k x)
        (stripJet p h x) (stripJet q j x) := by
  refine gradedM (Raw.nice_d2T o (nice_data (nice_z _) hμ hk hd)
    hh.stripJet hj.stripJet) ?_
  filter_upwards [hh.eventually, hj.eventually]
    with y hh hj
  rw [d2T, hh.wjet, hj.wjet,
    (Raw.d2T_linear1 o _ _).map_smul,
    (Raw.d2T_linear2 o _ _).map_smul]
  simp only [pow_add, mul_smul, algebraMap_smul]

theorem graded_d2T
    (hh : OrderM p h x) (hj : OrderM q j x) :
    OrderM (p+q) (d2T o z μ k h j) x :=
  (graded_d2T_strip o hk hd hμ hh hj).1

theorem graded_d3T_strip
    (hh : OrderM p h x) (hj : OrderM q j x) (hl : OrderM r l x) :
    OrderM (p+q+r) (d3T o z μ k h j l) x ∧
    stripM (p+q+r) (d3T o z μ k h j l) x =
      Raw.d3T o (data z μ k x)
        (stripJet p h x) (stripJet q j x) (stripJet r l x) := by
  refine gradedM (Raw.nice_d3T o (nice_data (nice_z _) hμ hk hd)
    hh.stripJet hj.stripJet hl.stripJet) ?_
  filter_upwards [hh.eventually, hj.eventually, hl.eventually]
    with y hh hj hl
  rw [d3T, hh.wjet, hj.wjet, hl.wjet,
    (Raw.d3T_linear1 o _ _ _).map_smul,
    (Raw.d3T_linear2 o _ _ _).map_smul,
    (Raw.d3T_linear3 o _ _ _).map_smul]
  simp only [pow_add, mul_smul, algebraMap_smul]

theorem graded_d3T
    (hh : OrderM p h x) (hj : OrderM q j x) (hl : OrderM r l x) :
    OrderM (p+q+r) (d3T o z μ k h j l) x :=
  (graded_d3T_strip o hk hd hμ hh hj hl).1

theorem graded_J_strip
    (hh : OrderM p h x) :
    OrderV p (J z μ k h) x ∧
    stripV p (J z μ k h) x =
      Raw.J (data z μ k x)
        (stripJet p h x) := by
  refine gradedV (Raw.nice_J (nice_data (nice_z _) hμ hk hd)
    hh.stripJet) ?_
  filter_upwards [hh.eventually]
    with y hh
  rw [J, hh.wjet,
    (Raw.J_linear _).map_smul]
  simp only [algebraMap_smul]

theorem graded_J
    (hh : OrderM p h x) :
    OrderV p (J z μ k h) x :=
  (graded_J_strip hk hd hμ hh).1

theorem graded_dJ_strip
    (hh : OrderM p h x) (hj : OrderM q j x) :
    OrderV (p+q) (dJ z μ k h j) x ∧
    stripV (p+q) (dJ z μ k h j) x =
      Raw.dJ (data z μ k x)
        (stripJet p h x) (stripJet q j x) := by
  refine gradedV (Raw.nice_dJ (nice_data (nice_z _) hμ hk hd)
    hh.stripJet hj.stripJet) ?_
  filter_upwards [hh.eventually, hj.eventually]
    with y hh hj
  rw [dJ, hh.wjet, hj.wjet,
    (Raw.dJ_linear1 _ _).map_smul,
    (Raw.dJ_linear2 _ _).map_smul]
  simp only [pow_add, mul_smul, algebraMap_smul]

theorem graded_dJ
    (hh : OrderM p h x) (hj : OrderM q j x) :
    OrderV (p+q) (dJ z μ k h j) x :=
  (graded_dJ_strip hk hd hμ hh hj).1

theorem graded_W_strip
    (hh : OrderM p h x) (hj : OrderM q j x) :
    OrderV (p+q) (W z μ k h j) x ∧
    stripV (p+q) (W z μ k h j) x =
      Raw.W (data z μ k x)
        (stripJet p h x) (stripJet q j x) := by
  refine gradedV (Raw.nice_W (nice_data (nice_z _) hμ hk hd)
    hh.stripJet hj.stripJet) ?_
  filter_upwards [hh.eventually, hj.eventually]
    with y hh hj
  rw [W, hh.wjet, hj.wjet,
    (Raw.W_linear1 _ _).map_smul,
    (Raw.W_linear2 _ _).map_smul]
  simp only [pow_add, mul_smul, algebraMap_smul]

theorem graded_W
    (hh : OrderM p h x) (hj : OrderM q j x) :
    OrderV (p+q) (W z μ k h j) x :=
  (graded_W_strip hk hd hμ hh hj).1

theorem graded_dW_strip
    (hh : OrderM p h x) (hj : OrderM q j x) (hl : OrderM r l x) :
    OrderV (p+q+r) (dW z μ k h j l) x ∧
    stripV (p+q+r) (dW z μ k h j l) x =
      Raw.dW (data z μ k x)
        (stripJet p h x) (stripJet q j x) (stripJet r l x) := by
  refine gradedV (Raw.nice_dW (nice_data (nice_z _) hμ hk hd)
    hh.stripJet hj.stripJet hl.stripJet) ?_
  filter_upwards [hh.eventually, hj.eventually, hl.eventually]
    with y hh hj hl
  rw [dW, hh.wjet, hj.wjet, hl.wjet,
    (Raw.dW_linear1 _ _ _).map_smul,
    (Raw.dW_linear2 _ _ _).map_smul,
    (Raw.dW_linear3 _ _ _).map_smul]
  simp only [pow_add, mul_smul, algebraMap_smul]

theorem graded_dW
    (hh : OrderM p h x) (hj : OrderM q j x) (hl : OrderM r l x) :
    OrderV (p+q+r) (dW z μ k h j l) x :=
  (graded_dW_strip hk hd hμ hh hj hl).1

theorem graded_d2W_strip
    (hh : OrderM p h x) (hj : OrderM q j x) (hl : OrderM r l x) (hm : OrderM s m x) :
    OrderV (p+q+r+s) (d2W z μ k h j l m) x ∧
    stripV (p+q+r+s) (d2W z μ k h j l m) x =
      Raw.d2W (data z μ k x)
        (stripJet p h x) (stripJet q j x) (stripJet r l x) (stripJet s m x) := by
  refine gradedV (Raw.nice_d2W (nice_data (nice_z _) hμ hk hd)
    hh.stripJet hj.stripJet hl.stripJet hm.stripJet) ?_
  filter_upwards [hh.eventually, hj.eventually, hl.eventually, hm.eventually]
    with y hh hj hl hm
  rw [d2W, hh.wjet, hj.wjet, hl.wjet, hm.wjet,
    (Raw.d2W_linear1 _ _ _ _).map_smul,
    (Raw.d2W_linear2 _ _ _ _).map_smul,
    (Raw.d2W_linear3 _ _ _ _).map_smul,
    (Raw.d2W_linear4 _ _ _ _).map_smul]
  simp only [pow_add, mul_smul, algebraMap_smul]

theorem graded_d2W
    (hh : OrderM p h x) (hj : OrderM q j x) (hl : OrderM r l x) (hm : OrderM s m x) :
    OrderV (p+q+r+s) (d2W z μ k h j l m) x :=
  (graded_d2W_strip hk hd hμ hh hj hl hm).1

end

/-! ## Linear approximation

The filtration by vanishing order also controls the nonlinear operators.
-/

open scoped DualNumber

local notation "R" => V4 F → E

/-- Relation saying the second (dual-valued) expression gives the
linear approximation of the first one in the perturbation. -/
def approxRel (x : V4 F) (p q : ℕ) (hle : q ≤ p+p) :
    EE.Rel R (DualNumber R) where
  r _ a A := nice A.fst x ∧ Order p A.snd x ∧ Order q (a - A.fst - A.snd) x
  mono h _ := h
  add h k := ⟨h.1.add k.1, h.2.1.add k.2.1, (h.2.2.add k.2.2).congr
    (Eventually.of_forall fun _ => by simp; ring)⟩
  neg h := ⟨h.1.neg, h.2.1.neg, h.2.2.neg.congr (Eventually.of_forall fun _ => by simp; ring)⟩
  zero := by
    simp
    exact ⟨nice_const _, Order.zero .., Order.zero ..⟩
  one := by
    simp
    exact ⟨nice_const _, Order.zero .., Order.zero ..⟩
  half := by
    refine ⟨nice_const EE.half, Order.zero p x, ?_⟩
    change Order q ((EE.half : R) - EE.half - 0) x
    rw [sub_self, sub_zero]; exact Order.zero ..
  mul {_ _ a b A B} h k := by
    have ha : nice a x := (h.2.2.nice.add (h.1.add h.2.1.nice)).congr
      (Eventually.of_forall fun _ => by simp)
    refine ⟨h.1.mul k.1, (Order.nice_mul h.1 k.2.1).add (h.2.1.mul_nice k.1),
      ((((Order.nice_mul ha k.2.2).add (h.2.2.mul_nice (k.1.add k.2.1.nice))).add
        ((h.2.1.mul k.2.1).mono hle))).congr ?_⟩
    exact Eventually.of_forall fun _ => by simp; ring

private theorem approx_wjet (hk : niceM k x) (hj : niceM j x) (hh : OrderM p (j-k) x)
    (hle : q ≤ p+p) :
    (approxRel x p q hle).jet 0 0
      (Raw.stackJet (wjet z j))
      (Raw.duoJ (Raw.stackJet (wjet z k)) (Raw.stackJet (wjet z (j-k)))) := by
  have hw := nice_wjet (nice_z x) hk
  have hs := hh.stripJet
  have he : ∀ᶠ y in hood x,
      wjet z j y - wjet z k y - wjet z (j-k) y = 0 :=
    (hj.eventually.and hk.eventually).mono fun y hy =>
      sub_eq_zero.mpr ((wjet_slot z y).sub hy.1 hy.2).symm
  have eo : ∀ᶠ y in hood x, wjet z (j-k) y = z y ^ p • stripJet p (j-k) y :=
    hh.eventually.mono fun y hy => hy.wjet.trans (by rw [algebraMap_smul])
  exact ⟨fun i j => ⟨hw.val i j, hh i j,
    (Order.zero ..).congr (he.mono fun _ e => congrArg (fun v => v.1 i j) e.symm)⟩,
   fun a i j => ⟨hw.first a i j, Order.of_factor (hs.first a i j)
      (eo.mono fun _ e => congrArg (fun v => v.2.1 a i j) e),
    (Order.zero ..).congr (he.mono fun _ e => congrArg (fun v => v.2.1 a i j) e.symm)⟩,
   fun a b i j => ⟨hw.second a b i j, Order.of_factor (hs.second a b i j)
    (eo.mono fun _ e => congrArg (·.2.2 a b i j) e),
    (Order.zero ..).congr (he.mono fun _ e => congrArg (·.2.2 a b i j) e.symm)⟩⟩

omit [Algebra ℚ E] in
theorem inv_remainder (hk : niceM k x) (hd : (k x).det ≠ 0)
    (hj : niceM j x) (he : (j x).det ≠ 0) (hh : OrderM p (j-k) x) :
    OrderM (p+p)
      (fun y => (j y)⁻¹ - (k y)⁻¹ + (k y)⁻¹ * (j y - k y) * (k y)⁻¹) x := by
  have hl := OrderM.nice_mul (hj.inv he) hh
  have hr := (OrderM.nice_mul (hk.inv hd) hh).mul_nice (hk.inv hd)
  refine (hl.mul hr).congr ?_
  filter_upwards [hk.det.eventually_ne hd, hj.det.eventually_ne he] with y hd he
  have el : (j y)⁻¹ * (j y - k y) * (k y)⁻¹ = (k y)⁻¹ - (j y)⁻¹ := by
    rw [mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he), sub_mul,
      one_mul, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one]
  rw [Pi.sub_apply, ← mul_assoc, ← mul_assoc, el, sub_mul, sub_mul, el]
  abel

theorem graded_dvol (hμ : nice μ x) (hk : niceM k x) (hd : (k x).det ≠ 0)
    (hh : OrderM p h x) : Order p (fun y => Raw.dvol (μ y) (k y)⁻¹ (h y)) x :=
  Order.nice_mul ((nice_const _).mul hμ)
    (by
      have ht : OrderM p (fun y => (h y)ᵀ) x := fun i j => hh j i
      rw [← zero_add p]
      exact (OrderM.of_nice (hk.inv hd)).pair ht)

variable {ν : V4 F → E}
variable (hk : niceM k x) (hd : (k x).det ≠ 0)
  (hj : niceM j x) (he : (j x).det ≠ 0)
  (hh : OrderM p (j-k) x)

include hk hd hj he hh

section

variable (hle : q ≤ p+p) (hμ : nice μ x)
  (hv : Order q (fun y => ν y - μ y - Raw.dvol (μ y) (k y)⁻¹ ((j-k) y)) x)
include hle hμ hv

private theorem approx_data :
    (approxRel x p q hle).state 0 0
      (Raw.stackState (data z ν j))
      (Raw.tangent (Raw.stackState (data z μ k)) (Raw.stackJet (wjet z (j-k)))) := by
  let u := Raw.stackM fun y => (k y)⁻¹
  let h := Raw.stackM (j-k)
  let ev := Pi.evalRingHom (fun _ : V4 F => E)
  refine ⟨approx_wjet hk hj hh hle, ?_, ?_⟩
  · have e : EE.linInv u h = Raw.stackM (fun y => EE.linInv (k y)⁻¹ ((j-k) y)) := by
      ext a b y
      exact congrArg (fun v => v a b) (EE.map_linInv (ev y) u h)
    change (approxRel x p q hle).mat 0 _ (EE.duoM u (EE.linInv u h))
    rw [e]
    have hu := hk.inv hd
    intro a b
    refine ⟨hu a b, ((OrderM.nice_mul hu hh).mul_nice hu a b).neg, ?_⟩
    apply ((inv_remainder hk hd hj he hh).mono hle a b).congr
    refine Eventually.of_forall fun y => ?_
    exact (sub_neg_eq_add ..).symm
  · have e : Raw.dvol μ u h = fun y => Raw.dvol (μ y) (k y)⁻¹ ((j-k) y) :=
      funext fun y => EE.map_linVol (ev y) μ u hᵀ
    change (approxRel x p q hle).r 0 ν (EE.duo μ (Raw.dvol μ u h))
    rw [e]
    exact ⟨hμ, graded_dvol hμ hk hd hh, hv⟩

/-- The quadratic estimate. If `j - k` is of order `p`, and the volume
has the appropriate variation to order `q ≤ 2p`, the error in the
linear approximation to the change in `T` is of order `q`. -/
theorem approx_T (o : Kind) :
    OrderM q (T o z ν j - T o z μ k - dT o z μ k (j-k)) x := by
  have e := (approxRel x p q hle).T o (approx_data hk hd hj he hh hle hμ hv)
  rw [Raw.T_tangent, ← Raw.stack_T, ← Raw.stack_T, ← Raw.stack_dT] at e
  exact fun i j => (e i j).2.2

theorem approx_dT (o : Kind)
    (hl : niceM l x) (hm : niceM m x) (hdiff : OrderM p (m-l) x) :
    OrderM q (dT o z ν j m - dT o z μ k l -
      (d2T o z μ k (j-k) l + dT o z μ k (m-l))) x := by
  have e := (approxRel x p q hle).dT o (approx_data hk hd hj he hh hle hμ hv)
    (approx_wjet hl hm hdiff hle)
  rw [Raw.dT_tangent, ← Raw.stack_dT, ← Raw.stack_dT,
    ← Raw.stack_d2T, ← Raw.stack_dT] at e
  exact fun i j => (e i j).2.2

end

theorem approx_N :
    OrderM (p+p) (N z j - N z k - dN z k (j-k)) x := by
  refine approx_T hk hd hj he hh le_rfl (ν := 0) (nice_const 0) ?_ .ric
  simp only [Pi.zero_apply, Raw.dvol, mul_zero, zero_mul, sub_zero]
  exact Order.zero ..

variable (hμ : nice μ x) (hv : Order p (ν-μ) x)
include hμ hv

theorem graded_T_sub (o : Kind) : OrderM p (T o z ν j - T o z μ k) x := by
  have e := approx_T hk hd hj he hh (by omega : p ≤ p+p) hμ
    (hv.sub (graded_dvol hμ hk hd hh)) o
  rw [← sub_add_cancel (T o z ν j - T o z μ k) (dT o z μ k (j-k))]
  exact e.add (graded_dT o hk hd hμ hh)

theorem graded_dT_sub (o : Kind)
    (hl : niceM l x) (hm : niceM m x) (hdiff : OrderM p (m-l) x) :
    OrderM p (dT o z ν j m - dT o z μ k l) x := by
  have e := approx_dT hk hd hj he hh (by omega : p ≤ p+p) hμ
    (hv.sub (graded_dvol hμ hk hd hh)) o hl hm hdiff
  rw [← sub_add_cancel (dT o z ν j m - dT o z μ k l)
    (d2T o z μ k (j-k) l + dT o z μ k (m-l))]
  exact e.add ((graded_d2T o hk hd hμ hh (.of_nice hl)).add
    (graded_dT o hk hd hμ hdiff))

end FG

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
