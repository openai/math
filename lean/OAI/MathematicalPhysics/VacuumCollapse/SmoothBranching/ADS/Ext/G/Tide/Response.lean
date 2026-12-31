module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Equation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinCov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# AF bounds for the model fields

Besides valuation bounds, for the static term we derive ordinary size
bounds with constants independent of the zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped TensorLinear

section

open ZoomCalc Screen AxK
open Screen.SS hiding D Y
open scoped Matrix

open Model

variable [Zoom]

omit [Zoom] in
private lemma log_three : 1 / 100 < Real.log 3 - 16/15 ∧ Real.log 3 - 16/15 < 8 / 100 := by
  have l := Real.sum_range_le_log_div (x := 1/2) (by norm_num) (by norm_num) 2
  have u := Real.log_div_le_sum_range_add (x := 1/2) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at l u
  constructor <;> linarith

lemma normalization_eq : normalization = K.real (Real.log 3 - 16/15) := by
  simp only [normalization, map_sub, ← K.log_real, map_div₀, map_ofNat]

lemma normalization_exact : ExactPrice 0 normalization :=
  normalization_eq.symm ▸ ExactPrice.real (ne_of_gt ((by norm_num : (0:ℝ) < 1/100).trans log_three.1))

lemma ν_bounds : 1 < ν ∧ ν < 10 := by
  obtain ⟨l, u⟩ := log_three
  have l' := K.real_strictMono l
  have u' := K.real_strictMono u
  rw [← normalization_eq, map_div₀, map_one, map_ofNat] at l'
  rw [← normalization_eq, map_div₀, map_ofNat, map_ofNat] at u'
  have h : 0 < 45 * normalization := by linarith
  rw [ν, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

lemma exact_num (n : ℕ) [n.AtLeastTwo] : ExactPrice 0 (ofNat(n) : K) := by
  simpa only [map_ofNat] using ExactPrice.real (NeZero.ne _ : (ofNat(n):ℝ) ≠ 0)

lemma exact_inv_num (n : ℕ) [n.AtLeastTwo] : ExactPrice 0 (ofNat(n) : K)⁻¹ :=
  (neg_zero (G := ℝ)) ▸ (exact_num _).inv

lemma collar_lower {w} (hw : 0 ≤ w) {x} (hx : x ∈ extAF w) : 5/2 < srad x := by
  rcases hx with h | h
  · linarith
  · have h := (h.mono hw).abs_lt (exact_inv_num 2).low
    rw [abs_of_pos (by positivity : 0 < (2:K)⁻¹), abs_lt] at h
    linarith

lemma outside {w} (hw : 0 ≤ w) {x} (hx : x ∈ extAF w) : 2 < srad x :=
  lt_trans (by norm_num) (collar_lower hw hx)

lemma lapse_lower {x} (hx : x ∈ extAF 0) : (5:K)⁻¹ ≤ f (srad x)⁻¹ := by
  have h := collar_lower le_rfl hx
  rw [f, le_sub_comm, ← div_eq_mul_inv, div_le_iff₀ (show 0 < srad x by linarith)]
  linarith

namespace Infinity

open KerrK (square)

abbrev Pt := K × X4

def cap : Set Pt := {b | Price 0 b ∧ Low 0 (f b.1)}

structure On (p : ℝ) (u : Pt → K) : Prop where
  lifts : LiftsOn u cap
  hol : Hol u cap
  price : ∀ x ∈ cap, Price p (u x)

def Shell (p : ℝ) (U : Pt → T4) : Prop :=
  ∀ i j, On p (fun x => U x i j)

variable {p : ℝ}

namespace On

variable {u v : Pt → K}

lemma const {c : K} (hc : Price p c) : On p (fun _ => c) :=
  ⟨.const _, .const _, fun _ _ => hc⟩

lemma n (k : ℕ) [k.AtLeastTwo] : On 0 (fun _ => ofNat(k)) :=
  const (.ofNat _)

lemma one : On 0 (fun _ => 1) := const .one

lemma z : On 0 Prod.fst :=
  ⟨.fst .id, .fst .id, fun _ h => h.1.1⟩

lemma dir (i : I4) : On 0 (fun x => x.2 i) :=
  ⟨.apply (.snd .id) i, .apply (.snd .id) i, fun _ h => h.1.2 i⟩

lemma add (h : On p u) (k : On p v) : On p (fun x => u x + v x) :=
  ⟨h.lifts.add k.lifts, h.hol.add k.hol, fun x hx => (h.price x hx).add (k.price x hx)⟩

lemma sub (h : On p u) (k : On p v) : On p (fun x => u x - v x) :=
  ⟨h.lifts.sub k.lifts, h.hol.sub k.hol, fun x hx => (h.price x hx).sub (k.price x hx)⟩

lemma neg (h : On p u) : On p (fun x => -u x) :=
  ⟨h.lifts.neg, h.hol.neg, fun x hx => (h.price x hx).neg⟩

lemma mul (h : On p u) (k : On 0 v) : On p (fun x => u x * v x) :=
  ⟨h.lifts.mul k.lifts, h.hol.mul k.hol, fun x hx =>
    ((h.price x hx).mul (k.price x hx)).mono (add_zero _).ge⟩

lemma left (h : On 0 u) (k : On p v) : On p (fun x => u x * v x) := by
  simpa only [mul_comm (v _) (u _)] using k.mul h

lemma sq (h : On 0 u) : On 0 (fun x => u x ^ 2) := by
  simpa only [pow_two] using h.mul h

lemma cube (h : On 0 u) : On 0 (fun x => u x ^ 3) := by
  simp_rw [pow_succ _ 2]
  exact h.sq.mul h

lemma div (h : On p u) (k : ℕ) [k.AtLeastTwo] : On p (fun x => u x / ofNat(k)) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul (const (exact_inv_num k).price)

lemma sum {u : Pt → I4 → K} (h : ∀ i, On p (fun x => u x i)) :
    On p (fun x => ∑ i, u x i) :=
  ⟨.sum fun i _ => (h i).lifts, .sum fun i _ => (h i).hol,
   fun x hx => .sum fun i _ => (h i).price x hx⟩

lemma lapse : On 0 (fun x => f x.1) :=
  one.sub ((n 2).mul z)

lemma exact_lapse {x} (hx : x ∈ cap) : ExactPrice 0 (f x.1) :=
  ⟨lapse.price x hx, hx.2⟩

lemma lapse_inv [ArcTheory] : On 0 (fun x => (f x.1)⁻¹) where
  lifts := lapse.lifts.inv fun _ hx => (exact_lapse hx).ne_zero
  hol _ hg hm := (lapse.hol hg hm).inv (fun _ ht => lapse.price _ (hm ht)) (hm zero_mem_delta).2
  price _ hx := (exact_lapse hx).inv.price.mono (neg_zero (G := ℝ)).ge

lemma logPart_on [ElemTheory] : On 0 (fun x => logPart x.1) := by
  have e x (hx : x ∈ cap) : ExactPrice 0 (3 * f x.1) := by
    simpa only [add_zero] using (exact_num 3).mul (exact_lapse hx)
  refine ⟨((n 3).mul lapse).lifts.log fun _ hx => (e _ hx).ne_zero, ?_, fun _ _ => .log _⟩
  intro _ hg hm
  have e0 := e _ (hm zero_mem_delta)
  exact (((n 3).mul lapse).hol hg hm).log e0.low (fun _ ht => (e _ (hm ht)).price.sub e0.price)

end On

namespace Shell

variable {U V : Pt → T4}

lemma const {T : T4} (h : Price p T) : Shell p (fun _ => T) :=
  fun i j => .const (h i j)

lemma smul {u} (h : On p u) (k : Shell 0 U) : Shell p (fun x => u x • U x) :=
  fun i j => h.mul (k i j)

lemma scale (h : Shell p U) {u} (k : On 0 u) : Shell p (fun x => u x • U x) :=
  fun i j => k.left (h i j)

lemma add (h : Shell p U) (k : Shell p V) : Shell p (fun x => U x + V x) :=
  fun i j => (h i j).add (k i j)

lemma sub (h : Shell p U) (k : Shell p V) : Shell p (fun x => U x - V x) :=
  fun i j => (h i j).sub (k i j)

lemma mul (h : Shell p U) (k : Shell 0 V) : Shell p (fun x => U x * V x) :=
  fun i j => .sum fun l => (h i l).mul (k l j)

lemma left (h : Shell 0 U) (k : Shell p V) : Shell p (fun x => U x * V x) :=
  fun i j => .sum fun l => (h i l).left (k l j)

lemma nn : Shell 0 (fun x => square x.2) :=
  fun i j => (On.dir i).mul (On.dir j)

variable [AxK.Theory]

lemma tt : Shell 0 (fun _ => square dt) :=
  fun i j => (On.const (price_dt i)).mul (On.const (price_dt j))

lemma angular : Shell 0 (fun x => tan x.2) :=
  ((const .one).sub tt).sub nn

lemma rad {a b c} (ha : On 0 a) (hb : On 0 b) (hc : On 0 c) :
    Shell 0 (fun x => radial x.2 (a x) (b x) (c x)) :=
  ((tt.scale ha).add (nn.scale hb)).add (angular.scale hc)

end Shell

open On

lemma kottler_shell [AxK.Theory] [ArcTheory] :
    Shell 0 (fun x => kottler x.1 x.2) := by
  apply Shell.rad
  · exact (lapse.neg.mul (((n 3).add ((n 8).mul z)).add ((n 30).mul z.sq))).div 3
  · apply On.div
    simp_rw [div_eq_mul_inv]
    exact (((n 3).add ((n 20).mul z)).sub ((n 9).mul z.sq)).mul lapse_inv
  · exact (((n 2).add ((n 14).mul z)).add ((n 21).mul z.sq)).div 3

def electric (S : T4) (x : Pt) : T4 :=
  normalization⁻¹ • polar S x.1 x.2

lemma electric_shell [AxK.Theory] [ArcTheory] [ElemTheory]
    {S : T4} (h : Price p S) : Shell p (electric S) := by
  have hlog := logPart_on.sub ((n 16).div 15)
  have hH : On 0 (fun x => H x.1) := by
    unfold H
    simp_rw [div_mul_eq_div_div, div_eq_mul_inv _ (f _)]
    exact ((((lapse.mul hlog).add ((n 2).mul z)).sub ((n 2).mul z.sq)).sub
      ((((n 8).mul z.cube).div 15).mul lapse_inv)).sub (((n 4).mul z.cube).div 5)
  have hJ : On 0 (fun x => J x.1) :=
    ((((one.sub ((n 2).mul z.sq)).mul hlog).add ((n 2).mul z)).add
      ((n 2).mul z.sq)).sub (((n 8).mul z.cube).div 5)
  have hy : On p (fun x => Y S x.2) :=
    .sum fun i => (On.dir i).left (.sum fun j => (On.const (h i j)).mul (On.dir j))
  have hp := Shell.angular
  have hz : Shell p (fun x => Z S x.2) :=
    (((hp.left (.const h)).mul hp).sub (.smul hy hp)).scale (n 2)
  have hg : On 0 (fun x => Gcoef x.1) := (((n 2).mul z.sq).mul logPart_on).div 15
  unfold electric Model.polar
  simp_rw [div_eq_mul_inv]
  exact ((Shell.smul hy (.rad (lapse.mul hH) (hH.mul lapse_inv) hJ)).add
    (hz.scale hg)).scale (.const (normalization_exact.inv.price.mono (neg_zero (G := ℝ)).ge))

def coords (x : X4) : Pt := ((srad x)⁻¹, dr x)

lemma cap_coords [AxK.Theory] [AFTheory] {x} (hx : x ∈ extAF 0) : coords x ∈ cap := by
  refine ⟨⟨?_, price_dr x⟩, ?_⟩
  · simpa only [coords, neg_zero] using (srad_low le_rfl hx).inv
  · exact (exact_inv_num 5).low.of_abs_le
      ((abs_of_pos (by positivity : 0 < (5:K)⁻¹)).le.trans
        ((lapse_lower hx).trans (le_abs_self _)))

lemma cap_delta {N : X4} (hn : Price 0 N) {t : K} (ht : t ∈ delta) : (t, N) ∈ cap := by
  have ht : High 0 t := ht
  refine ⟨⟨ht.price, hn⟩, fun (h : High 0 (1 - 2*t)) => (ExactPrice.one (A := K)).low ?_⟩
  have hm := (Price.ofNat 2).mul_high ht
  rw [add_zero] at hm
  simpa using h.add hm

def render (U : Pt → T4) : Ten := fun x =>
  srad x ^ 2 • U (coords x)

def rim (U : Pt → T4) : Ten := fun x =>
  srad x ^ 2 • U (0, dr x)

namespace Shell

variable {U : Pt → T4}

lemma lifts (h : Shell p U) : LiftsOn U cap := .matrix fun i j => (h i j).lifts
lemma hol (h : Shell p U) : Hol U cap := fun _ hg hm i j => (h i j).hol hg hm
lemma price (h : Shell p U) {x} (hx : x ∈ cap) : Price p (U x) :=
  fun i j => (h i j).price x hx

lemma arc (h : Shell p U) {N : X4} (hn : Price 0 N) : Arc (fun t => U (t, N)) :=
  h.hol (.pair .id (.const N)) fun _ ht => cap_delta hn ht

variable [AxK.Theory] [AFTheory]

lemma reg [ArcTheory] (h : Shell p U) : RegAF 0 (render U) where
  lifts := by
    have r : LiftsOn srad (extAF 0) := ⟨_, model_srad.mono (Set.subset_univ _)⟩
    have c : LiftsOn coords (extAF 0) :=
      (r.inv fun _ hx => (srad_pos le_rfl hx).ne').pair
        ⟨_, model_dr.mono fun _ hx => srad_pos le_rfl hx⟩
    exact (r.pow 2).smul (h.lifts.comp c fun _ hx => cap_coords hx)
  hol x hx := by
    obtain ⟨s, _, he⟩ := exists_cost le_rfl hx
    have eq : discAF 0 x = disc (-s) x := by rw [discAF_eq he, zero_sub]
    have r := eq.symm ▸ hol_srad he.low
    have c : Hol coords (discAF 0 x) :=
      (r.inv fun _ => cost_discAF he le_rfl).pair (eq.symm ▸ hol_dr he.low)
    exact (r.pow 2).smul (h.hol.comp c fun _ hy => cap_coords (discAF_subset le_rfl hx hy))

lemma coarse (h : Shell p U) : BoundAF 0 0 (-2) p (render U) :=
  .of_val fun _ hx _ he =>
    ((he.pow 2).price.smul (h.price (cap_coords hx))).mono (by push_cast; linarith)

lemma bound [ArcTheory] (h : Shell p U) : BoundAF 0 2 (-2) p (render U) := by
  simpa only [mul_zero, sub_zero] using h.coarse.more h.reg le_rfl 2

lemma drop [ArcTheory] (h : Shell p U) :
    BoundAF 0 0 (-1) p (render U - rim U) := by
  refine .of_val fun x hx s he => ?_
  rw [Pi.sub_apply, render, rim, ← smul_sub]
  suffices g : Price (p+s) (U (coords x) - U (0, dr x)) from
    ((he.pow 2).price.smul g).mono (by push_cast; linarith)
  have hp t (ht : t ∈ delta) := h.price (cap_delta (price_dr x) ht)
  rcases le_or_gt s 0 with hs | hs
  · exact ((h.price (cap_coords hx)).sub (hp _ zero_mem_delta)).mono (by linarith)
  · have hr : Price s (srad x)⁻¹ := by simpa only [neg_neg] using he.inv.price
    exact (h.arc (price_dr x)).price_sub hp (hr.high hs) zero_mem_delta
      (by rwa [sub_zero])

end Shell

lemma coords_sphere (n : KS2) {r : K} (hr : 0 < r) :
    srad (ktx 0 (r • n.1)) = r ∧ dr (ktx 0 (r • n.1)) = ktx 0 n.1 := by
  have e : srad (ktx 0 (r • n.1)) = r := by
    rw [srad, ksp_ktx, smul_dotProduct, dotProduct_smul, n.2,
      smul_eq_mul, smul_eq_mul, mul_one, ← pow_two, K.sqrt_sq hr.le]
  refine ⟨e, ?_⟩
  rw [dr, e, ksp_ktx, inv_smul_smul₀ hr.ne']

variable [AxK.Theory]

lemma render_sta (U : Pt → T4) (x : X4) : StationaryAt (render U) x := by
  intro t
  simp only [render, coords, srad_shiftT, dr_shiftT]

lemma Shell.ear [ArcTheory] [AFTheory] [Neck.NeckTheory]
    {U} (h : Shell p U) : Ear 0 0 1 2 (render U) where
  reg := h.reg
  sta x _ := render_sta U x
  bounded := ⟨_, by push_cast; exact h.coarse⟩
  neck n := by
    have hn : Price 0 (ktx 0 n.1) := by
      rw [← (coords_sphere n one_pos).2]
      exact price_dr _
    refine (Neck.Both.of_arc (h.arc hn) ⟨_, fun _ ht => h.price (cap_delta hn ht)⟩).congr ?_
    intro y hy
    have hr := one_div_pos.mpr (Neck.mem_belt_zero.mp hy).1
    rw [Ear.ray, render, coords, (coords_sphere n hr).1, (coords_sphere n hr).2,
      zpow_neg, zpow_ofNat, inv_smul_smul₀ (pow_ne_zero _ hr.ne'), one_div, inv_inv]
  wide x hx _ := h.reg.hol x hx

end Infinity

/-- Quadratic function obtained by discarding the temporal input. -/
def crest (S : T4) : Ten :=
  fun x => Y S (ktx 0 (ksp x)) • 1

open KerrK (square)

lemma r_dr {x : X4} (hx : 0 < srad x) :
    srad x • dr x = ktx 0 (ksp x) := by
  ext i
  cases i using Fin.cases
  · simp [Equation.dr_zero]
  · rw [Pi.smul_apply, Equation.dr_succ, Equation.z, smul_eq_mul,
      mul_inv_cancel_left₀ hx.ne']
    rfl

namespace Infinity

lemma sea_rim {x} (hx : 0 < srad x) :
    sea x = rim (fun b => kottler b.1 b.2) x := by
  have sq : ksp x ⬝ᵥ ksp x = srad x ^ 2 := (K.sq_sqrt (K.sqrt_pos.mp hx).le).symm
  rw [sea, rim, ← r_dr hx, sq]
  have k (N : X4) : kottler 0 N = radial N (-1) 1 (2/3) := by
    unfold kottler f
    norm_num
  rw [k]
  dsimp only
  tensor_linear unfolding [radial, tan, square]

lemma electric_zero (S : T4) (N : X4) :
    electric S (0, N) = Y S N • 1 := by
  have p : polar S 0 N = normalization • Y S N • 1 := by
    unfold Model.polar H J Gcoef logPart f normalization
    norm_num
    tensor_linear unfolding [radial, tan]
  rw [electric, p, inv_smul_smul₀ normalization_exact.ne_zero]

lemma crest_rim {x} (hx : 0 < srad x) (S : T4) :
    crest S x = rim (electric S) x := by
  rw [rim, electric_zero, crest, ← r_dr hx]
  tensor_linear unfolding [Model.Y]

lemma storm_formula (S : T4) : storm S = render (electric S) := by
  funext x
  exact smul_comm _ _ _

lemma Shell.top [AxK.Theory] [ArcTheory] [AFTheory] [Tip.EarTheory] [Neck.NeckTheory]
    {p U} (h : Shell p U) {w} (hw : 0 ≤ w) {T : Ten} (hn : Note w 2 T)
    (he : Set.EqOn T (rim U) punctured) :
    Set.EqOn (Ear.top 1 2 (render U)) T punctured := by
  have ht : Tuned w w 1 := ⟨hw, le_rfl, le_rfl⟩
  have hh := h.ear.mono ⟨le_rfl, le_rfl, le_rfl⟩ ht hw hw
    (by simpa using (Price.one (A := K))) le_rfl
  apply hh.top_unique ht hn (p := w) (q := p) (b := 1) _ (by norm_num)
  refine .of_val fun x hx s hs => ?_
  rw [Pi.sub_apply, he (show x ∈ punctured from srad_pos hw hx)]
  exact h.drop.val (extAF_mono hw hx) hs

end Infinity

section
open Infinity
variable [AxK.Theory]

lemma static_sta (x : X4) : StationaryAt static x :=
  render_sta (fun b => kottler b.1 b.2) x

lemma storm_sta (S : T4) (x : X4) : StationaryAt (storm S) x := by
  rw [storm_formula]
  exact render_sta _ x

variable [ArcTheory] [AFTheory]

lemma static_reg : RegAF 0 static := kottler_shell.reg
lemma static_bound : BoundAF 0 2 (-2) 0 static := kottler_shell.bound
lemma static_ear [Neck.NeckTheory] : Ear 0 0 1 2 static := kottler_shell.ear

lemma static_top_of_note [Neck.NeckTheory] [Tip.EarTheory] (hn : Note 0 2 sea) :
    Set.EqOn (Ear.top 1 2 static) sea punctured :=
  kottler_shell.top le_rfl hn fun _ hx => sea_rim hx

variable [ElemTheory]

lemma storm_reg (S : T4) : RegAF 0 (storm S) := by
  obtain ⟨_, h⟩ := exists_price S
  rw [storm_formula]
  exact (electric_shell h).reg

lemma storm_bound {S : T4} {p} (h : Price p S) :
    BoundAF 0 2 (-2) p (storm S) := by
  rw [storm_formula]
  exact (electric_shell h).bound

lemma storm_ear [Neck.NeckTheory] (S : T4) : Ear 0 0 1 2 (storm S) := by
  obtain ⟨_, h⟩ := exists_price S
  rw [storm_formula]
  exact (electric_shell h).ear

lemma storm_top_of_note [Neck.NeckTheory] [Tip.EarTheory] {S : T4} (hn : Note 0 2 (crest S)) :
    Set.EqOn (Ear.top 1 2 (storm S)) (crest S) punctured := by
  obtain ⟨_, h⟩ := exists_price S
  rw [storm_formula]
  exact (electric_shell h).top le_rfl hn fun _ hx => crest_rim hx S

end

/-! ## Ordinary uniform bounds

A small symbol algebra, closed under coordinate derivatives. Allowing
parameterized families lets us take arbitrary bounded directions and
keep uniform bounds.
-/

namespace Symbol

open Equation Cal

variable {I : Type}

inductive Has : ℤ → (I → F4) → Prop
  | zero {k} : Has k (fun _ _ => 0)
  | dot {b : I → K} (n : ℕ) (h : ∀ i, |b i| ≤ n) : Has 0 (fun i _ => b i)
  | rad : Has 1 (fun _ => srad)
  | recp : Has (-1) (fun _ => z)
  | units (a : I4) : Has 0 (fun _ x => dr x a)
  | red : Has 0 (fun _ => linv)
  | add {k F G} : Has k F → Has k G → Has k (fun i x => F i x + G i x)
  | mul {k l F G} : Has k F → Has l G → Has (k+l) (fun i x => F i x * G i x)
  | mono {k l F} : Has k F → k ≤ l → Has l F
  | congr {k F G} : Has k F → (∀ i, Set.EqOn (F i) (G i) (extAF 0)) → Has k G

variable {k : ℤ} {F G : I → F4}

lemma one_le_rad {x} (hx : x ∈ extAF 0) : 1 ≤ srad x :=
  le_trans (by norm_num) (outside le_rfl hx).le

lemma dir_le {x} (hx : x ∈ extAF 0) (i : I4) : |dr x i| ≤ 1 := by
  have h : dr x i * dr x i ≤ dr x ⬝ᵥ dr x :=
    Finset.single_le_sum (f := fun j => dr x j * dr x j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [dr_sq (rpos (outside le_rfl hx))] at h
  rw [abs_le]
  constructor <;> nlinarith

namespace Has

lemma bound (h : Has k F) :
    ∃ n : ℕ, ∀ i, ∀ x ∈ extAF 0, |F i x| ≤ n * srad x ^ k := by
  induction h with
  | zero => exact ⟨0, fun _ _ _ => by simp⟩
  | dot n h => exact ⟨n, fun i _ _ => by simpa using h i⟩
  | rad => exact ⟨1, fun _ _ hx => by simp [abs_of_pos (rpos (outside le_rfl hx))]⟩
  | recp => exact ⟨1, fun _ _ hx => by simp [z, abs_of_pos (rpos (outside le_rfl hx))]⟩
  | units i => exact ⟨1, fun _ _ hx => by simpa using dir_le hx i⟩
  | red =>
    refine ⟨5, fun _ _ hx => ?_⟩
    dsimp only
    rw [linv, abs_of_pos (inv_pos.mpr (lapse_pos (outside le_rfl hx)))]
    simpa [lapse, z] using one_div_le_one_div_of_le (by positivity) (lapse_lower hx)
  | add _ _ i j =>
    obtain ⟨a, ha⟩ := i
    obtain ⟨b, hb⟩ := j
    refine ⟨a+b, fun _ _ hx => ?_⟩
    rw [Nat.cast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add (ha _ _ hx) (hb _ _ hx))
  | mul _ _ i j =>
    obtain ⟨a, ha⟩ := i
    obtain ⟨b, hb⟩ := j
    refine ⟨a*b, fun _ _ hx => ?_⟩
    have hp := rpos (outside le_rfl hx)
    rw [abs_mul, Nat.cast_mul, zpow_add₀ hp.ne', mul_mul_mul_comm (a:K)]
    exact mul_le_mul (ha _ _ hx) (hb _ _ hx) (abs_nonneg _) (by positivity)
  | mono _ le ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a, fun i _ hx => (ha i _ hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (one_le_rad hx) le) (by positivity)
  | congr _ he ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a, fun i _ hx => he i hx ▸ ha i _ hx⟩

lemma left {F G : I → F4} (h : Has 0 F) (g : Has k G) :
    Has k (fun i x => F i x * G i x) := by
  simpa only [zero_add] using h.mul g

lemma num (n : ℕ) [n.AtLeastTwo] : Has (I := I) 0 (fun _ _ => ofNat(n)) :=
  dot n fun _ => (abs_of_nonneg (Nat.cast_nonneg n)).le

lemma one : Has (I := I) 0 (fun _ _ => 1) := dot 1 fun _ => by norm_num

lemma neg (h : Has k F) : Has k (fun i x => -F i x) := by
  simpa only [neg_one_mul] using (dot (b := fun _ => -1) 1 (by simp)).left h

lemma sub (h : Has k F) (g : Has k G) : Has k (fun i x => F i x - G i x) := by
  simp_rw [sub_eq_add_neg]
  exact h.add g.neg

lemma dt_has (a : I4) : Has (I := I) 0 (fun _ _ => dt a) := by
  cases a using Fin.cases
  · exact one
  · rw [Equation.dt_succ]
    exact zero

lemma angular (a b : I4) : Has (I := I) 0 (fun _ x => tan (dr x) a b) := by
  have m : Has (I := I) 0 (fun _ _ => (1 : T4) a b) := by
    rw [Matrix.one_apply]
    split
    · exact one
    · exact zero
  exact (m.sub ((dt_has a).left (dt_has b))).sub ((units a).left (units b))

lemma sum {α : Type} {s : Finset α} {F : I → X4 → α → K}
    (h : ∀ a, Has k (fun i x => F i x a)) : Has k (fun i x => ∑ a ∈ s, F i x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

lemma kottler_has (a b : I4) :
    Has (I := I) 0 (fun _ x => kottler (z x) (dr x) a b) := by
  have v : Has (I := I) 0 (fun _ _ => (3:K)⁻¹) := dot 1 fun _ => by norm_num
  have r : Has (I := I) 0 (fun _ x => z x) := recp.mono (by decide)
  have aa := ((num 3).add ((num 8).left r)).add ((num 30).left (r.left r))
  have bb := ((num 3).add ((num 20).left r)).sub ((num 9).left (r.left r))
  have cc := ((num 2).add ((num 14).left r)).add ((num 21).left (r.left r))
  have ta := (((one.sub ((num 2).left r)).neg.left aa).left v).left ((dt_has a).left (dt_has b))
  have tb := ((bb.left red).left v).left ((units a).left (units b))
  have tc := (cc.left v).left (angular a b)
  simp only [kottler, div_eq_mul_inv, pow_two]
  exact (ta.add tb).add tc

lemma static_has (a b : I4) : Has (I := I) 2 (fun _ x => static x a b) := by
  simp only [static, pow_two]
  exact (rad.mul rad).mul (kottler_has a b)

variable [AFTheory] [AxK.Theory] [ZoomTheory]

lemma good (h : Has k F) {x} (hx : x ∈ extAF 0) (i : I) : nice (F i) x := by
  have hout := outside le_rfl hx
  induction h with
  | zero => exact nice_const _
  | dot => exact nice_const _
  | rad => exact nice_r hout
  | recp => exact nice_z hout
  | units _ => exact nice_dr hout _
  | red => exact nice_linv hout
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | mono _ _ ih => exact ih
  | congr _ he ih =>
    exact ih.congr ((extAF_mem le_rfl hx).mono fun _ hy => he _ hy)

lemma diff (h : Has k F) (a : I4) : Has (k-1) (fun i => D a (F i)) := by
  induction h with
  | zero => exact zero.congr fun _ _ _ => (D_const ..).symm
  | dot => exact zero.congr fun _ _ _ => (D_const ..).symm
  | rad => exact (units a).congr fun _ _ hx => (D_srad (srad_pos le_rfl hx) a).symm
  | recp =>
    refine (((recp.mul recp).neg).mul (units a)).congr fun _ _ hx => ?_
    dsimp only
    rw [D_z (outside le_rfl hx), pow_two]
  | units b =>
    exact (recp.mul (angular a b)).congr fun _ _ hx => (D_dr (outside le_rfl hx) a b).symm
  | red =>
    refine Has.mono (k := -2) ?_ (by decide)
    refine (((((num 2).left (recp.mul recp)).mul (units a)).neg).mul (red.mul red)).congr
      fun _ _ hx => ?_
    have g := outside le_rfl hx
    dsimp only [linv]
    unfold linv
    rw [D_inv (nice_lapse g) (lapse_pos g).ne', D_lapse g, div_eq_mul_inv, ← inv_pow, pow_two, pow_two]
  | add f g i j =>
    exact (i.add j).congr fun _ _ hx => (D_add (f.good hx _) (g.good hx _) a).symm
  | mul f g i j =>
    exact (((i.mul g).mono (by omega)).add ((f.mul j).mono (by omega))).congr
      fun _ _ hx => (D_mul (f.good hx _) (g.good hx _) a).symm
  | mono _ _ ih => exact ih.mono (by omega)
  | congr f he i =>
    exact i.congr fun _ _ hx => D_congr (f.good hx _) ((extAF_mem le_rfl hx).mono fun _ hy => he _ hy) a

lemma dir (h : Has k F) {v : I → X4} (hv : ∀ i a, |v i a| ≤ 1) :
    Has (k-1) (fun i x => difZ (F i) x (v i)) := by
  have h1 (a : I4) : Has 0 (fun i _ => v i a) := dot 1 fun i => by simpa using hv i a
  have h2 : Has (k-1) (fun i x => ∑ a, v i a * D a (F i) x) :=
    sum fun a => (h1 a).left (h.diff a)
  exact h2.congr fun _ _ hx => (difZ_eq_sum_D (h.good hx _) _).symm

lemma iter (h : Has k F) {n : ℕ} {v : I → Fin n → X4} (hv : ∀ i a j, |v i j a| ≤ 1) :
    Has (k-n) (fun i x => iterZ n (F i) x (v i)) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, sub_zero, iterZ_zero]
  | succ n ih =>
    rw [Nat.cast_succ, ← sub_sub]
    simp only [iterZ_succ]
    exact (ih (v := fun i j => v i j.succ) (fun i a j => hv i a _)).dir fun i a => hv i a 0

end Has
end Symbol

theorem static_uniform [AFTheory] [AxK.Theory] [Cal.ZoomTheory] [ArcTheory]
    [GenericAPI.SizeTheory] :
    ∃ C : ℕ, ∀ x ∈ extAF 0, ∀ n ≤ 2, ∀ v : Fin n → X4, Cart.size v ≤ 1 →
      Cart.size (iterZ n static x v) ≤ C * srad x ^ (2 - n) := by
  have aux (m : Fin 3) (a b : I4) :
      ∃ c : ℕ, ∀ v : Fin m.val → X4, Cart.size v ≤ 1 →
       ∀ x ∈ extAF 0, |iterZ m.val static x v a b| ≤ c * srad x ^ (2 - m.val) := by
    let I := {v : Fin m.val → X4 // Cart.size v ≤ 1}
    have hu : ∀ i : I, ∀ a j, |i.val j a| ≤ 1 := by
      intro i a j
      let k : Cart.Index (Fin m.val → X4) := ⟨j, a, ()⟩
      exact (Cart.abs_coord_le_size i.val k).trans i.2
    obtain ⟨c, hc⟩ := ((Symbol.Has.static_has a b).iter hu).bound
    refine ⟨c, fun v hv x hx => ?_⟩
    have h := hc ⟨v, hv⟩ x hx
    rw [show (2 : ℤ) - m.val = ↑(2 - m.val : ℕ) by omega, zpow_natCast] at h
    change |(Matrix.entryLinearMap K K a b) (iterZ m.val static x v)| ≤ _
    rw [← (static_reg.holAt hx).iterZ_linear]
    exact h
  choose c hc using aux
  obtain ⟨C, hC⟩ := Finite.exists_le (fun p : Fin 3 × I4 × I4 => c p.1 p.2.1 p.2.2)
  refine ⟨C, fun x hx n hn v hv => Cart.size_le_iff.mpr ?_⟩
  have hr := srad_pos le_rfl hx
  refine ⟨by positivity, ?_⟩
  rintro ⟨a, b, ⟨⟩⟩
  let m : Fin 3 := ⟨n, by omega⟩
  exact (hc m a b v hv x hx).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hC (m, a, b))) (pow_nonneg hr.le _))

end

/-!
# Model responses

Symmetries and boundary equations of the cosmological and electric
responses, including the integral rows.
-/

open ZoomCalc Screen AxK
open Screen.SS hiding D Y
open scoped Matrix

open Model

variable [Zoom]

open KerrK (square)

lemma Y_sub (S T : T4) (N : X4) : Y (S - T) N = Y S N - Y T N := by
  tensor_linear unfolding [Model.Y]

lemma storm_add (S T : T4) : storm (S + T) = storm S + storm T := by
  funext x
  rw [Pi.add_apply]
  have h : Y (S + T) (dr x) = Y S (dr x) + Y T (dr x) := by
    tensor_linear unfolding [Model.Y]
  tensor_linear unfolding [storm, Model.polar, Z] [h]

lemma storm_smul (c : K) (S : T4) : storm (c • S) = c • storm S := by
  funext x
  rw [Pi.smul_apply]
  have h : Y (c • S) (dr x) = c * Y S (dr x) := by
    tensor_linear unfolding [Model.Y]
  tensor_linear unfolding [storm, Model.polar, Z] [h]

lemma storm_zero : storm 0 = 0 := by
  simpa using storm_smul 0 0

def stormLinear : T4 →ₗ[K] Ten where
  toFun := storm
  map_add' := storm_add
  map_smul' := storm_smul

lemma storm_sub (S T : T4) : storm (S - T) = storm S - storm T :=
  map_sub stormLinear _ _

lemma storm_arc {S : K → T4} (h : Arc S) (x : X4) :
    Arc (fun t => storm (S t) x) :=
  h.linear ((LinearMap.proj x).comp stormLinear)

lemma storm_lifts [AxK.Theory] [AFTheory] [ArcTheory] [ElemTheory]
    {B R : Type} [Reps B R] {s : Set B} {S : B → T4} (h : LiftsOn S s)
    {f : B → X4} (hf : LiftsOn f s) (hm : Set.MapsTo f s (extAF 0)) :
    LiftsOn (fun x => storm (S x) (f x)) s := by
  have e (u : T4) : storm u = ∑ i, ∑ j, u i j • storm (Matrix.single i j 1) := by
    change stormLinear u = ∑ i, ∑ j, u i j • stormLinear (Matrix.single i j 1)
    simp only [← map_smul, ← map_sum, Matrix.smul_single, smul_eq_mul, mul_one]
    exact congrArg stormLinear u.matrix_eq_sum_single
  refine (LiftsOn.sum (s := Finset.univ) fun i _ =>
    .sum (s := Finset.univ) fun j _ =>
      (h.entry i j).smul ((storm_reg (Matrix.single i j 1)).lifts.comp hf hm)).congr ?_
  intro x _
  dsimp only
  rw [e (S x)]
  simp only [Finset.sum_apply, Pi.smul_apply]

lemma price_spatial {A : KV 3} {p : ℝ} (h : Price p A) : Price p (ktx 0 A) := by
  intro i
  cases i using Fin.cases
  · exact Price.zero (A := K)
  · exact h _

lemma signal_price {A : KV 3} {p : ℝ} (h : Price p A) : Price p (signalMatrix A) := by
  have hz : Price 0 (Pi.single 2 1 : KV 3) := by
    intro i
    simp only [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have h₁ := price_spatial hz
  have h₂ := price_spatial h
  refine ((exact_inv_num 2).price.smul ?_).mono (zero_add p).ge
  exact Price.add
    (fun i j => ((h₁ i).mul (h₂ j)).mono (zero_add p).ge)
    (fun i j => ((h₂ i).mul (h₁ j)).mono (add_zero p).ge)

lemma elect_add (A B : KV 3) : elect (A + B) = elect A + elect B := by
  have h := ktx_add 0 0 A B
  rw [zero_add] at h
  rw [elect, elect, elect, ← storm_add]
  congr 1
  simp only [signalMatrix, h]
  tensor_linear

lemma elect_smul (c : K) (A : KV 3) : elect (c • A) = c • elect A := by
  have h := ktx_smul c 0 A
  rw [mul_zero] at h
  rw [elect, elect, ← storm_smul]
  congr 1
  simp only [signalMatrix, h]
  tensor_linear

/-! ## Symmetries -/

lemma static_symm (x : X4) : (static x).IsSymm := by
  tensor_linear unfolding [static, kottler, radial, square, Matrix.IsSymm]
    [Equation.tan_sym (dr x)]

lemma storm_symm {S : T4} (h : S.IsSymm) (x : X4) : (storm S x).IsSymm := by
  tensor_linear unfolding [storm, Model.polar, radial, Z, square, Matrix.IsSymm]
    [h.eq, Equation.tan_sym (dr x)]

def conj (M Q : T4) : T4 := Mᵀ * Q * M

lemma conj_smul (M Q : T4) (c : K) : conj M (c • Q) = c • conj M Q := by
  tensor_linear unfolding [conj]

lemma conj_price {M Q : T4} {p} (hM : Price 0 M) (hQ : Price p Q) : Price p (conj M Q) := by
  have ht : Price 0 Mᵀ := fun _ _ => hM _ _
  exact ((ht.mul hQ).mul hM).mono (by simp)

lemma conj_symm (M : T4) {Q : T4} (h : Q.IsSymm) : (conj M Q).IsSymm := by
  tensor_linear unfolding [conj, Matrix.IsSymm] [h.eq]

lemma conj_Y (M Q : T4) (x : X4) : Y (conj M Q) x = Y Q (M *ᵥ x) := by
  tensor_linear unfolding [conj, Model.Y]

structure Orth (M : T4) : Prop where
  orth : Mᵀ * M = 1
  fix : M *ᵥ dt = dt

namespace Orth

variable {M : T4} (h : Orth M)
include h

lemma orth' : M * Mᵀ = 1 := mul_eq_one_comm.mp h.orth

lemma symm : Orth Mᵀ where
  orth := by rw [Matrix.transpose_transpose, h.orth']
  fix := by nth_rw 1 [← h.fix]; rw [Matrix.mulVec_mulVec, h.orth, Matrix.one_mulVec]

lemma time (x : X4) : (M *ᵥ x) 0 = x 0 := by
  rw [← Equation.dt_dot (M *ᵥ x), ← Equation.dt_dot x]
  tensor_linear [h.symm.fix]

lemma tt (Q : T4) : conj M Q 0 0 = Q 0 0 := by
  have f (T : T4) : Y T dt = T 0 0 := by
    rw [Model.Y, Equation.dt_dot]
    change T 0 ⬝ᵥ dt = _
    rw [dotProduct_comm, Equation.dt_dot]
  rw [← f (conj M Q), conj_Y, h.fix, f]

lemma stf {Q : T4} (g : STF Q) : STF (conj M Q) where
  symm := conj_symm M g.symm
  spatial := by
    rw [conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.fix, g.spatial, Matrix.mulVec_zero]
  trace := by tensor_linear unfolding [conj] [h.orth', g.trace]

lemma tan_conj (N : X4) : conj M (tan (M *ᵥ N)) = tan N := by
  tensor_linear unfolding [conj, tan, square] [h.orth, h.symm.fix]

lemma radial_conj (N : X4) (a b c : K) :
    conj M (radial (M *ᵥ N) a b c) = radial N a b c := by
  tensor_linear unfolding [conj, radial, square] [h.orth, h.symm.fix, h.tan_conj N]

lemma sandwich (P Q : T4) :
    conj M (P * Q * P) = conj M P * conj M Q * conj M P := by
  tensor_linear unfolding [conj] [h.orth']

lemma Z_conj (N : X4) (S : T4) : conj M (Z S (M *ᵥ N)) = Z (conj M S) N := by
  unfold Z
  rw [← h.tan_conj N, ← h.sandwich, conj_Y]
  tensor_linear unfolding [conj]

lemma static_conj (x y : X4) (hr : srad y = srad x) (hd : dr y = M *ᵥ dr x) :
    conj M (static y) = static x := by
  rw [static, static, hd, hr, conj_smul, kottler, h.radial_conj, kottler]

lemma storm_conj (S : T4) (x y : X4) (hr : srad y = srad x) (hd : dr y = M *ᵥ dr x) :
    conj M (storm S y) = storm (conj M S) x := by
  rw [storm, storm, hd, hr, conj_smul, conj_smul, Model.polar, Model.polar, conj_Y,
    ← h.radial_conj (dr x), ← h.Z_conj]
  simp only [conj, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma undo {A B : T4} (he : conj M A = B) : A = M * B * Mᵀ := by
  rw [← he]
  tensor_linear unfolding [conj] [h.orth']

end Orth

section
variable [AxK.Theory]

lemma orth_rot (z : K) : Orth (rotM z) where
  orth := by rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
  fix := by
    rw [rotM_mulVec]
    ext i
    fin_cases i
    · rfl
    · change _ * 0 - _ * 0 = (0 : K)
      simp
    · change _ * 0 + _ * 0 = (0 : K)
      simp
    · rfl

lemma orth_parity : Orth parityM where
  orth := by rw [transpose_parityM, parityM_mul_self]
  fix := by
    rw [parityM_mulVec]
    ext i
    cases i using Fin.cases
    · rfl
    · simp [parity, ksp, Equation.dt_succ]

lemma rot_static (z : K) : turnTen z static = static := by
  funext x
  apply (orth_rot z).static_conj x (rot z x) (srad_rot z x)
  rw [dr_rot, rotM_mulVec]

lemma rot_storm (z : K) (S : T4) :
    turnTen z (storm S) = storm (conj (rotM z) S) := by
  funext x
  apply (orth_rot z).storm_conj S x (rot z x) (srad_rot z x)
  rw [dr_rot, rotM_mulVec]

lemma static_toric (x : X4) : ToricAt static x where
  time := static_sta x
  axial z := (orth_rot z).undo (congrFun (rot_static z) x)

lemma static_even (x : X4) : EvenAt static x := by
  have h := orth_parity.undo (orth_parity.static_conj x _ (srad_parity x)
    (by rw [dr_parity, parityM_mulVec]))
  rwa [transpose_parityM] at h

lemma storm_even {S} (hs : STF S) (x : X4) : EvenAt (storm S) x := by
  have e : conj parityM S = S := by
    rw [parityM, Equation.keta_dt]
    tensor_linear unfolding [conj, square] [hs.spatial, hs.symm.eq]
  have h := orth_parity.undo (orth_parity.storm_conj S x _ (srad_parity x)
    (by rw [dr_parity, parityM_mulVec]))
  rwa [transpose_parityM, e] at h

lemma dr_neg (x : X4) : dr (parity x) = -dr x := by
  rw [dr_parity]
  ext i
  cases i using Fin.cases <;> simp [parity, Equation.dr_zero, ksp]

omit [AxK.Theory] in
lemma kottler_neg (z : K) (N : X4) : kottler z (-N) = kottler z N := by
  tensor_linear unfolding [kottler, radial, tan, square]

omit [AxK.Theory] in
lemma polar_neg (S : T4) (z : K) (N : X4) : polar S z (-N) = polar S z N := by
  have m : square (-N) = square N := by tensor_linear unfolding [square]
  have e : Y S (-N) = Y S N := by tensor_linear unfolding [Model.Y]
  simp only [Model.polar, radial, tan, Z, m, e]

lemma static_parity (x : X4) : static (parity x) = static x := by
  rw [static, static, srad_parity, dr_neg, kottler_neg]

lemma storm_parity (S : T4) (x : X4) : storm S (parity x) = storm S x := by
  rw [storm, storm, srad_parity, dr_neg, polar_neg]

end

/-! ## Boundary values -/

namespace ScreenData
open Screen.Kin

def N (n : KS2) : X4 := ktx 0 n.1

lemma nt (n : KS2) : dt ⬝ᵥ N n = 0 := Equation.dt_dot _
lemma tt : dt ⬝ᵥ dt = 1 := Equation.dt_dot _

lemma nn (n : KS2) : N n ⬝ᵥ N n = 1 := by rw [N, ktx_dotProduct, n.2]; simp

lemma rad (n : KS2) : srad (face 0 n) = 3 :=
  (Infinity.coords_sphere n (by norm_num)).1

lemma normal (n : KS2) : dr (face 0 n) = N n :=
  (Infinity.coords_sphere n (by norm_num)).2

lemma tang_eq (n : KS2) : tang n = 1 - square (N n) := rfl

def tag (a : K) : Knob := (fun _ => a * 27, 0)

lemma zero_tag : tag 0 = 0 := by
  unfold tag
  simp only [zero_mul]
  rfl

lemma scale_tag (a : K) : tag a = a • tag 1 := by
  simp [tag]
  rfl

lemma schwarz (n : KS2) :
    schwarzPilot.g (face 0 n) = radial (N n) (-(1/3)) 3 1 := by
  rw [← normal]
  exact Equation.schwarz₀ (rad n)

lemma Q_eq (h : Ten) (n : KS2) :
    roundQ h 0 n =
      let x := face 0 n
      let C := kRound / 6 * (N n ⬝ᵥ (h x *ᵥ N n))
      cut n ((sRound/2) • Equation.faceE h x + C • schwarzPilot.g x - kRound • h x) := by
  dsimp only [Equation.faceE]
  rw [normal]
  rfl

lemma g_inv (n : KS2) :
    (schwarzPilot.g (face 0 n))⁻¹ = radial (N n) (-3) (1/3) 1 := by
  rw [schwarz]
  apply Matrix.inv_eq_right_inv
  tensor_linear unfolding [radial, tan, square] [nn n, nt n, tt]

lemma static_normal (n : KS2) :
    N n ⬝ᵥ (static (face 0 n) *ᵥ N n) = 78 := by
  rw [Equation.static₀ (rad n), normal]
  tensor_linear unfolding [radial, tan, square] [nn n, nt n]

variable [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] [ElemTheory]

lemma static_Q (n : KS2) : roundQ static 0 n = 0 := by
  rw [Q_eq]
  dsimp only
  rw [static_normal, schwarz, Equation.static_faceE (rad n),
    Equation.static₀ (rad n), normal, cut, tang_eq]
  tensor_linear unfolding [kRound, radial, square] [nn n]

lemma storm_Q (S : T4) (n : KS2) :
    roundQ (storm S) 0 n = (-(sRound / 2) * ν) • cut n (slope S (N n)) := by
  rw [Q_eq]
  dsimp only
  rw [Equation.storm₀ (rad n), Equation.storm_faceE (rad n), normal]
  simp only [cut, tang_eq]
  tensor_linear unfolding [square] [nn n]

lemma static_trace (n : KS2) : roundTrace static 0 n = 0 := by
  rw [roundTrace, static_Q]
  tensor_linear unfolding [EE.pair]

section

omit [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] [ElemTheory]

lemma Pn (n : KS2) : tan (N n) *ᵥ N n = 0 := by
  tensor_linear unfolding [tan, square] [nn n, nt n]

lemma Pt (n : KS2) : tan (N n) *ᵥ dt = 0 := by
  tensor_linear unfolding [tan, square] [tt, nt n]

lemma slope_n (S : T4) (n : KS2) :
    slope S (N n) *ᵥ N n = (12 * Y S (N n)) • N n := by
  tensor_linear unfolding [Model.slope, radial, square, Z] [Pn n, nn n, nt n]

lemma slope_t (S : T4) (n : KS2) :
    (slope S (N n))ᵀ *ᵥ dt = (4/3 * Y S (N n)) • dt := by
  tensor_linear unfolding [Model.slope, radial, square, Z]
    [Equation.tan_sym (N n), Pt n, tt, nt n]

lemma slope_trace {S} (hs : STF S) (n : KS2) :
    (∑ i, slope S (N n) i i) = (52/3) * Y S (N n) := by
  tensor_linear unfolding [Model.slope, radial, tan, square, Z, Model.Y]
    [nn n, nt n, tt, hs.trace, hs.spatial]

lemma cut_pair (A : T4) (n : KS2) :
    EE.pair (radial (N n) (-3) (1/3) 1) (cut n A) =
      (∑ i, A i i) - 4 * (dt ⬝ᵥ (A *ᵥ dt)) - N n ⬝ᵥ (A *ᵥ N n) := by
  rw [cut, tang_eq]
  tensor_linear unfolding [EE.pair, radial, tan, square] [nn n, nt n]

end

lemma storm_trace {S} (hs : STF S) (n : KS2) : roundTrace (storm S) 0 n = 0 := by
  have h :
      EE.pair (radial (N n) (-3) (1/3) 1) (cut n (slope S (N n))) = 0 := by
    rw [cut_pair, slope_trace hs, slope_n]
    tensor_linear [slope_t S n, tt, nn n]
  rw [roundTrace, storm_Q]
  change EE.pair (schwarzPilot.g (face 0 n))⁻¹ _ = 0
  rw [g_inv]
  tensor_linear unfolding [EE.pair] [h]

lemma storm_row (S : T4) (n : KS2) (v : X4) :
    -3 * (dt ⬝ᵥ (roundQ (storm S) 0 n *ᵥ v)) =
      (2 * sRound * ν) * Y S (N n) * (dt ⬝ᵥ v) := by
  rw [storm_Q, cut, tang_eq]
  tensor_linear unfolding [square] [slope_t S n, nt n]

end ScreenData

lemma STF.time_col {S} (hs : STF S) (i) : S i 0 = 0 := by
  rw [← Equation.dt_dot (S i), dotProduct_comm]
  exact congrFun hs.spatial i

namespace ScreenData

open Screen.Kin

/-- Integrate a tracefree linear field against the sphere normal. -/
lemma flux [KAnnulus] [ArcTheory] (L : KV 3 →ₗ[K] KV 3)
    (hl : ∑ i, L (Pi.single i 1) i = 0) :
    (∫ᶻ n, n.1 ⬝ᵥ L n.1 ∂kArea2) = 0 := by
  have sm (s) : SmoothZ (fun x => L x) s :=
    ⟨0, .linear .id L, fun _ _ => .linear .id L⟩
  have div (x) : (∑ i, difZ (fun x => L x) x (Pi.single i 1) i) = 0 := by
    simpa only [HolAt.id.difZ_linear, difZ_id] using hl
  have h := kAnnulus_div (n := 2) (sm _) (a := 0) (b := 1) le_rfl zero_le_one
  simp only [div, integralZ_zero, smul_zero, one_smul, one_pow, zero_pow (by decide : 2 ≠ 0),
    zero_smul, sub_zero] at h
  exact h.symm

lemma spatial_single (j : Fin 3) :
    ktx 0 (Pi.single j 1) = Pi.single j.succ 1 := by
  ext i; cases i using Fin.cases <;> simp [Pi.single_apply]

def spatialField (S : T4) : KV 3 →ₗ[K] KV 3 where
  toFun v := ksp (S *ᵥ ktx 0 v)
  map_add' := by intros; rw [← ksp_add, ← Matrix.mulVec_add, ← ktx_add, add_zero]
  map_smul' := by intros; simp only [RingHom.id_apply, ← ksp_smul, ← Matrix.mulVec_smul,
    ← ktx_smul, mul_zero]

lemma mean_zero [KAnnulus] [ArcTheory] {S} (hs : STF S) :
    (∫ᶻ n, Y S (N n) ∂kArea2) = 0 := by
  have e (n : KS2) : Y S (N n) = n.1 ⬝ᵥ spatialField S n.1 := by
    rw [Model.Y, dotProduct, Fin.sum_univ_succ, show N n 0 = 0 by rfl, zero_mul, zero_add]
    rfl
  simp only [e]
  apply flux
  have t := hs.trace
  rw [Fin.sum_univ_succ, hs.time_col, zero_add] at t
  change (∑ i, (S *ᵥ ktx 0 (Pi.single i 1)) i.succ) = 0
  simpa only [spatial_single, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    using t

variable [AFTheory] [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] [ElemTheory] [CovTheory]

lemma static_reply : reply schwarzPilot static (tag 1) 0 = 0 := by
  have g := regularity.gentleAF static_reg (fun x _ => static_symm x) 0
  rw [reply_schwarz g, roundReply]
  simp only [static_trace, static_Q, Matrix.zero_mulVec, dotProduct_zero, mul_zero,
    sub_zero, integralZ_zero, neg_zero]
  exact smul_zero _

lemma storm_reply [KAnnulus] {S} (hs : STF S) :
    reply schwarzPilot (storm S) 0 0 = 0 := by
  have z (x : X4) : dt ⬝ᵥ axis x = 0 := Equation.dt_dot _
  have g := regularity.gentleAF (storm_reg S) (fun x _ => storm_symm hs.symm x) 0
  rw [reply_schwarz g, roundReply]
  simp only [storm_trace hs, storm_row, z, tt, mul_zero, mul_one, sub_zero,
    integralZ_zero, neg_zero]
  simp_rw [← smul_eq_mul (2*sRound*ν)]
  rw [integralZ_smul, mean_zero hs, smul_zero]
  exact smul_zero _

end ScreenData

open ScreenData Screen.Kin

lemma clin_no_rates (p : Pilot) (h : Ten) {b : Knob} (hb : b.2 = 0) (t : K) (n : KS2) :
    clin p h b t n =
      cut n (h (face t n)) - b.1 n • cut n (p.g (face 0 n)) := by
  have df (c : Knob) (k : c.2 = 0) : dframe c n = 0 := by
    rw [dframe, k]
    simp
  have fr : frame stand n = tang n := by rw [frame, sub_self, df _ rfl, add_zero]
  have sym : (tang n)ᵀ = tang n := by
    rw [tang_eq]
    tensor_linear unfolding [square]
  simp only [clin, dpin, fr, df b hb, sym, Matrix.transpose_zero, zero_mul, mul_zero,
    add_zero, smul_zero]
  rfl

/-! ## Combined response -/

def response (a : K) (S : T4) : Ten := a • static + storm S

variable {S : T4} (a : K)

lemma tag_ok {w : ℝ} : KnobOK w (tag a) where
  reg := .const _
  even _ := rfl

lemma tag_nice : Knob.Nice (tag a) := ⟨0, (tag_ok _).reg⟩

lemma tag_bound [KinToolsTheory] {a : K} {p} (ha : Price p a) :
    BoundK 2 p (tag a) := by
  refine ⟨?_, Price.zero⟩
  have h : BoundS 0 p (tag a).1 :=
    .of_val fun _ => (ha.mul (.ofNat 27)).mono (add_zero p).ge
  simpa only [mul_zero, sub_zero] using h.more (tag_ok _).reg le_rfl 2

lemma response_clin (S : T4) : clin schwarzPilot (response a S) (tag a) 0 = 0 := by
  funext n
  rw [Pi.zero_apply, clin_no_rates _ _ (b := tag a) rfl, response, Pi.add_apply, Pi.smul_apply,
    Equation.static₀ (ScreenData.rad n), Equation.storm₀ (ScreenData.rad n), add_zero, normal,
    ScreenData.schwarz]
  simp only [cut, tang_eq, tag]
  tensor_linear unfolding [radial, square] [nn n]

lemma response_symm (h : STF S) (x : X4) : (response a S x).IsSymm :=
  ((static_symm x).smul a).add (storm_symm h.symm x)

variable [AxK.Theory]

lemma response_even (h : STF S) (x : X4) : EvenAt (response a S) x := by
  simp only [EvenAt, response, Pi.add_apply, Pi.smul_apply,
    show static (parity x) = _ from static_even x, show storm S (parity x) = _ from storm_even h x,
    mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma response_time (h : STF S) (x : X4) :
    keta 4 * response a S x * keta 4 = response a S x := by
  have e : response a S (parity x) = response a S x :=
    congrArg₂ (fun t u => a • t + u) (static_parity x) (storm_parity S x)
  rw [show response a S (parity x) = _ from response_even a h x, parityM, neg_mul,
    neg_mul_neg] at e
  exact e

lemma turn_response (S : T4) (z : K) :
    turnTen z (response a S) = response a (conj (rotM z) S) := by
  rw [response, response, ← rot_storm]
  funext x
  nth_rw 2 [← rot_static z]
  simp only [turnTen, Pi.add_apply, Pi.smul_apply, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

variable [AFTheory] [ArcTheory] [ElemTheory]

lemma response_reg (S : T4) : RegAF 0 (response a S) :=
  (static_reg.const_smul a).add (storm_reg S)

lemma response_bound {a : K} {p} (ha : Price p a) (hs : Price p S) :
    BoundAF 0 2 (-2) p (response a S) :=
  ((static_bound.const_smul ha static_reg).mono (add_zero p).ge).add
    (storm_bound hs) (static_reg.const_smul a) (storm_reg S)

lemma response_ear [Neck.NeckTheory] [Tip.EarTheory] (S : T4) :
    Ear 0 0 1 2 (response a S) :=
  (static_ear.const_smul a).add (storm_ear S)

variable [ToolsTheory] [Cal.ZoomTheory]

lemma response_reply [CovTheory] [KAnnulus] (h : STF S) :
    reply schwarzPilot (response a S) (tag a) 0 = 0 := by
  have s := regularity.gentleAF static_reg (fun x _ => static_symm x) 0
  have t := regularity.gentleAF (storm_reg S) (fun x _ => storm_symm h.symm x) 0
  have g := (schwarz_okay le_rfl).good.toShape
  have u : Knob.Nice 0 := zero_tag ▸ tag_nice 0
  rw [response, ← add_zero (tag a), reply_add g (regularity.gentle_smul s a) t (tag_nice a) u,
    scale_tag a, reply_smul g s (tag_nice _), static_reply, storm_reply h, smul_zero, add_zero]

omit [AFTheory] in
lemma static_eqn {x} (hx : x ∈ extAF 0) :
    A schwarzPilot static x = (3:K) • schwarzPilot.g x :=
  Equation.equation_static (outside le_rfl hx) ((schwarz_okay le_rfl).good.ricci x hx)

omit [AFTheory] in
lemma storm_eqn (h : STF S) {x} (hx : x ∈ extAF 0) :
    A schwarzPilot (storm S) x = 0 :=
  Equation.equation_storm (outside le_rfl hx) ((schwarz_okay le_rfl).good.ricci x hx) h

lemma response_eqn (h : STF S) {x} (hx : x ∈ extAF 0) :
    A schwarzPilot (response a S) x = (3 * a) • schwarzPilot.g x := by
  have m : EE.Spot.LocalLinear (A schwarzPilot) := EE.Spot.linEinstein_linear _ _
  have s := Cal.niceM_zoom.mpr (static_reg.holAt hx)
  have t := Cal.niceM_zoom.mpr ((storm_reg S).holAt hx)
  refine (m.add (s.smul (Cal.nice_const a)) t).trans ?_
  rw [m.smul a s, static_eqn hx, storm_eqn h hx, add_zero, smul_smul, mul_comm a]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
