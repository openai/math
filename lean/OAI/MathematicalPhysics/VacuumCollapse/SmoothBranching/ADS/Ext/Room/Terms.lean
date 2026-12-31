module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Inkpatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Patchwork.Ramp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic

/-!
# Drift across the patch

At low order through the annulus reset, besides symbolic prices we must account
for the secular drift. Here we record elementary chain/product bounds in K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Terms

set_option autoImplicit false

noncomputable section

open scoped ZoomCalc.KTropic
open Filter Ultra ZoomCalc T.Fill
open scoped Topology ContDiff

section
variable [Zoom]

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Absolute directional bounds through order n. -/
structure Cap (P : A → Prop) (n : ℕ) (f : A → K) (x : A) (a : K) : Prop where
  hol : HolAt f x
  paid (m : ℕ) (hm : m ≤ n) (v : Fin m → A) (hv : ∀ i, P (v i)) :
    |iterZ m f x v| ≤ a

variable {P : A → Prop} {n : ℕ} {f g : A → K} {x : A} {a b : K}

namespace Cap

omit [Cart A] in
section

lemma value (h : Cap P n f x a) : |f x| ≤ a := by
  simpa only [iterZ_zero] using h.paid 0 (Nat.zero_le _) Fin.elim0 (fun i => i.elim0)

lemma nonneg (h : Cap P n f x a) : 0 ≤ a := (abs_nonneg _).trans h.value

lemma mono (h : Cap P n f x a) (le : a ≤ b) : Cap P n f x b :=
  ⟨h.hol, fun m hm v hv => (h.paid m hm v hv).trans le⟩

lemma lower (h : Cap P (n + 1) f x a) : Cap P n f x a :=
  ⟨h.hol, fun m hm => h.paid m (Nat.le_succ_of_le hm)⟩

lemma base (hf : HolAt f x) (h : |f x| ≤ a) : Cap P 0 f x a :=
  ⟨hf, fun _ hm _ _ => by cases hm; rw [iterZ_zero]; exact h⟩

lemma step (hf : HolAt f x) (h : |f x| ≤ a)
    (good : ∀ v, P v → Cap P n (fun y => difZ f y v) x a) : Cap P (n + 1) f x a where
  hol := hf
  paid
  | 0, _, _, _ => by rw [iterZ_zero]; exact h
  | m + 1, hm, v, hv => by
    rw [iterZ_succ']
    exact (good _ (hv _)).paid _ (Nat.le_of_succ_le_succ hm) _ (fun _ => hv _)

end

lemma congr (h : Cap P n f x a) (e : f =ᶠ[nhdsZ x] g) : Cap P n g x a := by
  refine ⟨h.hol.congr e, fun m hm v hv => ?_⟩
  rw [← iterZ_congr e]
  exact h.paid m hm v hv

omit [Cart A] in
lemma const {c : K} (hc : |c| ≤ a) : Cap P n (fun _ => c) x a where
  hol := HolAt.const c
  paid
    | 0, _, _, _ => by rw [iterZ_zero]; exact hc
    | _ + 1, _, _, _ => by rw [iterZ_const_succ, abs_zero]; exact (abs_nonneg _).trans hc

variable [ArcTheory]

lemma descend (h : Cap P (n + 1) f x a) {v : A} (hv : P v) :
    Cap P n (fun y => difZ f y v) x a := by
  refine ⟨h.hol.holAt_difZ_const v, fun m hm w hw => ?_⟩
  have ok : ∀ i, P (Fin.snoc (α := fun _ => A) w v i) :=
    Fin.lastCases (by simpa) (by simpa using hw)
  simpa only [iterZ_succ', Fin.snoc_last, Fin.snoc_castSucc] using
    h.paid (m + 1) (Nat.succ_le_succ hm) _ ok

lemma add (h : Cap P n f x a) (k : Cap P n g x b) :
    Cap P n (fun y => f y + g y) x (a + b) := by
  refine ⟨h.hol.add k.hol, fun m hm v hv => ?_⟩
  rw [h.hol.iterZ_add k.hol]
  exact (abs_add_le ..).trans (add_le_add (h.paid m hm v hv) (k.paid m hm v hv))

lemma sub (h : Cap P n f x a) (k : Cap P n g x b) :
    Cap P n (fun y => f y - g y) x (a + b) := by
  refine ⟨h.hol.sub k.hol, fun m hm v hv => ?_⟩
  rw [h.hol.iterZ_sub k.hol]
  exact (abs_sub ..).trans (add_le_add (h.paid m hm v hv) (k.paid m hm v hv))

lemma mul (h : Cap P n f x a) (k : Cap P n g x b) :
    Cap P n (fun y => f y * g y) x (2 ^ n * (a * b)) := by
  have value (n : ℕ) {f g : A → K} (h : Cap P n f x a) (k : Cap P n g x b) :
      |f x * g x| ≤ 2 ^ n * (a * b) := by
    rw [abs_mul]
    exact (mul_le_mul h.value k.value (abs_nonneg _) h.nonneg).trans
      (le_mul_of_one_le_left (mul_nonneg h.nonneg k.nonneg) (one_le_pow₀ one_le_two))
  induction n generalizing f g with
  | zero => exact base (h.hol.mul k.hol) (value _ h k)
  | succ n ih =>
    refine step (h.hol.mul k.hol) (value _ h k) (fun v hv => ?_)
    have := (ih (h.descend hv) k.lower).add (ih h.lower (k.descend hv))
    rw [pow_succ', mul_assoc, two_mul]
    apply this.congr
    filter_upwards [h.hol.eventually, k.hol.eventually] with y hy ky
    exact (hy.difZ_mul ky v).symm

lemma comp {g : K → K} (h : Cap P n f x a) (k : Cap (· = 1) n g (f x) b)
    (ha : 1 ≤ a) (hg : ∀ y, HolAt g y) (hn : n ≤ 6) :
    Cap P n (fun y => g (f y)) x ((64 * a) ^ n * b) := by
  have ha' : 1 ≤ 64 * a := one_le_mul_of_one_le_of_one_le (by norm_num) ha
  induction n generalizing g with
  | zero =>
    rw [pow_zero, one_mul]
    exact base (k.hol.comp h.hol) k.value
  | succ n ih =>
    apply step (k.hol.comp h.hol)
      (k.value.trans (le_mul_of_one_le_left k.nonneg (one_le_pow₀ ha')))
    intro v hv
    have := (h.descend hv).mul (ih h.lower (k.descend rfl)
      (fun _ => (hg _).holAt_difZ_const _) (Nat.le_of_succ_le hn))
    rw [pow_succ', mul_assoc, mul_assoc]
    refine (this.mono ?_).congr ?_
    · refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg h.nonneg (mul_nonneg (by positivity) k.nonneg))
      exact (pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hn)).trans (by norm_num)
    · filter_upwards [h.hol.eventually] with y hy
      exact (((hg _).difZ_comp hy v).trans ((hg _).difZ_eq_smul _)).symm

end Cap
end

omit [Zoom] in
section
lemma smooth (n : ℕ) : ContDiff ℝ n Real.smoothTransition := by
  exact Real.smoothTransition.contDiff (n := n)

lemma global (n : ℕ) : ∃ c, ∀ x, ‖iteratedFDeriv ℝ n Real.smoothTransition x‖ ≤ c := by
  obtain _|n := n
  · exact ⟨1, fun _ => by
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _⟩
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    ((smooth (n + 1)).continuous_iteratedFDeriv le_rfl).continuousOn
  have c0 := (norm_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨c, fun x => ?_⟩
  rcases lt_or_ge x 0 with h | h
  · have eq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds h).mono fun _ hz => Real.smoothTransition.zero_of_nonpos hz.le
    rw [(eq.iteratedFDeriv ℝ _).eq_of_nhds, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact c0
  rcases lt_or_ge 1 x with e | e
  · have eq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds e).mono fun _ hz => Real.smoothTransition.one_of_one_le hz.le
    rw [(eq.iteratedFDeriv ℝ _).eq_of_nhds, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact c0
  exact hc x ⟨h, e⟩

lemma finite : ∃ c, ∀ n ≤ 6, ∀ x, ‖iteratedFDeriv ℝ n Real.smoothTransition x‖ ≤ c := by
  choose f h using global
  obtain ⟨c, hc⟩ := ((Set.finite_Iic 6).image f).bddAbove
  exact ⟨c, fun n hn x => (h n x).trans (hc ⟨n, hn, rfl⟩)⟩

/-- Fixed bound for six derivatives of the transition. -/
public def tab : ℝ := finite.choose

end

lemma tame : TameZ Real.smoothTransition (Set.univ : Set K) := by
  intro _ _ _ _ n
  obtain ⟨c, hc⟩ := global n
  refine ⟨.of_forall (smooth n).contDiffAt, (Moderate.const c).of_bound ?_⟩
  exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (hc _))

lemma table [TransferTheory] [ElemTheory] (x : K) :
    Cap (· = 1) 6 K.smoothTransition x (K.real tab) := by
  refine ⟨⟨0, hol_smoothTransition x⟩, fun n hn v hv => ?_⟩
  have m : ModelsOn K.smoothTransition Real.smoothTransition Set.univ :=
    fun _ _ _ h => h.smoothTransition
  have w : Reads v (fun _ : Fin n => (1 : ℝ)) :=
    fun i => by rw [hv i]; exact Reads.one
  refine (m.reads_iterZ tame .univ (.rep x) w).abs.le (.real tab) (.of_forall ?_)
  intro
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm ..).trans ?_
  rw [norm_one, Finset.prod_const_one, mul_one]
  exact finite.choose_spec n hn _

variable [Request] [Design] [Block]

/-- Smallness including the fixed-order transition constant. -/
public structure Entry (h : Hall K) : Prop where
  pos : 0 < h.d
  tiny : h.d ≤ 1e-8
  tab : |K.real tab| ≤ h.d⁻¹
  bill : h.d ^ s 630 ≤ h.ann.a * h.ann.quiet / 3

namespace Entry
variable {h : Hall K}

public theorem power (e : Entry h) {p : ℚ} (hp : Slot.Valid p) :
    0 < h.d ^ s p ∧ h.d ^ s p ≤ h.d := by
  refine ⟨pow_pos e.pos _, ?_⟩
  exact pow_le_of_le_one e.pos.le (e.tiny.trans (by norm_num)) (s_pos hp).ne'

set_option exponentiation.threshold 4096 in
public theorem ladder {r : K} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    {p q : ℚ} (hp : Slot.Valid p) (hq : Slot.Valid q) (lt : p < q) :
    r ^ s q ≤ (r ^ s p) ^ 100 := by
  rw [← pow_mul]
  apply pow_le_pow_of_le_one h0 h1
  have tiny : 100 ≤ 2 ^ 4096 :=
    (by decide : 100 ≤ 2 ^ 7).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have a : 100 ≤ s p := tiny.trans
    ((Slot.base_step _).le.trans (s_start hp))
  refine (Nat.mul_le_mul_left _ a).trans ((?_ : _ ≤ Slot.step (s p)).trans (s_step hp hq lt))
  rw [← pow_two]
  exact (Nat.pow_le_pow_right (s_pos hp)
    (le_add_of_le_of_nonneg ((by decide : 2 ≤ 100).trans a) (Nat.zero_le _))).trans
    (Slot.pow_step _).le

theorem pair (e : Entry h) (p q : ℚ) (hp : Slot.Valid p := by decide)
    (hq : Slot.Valid q := by decide) (lt : p < q := by decide) :
    (0 < h.d ^ s p ∧ h.d ^ s p ≤ h.d) ∧ 0 < h.d ^ s q ∧
    h.d ^ s q ≤ (h.d ^ s p) ^ 100 :=
  ⟨e.power hp, (e.power hq).1, ladder e.pos.le (e.tiny.trans (by norm_num)) hp hq lt⟩

open T.Glide Silo.Warden.Patchwork

variable {w : ℝ}

lemma quiet (e : Entry h) (hreg : h.ann.Regular w) {x}
    (hx : |h.level x| ≤ h.d ^ s 630) : h.ann.Quiet (h.ann.pitch x) :=
  lt_of_le_of_lt
    (pitch_gap hreg (hx.trans (e.bill.trans_eq (mul_div_assoc ..))))
    (by linarith only [hreg.quiet.pos])

def base (h : Hall K) (x : KV 4) : K :=
  let b := h.d ^ s 630
  (h.level x - b / 2) / (b / 4)

lemma quiet' (e : Entry h) (hreg : h.ann.Regular w) {x}
    (lo : 0 < base h x) (hi : base h x < 1) : h.ann.Quiet (h.ann.pitch x) := by
  apply quiet e hreg
  have hp := pow_pos e.pos (s 630)
  have hp' := div_pos hp (by norm_num : (0 : K) < 4)
  have a := (lt_div_iff₀ hp').mp lo
  have b := (div_lt_iff₀ hp').mp hi
  rw [abs_le]
  constructor <;> linarith only [hp, a, b]

lemma still (hreg : h.ann.Regular w) (x : KV 4) :
    ∀ᶠ y in nhdsZ x, High 0 (base h y - base h x) := by
  obtain ⟨q, hq⟩ := exists_price ((h.d ^ s 630 / 4)⁻¹)
  filter_upwards [disc_mem_nhdsZ (w - q)] with y hy
  dsimp only [base]
  rw [← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
  exact ((level_change hreg hy).mul_price hq).mono (by linarith)

omit [Request] [Design] [Block] in
lemma level_hol [ArcTheory] (hreg : h.ann.Regular w) {x}
    (hq : h.ann.Quiet (h.ann.pitch x)) : HolAt h.level x := by
  have hx : x ∈ h.ann.tube := hreg.near_wide (hreg.quiet_near hq)
  have pitch : HolAt h.ann.pitch x := ⟨_, hreg.pitch_reg.hol x hx⟩
  exact (HolAt.const _).mul (pitch.sub (.const _))

def unit (x : KV 4) := ∀ i, |x i| ≤ 1

lemma core [ArcTheory] (e : Entry h) {x}
    (lev : Cap unit 6 h.level x (h.d ^ s 632)⁻¹) :
    Cap unit 6 (base h) x (h.d ^ s 635)⁻¹ := by
  unfold base
  simp_rw [div_eq_mul_inv _ (h.d ^ s 630 / 4)]
  have hb : |h.d ^ s 630 / 2| ≤ 1 := by
    rw [abs_of_pos (half_pos (pow_pos e.pos _))]
    ktropic [e.pair 630 632, e.tiny]
  refine ((lev.sub (.const hb)).mul (.const le_rfl)).mono ?_
  rw [abs_of_pos (inv_pos.mpr (div_pos (pow_pos e.pos _) (by norm_num)))]
  ktropic [e.pair 630 632, e.pair 632 635, e.tiny]

variable [Forecast] {early : Prop} {v : Cloth K} {raw : Hy (Cloth ℝ)}
variable [TransferTheory] [ArcTheory] [ElemTheory]

lemma ramp_fee (e : Entry h) (V : Upon w early h v raw) (x) :
    Cap unit 6 (ramp h) x (h.d ^ s 640)⁻¹ := by
  have cheap : 1 ≤ (h.d ^ s 640)⁻¹ := by ktropic [e.pair 635 640, e.tiny]
  by_cases a : base h x ≤ 0
  · exact (Cap.const (show |(0 : K)| ≤ 1 by norm_num)).congr
      ((still V.regular x).mono (fun _ d => (mask_zero a d).symm)) |>.mono cheap
  by_cases b : 1 ≤ base h x
  · exact (Cap.const (show |(1 : K)| ≤ 1 by norm_num)).congr
      ((still V.regular x).mono (fun _ d => (mask_one b d).symm)) |>.mono cheap
  have hq := quiet' e V.regular (not_le.mp a) (not_le.mp b)
  have c := core e ⟨level_hol V.regular hq, fun m hm => V.level m hm x hq⟩
  refine (c.comp ((table _).mono ((le_abs_self _).trans e.tab)) ?_
    (fun _ => ⟨0, hol_smoothTransition _⟩) le_rfl).mono ?_
  all_goals ktropic [e.pair 635 640, e.tiny]

def probe (z : K × K4) := |z.1| ≤ 1 ∧ unit z.2

def cell (i j : Fin 4) : Matrix (Fin 4) (Fin 4) K →ₗ[K] K where
  toFun g := g i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {g : K → Cloth K}

omit [Request] [Design] [Block] [Forecast] [TransferTheory] [ElemTheory] in
lemma cap_cell {x : K × K4} {ε : K}
    (d : Drift v g ε) (hg : HolAt (fun z => g z.1 z.2 - v z.2) x) (i j) :
    Cap probe 6 (fun z => (g z.1 z.2 - v z.2) i j) x ε := by
  refine ⟨hg.linear (cell i j), fun n hn w hw => ?_⟩
  change |iterZ _ (fun z : K × K4 => cell i j (g z.1 z.2 - v z.2)) _ _| ≤ _
  rw [hg.iterZ_linear]
  exact d n hn x w (fun k => (hw k).1) (fun k => (hw k).2) i j

lemma ramp_joint (e : Entry h) (V : Upon w early h v raw) (x) :
    Cap probe 6 (fun z => ramp h z.2) x (h.d ^ s 640)⁻¹ := by
  have C := e.ramp_fee V x.2
  refine ⟨C.hol.comp HolAt.id.snd, fun n hn v hv => ?_⟩
  change |iterZ _ (fun z => ramp h (LinearMap.snd K K K4 z)) _ _| ≤ _
  rw [iterZ_linear]
  exact C.paid n hn _ (fun i => (hv i).2)

/-- Patching a nomination on the main lane consumes a small part of the drift budget. -/
theorem patch (e : Entry h) (V : Upon w early h v raw) (main : h.lane = .main)
    {w' w'' : ℝ} (width : UniformZ w' (Function.uncurry g)) {wall : Cloth K}
    (wallWidth : UniformZ w'' wall) (baseDrift : Drift v g (h.d ^ s 660))
    (wallDrift : Drift v (fun _ => wall) (h.d ^ s 660)) :
    Drift v (fun u => inkpatch h wall (g u)) h.err := by
  intro n hn x ds ha hb i j
  have r := e.ramp_joint V x
  have hw : HolAt (fun z => wall z.2) x := (wallWidth.holAt _).comp HolAt.id.snd
  have hv : HolAt (fun z => v z.2) x := (V.width.holAt _).comp HolAt.id.snd
  have hp : HolAt (fun z => inkpatch h wall (g z.1) z.2 - v z.2) x :=
    (hw.add (r.hol.smul ((width.holAt x).sub hw))).sub hv
  have g_fee := cap_cell baseDrift ((width.holAt x).sub hv) i j
  have wall_fee := cap_cell wallDrift (hw.sub hv) i j
  change |cell i j _| ≤ _
  rw [← hp.iterZ_linear]
  refine ((wall_fee.add (r.mul (g_fee.sub wall_fee))).congr ?_ |>.paid n hn ds
    (fun k => ⟨ha k, hb k⟩)).trans ?_
  · exact Eventually.of_forall fun z => by
      change _ = (inkpatch h wall (g z.1) z.2 - v z.2) i j
      simp only [inkpatch, Matrix.add_apply, Matrix.sub_apply, sub_sub_sub_cancel_right]
      rw [add_sub_right_comm]
      rfl
  · rw [Hall.err, ite_eq_left main]
    ktropic [e.pair 640 650, e.pair 650 660, e.tiny]

end Entry

open Silo
open scoped Matrix

public section

variable {w : ℝ} {h : Hall K} {V : Cloth K} {g : K → Cloth K}

/-- Pre-patch cleanliness: the slightly tighter drift bound. -/
structure Source (w : ℝ) (h : Hall K) (V : Cloth K) (g : K → Cloth K) : Prop where
  width : UniformZ w (Function.uncurry g)
  symm (v x) : (g v x).IsSymm
  drift : Drift V g (h.d ^ s 660)
  fake (v x) (hr : 6 ≤ Hall.radius x) : g v x = V x

lemma Source.mono {w'} (a : Source w h V g) (e : w ≤ w') : Source w' h V g :=
  { a with width := a.width.mono' e }

lemma Source.pin (a : Source w h V g) (u : K) : Source w h V (fun _ => g u) where
  width := (a.width.fix_fst u).pre_snd
  symm _ := a.symm u
  fake _ := a.fake u
  drift := by
    intro n hn x ds _ hb i j
    have eq := iterZ_change (P := fun z : K × K4 => (u, z.2))
      (v := ds) (w := fun i => (0, (ds i).2)) (fun _ _ _ => Prod.ext
      (by change u = u + _ • (0 : K); rw [smul_zero, add_zero]) rfl)
      (fun z => g z.1 z.2 - V z.2) x
    rw [show iterZ n (fun z : K × K4 => g u z.2 - V z.2) x ds = _ from eq]
    exact a.drift _ hn _ (fun i => (0, (ds i).2)) (fun _ => show |(0 : K)| ≤ 1 by norm_num) hb i j

@[expose] def paste (h : Hall K) (V : Cloth K) (g : K → Cloth K) : K → Cloth K :=
  fun v => inkpatch h (repairK h.ann V) (g v)

/-- The quiet resetting account on the main lane. -/
structure House (w : ℝ) (h : Hall K) (V : Cloth K) : Prop extends Entry h where
  main : h.lane = .main
  width : UniformZ w (ramp h)
  repair : Source w h V (fun _ => repairK h.ann V)
  toric (x) : AxK.ToricAt (repairK h.ann V) x
  rev (x) : AxK.ReversibleAt (repairK h.ann V) x
  central (x) : |h.level x| ≤ h.d ^ s 630 → repairK h.ann V x = h.ann.gCart x
  level_time (t x) : h.level (AxK.shiftT t x) = h.level x
  level_rot (z x) : h.level (AxK.rot z x) = h.level x
  level_rev (x) : h.level (AxK.rev x) = h.level x
  patchDrift {b : ℝ} {g} (a : Source b h V g) : Drift V (paste h V g) h.err

namespace House
variable (H : House w h V)
include H

lemma tight {b} (a : Source b h V g) : Taut b h V g where
  width := a.width
  symm := a.symm
  fake := a.fake
  drift n hn x hs ha hb i j := le_trans (a.drift n hn x hs ha hb i j) (by
    rw [Hall.err, ite_eq_left H.main]
    ktropic [H.toEntry.pair 650 660, H.tiny])

lemma patch {b} (a : Source b h V g) (le : w ≤ b) : Taut b h V (paste h V g) where
  width :=
    let r := (H.repair.mono le).width
    r.add' ((H.width.mono' le).pre_snd.ksmul (a.width.sub' r))
  symm v x :=
    let r := H.repair.symm 0 x
    r.add (((a.symm v x).sub r).smul _)
  drift := H.patchDrift a
  fake v x hr := by
    rw [paste, inkpatch, a.fake v x hr, H.repair.fake 0 x hr, sub_self, smul_zero, add_zero]

lemma echo {u v t : K} {x}
    (eq : g u (AxK.shiftT t x) = g v x) :
    paste h V g u (AxK.shiftT t x) = paste h V g v x := by
  simp only [paste, inkpatch, ramp, H.level_time, (H.toric x).time t, eq]

lemma paste_toric {v x} (hx : AxK.ToricAt (g v) x) : AxK.ToricAt (paste h V g v) x where
  time t := H.echo (hx.time t)
  axial z := by
    simp only [paste, inkpatch, ramp, H.level_rot, (H.toric x).axial z, hx.axial z,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]

lemma paste_rev {v x} (hx : AxK.ReversibleAt (g v) x) : AxK.ReversibleAt (paste h V g v) x := by
  have r := H.rev x
  unfold AxK.ReversibleAt at *
  simp only [paste, inkpatch, ramp, H.level_rev, r, hx, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

end House

variable [Forecast] {early : Prop} {raw : Hy (Cloth ℝ)} [Warden.RepairTheory]

private lemma reverse (u : Upon w early h V raw) (main : h.lane = .main) (x) :
    AxK.ReversibleAt (repairK h.ann V) x := by
  have a := u.rev main x
  unfold AxK.ReversibleAt at *
  by_cases hq : h.ann.Quiet (h.ann.pitch x)
  · have b := u.regular.rev (u.regular.near_wide (u.regular.quiet_near hq))
    unfold AxK.ReversibleAt at b
    simp only [repairK, a, b, u.regular.pitch_rev, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  · have law := Warden.RepairTheory.law u.regular.toRegular V
    rw [law.outer x hq, law.outer (AxK.rev x) (by rw [u.regular.pitch_rev]; exact hq)]
    exact a

private lemma ramp_width (u : Upon w early h V raw) (e : Entry h)
    {r} (hr : 0 ≤ r) (p : Price (-r) (h.d ^ s 630)⁻¹) : UniformZ (2 * w + r) (ramp h) := by
  have a := u.regular
  have hd := pow_pos e.pos (s 630)
  have gap : h.d ^ s 630 ≤ h.ann.a * h.ann.wide / 3 := e.bill.trans (by
    gcongr
    · exact a.a.pos.le
    · linarith only [a.quiet.pos, a.near_small, a.quiet_small])
  refine Warden.RepairTheory.ramp a ?_ ?_ hr ?_
  · rw [abs_of_pos (half_pos hd)]
    linarith only [gap, hd]
  · rw [abs_of_pos (by positivity)]
    linarith only [gap, hd]
  · rw [inv_div, div_eq_mul_inv]
    simpa only [zero_add] using (Price.ofNat 4).mul p

/-- Opening a quiet account. -/
lemma build [TransferTheory] [ArcTheory] [ElemTheory] (u : Upon w early h V raw)
    (e : Entry h) (main : h.lane = .main)
    {r b} (hr : 0 ≤ r) (p : Price (-r) (h.d ^ s 630)⁻¹) (le : 3 * w + r ≤ b) : House b h V :=
  let a := u.regular
  let law := Warden.RepairTheory.law a.toRegular V
  have ww := law.width u.width
  have dd : Drift V (fun _ => repairK h.ann V) (h.d ^ s 660) := by
    simpa only [ite_eq_left main] using u.drift
  { toEntry := e
    main := main
    width := (ramp_width u e hr p).mono' (by linarith only [a.width, le])
    repair := {
      width := (ww.mono' (by linarith only [le, hr])).pre_snd
      symm _ x := law.symm x (u.symm x)
      drift := dd
      fake _ x hx := law.far x (le_trans (by norm_num) hx) }
    toric x :=
      ⟨fun t => law.time ((u.toric main x).time t), fun z => law.axial ((u.toric main x).axial z)⟩
    rev := reverse u main
    central x hx := Warden.RepairTheory.central a V x (hx.trans e.bill)
    level_time t x := by simp only [Hall.level, T.Glide.Ann.level, a.pitch_time]
    level_rot z x := by simp only [Hall.level, T.Glide.Ann.level, a.pitch_rot]
    level_rev x := by simp only [Hall.level, T.Glide.Ann.level, a.pitch_rev]
    patchDrift k := e.patch u main k.width ww k.drift dd }

end

end

/-! ## Terms are met at dawn and at the main scenario -/

open Stage Silo T.Glide
variable [Request] [Design] [Forecast] [Block]

public section

/-- Only needed late: the low-order transition constants are fixed. -/
def small (p : Input) : Prop :=
  letI : UIdx := p.world
  d ≤ 1e-8 ∧ |tab| ≤ d⁻¹

stage_ok small

end

omit [Forecast] in
lemma tiny : Ev (d ≤ 1e-8 ∧ |tab| ≤ d⁻¹) := by
  let c := |tab| + 1
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [d_small.lt_mul (lt_min (by norm_num : (0 : ℝ) < 1e-8)
    (inv_pos.mpr hc))] with u hu
  rw [abs_one, mul_one, abs_of_pos d_pos, lt_min_iff] at hu
  exact ⟨hu.1.le, (le_add_of_nonneg_right zero_le_one).trans
    (le_inv_of_le_inv₀ d_pos hu.2.le)⟩

lemma allOK [Play] (l) (env : Hy Bus) : Play.AllOK small l env :=
  tiny.mono (fun h _ _ => h)

public theorem smallMain [Script] [Play] [MainEnv] : small.Main :=
  ⟨allOK _ _⟩

public theorem smallDisk [Script] [Play] [DiskEnv] : small.Disk :=
  ⟨fun _ => allOK _ _⟩

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Terms.smallMain SmoothBranching.ADS.Ext.Room.Terms.smallDisk
end

open Calendar
section
variable [Zoom] [Desk] [Calendar]

lemma invoice {a : Hall K} (eq : a.d = scale)
    (m : Ev (visit d ≤ 1e-8 ∧ |tab| ≤ (visit d)⁻¹))
    (c : a.ann.Coarse (scale ^ s 600)⁻¹) : Entry a := by
  have p := stamp_scale.pos
  have t := scale_read.le (Reads.real 1e-8) (m.mono (fun h => h.1))
  rw [show K.real 1e-8 = 1e-8 by norm_num; rw [map_ofNat, one_div]] at t
  refine ⟨eq.symm ▸ p, eq.symm ▸ t,
    eq.symm ▸ (Reads.real tab).abs.le (scale_read.inv p.ne') (m.mono (fun h => h.2)), ?_⟩
  rw [eq]
  have h := t.trans (by norm_num : (1e-8 : K) ≤ 1)
  refine (Entry.ladder (p := 600) p.le h (by decide) (by decide) (by decide)).trans ?_
  have := pow_le_of_le_one p.le h (s_pos (by decide : Slot.Valid 600)).ne'
  ktropic [this, t, c.a.1, c.quiet.1, pow_pos p (s 600)]

variable [TransferTheory] [ArcTheory] [ElemTheory] [Warden.RepairTheory]

lemma finance {a : Hall K} {V : Cloth K} {raw : Hy (Cloth ℝ)} {early : Prop}
    (eq : a.d = scale) (main : a.lane = .main)
    (c : Upon (dw * cost .main) early a V raw) (e : Entry a) :
    House (dw * s 635) a V := by
  refine build (r := dw * s 630) c e main
    (mul_nonneg dw_nonneg (Nat.cast_nonneg _)) ?_ ?_
  · rw [eq]
    exact (stamp_scale.pow _).exactPrice.inv.price
  · simp only [cost, ↓reduceIte]
    eprice [dw_nonneg]

end

variable [Aperture] [Vista]
    [TransferTheory] [ArcTheory] [ElemTheory] [Warden.RepairTheory]
    [T.Ridge] [Loop] [T.Glide.Cap]

/-- Payment terms at the first step. -/
public theorem dawn [Early] [Early.Echo] [DawnHub] :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    House (dw * s 635) dawnHallK dawnVenueK := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  have day : ¬Desk.Late := by
    intro h
    obtain ⟨u, hu⟩ := (h 1).exists
    exact (by decide : ¬(1 : ℤ) ≤ 0) hu
  apply finance rfl rfl (raw := dawnVenue) (early := True)
  · rw [dw_early day, one_mul]
    exact DawnHub.holds
  apply invoice rfl tiny
  have p (n : ℕ) : scale ^ n = mon (n : ℝ) := by
    rw [scale_early day]
    induction n with
    | zero => rw [Nat.cast_zero, mon_zero, pow_zero]
    | succ n ih => rw [pow_succ, Nat.cast_succ, ih, mon_add]
  rw [p, ← mon_neg]
  exact Early.Echo.dawn.coarse

variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]
attribute [local instance] Scenario.calendar

/-- Payment terms in the main scenario. -/
public theorem now [Echo] [T.Fill.Entry] [small.Read] (main : Scenario.lane = .main) :
    House (dw * s 635) Scenario.hall Scenario.venue := by
  apply finance rfl main (raw := Scenario.point.venue) (early := ¬Desk.Late)
  · have w : dw * cost .main = costNow := by
      unfold costNow
      split
      · rw [dw_late ‹_›, zero_mul]
      · rw [dw_early ‹_›, one_mul, main]
    rw [w]
    exact T.Fill.Entry.holds
  apply invoice rfl
  · exact Scenario.point_good.mono fun h => small.Read.get _ h
  have eq (n : ℕ) : Scenario.mag.pow (-(n : ℝ)) = (scale ^ n)⁻¹ := by
    change K.of ((visit d) ^ (-(n : ℝ))) = _
    apply Reads.of_eq
    refine ((scale_read.pow n).inv (pow_pos stamp_scale.pos _).ne').congr (.of_forall ?_)
    intro
    rw [Real.rpow_neg visit_d_pos.le, Real.rpow_natCast]
  rw [← eq]
  exact Echo.holds.coarse

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Terms
