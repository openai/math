module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Switch

/-!
The dyadic grid and representatives; finishing stability.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

/-!
Dyadic grid; rounded motions.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Apex
open Filter P3.Vol MeasureTheory
open scoped ENNReal Topology

variable {d k l : ℕ}

abbrev Index (d k : ℕ) := Fin d → Fin (2^k)
abbrev Leaf (d k l : ℕ) := Fin (l+1) → Index d k
def bits (J : ℕ) := 2 * J
def depth (d J l : ℕ) := (l+1) * (d * bits J)

structure Cube where
  r : ℝ
  pos : 0 < r

namespace Cube
variable (Q : Cube)

def box (d : ℕ) : Set (Zone d) := Set.univ.pi (fun _ => Set.Ico (-Q.r) Q.r)

private lemma meas : MeasurableSet (Q.box d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

def side := Q.r - -Q.r
private lemma sp : 0 < Q.side := sub_pos.mpr (by linarith [Q.pos])

private lemma box_volume : volume (Q.box d) = ENNReal.ofReal Q.side ^ d := by
  simp [box, volume_pi_pi, Real.volume_Ico, side]

private lemma box_pos : volume (Q.box d) ≠ 0 := by
  rw [box_volume]
  have := Q.sp
  positivity

private lemma box_fin : volume (Q.box d) ≠ ∞ := by rw [box_volume]; finiteness

/-- Uniform probability on the cube. -/
def prob (d : ℕ) : Measure (Zone d) :=
  (volume (Q.box d))⁻¹ • volume.restrict (Q.box d)

instance : IsProbabilityMeasure (Q.prob d) where
  measure_univ := by
    rw [prob, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel Q.box_pos Q.box_fin

lemma prob_ae (p : Zone d → Prop) :
    (∀ᵐ x ∂Q.prob d, p x) ↔ ∀ᵐ x, x ∈ Q.box d → p x := by
  rw [← ae_restrict_iff' Q.meas, prob, ae_iff, ae_iff, Measure.smul_apply,
    smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero, or_iff_right Q.box_fin]

def w (k : ℕ) := Q.side / ((2:ℝ)^k)
private lemma wp (k) : 0 < Q.w k := div_pos Q.sp (by positivity)
private lemma whole (k) : (((2^k : ℕ):ℝ) * Q.w k) = Q.r - -Q.r := by
  unfold w
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

variable {b : Index d k} {x : Zone d}

def corner (b : Index d k) (i) := -Q.r + (b i).val * Q.w k

def cell (b : Index d k) : Set (Zone d) :=
  Set.univ.pi fun i => Set.Ico (Q.corner b i) (Q.corner b i + Q.w k)

private lemma coord (h : x ∈ Q.cell b) (i) :
    Q.corner b i ≤ x i ∧ x i < Q.corner b i + Q.w k :=
  h i (Set.mem_univ i)

private lemma sub (b : Index d k) : Q.cell b ⊆ Q.box d := by
  intro x hx i _
  obtain ⟨f,g⟩ := Q.coord hx i
  have w := Q.wp k
  unfold corner at f g
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) f, g.trans_le ?_⟩
  rw [add_assoc, ← add_one_mul, ← le_sub_iff_add_le', ← Q.whole k]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (b i).isLt) w.le

private lemma uniq {c : Index d k} (h : x ∈ Q.cell b) (h' : x ∈ Q.cell c) : b = c := by
  funext i
  apply Fin.ext
  have le {b c : Index d k} (h : x ∈ Q.cell b) (h' : x ∈ Q.cell c) : (b i).val ≤ (c i).val := by
    have e := (Q.coord h i).1.trans_lt (Q.coord h' i).2
    rw [corner,corner,add_assoc, ← add_one_mul, add_lt_add_iff_left,
      mul_lt_mul_iff_left₀ (Q.wp _)] at e
    exact Nat.lt_succ_iff.mp (by exact_mod_cast e)
  exact le_antisymm (le h h') (le h' h)

private lemma mass (b : Index d k) :
    Q.prob d (Q.cell b) = (Fintype.card (Index d k) : ℝ≥0∞)⁻¹ := by
  have e : volume (Q.cell b) = ENNReal.ofReal (Q.w k) ^ d := by
    simp [cell,volume_pi_pi,Real.volume_Ico]
  rw [prob, Measure.smul_apply, Measure.restrict_apply' Q.meas,
    Set.inter_eq_left.mpr (Q.sub b), smul_eq_mul, e,
    Q.box_volume, ENNReal.inv_pow, ← mul_pow, w,
    ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv,
    ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr Q.sp).ne' (by simp)]
  simp [Index, ENNReal.ofReal_pow, ENNReal.inv_pow]

/-! ## Representatives at the sample leaves -/

private lemma pick {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (int : Integrable f μ) {I : Type} [Fintype I] [Nonempty I]
    (c : I → Set Ω) (mc : ∀ i, MeasurableSet (c i))
    (disj : Pairwise (Function.onFun Disjoint c))
    (mass : ∀ i, μ (c i) = (Fintype.card I : ℝ≥0∞)⁻¹) :
    ∃ x : I → Ω, (∀ i, x i ∈ c i) ∧
      ∑ i, f (x i) ≤ Fintype.card I * (∫ x, f x ∂μ) := by
  have cover : μ.restrict (⋃ i, c i) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change μ (⋃ i, c i)ᶜ = 0
    rw [measure_compl (MeasurableSet.iUnion mc) (measure_ne_top μ _),measure_univ,
      measure_iUnion disj mc, tsum_fintype]
    simp_rw [mass]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp), tsub_self]
  have nz (i) : μ (c i) ≠ 0 := by simp [mass]
  choose x hx hf using fun i => exists_le_setAverage (nz i) (measure_ne_top μ _) int.integrableOn
  refine ⟨x, hx, (Finset.sum_le_sum (fun i _ => hf i)).trans ?_⟩
  simp only [setAverage_eq, measureReal_def, mass, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_inv, smul_eq_mul]
  rw [← Finset.mul_sum, ← integral_iUnion_fintype mc disj (fun _ => int.integrableOn), cover]

private def cylinder (v : Leaf d k l) : Set (Draw d) :=
  (Finset.range (l+1) : Set ℕ).pi fun i => Q.cell (v (Fin.ofNat _ i))

private lemma locate {v : Leaf d k l} {x : Draw d} (h : x ∈ Q.cylinder v) (i) :
    take l x i ∈ Q.cell (v i) := by
  simpa [Fin.ofNat_eq_cast, take] using h i (Finset.mem_range.mpr i.isLt)

lemma representatives (k : ℕ) (f : Pack d l → ℝ)
    (int : Integrable (fun x => f (take l x)) (iid (Q.prob d))) :
    ∃ p : Leaf d k l → Pack d l, (∀ v i, p v i ∈ Q.cell (v i)) ∧
      ∑ v, f (p v) ≤ Fintype.card (Leaf d k l) *
        (∫ x, f (take l x) ∂iid (Q.prob d)) := by
  have m (b : Index d k) : MeasurableSet (Q.cell b) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  refine Exists.elim (pick int (Q.cylinder (k := k) (l := l)) ?_ ?_ ?_)
    (fun x h => ⟨fun v => take l (x v), fun v => Q.locate (h.1 v), h.2⟩)
  · exact fun _ => MeasurableSet.pi (Set.to_countable _) (fun _ _ => m _)
  · exact fun _ _ ne => Set.disjoint_left.mpr fun _ h h' =>
      ne (funext fun i => Q.uniq (Q.locate h i) (Q.locate h' i))
  · intro v
    rw [cylinder, iid, Measure.infinitePi_pi _ (fun _ _ => m _)]
    simp [mass,Leaf,ENNReal.inv_pow]

/-! ## Rounded motions -/

def center (b : Index d k) : Zone d := fun i => Q.corner b i + Q.w k / 2

private lemma center_mem (b : Index d k) : Q.center b ∈ Q.cell b := by
  intro i _
  constructor <;> unfold center <;> linarith [Q.wp k]

private lemma cell_norm (hx : x ∈ Q.cell b) : ‖x‖ ≤ Q.r := by
  rw [pi_norm_le_iff_of_nonneg Q.pos.le]
  intro i
  obtain ⟨lo,hi⟩ := Q.sub b hx i (Set.mem_univ _)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨lo,hi.le⟩

private lemma center_dist (hx : x ∈ Q.cell b) : dist x (Q.center b) ≤ Q.w k := by
  rw [dist_pi_le_iff (Q.wp k).le]
  intro i
  obtain ⟨lo,hi⟩ := Q.coord hx i
  rw [Real.dist_eq,center,abs_le]
  constructor <;> linarith

variable (g : Zone d → Zone d)

def steps (b : Index d k) (i) :=
  round ((g (Q.center b) i - Q.center b i) / Q.w k)

open scoped Fin.CommRing in
def glide (b : Index d k) : Index d k :=
  fun i => b i + (Q.steps g b i : Fin _)

private lemma earlier (hg : Triangular g) (b c : Index d k) (i)
    (h : ∀ j < i, b j = c j) : Q.steps g b i = Q.steps g c i := by
  unfold steps
  rw [hg (Q.center b) (Q.center c) i (fun j hj => by rw [center,center,corner,corner,h j hj])]

private def raw (b : Index d k) : Zone d :=
  fun i => -Q.r + ((b i).val + Q.steps g b i : ℝ) * Q.w k

private lemma error (b : Index d k) : dist (Q.raw g b) (g (Q.center b)) ≤ Q.w k := by
  rw [dist_pi_le_iff (Q.wp k).le]
  intro i
  obtain ⟨h,h'⟩ : -(1/2) ≤ (g (Q.center b) i - Q.center b i) / Q.w k - Q.steps g b i ∧
      (g (Q.center b) i - Q.center b i) / Q.w k - Q.steps g b i ≤ 1/2 :=
    abs_le.mp (abs_sub_round _)
  rw [le_sub_iff_add_le, le_div_iff₀ (Q.wp k)] at h
  rw [sub_le_iff_le_add, div_le_iff₀ (Q.wp k)] at h'
  have u : Q.center b i = -Q.r + (b i).val * Q.w k + Q.w k / 2 := rfl
  rw [Real.dist_eq, raw, abs_le]
  constructor <;> linarith [Q.wp k]

open scoped Fin.CommRing in
private lemma nowrap {n : ℕ} [NeZero n] (a : Fin n) (b : ℤ)
    (lo : (0:ℝ) ≤ a.val + b) (hi : (a.val : ℝ) + b < n) :
    ((a+b : Fin n).val : ℝ) = a.val + b := by
  have lo' : 0 ≤ a.val + b := by exact_mod_cast lo
  have hi' : (a.val : ℤ) + b < n := by exact_mod_cast hi
  have eq : a+(b:Fin n) = ((a.val+b : ℤ) : Fin n) := by simp
  rw [eq,Fin.val_intCast,Int.emod_eq_of_lt lo' hi']
  exact_mod_cast Int.toNat_of_nonneg lo'

private lemma corner_glide (b : Index d k) (h : Q.raw g b ∈ Q.box d) (i) :
    Q.corner (Q.glide g b) i = Q.raw g b i := by
  obtain ⟨lo,hi⟩ := h i (Set.mem_univ _)
  unfold raw at lo hi
  rw [le_add_iff_nonneg_right,mul_nonneg_iff_of_pos_right (Q.wp k)] at lo
  rw [← lt_sub_iff_add_lt', ← Q.whole k, mul_lt_mul_iff_left₀ (Q.wp k)] at hi
  rw [corner,raw,glide,nowrap _ _ lo hi]

private lemma dist_raw (b : Index d k) (h : Q.raw g b ∈ Q.box d)
    {y} (hy : y ∈ Q.cell (Q.glide g b)) :
    dist y (Q.raw g b) ≤ Q.w k := by
  rw [dist_pi_le_iff (Q.wp k).le]
  intro i
  rw [Real.dist_eq, abs_le, ← Q.corner_glide g b h i]
  obtain ⟨lo,hi⟩ := Q.coord hy i
  constructor <;> linarith

private lemma fine (C : ℝ) : ∀ᶠ J : ℕ in atTop, C*Q.w (bits J) ≤ Real.exp (-J) := by
  have h₁ : Real.exp (1/2) < 2 := by
    have h := Real.add_one_lt_exp (show -(1/2:ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)] at h
    linarith
  have h : Real.exp 1 / (2:ℝ)^2 < 1 := by
    have e : Real.exp 1 = Real.exp (1/2)*Real.exp (1/2) := by
      rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith [Real.exp_pos (1/2)]
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).const_mul (C*Q.side)
  rw [mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds zero_lt_one)] with J hJ
  change C*Q.side * _ ≤ 1 at hJ
  rw [div_pow, ← Real.exp_nat_mul, mul_one, ← pow_mul] at hJ
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), w,bits]
  refine le_trans ?_ hJ
  apply le_of_eq
  ring

variable {P : Probe} [P.Saturated] {W : Ban ℝ P} {J : ℕ}
variable (B : Ballet W d)

def carry {B : Ballet W d} (i : Turn B J) (v : Leaf d (bits J) l) :
    Leaf d (bits J) l :=
  fun r => Q.glide i.g (v r)

open scoped Fin.CommRing in
lemma tree : Comb (depth d J l) (Q.carry (B := B) (J := J) (l := l)) := by
  refine Comb.fin (k := l+1) (n := d*bits J)
    (fun _ (i : Turn B J) => Q.glide (k := bits J) i.g) (fun _ =>
      Comb.triangular (n := bits J) d (fun (i : Turn B J) b r => (Q.steps i.g b r : Fin _)) ?_)
  intro i b c r h
  exact congrArg (fun z : ℤ => (z : Fin (2^bits J))) (Q.earlier i.g (B.triangular i.step) b c r h)

def Reaches (S D : Set (Zone d)) (J : ℕ) : Prop :=
  ∀ (i : Turn B J) (b : Index d (bits J)) (x y : Zone d),
    x ∈ Q.cell b → y ∈ Q.cell (Q.glide i.g b) → x ∈ S →
    y ∈ D ∧ Edge J i.g x y

lemma reaches (S D : Set (Zone d)) (hD : D ⊆ Q.box d)
    {η : ℝ} (he : 0 < η)
    (h : ∀ {J} (i : Turn B J) (x : Zone d), x ∈ S → Metric.closedBall (i.g x) η ⊆ D) :
    ∀ᶠ J in atTop, Q.Reaches B S D J := by
  obtain ⟨L,hL,lip⟩ := B.lipschitz Q.r Q.pos
  have t : Tendsto (fun J : ℕ => Real.exp (-J : ℝ)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [Q.fine (2+L),t.eventually (ge_mem_nhds he)] with J hf t
  intro i b x y hx hy xs
  let z := Q.raw i.g b
  let w := Q.w (bits J)
  have hnear : w + dist z (i.g x) ≤ Real.exp (-J) := by
    have h₁ : dist (i.g (Q.center b)) (i.g x) ≤ L*w := by
      rw [dist_comm]
      exact (lip i.step _ _ (Q.cell_norm hx) (Q.cell_norm (Q.center_mem b))).trans
        (mul_le_mul_of_nonneg_left (Q.center_dist hx) hL)
    have h₂ : dist z (i.g x) ≤ w + L*w :=
      (dist_triangle _ _ _).trans (add_le_add (Q.error i.g b) h₁)
    change (2+L)*w ≤ Real.exp (-J) at hf
    linarith only [hf,h₂]
  have hz : dist z (i.g x) ≤ η :=
    (le_add_of_nonneg_left (Q.wp _).le).trans (hnear.trans t)
  have hb := hD (h i x xs hz)
  have e : dist y (i.g x) ≤ Real.exp (-J) :=
    (dist_triangle y z _).trans
      ((add_le_add (Q.dist_raw i.g b hb hy) le_rfl).trans hnear)
  exact ⟨h i x xs (e.trans t),e⟩

end Cube

end BSD.P6.Motion.Apex


namespace BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Ban Probe RAb P3.Precision BanSlice _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound MeasureTheory
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
variable {d l : ℕ} {B : Ballet W d} {K : Zone d → W.Space} {D : Set (Zone d)}
variable {U : P.C} {m : W.over U ⟶ W.over U}

/-! ## Coordinating the estimates -/

private lemma depth_logs (d l : ℕ) {j} (hj : Levels j) :
    Logs (fun n => depth d (j n) l) := by
  simp only [depth,bits,Nat.cast_mul]
  exact (Poly.const ..).mul ((Poly.const ..).mul ((Poly.const ..).mul hj.2))

private lemma budget_logs (G : Growth) (l) {j h : ℕ → ℕ} {z r : ℕ → ℝ}
    (hj : Levels j) (hh : Logs (fun n => h n)) (hz : Logs z) (hr : Logs r) :
    Logs (fun n => budget G n (j n) l (h n) (z n) (r n)) := by
  have a := hh.mul (Poly.const _ (Real.log 2))
  have b : Logs (fun n => accuracy l (h n) (z n) (r n)) :=
    (((Poly.const ..).add a).add hz).add hr
  exact ((charge_logs G hj b).add a).add hz

private lemma fine {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ell n ∧ rate (ell n) ≤ ENNReal.ofReal ε := by
  have t : Tendsto (fun n : ℕ => ell n) atTop atTop :=
    tendsto_ell_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 1),
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp t).eventually (ge_mem_nhds he)] with n h g
  exact ⟨h,ENNReal.ofReal_le_ofReal g⟩

private lemma Book.vanish (b : Book B K D) (fw : W.Finite)
    (s t : Watch D) (R T : W.Space)
    (hd : D ⊆ B.region) (Q : Cube)
    (reach : ∀ᶠ J in atTop, Q.Reaches B s.set t.set J)
    (hs : R = essentialSup (ae (Q.prob d)) (gate s.set K))
    (ht : T = essentialSup (ae (Q.prob d)) (gate t.set K))
    (v : Valid B K) (hm : Assembled B m) :
    focus R T m = 0 := by
  apply Satchel.vanish _ (R.finite fw) (T.finite_quot fw)
  intro ε he
  have thirds : 0 < ε/3 := by positivity
  obtain ⟨l,low⟩ := (b.low_mean fw s t R T v hd (Q.prob d) hs ht thirds).exists
  rw [eventually_curry_iff] at low
  obtain ⟨k,low,G,hj,st⟩ := (low.and b.stages).exists
  obtain ⟨H,split⟩ := hm
  let j := b.fineness k
  let δ := (ε/3) / (2*(l+1))
  have hδ : 0 < δ := by unfold δ; positivity
  let cost (n : ℕ) := T.quot.dim * budget G n (j n) l (depth d (j n) l) (H (j n)) (ell n)
  have bw : Logs (fun n => 2*l+2 + (depth d (j n) l:ℝ)) :=
    (Poly.const ..).add (depth_logs d l hj)
  have bc : Logs cost :=
    (Poly.const ..).mul (budget_logs G l hj (depth_logs _ _ hj)
      (hj.2.growth H) (Poly.refl _))
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0, low, st δ hδ, hj.1.eventually reach,
    hj.1.eventually (split _ (half_pos he)), logs_small bw he, logs_small bc thirds,
    fine (half_pos he)] with n hn lo st reach split bw bc fine
  obtain ⟨p⟩ := st
  obtain ⟨x,loc,rep⟩ := Q.representatives (bits (j n)) (l := l)
    (b.bill fw s t R T (k,n)) (b.bill_integrable fw s t R T (Q.prob d) (k,n))
  obtain ⟨q,hq,width,price⟩ := b.root fw s t R T p hδ.le hn
    (Q.tree B) x rep
    (fun i y r => reach i (y r) _ _ (loc y r) (loc (Q.carry i y) r))
    split (H.nonneg _) fine.1
  refine ⟨q,hq.trans ?_, width.mono bw, price.trans ?_⟩
  · have h : cost n / n ≤ ε/3 := (div_le_iff₀ (by positivity)).mpr bc
    have u : 2*(l+1)*δ = ε/3 := mul_div_cancel₀ _ (by positivity)
    exact (add_le_add (add_le_add lo.le u.le) h).trans (by linarith)
  · exact (add_le_add le_rfl fine.2).trans (by rw [← ENNReal.ofReal_add,add_halves] <;> positivity)

/-! ## Compact exhaustion -/

variable (K) (S : Set (Zone d))

def hull := essentialSup (ae (volume.restrict S)) K

lemma hull_le_iff (fw : W.Finite) (hs : MeasurableSet S) (T : W.Space) :
    hull K S ≤ T ↔ ∀ᵐ x, x ∈ S → K x ≤ T := by
  rw [hull, essentialSup_le_iff (Space.dim_strictMono fw), ae_restrict_iff' hs]

private lemma hull_eq (fw : W.Finite) (hs : MeasurableSet S)
    (Q : Cube) (inbox : S ⊆ Q.box d) :
    hull K S = essentialSup (ae (Q.prob d)) (gate S K) := by
  apply eq_of_forall_ge_iff
  intro T
  rw [hull_le_iff K S fw hs, essentialSup_le_iff (Space.dim_strictMono fw), Q.prob_ae]
  refine eventually_congr (.of_forall fun x => ?_)
  by_cases h : x ∈ S
  · simp [gate,h,inbox h]
  · simp [gate,h]

private lemma maps_focus (R T : W.Space) (h : focus R T m = 0) : Maps m R.part T.part := by
  intro V a x hx
  obtain ⟨y,rfl⟩ := (R.sub.part_apply _).mp hx
  apply (proj_eq_zero T.sub _).mp
  change (focus R T m).hom a y = 0
  rw [h]; rfl

private lemma cube_exists (hc : IsCompact D) : ∃ Q : Cube, D ⊆ Q.box d := by
  obtain ⟨r,hr⟩ := hc.isBounded.subset_ball 0
  refine ⟨⟨max r 1, by positivity⟩, ?_⟩
  intro x hx i _
  have h : |x i| < max r 1 := (norm_le_pi_norm x i).trans_lt
    ((show ‖x‖ < r by simpa using hr hx).trans_le (le_max_left ..))
  exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

private lemma hull_mono (fw : W.Finite) (hs : MeasurableSet S)
    (h : S ⊆ B.region) : hull K S ≤ hull K B.region := by
  rw [hull_le_iff K S fw hs]
  exact ((hull_le_iff K _ fw B.isOpen.measurableSet _).mp le_rfl).mono
    (fun _ hx hy => hx (h hy))

variable {K}

private lemma Valid.compact (v : Valid B K) (fw : W.Finite)
    (hs : S ⊆ B.region) (cs : IsCompact S)
    (hm : Assembled B m) : Maps m (hull K S).part (hull K B.region).part := by
  obtain ⟨D₀,h₀,c₀,tour⟩ := B.tours S hs cs
  obtain ⟨η,he,hd⟩ := c₀.exists_cthickening_subset_open B.isOpen h₀
  let D := Metric.cthickening η D₀
  have cd : IsCompact D := c₀.cthickening
  have sub : S ⊆ D :=
    fun _ hx => Metric.self_subset_cthickening _ (tour (B.ident 0 U) hx)
  obtain ⟨Q,inbox⟩ := cube_exists cd
  obtain ⟨b⟩ := v.book fw hd cd
  have reach := Q.reaches B S D inbox he (fun i _ hx =>
    Metric.closedBall_subset_cthickening (tour i.step hx) _)
  have z := b.vanish fw ⟨S,cs.measurableSet,sub⟩ ⟨D,cd.measurableSet,Set.Subset.rfl⟩
    _ _ hd Q reach
    (hull_eq K S fw cs.measurableSet Q (sub.trans inbox))
    (hull_eq K D fw cd.measurableSet Q inbox) v hm
  exact (maps_focus _ _ z).mono le_rfl
    (Space.part_le_part.mpr (hull_mono K D fw cd.measurableSet hd))

/-- Stability of the essential join under every assembled mask.
See also `Valid.sampling` for recovery of essential joins by iid samples. -/
theorem Valid.stability (v : Valid B K) (fw : W.Finite) (hm : Assembled B m) :
    BanSlice.Stable m (hull K B.region) := by
  obtain ⟨S,hs,cs,cover⟩ := B.cover
  have join : (⨆ n, hull K (S n)) = hull K B.region := by
    refine le_antisymm
      (iSup_le (fun n => hull_mono K _ fw (cs n).measurableSet (hs n))) ?_
    rw [hull_le_iff K _ fw B.isOpen.measurableSet]
    have ae : ∀ᵐ x, ∀ n, x ∈ S n → K x ≤ ⨆ i, hull K (S i) :=
      ae_all_iff.mpr fun n =>
        (hull_le_iff K _ fw (cs n).measurableSet _).mp (le_iSup (fun i => hull K (S i)) n)
    filter_upwards [ae] with x hx hx'
    obtain ⟨n,hn⟩ := (cover x hx').exists
    exact hx n hn
  have h := Maps.iSup (S := fun n => hull K (S n)) (T := fun _ => hull K B.region)
    (fun n => v.compact _ fw (hs n) (cs n) hm)
  rwa [join,iSup_const] at h

end BSD.P6.Motion.Apex

end OAI.NumberTheory.BirchSwinnertonDyer
