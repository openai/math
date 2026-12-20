module

public import OAI.NumberTheory.BSD.C07.OK.Tors
public import OAI.NumberTheory.BSD.AG.Deck.Arithmetic
public import OAI.NumberTheory.BSD.AG.Metric.SupAPI
import OAI.NumberTheory.BSD.AG.Widths.Level
import OAI.NumberTheory.BSD.AG.Deck.Width
import OAI.NumberTheory.BSD.AG.Widths.Row

/-!
# Proof of OKAPI
-/

noncomputable section
namespace OAI.NumberTheory.BSD.Horiz.OKProof

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open Lit Filter RankCircuits.EC

variable {E : Geo} {W U : Width} {s t : MarkVal} {f g : ℕ+ → MarkVal}
  {b c : Budget ⊤}

lemma ratio_herm (hf : OK E W f b) : RatBlock W ∧ star W = W := by
  obtain ⟨D,hD⟩ := hf.raw.exists
  have e (M : Width) : (K D : ℚ)⁻¹ • (K D • M) = M := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (K_pos D).ne')]
  constructor
  · rw [← e W]
    exact hD.toRatBlock.qsmul _
  · rw [← e (star W), ← star_nsmul (K D) W, hD.herm, e]

lemma eventually_ag (hw : RatBlock W) (he : star W = W) :
    ∀ᶠ D in dlarge, AGWidth false (K D • W) := by
  change ∀ᶠ D in Axis.dlarge, _
  filter_upwards [hw.eventually_agWidth he] with D h
  rw [K, sq, mul_smul]
  exact h.nsmul _

lemma ag (hf : OK E W f b) : ∀ᶠ D in dlarge, AGWidth false (K D • W) :=
  eventually_ag (ratio_herm hf).1 (ratio_herm hf).2

lemma simple_of_lev (J : Scope) (q : ℚ) (d : ℕ) :
    SimpleCols false (d • lev J q) where
  single j _ _ i k h := by
    by_cases hi : i = j
    · right
      rw [FMat.smul_apply, lev_apply, ite_eq_right fun hk => h (hi.trans hk.2.symm), smul_zero]
    · left
      rw [FMat.smul_apply, lev_apply, ite_eq_right fun hk => hi hk.2, smul_zero]
  pure _ _ _ _ := .inr (RealMatrix.lev.nsmul d _ _)

lemma pluck_factor [MarkAPI] (hw : RawWidth true W) (hs : s ∈ marks E W) :
    ∃ U x, RawWidth false U ∧ x ∈ sections E false U ∧
      ∀ᶠ D in dlarge, ∃ A, AGSubst false false A ∧ RealMatrix A ∧ PullOK false false A U ∧
        pullW A U = K D • W ∧ pullM A x = pluck s D := by
  obtain ⟨J,hJ⟩ := W.exists_in
  obtain ⟨n,hn,hx⟩ := (hw.eventually_lev.and
    (Axis.eventually_dlarge.mpr (eventually_pullM_lev hs hJ))).exists
  refine ⟨_,_,hn J,hx,?_⟩
  change ∀ᶠ D in Axis.dlarge, _
  filter_upwards [(RatBlock.lev (J := J) (q := (n : ℚ)⁻¹)).eventually_agSubst] with D h
  have he : lev J (n : ℚ) * (D.val • lev J (n : ℚ)⁻¹) = D.val • projW J := by
    rw [mul_smul_comm, lev_mul_inv _ (by positivity)]
  refine ⟨_,h,RealMatrix.lev.nsmul _, (simple_of_lev ..).pullOK, ?_, ?_⟩
  · rw [← pullW_mul, he, pullW_nsmul, hJ.pullW_proj]
    rfl
  · rw [pullM_pullM .lev h.toRatBlock, he, ← pullM_pluck .proj, ← pluck_pullM .proj,
      pullM_proj_of_mem_sections hs hJ]

open Real

lemma of_d_bound {u : World → ℝ} {d : ℕ} (hd : 0 < d)
    (hi : ∀ g, u (.inf g) ≤ d)
    (hf : ∀ (p : Nat.Primes) g, (World.fin (p := p) g).v d * u (.fin g) ≤ 1) :
    ∃ b : Budget ⊤, ∀ w, u w ≤ exp (b w) := by
  let b : Budget ⊤ := Budget.of_av (F := ⊥) le_top (fun w => log (w.v d))
    ((OnField.abs (by simp)).comp log)
    (ShaFiniteness.WFinite.log_v (by simp)).fin
  refine ⟨|b|, fun w => ?_⟩
  have h := w.v.pos (Nat.cast_ne_zero.mpr hd.ne')
  change u w ≤ exp |log (w.v d)|
  cases w with
  | inf g =>
    refine le_trans ?_ (exp_le_exp.mpr (le_abs_self _))
    rw [exp_log h]
    simpa [World.v_inf] using hi g
  | fin g =>
    refine le_trans ?_ (exp_le_exp.mpr (neg_le_abs _))
    rw [exp_neg, exp_log h, ← one_div, le_div_iff₀' h]
    exact hf _ g

/-- Elementary splitting identity with bounds.

Think of `P n k x` as "a degree `n` homogeneous expression with at most
`2^k` monomials (counted with repetitions)". -/
private lemma doSplit {R : Type*} [CommRing R] (s t : R)
    (P : ℕ → ℕ → R → Prop)
    (zero : ∀ k, P 0 k 0)
    (one : P 0 0 1)
    (add : ∀ {n k x y}, P n k x → P n k y → P n (k+1) (x+y))
    (ms : ∀ {n k x}, P n k x → P (n+1) k (s*x))
    (mt : ∀ {n k x}, P n k x → P (n+1) k (t*x))
    (m n : ℕ) :
    ∃ a b, P n (m+n) a ∧ P m (m+n) b ∧ (s+t)^(m+n) = s^m * a + t^n * b := by
  have pow (k : ℕ) : P k k ((s+t)^k) := by
    induction k with
    | zero => simpa using one
    | succ k ih => rw [pow_succ', add_mul]; exact add (ms ih) (mt ih)
  induction m generalizing n with
  | zero =>
    rw [zero_add]
    exact ⟨_,_, pow n, zero n, by simp⟩
  | succ m ihm =>
    induction n with
    | zero => exact ⟨_,_, zero _, pow (m+1), by simp⟩
    | succ n ihn =>
      obtain ⟨a₁,b₁,ha₁,hb₁,e₁⟩ := ihm (n+1)
      obtain ⟨a₂,b₂,ha₂,hb₂,e₂⟩ := ihn
      rw [show m+1+n=m+(n+1) by omega] at ha₂ hb₂ e₂
      rw [Nat.succ_add]
      refine ⟨_,_, add ha₁ (mt ha₂), add (ms hb₁) hb₂, ?_⟩
      calc
        _ = s * (s^m * a₁ + t^(n+1) * b₁) + t * (s^(m+1) * a₂ + t^n * b₂) := by
          rw [← e₁, ← e₂, ← add_mul, pow_succ']
        _ = _ := by ring

def overhead : Budget ⊤ := log 2 • Budget.rat none

structure Nice (E : Geo) (F : ShaFiniteness.Amb) (W : Width) (b : Budget ⊤) (n k : ℕ) (s : MarkVal) : Prop where
  defn : DefinedOrd E (n • W) F s
  bound (w) : supOrd E (n • W) w s ≤ exp (n * b w + k * overhead w)

lemma ok_of_nice {F : ShaFiniteness.Amb} [NumberField F]
    {u : ℚ} (hu : 0 ≤ u) {k : ℕ+ → ℕ} {r : ℝ}
    (hk : ∀ᶠ D in dlarge, (k D : ℝ) = r * K D)
    (h : ∀ D, Nice E F W b (powerNat u D) (k D) (f D)) :
    OK E (u • W) f ((u : ℝ) • b + r • overhead) := by
  have e : ∀ᶠ D in dlarge, K D • (u • W) = powerNat u D • W := by
    filter_upwards [eventually_powerNat_cast hu] with D hd
    rw [← Nat.cast_smul_eq_nsmul ℚ (powerNat u D), hd, mul_comm, mul_smul,
      Nat.cast_smul_eq_nsmul]
  refine ⟨⟨F,inferInstance,?_⟩,Allow.of_exact ?_⟩
  · filter_upwards [e] with D hd
    rw [hd]
    exact (h D).defn
  · filter_upwards [e, eventually_powerNat_cast_real hu, hk] with D hd he hek w
    rw [hd]
    refine ((h D).bound w).trans (exp_le_exp.mpr ?_)
    rw [he, hek, Budget.add_apply, Budget.smul_apply, Budget.smul_apply]
    exact le_of_eq (by ring)

variable [SupOrdAPI]

lemma add_bound (E W w s t) :
    supOrd E W w (s+t) ≤ max (supOrd E W w s) (supOrd E W w t) * exp (overhead w) := by
  cases w with
  | inf g =>
    simp [overhead, exp_log (by norm_num : (0 : ℝ) < 2)]
    apply (supOrd_add_le ..).trans
    rw [mul_two]; exact add_le_add (le_max_left ..) (le_max_right ..)
  | fin e =>
    simpa [overhead] using supOrd_add_le_max E W (.fin e) s t

lemma budget (E W s) :
    ∃ b : Budget ⊤, ∀ w, supOrd E W w s ≤ exp (b w) := by
  obtain ⟨_,hd,hi,hf⟩ := supOrd_bound_d E W s
  exact of_d_bound hd hi hf

variable [DefinedOrdAPI]

namespace Nice
variable {F : ShaFiniteness.Amb} {n k : ℕ}

lemma add (hs : Nice E F W b n k s) (ht : Nice E F W b n k t) :
    Nice E F W b n (k+1) (s+t) := by
  refine ⟨hs.defn.add ht.defn, fun w => (add_bound ..).trans ?_⟩
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, exp_add _ (overhead w)]
  exact mul_le_mul_of_nonneg_right (max_le (hs.bound w) (ht.bound w)) (exp_pos _).le

lemma zero (h : F ≤ ShaFiniteness.alg) (k : ℕ) : Nice E F W b 0 k 0 :=
  ⟨by rw [zero_smul]; exact .zero .zero h (.inl .zero),
    fun _ => by rw [supOrd_zero]; exact (exp_pos _).le⟩

lemma one (h : F ≤ ShaFiniteness.alg) : Nice E F W b 0 0 1 :=
  ⟨by rw [zero_smul]; exact .one h,
    fun _ => by simp [supOrd_one]⟩

lemma mul (hs : DefinedOrd E W F s) (hb : ∀ w, supOrd E W w s ≤ exp (b w))
    (ht : Nice E F W b n k t) :
    Nice E F W b (n+1) k (s*t) := by
  have e : (n+1) • W = W + n • W := by rw [succ_nsmul, add_comm]
  refine ⟨by rw [e]; exact hs.mul ht.defn, fun w => ?_⟩
  rw [e, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * b w), add_assoc,
    exp_add]
  exact (supOrd_mul_le hs.mem ht.defn.mem w).trans
    (mul_le_mul (hb w) (ht.bound w) (supOrd_nonneg ..) (exp_pos _).le)

lemma pow (hs : DefinedOrd E W F s) (hb : ∀ w, supOrd E W w s ≤ exp (b w))
    (n : ℕ) : Nice E F W b n 0 (s^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one hs.le_alg
  | succ n ih => rw [pow_succ']; exact mul hs hb ih

end Nice

lemma ok_power {u : ℚ} (hw : RawWidth false W) (hs : s ∈ sections E false W)
    (hu : 0 ≤ u) (hb : ∀ w, supOrd E W w s ≤ exp (b w)) :
    OK E (u • W) (power s u) ((u : ℝ) • b) := by
  obtain ⟨F,hF,hsF⟩ := exists_definedOrd hw hs
  simpa using ok_of_nice hu (f := power s u) (r := 0) (by simp)
    (fun _ => Nice.pow hsF hb _)

lemma split {u v : ℚ} (hw : RawWidth false W)
    (hs : s ∈ sections E false W) (ht : t ∈ sections E false W)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbs : ∀ w, supOrd E W w s ≤ exp (b w))
    (hbt : ∀ w, supOrd E W w t ≤ exp (b w)) :
    ∃ f g,
      OK E (v • W) f ((v : ℝ) • b + ((u : ℝ)+(v : ℝ)) • overhead) ∧
      OK E (u • W) g ((u : ℝ) • b + ((u : ℝ)+(v : ℝ)) • overhead) ∧
      power (s+t) ↑(u+v : ℚ) =ᶠ[dlarge] power s u * f + power t v * g := by
  obtain ⟨F,hF,hsF⟩ := exists_definedOrd hw hs
  obtain ⟨G,hG,htG⟩ := exists_definedOrd hw ht
  choose f g hf hg he using fun D => doSplit s t (Nice E (F ⊔ G) W b)
    (Nice.zero (ShaFiniteness.le_alg _)) (Nice.one (ShaFiniteness.le_alg _)) Nice.add
    (Nice.mul (hsF.mono_nf le_sup_left) hbs)
    (Nice.mul (htG.mono_nf le_sup_right) hbt)
    (powerNat u D) (powerNat v D)
  have hk : ∀ᶠ D in dlarge, ((powerNat u D + powerNat v D : ℕ) : ℝ) =
      ((u : ℝ)+(v : ℝ)) * K D := by
    filter_upwards [eventually_powerNat_cast_real hu, eventually_powerNat_cast_real hv]
      with _ h₁ h₂
    rw [Nat.cast_add,h₁,h₂,add_mul]

  refine ⟨_,_,ok_of_nice hv hk hf,ok_of_nice hu hk hg,?_⟩
  filter_upwards [eventually_powerNat_add hu hv] with D hd
  rw [power, hd]
  exact he D

lemma ok_zero (hw : RatBlock W) (he : star W = W) : OK E W 0 b := by
  refine ⟨⟨gaussField,inferInstance,?_⟩, Allow.of_exact ?_⟩
  · filter_upwards [eventually_ag hw he] with _ hd
    exact .zero hd.toRawWidth (ShaFiniteness.le_alg _) (.inr I_mem_gaussField)
  · exact Eventually.of_forall fun _ _ => (supOrd_zero ..).le.trans (exp_pos _).le

lemma ok_one (E : Geo) : OK E 0 1 0 :=
  ⟨⟨gaussField,inferInstance,Eventually.of_forall fun _ => by
    rw [smul_zero]; exact .one (ShaFiniteness.le_alg _)⟩,
    Allow.of_exact (by simp [supOrd_one])⟩

lemma neg (hf : OK E W f b) : OK E W (-f) b := by
  obtain ⟨F,hF,h⟩ := hf.over_nf
  exact ⟨⟨F,hF,h.mono fun _ h => h.neg⟩,
    hf.bound.of_le (Eventually.of_forall fun _ _ => (supOrd_neg ..).le)⟩

lemma add (hf : OK E W f b) (hg : OK E W g b) : OK E W (f+g) b := by
  obtain ⟨F,hF,h⟩ := hf.over_nf
  obtain ⟨G,hG,h'⟩ := hg.over_nf
  refine ⟨⟨F ⊔ G,inferInstance,?_⟩,
    ((hf.bound.max hg.bound).mul_static overhead).of_le
      (Eventually.of_forall fun _ _ => add_bound ..)⟩
  filter_upwards [h,h'] with _ h h'
  exact (h.mono_nf le_sup_left).add (h'.mono_nf le_sup_right)

lemma mul (hf : OK E W f b) (hg : OK E U g c) : OK E (W+U) (f*g) (b+c) := by
  obtain ⟨F,hF,h⟩ := hf.over_nf
  obtain ⟨G,hG,h'⟩ := hg.over_nf
  refine ⟨⟨F ⊔ G,inferInstance,?_⟩,
    (hf.bound.mul hg.bound (Eventually.of_forall fun _ _ => supOrd_nonneg ..)).of_le ?_⟩
  · filter_upwards [h,h'] with _ h h'
    rw [smul_add]
    exact (h.mono_nf le_sup_left).mul (h'.mono_nf le_sup_right)
  · filter_upwards [h,h'] with _ h h' w
    rw [smul_add]
    exact supOrd_mul_le h.mem h'.mem w

lemma pull (hf : OK E W f b) {A} (ha : AGSubst false false A) :
    OK E (pullW A W) (fun D => pullM A (f D)) b := by
  obtain ⟨F,hF,h⟩ := hf.over_nf
  refine ⟨⟨F ⊔ gaussField,inferInstance,?_⟩,hf.bound.of_le ?_⟩
  · filter_upwards [h,ag hf] with _ h hw
    rw [← pullW_smul]
    exact (h.mono_nf le_sup_left).pull ha hw.pullOK
      (.inr (gaussField_le_iff.mp le_sup_right))
  · filter_upwards [h,ag hf] with _ h hw w
    rw [← pullW_smul]
    exact supOrd_pullM_le h.mem ha hw.pullOK w

variable [MarkAPI]

lemma pluck_ok (hw : RawWidth true W) (hs : s ∈ marks E W) :
    OK E W (pluck s) 0 := by
  obtain ⟨U,x,hu,hx,h⟩ := pluck_factor hw hs
  obtain ⟨F,hF,hxF⟩ := exists_definedOrd hu hx
  obtain ⟨b,hb⟩ := budget E U x
  refine ⟨⟨F,hF,?_⟩,(Allow.static b).of_le ?_⟩
  · filter_upwards [h]
    rintro _ ⟨_,ha,hr,hp,e,k⟩
    rw [← e, ← k]
    exact hxF.pull ha hp (.inl hr)
  · filter_upwards [h]
    rintro _ ⟨_,ha,-,hp,e,k⟩ w
    rw [← e, ← k]
    exact (supOrd_pullM_le hx ha hp w).trans (hb w)

lemma const (E : Geo) (x : Kalg) :
    OK E 0 (fun _ => algebraMap Kalg MarkVal x) 0 := by
  have h := pluck_ok .zero (algebraMap_mem_sections E true x)
  rw [AlgHom.commutes] at h
  exact h

public theorem result : OKAPI where
  rat hf := (ratio_herm hf).1
  herm hf := (ratio_herm hf).2
  ag := ag
  ok_zero := ok_zero
  ok_one := ok_one
  neg := neg
  add := add
  mul := mul
  pull := pull
  ok_const := const
  ok_pluck := pluck_ok
  ok_power := ok_power
  exists_budget := fun _ _ => budget _ _ _
  split_budget := split

end OAI.NumberTheory.BSD.Horiz.OKProof

namespace OAI.NumberTheory.BSD.Horiz.TorsProof
open Lit Filter FMat RankCircuits.EC

variable [PMarkAPI]

section
variable [MarkAPI] [SupOrdAPI] [DeckArithmeticAPI]

lemma bound_axis (E : Geo) (i : Axis) (w : World) {P n} (h : pmarkPeriod P ∣ n) :
    supOrd E (n • outer i.row) w (pmark E i.color i.row P n)
      ≤ (i.color.geo E).slack w ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_smul, pmark_zero, supOrd_one, pow_zero]
  have hP := isOfFinAddOrder_of_pmarkPeriod h hn
  have hv : DeckWidth (addOrderOf P) (n • outer i.row) :=
    .axis (addOrderOf_pos_iff.mpr hP).ne' ((dvd_mul_left _ 2).trans h) i
  have ht : addOrderOf P • Function.update (0 : Axis → Pt) i (-P) = 0 := by
    funext j
    by_cases hj : j = i <;> simp [hj, addOrderOf_nsmul_eq_zero]
  rw [pmark_axis E i hP h, supOrd_deck E hv ht, supOrd_pow (markZ_mem _ _ _)]
  exact pow_le_pow_left₀ (supOrd_nonneg ..) (supOrd_markZ ..) n

lemma bound_of_axis (E : Geo) (i : Axis) (w : World) {v P n}
    (hv : AGRow false i.color v) (h : pmarkPeriod P ∣ n) :
    supOrd E (n • outer v) w (pmark E i.color v P n) ≤ (i.color.geo E).slack w ^ n := by
  have ha : AGSubst false false (rowAt i v) := hv.rowAt rfl rfl
  have he : vecMul i.row (rowAt i v) = v := by
    rw [i.row_vecMul]
    ext
    simp
  have hi := i.agRow (t := false)
  have hb := supOrd_pullM_le (pmark_mem E hi h) ha (hi.pmark_width h).pullOK w
  rw [pullM_pmark _ _ _ hi.toRatRow ha.toRatBlock,
      pullW_smul, pullW_outer, he] at hb
  exact hb.trans (bound_axis E i w h)

lemma bound (E : Geo) (w : World) {c v P n} (hv : AGRow false c v)
    (h : pmarkPeriod P ∣ n) :
    supOrd E (n • outer v) w (pmark E c v P n) ≤ (c.geo E).slack w ^ n :=
  bound_of_axis E ⟨c,false,0⟩ w hv h

end

lemma pow_equiv (E : Geo) (c : Color) (v : MarkRow) {P r n}
    (h : pmarkPeriod P ∣ n) (hn : 0 < n) (hr : 0 ≤ r) :
    tors E c v P r =ᶠ[dlarge] power (pmark E c v P n) ↑(r / n : ℚ) := by
  have e := eventually_powerNat_natCast_mul (div_nonneg hr (Nat.cast_nonneg n)) n
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at e
  filter_upwards [e] with D he
  rw [tors, he, pmark_mul E c v h, power]

lemma origin (E : Geo) {c v} {r : ℚ} (hv : RatRow c v) (hr : 0 ≤ r) :
    tors E c v 0 r =ᶠ[dlarge] power (rowZ E c v) r := by
  filter_upwards [eventually_powerNat_dvd hr (show 0 < 2 by decide)] with D h
  exact pmark_origin E hv h

variable [MarkAPI] [SupOrdAPI] [DeckArithmeticAPI] [OKAPI]

lemma ok (E : Geo) {c v P} {r : ℚ} (hv : AGRow false c v)
    (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    OK E (r • outer v) (tors E c v P r) ((r : ℝ) • logSlack (c.geo E)) := by
  let n := pmarkPeriod P
  have hn : 0 < n := pmarkPeriod_pos hP
  have h : pmarkPeriod P ∣ n := dvd_refl _
  have hb (w) : supOrd E (n • outer v) w (pmark E c v P n) ≤
      Real.exp ((n • logSlack (c.geo E)) w) := by
    rw [Budget.nsmul_apply, nsmul_eq_mul, Real.exp_nat_mul, exp_logSlack]
    exact bound E w hv h
  have hk := (ok_power (hv.pmark_width h).toRawWidth (pmark_mem E hv h)
    (div_nonneg hr (Nat.cast_nonneg n)) hb).congr (pow_equiv E c v h hn hr).symm
  rwa [← Nat.cast_smul_eq_nsmul ℚ n (outer v), ← Nat.cast_smul_eq_nsmul ℝ n (logSlack _),
    smul_smul, smul_smul, Rat.cast_div, Rat.cast_natCast,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at hk

public theorem result : TorsAPI where
  supOrd_pmark_le := bound
  ok_tors := ok
  tors_power := pow_equiv
  tors_add E c v _ _ _ hP hr hs := by
    filter_upwards [eventually_powerNat_add hr hs,
      eventually_pmarkPeriod_dvd hP hr, eventually_pmarkPeriod_dvd hP hs] with D e h g
    rw [tors, e]
    exact pmark_add E c v h g
  tors_neg E _ _ _ _ hv hP hr := by
    filter_upwards [eventually_pmarkPeriod_dvd hP hr] with D h
    exact pmark_neg E hv h
  pullM_tors E P _ _ _ hv _ ha _ := pullM_pmark E P _ hv ha
  tors_origin := origin
  tors_axis_origin E i _ hr := origin E (i.agRow (t := false)).toRatRow hr
  tors_noBase E c v _ _ _ _ hP hQ ne hr hs := by
    filter_upwards [eventually_pmarkPeriod_dvd hP hr, eventually_pmarkPeriod_dvd hQ hs]
      with D h g
    exact pmark_noBase E c v h g ne

end OAI.NumberTheory.BSD.Horiz.TorsProof
