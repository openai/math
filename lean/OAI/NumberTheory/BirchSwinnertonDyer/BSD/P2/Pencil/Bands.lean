module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shift

/-!
## Coloring one point

For a reduced fiber, bound the cost of its indicator section
(one at one point, zero at the rest) and of powering the separation,
in the pencil itself.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section
namespace BSD.P2.Pencil

open Pole Real

variable {P : Pencil} {p : Pole}

private lemma det_fit {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I Qbar)
    (h : ∀ i j, p.Fits (M i j)) :
    ((Fintype.card I : ℝ) • p + log (Nat.factorial (Fintype.card I)) • H).Fits M.det := by
  rw [Matrix.det_apply']
  conv_lhs => rhs; lhs; rw [← Fintype.card_perm, ← Finset.card_univ]
  refine Fits.sum fun σ _ => ?_
  intro v
  have sg : v.abs (↑(σ.sign : ℤ)) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
  rw [map_mul,sg,one_mul,map_prod,smul_apply,exp_nat_mul]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => v.abs.nonneg (M (σ i) i))
    (fun i _ => h (σ i) i v)

private lemma solve {I : Type} [Fintype I] (M : Matrix I I Qbar) (b : I → Qbar)
    (ker : ∀ x, M.mulVec x = 0 → x = 0)
    (hp : p.IsFee) (h : ∀ i j, p.Fits (M i j)) (hb : ∀ i, p.Fits (b i)) :
    ∃ (x : I → Qbar) (q : Pole), M.mulVec x = b ∧ q.IsFee ∧ (∀ i, q.Fits (x i)) ∧
      q.width = Fintype.card I * p.width + log (Nat.factorial (Fintype.card I)) := by
  classical
  have ne : M.det ≠ 0 := by
    rw [Ne,← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨x,hx,e⟩; exact hx (ker x e)
  let cost := (Fintype.card I : ℝ) • p + log (Nat.factorial (Fintype.card I)) • H
  have fee : cost.IsFee := (hp.smul (Nat.cast_nonneg _)).add
    (.smul .arch (log_nonneg (by exact_mod_cast Nat.factorial_pos _)))
  refine ⟨M.det⁻¹ • M.cramer b, cost - growth M.det,
    by rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ ne],
    ⟨sub_nonneg.mpr ((det_fit M h).growth_le fee.nonneg),
      fee.pin.sub (isPin_growth _)⟩, fun i => ?_,by simp [cost]⟩
  rw [Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply,mul_comm,sub_eq_add_neg,← growth_inv]
  refine (det_fit _ ?_).mul (.self _)
  intro a c
  rw [Matrix.updateCol_apply]; split; exact hb _; exact h _ _

variable {z : Qbar} {x : P.Point} {B : ℕ}

/-- Indicates one fiber point. -/
structure Dye (P : Pencil) (B : ℕ) (x : P.Point) (G : P.USec) (p : Pole) : Prop where
  fee : p.IsFee
  tight : P.Tight G p
  pure : P.At B G
  here : P.uVal x G = 1
  there : ∀ y ∈ P.affineFiber (P.x0 x), y ≠ x → P.uVal y G = 0

/-- Residual cost term independent of fiber. -/
@[expose] def dyeFee (P : Pencil) : ℝ :=
  P.deg * P.lLoss + log (Nat.factorial P.deg) + P.deg

lemma dyeFee_nonneg : 0 ≤ P.dyeFee :=
  add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) P.lLoss_nonneg)
    (log_nonneg (by exact_mod_cast Nat.factorial_pos _))) (Nat.cast_nonneg _)

lemma exists_dye (h : P.IsFull) (hB : 0 < B) (b : ∀ g, P.start g ≤ B)
    (hz : P.Clean z) (hx : x ∈ P.affineFiber z) :
    ∃ G p, P.Dye B x G p ∧ p.width = P.deg * B * hgt z + P.dyeFee := by
  classical
  let := (P.finite_affineFiber z).fintype
  let row : P.Gen ≃ P.affineFiber z := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card (α := P.affineFiber z)]
    exact hz.symm)
  let m (i : P.Gen) : P.Mon := ⟨i,0,B-P.start i⟩
  have wt i : P.weight (m i) = B := by simpa [m,PencilData.weight] using Nat.add_sub_of_le (b i)
  let M : Matrix P.Gen P.Gen Qbar :=
    Matrix.of fun i j => P.uVal (row i).1 (P.uMon (m j))
  let lift (a : P.Gen → Qbar) := ∑ i, a i • P.uMon (m i)
  have at' a : P.At B (lift a) := Sec.pure_sum fun i _ => by
    simpa [wt] using! (P.pure_uMon (m i)).smul (a i)
  have val a i : P.uVal (row i).1 (lift a) = M.mulVec a i := by
    simp [lift,M,Matrix.mulVec,dotProduct,mul_comm]
  have ker a (ha : M.mulVec a = 0) : a = 0 := by
    have lo : P.LowX 1 (lift a) := .sum fun _ _ => .smul (.mon Nat.one_pos) _
    have eq : lift a = 0 := by
      refine lo.kernel h (at' a) hB hz (fun y hy => ?_)
      have : P.uVal y (lift a) = 0 := by
        simpa [ha] using val a (row.symm ⟨y,hy⟩)
      simpa using le_order_pow_of_zero this 1
    funext i
    have r := congrArg (fun s => s.uni (m i)) eq
    have me c : m c = m i ↔ c = i := ⟨fun h => congrArg PencilMon.gen h, by rintro rfl;rfl⟩
    simpa [lift,Finsupp.single_apply,me] using r
  have hp : (P.lFee + (B : ℝ) • (growth z)⁺).IsFee := P.mul_fee.add (.smul
    ⟨posPart_nonneg _,(isPin_growth _).sup .zero⟩ (Nat.cast_nonneg _))
  obtain ⟨a,q,eq,hq,ha,w⟩ := solve M (fun i => if (row i).1 = x then 1 else 0) ker hp
    (fun i j => by
      simpa [baseGrow,(row i).2.2] using! P.uMon_fits (row i).1 ⟨_,wt j⟩)
    (fun i => by split; exact Fits.one.mono hp.nonneg; exact Fits.zero _)
  refine ⟨lift a,q + (P.deg : ℝ) • H,
    ⟨hq.add (.smul .arch (Nat.cast_nonneg _)), ?_,at' a,?_,?_⟩,?_⟩
  · refine Tight.sum (fun i _ => (Tight.mon.smul (ha i)).mono (by simp)) ?_
    simp [PencilData.deg]
  · simpa [eq] using val a (row.symm ⟨x,hx⟩)
  · rw [hx.2]
    intro y hy ne
    simpa [eq,ne] using val a (row.symm ⟨y,hy⟩)
  · simp [w,dyeFee,hgt,lFee_width,PencilData.deg]; ring

variable (P)

/-- Has the zeros of `t`, repeated `j` times. -/
@[expose] def Through (s : P.USec) (j : ℕ) (t : P.USec) :=
  ∀ x, j • t.order () x ≤ s.order () x

lemma through_mul (s : P.USec) (t : P.USec) (i j : ℕ) (h : i ≤ j) :
    P.Through (s * t^j) i t := by
  intro x
  rw [Sec.order_mul,Sec.order_pow]
  exact le_add_left (nsmul_le_nsmul_left bot_le h)

private lemma powXY (j : ℕ) : P.uY^j = Sec.XY _ 0 (fun _ => j) := by
  induction j with
  | zero => rw [pow_zero];rfl
  | succ j ih =>
    rw [pow_succ,ih]
    exact (Sec.XY_add _ 0 0 (fun _ => j) (fun _ => 1)).symm

lemma tint_Y (F : Level) (j) : P.Tint F 0 (P.uY^j) := by
  rw [powXY]
  unfold Sec.XY
  rw [P.ofMon_unit]
  exact Tint.mon

def dropY (j : ℕ) : P.USec →ₗ[Qbar] P.USec where
  toFun := Sec.unshift 0 (fun _ => j)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

variable {P} {s : P.USec} {d : ℕ}

lemma at_dropY (hs : P.At d s) (j : ℕ) : P.At (d-j) (P.dropY j s) := by
  have h := hs.unshift 0 (fun _ => j)
  rw [zero_add] at h
  exact h

lemma dropY_mul (hs : P.At d s) {j} (h : P.Through s j P.uY) :
    P.dropY j s * P.uY^j = s := by
  rw [powXY]
  apply hs.unshift_mul_XY
  rintro ⟨⟩ x
  rw [← powXY,Sec.order_pow]
  exact h x

lemma tint_dropY (F : Level) (j) (m : P.Mon) : P.Tint F 0 (P.dropY j (P.uMon m)) := by
  classical
  by_cases h : ∃ n : P.Mon, n.shift 0 j = m
  · obtain ⟨n,rfl⟩ := h
    have e := Sec.ofMon_mul_XY (P := fun _ : Unit => P) (fun _ => n) 0 (fun _ => j)
    rw [P.ofMon_unit,P.ofMon_unit] at e
    change P.uMon n * _ = P.uMon (n.shift 0 j) at e
    rw [← e]
    change P.Tint F 0 (Sec.unshift _ _ _)
    rw [Sec.unshift_mul]
    exact Tint.mon
  have e : P.dropY j (P.uMon m) = 0 := by
    ext u
    change (Sec.unshift _ _ _).coeff u = _
    rw [Sec.coeff_unshift,uMon,Sec.coeff_ofMon,Finsupp.single_eq_of_ne]
    · simp
    · exact fun e => h ⟨_,congrFun e ()⟩
  rw [e]; exact Tint.zero

lemma bernFee_isFee (hp : p.IsFee) : (P.bernFee p).IsFee :=
  (((hp.add .arch).add P.mul_fee).smul (by norm_num)).add (.smul .arch (by norm_num))

lemma bernFee_width :
    (P.bernFee p).width = 2*(p.width+1+P.lLoss)+5 := by
  simp [bernFee,lFee_width]; ring

/-- The powered separation. Costs are for order `r`; uses `J`
copies of the fiber at infinity as input constraint. -/
lemma Dye.split {G} (dye : P.Dye B x G p) (hx : P.y0 x = 1) {F : Level}
    (hP : P.AtLevel F) (hG : G.AtLevel F)
    {r J d : ℕ} (hj : 2*r*B ≤ J) (hd : J ≤ d) :
    ∃ L : Bool → P.USec →ₗ[Qbar] P.USec,
      (∀ i, Tints (L i) d F ((r : ℝ) • P.bernFee p + (P.lFee+P.lFee+H))) ∧
      ∀ s, P.At d s →
        (∀ i, P.At d (L i s)) ∧
        (∀ i, P.Through (L i s) (J-2*r*B) P.uY) ∧
        (∀ y ∈ P.affineFiber (P.x0 x), y ≠ x → ↑r ≤ (L false s).order () y) ∧
        (↑r ≤ (L true s).order () x) ∧
        (P.Through s J P.uY → L false s + L true s = s) := by
  let f := P.bern r G (P.uY^B)
  let w : Bool → P.USec
    | false => f
    | true => P.uY^(2*r*B)-f
  let t := J-2*r*B
  have tf : P.Tint F ((r : ℝ) • P.bernFee p) f :=
    ⟨bern_tight dye.tight ((P.tint_Y F B).tight.mono dye.fee.nonneg) r,
      bern_level _ hP hG (P.tint_Y F B).level⟩
  have tw i : P.Tint F ((r : ℝ) • P.bernFee p + H) (w i) := by
    cases i
    · exact tf.mono (le_add_of_nonneg_right H_nonneg)
    · exact ((P.tint_Y _ _).mono (smul_nonneg (Nat.cast_nonneg _)
        (bernFee_isFee dye.fee).nonneg)).sub tf
  refine ⟨fun i => LinearMap.mulRight Qbar (P.uY^t) ∘ₗ LinearMap.mulRight Qbar (w i)
    ∘ₗ P.dropY J, fun i m => ?_, fun s hs => ?_⟩
  · exact (((tint_dropY ..).mul (tw i) hP).mul (P.tint_Y _ _) hP).mono (le_of_eq (by abel))
  simp only [LinearMap.comp_apply,LinearMap.mulRight_apply]
  refine ⟨fun i => ?_, fun _ => P.through_mul _ _ _ _ le_rfl, fun y hy ne => ?_, ?_, fun through => ?_⟩
  · have af := bern_at r dye.pure (P.at_Y_pow B)
    have aw : P.At (2*r*B) (w i) := by cases i; exact af; exact (P.at_Y_pow _).sub af
    have h := ((at_dropY hs J).times aw).times (P.at_Y_pow t)
    rwa [show d-J+2*r*B+t = d by unfold t;omega] at h
  · rw [Sec.order_mul,Sec.order_mul]
    exact le_add_right (le_add_left (bern_zero _ (dye.there _ hy ne) _))
  · rw [Sec.order_mul,Sec.order_mul]
    refine le_add_right (le_add_left ?_)
    simp only [w]
    rw [← neg_sub,Sec.order_neg,mul_comm _ B,pow_mul]
    exact bern_eq r (by simp [dye.here,hx])
  · rw [← add_mul,← mul_add]
    simp only [w]
    rw [add_sub_cancel,mul_assoc,← pow_add,Nat.add_sub_of_le hj]
    exact dropY_mul hs through

end BSD.P2.Pencil

end

/-!
## Whole-fiber projection, with rebate

Regroup the terms of the binomial expansion according to the number of
factors of the new fiber; each set of indices contributes only according
to the maximum of that set.
-/

public noncomputable section
namespace BSD.P2.Pencil

open Pole Real
variable {P : Pencil}

/-- One-step budget to expand x = (x-zy)+zy.
The `c`-component is charged only for terms taking x-zy. -/
structure Band (P : Pencil) (z : Qbar) (p c : Pole) : Prop where
  base : p.IsFee
  premium : c.IsFee
  step {q} {a b} : P.Tight a (q-c) → P.Tight b q →
    P.Tight (a * P.linearForm z + z • (b * P.uY)) (q+p)

variable {p c : Pole} {z : Qbar}

private lemma mul_X (v) (s : P.USec) : (s*P.uX).l1 v ≤ s.l1 v :=
  Sec.l1_shift v s 1 0
private lemma mul_Y (v) (s : P.USec) : (s*P.uY).l1 v ≤ s.l1 v :=
  Sec.l1_shift v s 0 1

lemma band_zero (P : Pencil) : P.Band 0 0 0 := by
  refine ⟨.zero,.zero, fun {q a b} ha _ => ?_⟩
  simp [linearForm]
  intro v
  exact (mul_X v a).trans (by simpa using ha v)

lemma band_regular (P : Pencil) (z) {δ : ℝ} (h : 0 < δ) (h1 : δ ≤ 1) :
    P.Band z ((growth z)⁺ + log (1+δ) • H) (log (2/δ) • H) := by
  have hp : (growth z)⁺.IsFee := ⟨posPart_nonneg _,(isPin_growth _).sup .zero⟩
  refine ⟨hp.add (.smul .arch (log_nonneg (by linarith))),
    .smul .arch (log_nonneg ((le_div_iff₀ h).mpr (by linarith))),
    fun {q a b} ha hb v => ?_⟩
  let p := (growth z)⁺
  let c := log (2/δ) • H
  have hA : (a * P.uX).l1 v ≤ exp ((p+(q-c)) (.inl v)) :=
    (mul_X v _).trans (ha.mono (le_add_of_nonneg_left hp.nonneg) v)
  have hy {u} {r} (hu : P.Tight u r) : P.Tight (z • (u*P.uY)) (p+r) :=
    Tight.smul (fun w => (mul_Y w _).trans (hu w)) (fits_posPart_growth z)
  have hB : (-(z • (a * P.uY))).l1 v ≤ exp ((p+(q-c)) (.inl v)) := by
    rw [Sec.l1_neg]; exact hy ha v
  rw [linearForm,mul_sub,mul_smul_comm,sub_eq_add_neg]
  rw [← add_assoc,add_comm q p]
  by_cases hv : v.IsArch
  · refine (Sec.l1_add_le ..).trans ((add_le_add
      ((Sec.l1_add_le ..).trans (add_le_add hA hB)) (hy hb v)).trans (le_of_eq ?_))
    rw [← add_sub_assoc,Pole.sub_apply,add_apply (p+q),exp_add, exp_sub]
    simp only [c,Pole.smul_apply,H_inl,_root_.ite_eq_left hv,mul_one,exp_log (show 0 < 2/δ by positivity),
      exp_log (show 0 < 1+δ by positivity)]
    rw [div_div_eq_mul_div]
    ring
  · have hn := AbsPlace.nonarch hv
    rw [add_apply (p+q),Pole.smul_apply,H_inl,_root_.ite_eq_right hv,mul_zero,add_zero]
    refine (Sec.l1_nonarch v hn _ _).trans (max_le ((Sec.l1_nonarch v hn _ _).trans
      ((max_le hA hB).trans (le_of_eq ?_))) (hy hb v))
    rw [← add_sub_assoc,Pole.sub_apply]; simp [c,H_inl,hv]

namespace Through
variable {i j : ℕ} {s t r : P.USec}

lemma mono (h : P.Through s j r) (le : i ≤ j) : P.Through s i r :=
  fun x => (nsmul_le_nsmul_left bot_le le).trans (h x)

lemma zero : P.Through 0 j r := by intro; simp

lemma add (hs : P.Through s j r) (ht : P.Through t j r) : P.Through (s+t) j r :=
  fun x => (le_min (hs x) (ht x)).trans (Sec.min_order_le_order_add ..)

lemma smul (h : P.Through s j r) (a : Qbar) : P.Through (a • s) j r :=
  fun x => (h x).trans (Sec.le_order_smul ..)

lemma mul_right (h : P.Through s j r) (t : P.USec) : P.Through (s*t) j r := by
  intro;rw [Sec.order_mul];exact le_add_right (h _)

lemma step (h : P.Through s (j-1) r) : P.Through (s*r) j r := by
  intro;rw [Sec.order_mul]
  exact (nsmul_le_nsmul_left bot_le (show j ≤ j-1+1 by omega)).trans
    (by rw [succ_nsmul];exact add_le_add_left (h _) _)

lemma sum {I : Type*} {v : Finset I} {f : I → P.USec}
    (h : ∀ a ∈ v, P.Through (f a) j r) : P.Through (∑ a ∈ v, f a) j r :=
  Finset.sum_induction f (fun s => P.Through s j r) (fun _ _ => add) zero h

end Through

namespace Band
variable {F : Level} {I : Type} [Fintype I]

private lemma timesY (g : P.Gen) (x y j : ℕ) :
    P.uMon ⟨g,x,y⟩ * P.uY^j = P.uMon ⟨g,x,y+j⟩ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← mul_assoc,ih]
    exact (Sec.ofMon_shift _ 0 1).symm

private lemma chunk (h : P.Band z p c) (hp : P.AtLevel F) (hz : z ∈ F.toIntermediateField)
    (g : P.Gen) (x y : ℕ)
    (u w : I → ℕ) (q : I → ℝ)
    (cover : ∀ j ≤ x, ∃ i, u i ≤ j ∧ w i ≤ x + y - j ∧ (j : ℝ) ≤ q i) :
    ∃ t : I → P.USec,
      (∑ i, t i) = P.uMon ⟨g,x,y⟩ ∧
      ∀ i, P.Tint F ((x : ℝ) • p + q i • c) (t i) ∧
        P.At (P.start g + y + x) (t i) ∧
        P.Through (t i) (u i) (P.linearForm z) ∧
        P.Through (t i) (w i) P.uY := by
  induction x generalizing u w q with
  | zero =>
    classical
    obtain ⟨i,hu,hw,hq⟩ := cover 0 le_rfl
    refine ⟨fun i' => if i' = i then P.uMon ⟨g,0,y⟩ else 0, by simp, fun i' => ?_⟩
    dsimp only
    split
    · subst i'
      simp at hu hw hq
      refine ⟨Tint.mon.mono (by simpa using smul_nonneg hq h.premium.nonneg), ?_,
        fun _ => by simp [hu], ?_⟩
      · simpa [PencilData.weight] using! P.pure_uMon ⟨g,0,y⟩
      · simpa [timesY] using! P.through_mul (P.uMon ⟨g,0,0⟩) P.uY (w i) y hw
    · exact ⟨Tint.zero,Sec.pure_zero _ _,.zero,.zero⟩
  | succ x ih =>
    obtain ⟨a,ea,A⟩ := ih (fun i => u i - 1) w (fun i => q i - 1) (by
      intro j hj
      obtain ⟨i,r,s,t⟩ := cover (j+1) (by omega)
      rw [Nat.cast_add,Nat.cast_one] at t
      exact ⟨i,by omega,by omega,by linarith⟩)
    obtain ⟨b,eb,B⟩ := ih u (fun i => w i - 1) q (by
      intro j hj
      obtain ⟨i,r,s,t⟩ := cover j (by omega)
      exact ⟨i,r,by omega,t⟩)
    refine ⟨fun i => a i * P.linearForm z + z • (b i * P.uY), ?_, fun i => ?_⟩
    · dsimp only
      rw [Finset.sum_add_distrib, ← Finset.smul_sum,← Finset.sum_mul,← Finset.sum_mul,
        ea,eb,linearForm,mul_sub,mul_smul_comm,sub_add_cancel]
      exact (Sec.ofMon_shift _ 1 0).symm
    · obtain ⟨ta,da,ua,wa⟩ := A i
      obtain ⟨tb,db,ub,wb⟩ := B i
      refine ⟨⟨?_,?_⟩,(da.times (P.pure_linearForm z)).add ((db.times P.pure_uY).smul _),
        ua.step.add ((ub.mul_right _).smul _), (wa.mul_right _).add (wb.step.smul _)⟩
      · rw [Nat.cast_succ,add_smul,one_smul,add_right_comm]
        apply h.step _ tb.tight
        simpa [sub_smul,add_sub_assoc] using ta.tight
      · exact (ta.level.mul (fun _ => hp) (.sub .ofMon (.smul .ofMon hz))).add
          ((tb.level.mul (fun _ => hp) .ofMon).smul hz)

/-- Regroup the expansion on inputs already divisible by `y^J`.
`u i,w i` are the numbers of factors of the new fiber and fiber at
infinity respectively required in bucket `i`; `q i` upper-bounds the
number of factors of the new fiber attached. -/
lemma bins (h : P.Band z p c) (hp : P.AtLevel F) (hz : z ∈ F.toIntermediateField)
    {B : ℕ} (hb : ∀ g, P.start g ≤ B) {J d : ℕ} (hj : J ≤ d)
    (u w : I → ℕ) (q : I → ℝ)
    (cover : ∀ j ≤ d, ∃ i, u i ≤ j ∧ w i ≤ d-B-j ∧ (j : ℝ) ≤ q i) :
    ∃ L : I → P.USec →ₗ[Qbar] P.USec,
      (∀ i, Tints (L i) d F (((d : ℝ) - J) • p + q i • c)) ∧
      ∀ s, P.At d s →
        (∀ i, P.At d (L i s) ∧ P.Through (L i s) (u i) (P.linearForm z) ∧
          P.Through (L i s) (w i) P.uY) ∧
        (P.Through s J P.uY → (∑ i, L i s) = s) := by
  let N := d - J
  have pick (m : P.HMon N) : ∃ t : I → P.USec,
      (∑ i, t i) = P.uMon m.1 * P.uY^J ∧
      ∀ i, P.Tint F (((d : ℝ)-J) • p + q i • c) (t i) ∧
        P.At d (t i) ∧ P.Through (t i) (u i) (P.linearForm z) ∧ P.Through (t i) (w i) P.uY := by
    rcases m with ⟨⟨g,x,y⟩,e⟩
    change P.start g + x + y = d-J at e
    have hx : (x : ℝ) ≤ d - J := by exact_mod_cast (show x ≤ d-J by omega)
    obtain ⟨t,et,ht⟩ := h.chunk hp hz g x (y+J) u w q (by
      intro j hj
      obtain ⟨i,r,s,h⟩ := cover j (by omega)
      exact ⟨i,r, by have := hb g; omega,h⟩)
    rw [show P.start g + (y+J) + x = d by omega] at ht
    exact ⟨t,et.trans (timesY g x y J).symm, fun i =>
      ⟨(ht i).1.mono (add_le_add_left (smul_le_smul_of_nonneg_right hx h.base.nonneg) _),
        (ht i).2⟩⟩
  choose t et ht using pick
  classical
  let L (i : I) : P.USec →ₗ[Qbar] P.USec := ∑ m : P.HMon N,
    (Finsupp.lapply m.1 ∘ₗ P.uEquiv.toLinearMap).smulRight (t m i)
  have eq i s : L i s = ∑ m : P.HMon N, s.uni m.1 • (t m i) := by
    rw [show L i = _ from rfl,LinearMap.sum_apply]; rfl
  refine ⟨fun i => L i ∘ₗ P.dropY J, fun i m => ?_, fun s hs => ⟨fun i => ?_, fun th => ?_⟩⟩
  · have hL : Tints (L i) N F (((d : ℝ)-J) • p + q i • c) := by
      intro k
      rw [eq,Sec.uni_uMon]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · simpa using (ht k i).1
      · intro m _ ne
        rw [Finsupp.single_eq_of_ne (mt Subtype.ext ne),zero_smul]
    have hm : P.At d (P.uMon m.1) := by simpa [m.2] using! P.pure_uMon m.1
    exact (hL.run (at_dropY hm J) (tint_dropY ..)).mono (by rw [add_zero])
  · rw [LinearMap.comp_apply,eq]
    exact ⟨Sec.pure_sum (fun m _ => (ht m i).2.1.smul _),
      Through.sum (fun m _ => (ht m i).2.2.1.smul _),
      Through.sum (fun m _ => (ht m i).2.2.2.smul _)⟩
  · simp_rw [LinearMap.comp_apply,eq]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum,et,← smul_mul_assoc]
    rw [← Finset.sum_mul,(at_dropY hs J).sum,dropY_mul hs th]

end Band
end BSD.P2.Pencil

end
end OAI.NumberTheory.BirchSwinnertonDyer
