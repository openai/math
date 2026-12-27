module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Merge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Caps

@[expose] public section
noncomputable section

/-!
Width descent via radix carries, using arbitrarily many independent replicas.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField

variable {F K A B L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
  {b : Basis K} {g : K →ₐ[ℚ] F} {r : Request}

namespace Carry

/-- Prefix radix accumulators, big-endian. -/
def acc (d : ℕ) {k : ℕ} (x : Fin k → 𝓞 K) : ℕ → 𝓞 K
  | 0 => 0
  | i+1 => d • acc d x i + if h : i < k then x ⟨i,h⟩ else 0

def quo (b : Basis K) (d : ℕ) (z : 𝓞 K) :=
  b.equivFun.symm (fun j => b.repr z j / d)

def digit (b : Basis K) (d : ℕ) {k : ℕ} (x : Fin k → 𝓞 K) (i : ℕ) :=
  (quo b d)^[k-i] (acc d x k) - acc d x i

variable {d N n k : ℕ} {x : Fin k → 𝓞 K}

@[simp] lemma digit_last : digit b d x k = 0 := by simp [digit]

lemma repr_quo (z) (j) :
    b.repr (quo b d z) j = b.repr z j / d := by
  change b.equivFun _ _ = _
  rw [quo,b.equivFun.apply_symm_apply]

lemma repr_digit (hd : 0 < d) {i} (h : i < k) (j) :
    b.repr (digit b d x i) j =
      (b.repr (digit b d x (i+1)) j + b.repr (x ⟨i,h⟩) j) / d := by
  have eq : (quo b d)^[k-(i+1)] (acc d x k) =
      digit b d x (i+1) + x ⟨i,h⟩ + d • acc d x i := by
    rw [digit,acc,_root_.dite_eq_left h]
    abel
  rw [digit, show k-i = k-(i+1)+1 by omega, Function.iterate_succ_apply', eq]
  simp only [map_sub,Finsupp.sub_apply,repr_quo,map_add,Finsupp.add_apply,
    map_nsmul,Finsupp.smul_apply]
  rw [nsmul_eq_mul,Int.add_mul_ediv_left _ _ (by positivity), add_sub_cancel_right]

lemma cube_digit (hd : 0 < d) (hn : 0 < n) (hN : N+n ≤ d*n)
    (hx : ∀ i, InCube b N (x i)) {i} (hi : i ≤ k) :
    InCube b n (digit b d x i) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [digit_last]; exact InCube.zero _ _ hn
  | of_succ i hi ih =>
    intro j
    rw [repr_digit hd hi]
    constructor
    · exact Int.ediv_nonneg (add_nonneg (ih j).1 (hx _ _).1) (by omega)
    · apply (Int.ediv_lt_iff_lt_mul (by positivity)).2
      have hz : (N:ℤ) + n ≤ (d:ℤ)*n := by exact_mod_cast hN
      linarith [(ih j).2, (hx ⟨i,hi⟩ j).2]

lemma cube_acc (hn : 0 < n) (hN : N+n ≤ d*n)
    (hx : ∀ i, InCube b N (x i)) :
    InCube b (d^k*n) (acc d x k) := by
  intro j
  have aux (i : ℕ) (hi : i ≤ k) : b.repr (acc d x i) j ∈
      Set.Icc 0 ((d : ℤ)^i*n-n) := by
    induction i with
    | zero => simp [acc]
    | succ i ih =>
      obtain ⟨lo,up⟩ := ih (by omega)
      rw [acc,_root_.dite_eq_left (show i < k from hi),map_add,map_nsmul,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg (by omega) lo) (hx _ _).1, ?_⟩
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left up (by omega)) (hx _ _).2.le)
      have hz : (N:ℤ)+n ≤ (d:ℤ)*n := by exact_mod_cast hN
      rw [pow_succ]
      linarith
  obtain ⟨lo,up⟩ := aux _ le_rfl
  refine ⟨lo,up.trans_lt ?_⟩
  push_cast
  omega

lemma separate {y : Fin k → 𝓞 K}
    (eq : acc d x k = acc d y k)
    (he : ∀ i, i < k → digit b d x i = digit b d y i) :
    x = y := by
  have h (i) (hi : i ≤ k) : acc d x i = acc d y i := by
    rcases hi.eq_or_lt with rfl|hi
    · exact eq
    · simpa only [digit,eq,sub_right_inj] using he i hi
  funext i
  simpa only [acc,_root_.dite_eq_left i.isLt,h _ i.isLt.le,add_right_inj] using h _ i.isLt

lemma tag_acc {X : Stock F A} {e I m} {x : A → Fin k → 𝓞 K}
    (hx : ∀ j, X.Tagged e g I m (fun a => x a j)) (i) :
    X.Tagged e g I m (fun a => acc d (x a) i) := by
  induction i with
  | zero => exact .const _
  | succ i ih =>
    simp only [acc,nsmul_eq_mul]
    by_cases hi : i < k
    · simp only [_root_.dite_eq_left hi]
      exact (ih.smul d).add (hx ⟨i,hi⟩)
    · simp only [_root_.dite_eq_right hi,add_zero]
      exact ih.smul d

local notation "Vec" => Fin k → L → 𝓞 K

def total (d : ℕ) (a : Vec) := fun i => acc d (fun j => a j i) k
def carries (b : Basis K) (d : ℕ) (a : Vec) (p : Fin k × L) :=
  digit b d (fun j => a j p.2) p.1.val

lemma separate' : Function.Injective (fun a : Vec => (carries b d a,total d a)) := by
  intro a a' h
  obtain ⟨hc,ht⟩ := Prod.mk.inj h
  funext j i
  have eq : (fun j => a j i) = (fun j => a' j i) :=
    separate (b := b) (congrFun ht i) (fun j hj => congrFun hc (⟨j,hj⟩,i))
  exact congrFun eq j

variable {X : Stock F (Fin k → L → 𝓞 K)}
variable (hd : 0 < d) (hn : 0 < n) (hN : r.side+n ≤ d*n)
variable (h : ∀ j, Shows b g r X (fun a => a j))

include h

lemma free (v) (hv : v ∈ r.sector.dirs) : X.entropy v = 0 :=
  X.free_tuple id v (fun j => (h j).free v hv)

include hn hN

lemma shows_total : Shows b g (r.resize (d^k*n)) X (total d) where
  free v hv := X.free_mapped (free h v hv) _
  cube a ha i := cube_acc hn hN (fun j => (h j).cube a ha i)
  tag i := tag_acc (fun j => (h j).tag i) k

include hd

lemma shows_carries
    (recall : (X.map (total d)).Also r.sector.axis.val) :
    Shows b g (r.resize n) X (carries b d) where
  free v hv := X.free_mapped (free h v hv) _
  cube a ha p := cube_digit hd hn hN (fun j => (h j).cube a ha _) p.1.isLt.le
  tag p := (tagged_revealed recall (fun z => (quo b d)^[k-p.1.val] (z p.2))).sub
    (tag_acc (fun j => (h j).tag p.2) p.1.val)

end Carry

namespace Possible

private lemma split_width {d n k : ℕ} {q}
    (hd : 0 < d) (hn : 0 < n) (hN : r.side+n ≤ d*n) (hk : 0 < k)
    (hq : Possible b g r q) {ε : ℝ} (hε : 0 < ε) :
    ∃ p s, Possible b g (r.resize n) p ∧ Possible b g (r.resize (d^k*n)) s ∧
      k * p.E + s.E = k * q.E ∧ k * p.h + s.h ≤ k * q.h + ε := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨Y,hY,rfl⟩ := hq
  let e := r.sector.axis
  let U := Stock.pi (fun _ : Fin k => Y.stock)
  let V := U.promote e
  have hv (j) : Shows b g r V (fun a => a j) :=
    (hY.shows.via (Stock.continues_pi (fun _ => Y.stock) j e)).continues (U.continues_promote e)
  obtain ⟨s,Z,hs,_,c,recall,_,he,hh⟩ :=
    (Carry.shows_total hn hN hv).reveal (U.ready_promote e) (mul_pos (size_pos Y.Lane) hε)
  obtain ⟨p,hp,hE,hH⟩ :=
    (Carry.shows_carries hd hn hN (fun j => (hv j).continues c) recall).possible
  rw [size_prod,size_card (L := Fin k),Fintype.card_fin] at hE hH
  have hE := hE.trans (entropy_with_free Z _
    (Stock.entropy_zero_of_also _ recall) Carry.separate'.injOn)
  refine ⟨p,s,hp,hs,mul_left_cancel₀ (size_pos Y.Lane).ne' ?_,
    (mul_le_mul_iff_right₀ (size_pos Y.Lane)).mp ?_⟩
  · rw [mul_add, mul_left_comm _ (k : ℝ), ← mul_assoc, hE]
    refine he.trans ?_
    change V.entropy e.val = _
    rw [mul_left_comm (size _) (k : ℝ),size_mul_E]
    simp [V,U,e,Stock.entropy_promote,Stock.entropy_pi]
  · rw [mul_add, mul_left_comm _ (k : ℝ), ← mul_assoc]
    refine (add_le_add hH le_rfl).trans (hh.trans ?_)
    rw [mul_add, mul_left_comm (size _) (k : ℝ),size_mul_h]
    refine add_le_add ((U.height_promote e).trans ((Stock.height_pi _).trans ?_)) le_rfl
    simp

local notation "D" => (Module.finrank ℚ K : ℝ)

/-- Width descent assuming the harvest inequality. -/
lemma descend
    (pos : ∀ r q, Possible b g r q → 0 ≤ r.X D q)
    {q} (h : Possible b g r q) {d n : ℕ} (hd : 2 ≤ d)
    (hr : 0 < r.side) (hn : r.side ≤ (d-1)*n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p, Possible b g (r.resize n) p ∧
      (r.resize n).X D p ≤ r.X D q + ε ∧
      q.E ≤ p.E + r.sector.share * (D * Real.log d) + ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (r.sector.share * (D * Real.log n) / ε))
  rw [max_lt_iff, div_lt_iff₀ hε] at hk
  have npos := Nat.pos_of_mul_pos_left (hr.trans_le hn)
  have dpos : 0 < d := by omega
  have bound : r.side+n ≤ d*n := by
    calc
      _ ≤ (d-1)*n+n := by gcongr
      _ = _ := by rw [← add_one_mul, Nat.sub_add_cancel (show 1 ≤ d from dpos)]
  obtain ⟨p,s,hp,hs,hE,hH⟩ :=
    split_width dpos npos bound (Nat.cast_pos.mp hk.1) h (mul_pos hk.1 hε)
  refine ⟨p,hp,(mul_le_mul_iff_right₀ hk.1).mp ?_,(mul_le_mul_iff_right₀ hk.1).mp ?_⟩
  · have x := pos _ _ hs
    change 0 ≤ r.X D s at x
    change _ * r.X D p ≤ _
    unfold Request.X at x ⊢
    linear_combination hH - (r.stamp.mass / D) * hE + x
  · have le := hs.E_le (show 0 < d^k*n from by positivity)
    change s.E ≤ r.sector.share * (D * Real.log (d^k*n : ℕ)) at le
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at le
    linear_combination le - hE + hk.2.le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Possible
