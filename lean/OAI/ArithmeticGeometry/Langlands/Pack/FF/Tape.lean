module

public import OAI.ArithmeticGeometry.Langlands.Pack.FF.Atlas
import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Panel

/-!
# Tape realization

Turn independent polynomial slots into layered digit shifts.
Each row may be queried with its own sensor panel.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.FF
open Polynomial Real Sim

@[expose] public section

variable {k E K : Type} [Field k] [Field E] [Algebra (RatFunc k) E]
    [NormedField K]

/-- Prime values available for finite simulation. -/
def Paired (k : Type) [Field k] [Algebra k E]
    (b : PhaseBase K) (s : Seq K) (y : Nat.Primes → E) : Prop :=
  ∃ R, Simulates b k R ∧ ∀ p, R (s p 1) (y p)

/-- A cost radius for watching a set of primes. -/
def Atlas.Spot (a : Atlas k E) (y : Nat.Primes → E) (Y : Finset Nat.Primes)
    (M : ℝ) : Prop :=
  1 ≤ M ∧ (∀ p ∈ Y, (a.H (y p) : ℝ) ≤ M) ∧
    ∃ e, (tariff k).cost e ≤ M ∧ ∀ p ∈ Y, ∀ i, a.tag (y p) i ≤ e

/-- Overhead constant for realization. -/
def Atlas.fee (a : Atlas k E) := 50000*a.dim*(a.overhead+a.dim+2)

theorem Atlas.fee_lower (a : Atlas k E) : 50000*a.dim ≤ a.fee :=
  le_mul_of_one_le_right (by linarith [a.dim_lower])
    (by linarith [a.dim_lower,a.overhead_lower])

variable {L : Type}

/-- Tape with d slots in each row and b copies per slot. -/
structure Tape (K : Type) (d : L → ℕ) where
  r : ℕ
  [prime : Fact r.Prime]
  copies : ℕ
  shift : ((l : L) → Fin (d l * copies) → Fin r) → K

attribute [instance] Tape.prime

variable [Fintype L]

abbrev Slots (d : L → ℕ) := (l : L) × Fin (d l)

def width (d : L → ℕ) := Fintype.card (Slots d)

theorem width_eq (d : L → ℕ) : width d = ∑ l, d l := by
  simp [width, Slots]

namespace Tape

variable {d : L → ℕ} (t : Tape K d)

abbrev Digit (l : L) := Fin (d l * t.copies)
abbrev Row (l : L) := t.Digit l → Fin t.r
abbrev Word := (l : L) → t.Row l

def g : ℝ := log t.r
def unit : ℝ := t.copies * t.g
def tol : ℝ := exp (-18*t.g)

omit [Fintype L] [NormedField K] in
theorem g_pos : 0 < t.g := log_pos (by exact_mod_cast t.prime.out.one_lt)

structure Valid (G : ℝ) : Prop where
  copies : 0 < t.copies
  big : G ≤ t.g
  cap : (width d : ℝ) * t.copies ≤ t.g
  shift : ∀ w, ‖t.shift w‖ ≤ exp (-t.g)
  zero : t.shift 0 = 0
  linear : ∃ c : (l : L) → t.Digit l → K,
    (∀ l i, ‖c l i‖ ≤ exp (-8*t.g)) ∧
    ∀ w : t.Word, t.shift w = ∑ l, ∑ i, c l i * (w l i).val

theorem Valid.g_le {t : Tape K d} {G : ℝ} (h : t.Valid G) : t.g ≤ t.unit :=
  le_mul_of_one_le_left t.g_pos.le (by exact_mod_cast h.copies)

/-- Query criterion in terms of a single coordinate. -/
def sensors (b : PhaseBase K) (s : Seq K) (x : Nat.Primes → RatFunc k)
    (Y : Finset Nat.Primes) (P : Slots d → k[X]) (depth : ℝ) : Prop :=
  ∀ (l : L) (D : Submodule k (RatFunc k)) (st : Nat.Primes → Prop),
    let clean p n := ∀ j, x p * poly (P ⟨n,j⟩) ∈ D
    (∀ p, st p → ∀ c, x p * poly (blend (fun j ↦ P ⟨l,j⟩) c) ∈ D → ∀ j, c j = 0) →
    ∃ θ : t.Digit l → K,
      (∀ i, ‖θ i‖ ≤ exp (depth/2)) ∧
      (∀ p ∈ Y, ∀ w v : t.Word, (∀ n, w n ≠ v n → clean p n) → ∀ i,
        dist (b (θ i * (s p 1 * (t.shift w - t.shift v)))) 0 ≤ t.tol) ∧
      ∀ p ∈ Y, st p → ∃ e : Equiv.Perm (t.Row l), e 0 = 0 ∧
        ∀ w v : t.Word, (∀ n ≠ l, w n ≠ v n → clean p n) → ∀ i,
          dist (b (θ i * (s p 1 * (t.shift w - t.shift v))))
            (cell (e (w l) i) - cell (e (v l) i)) ≤ t.tol

end Tape

end

variable {k E K L : Type} [Field k] [Field E] [NormedField K]
    [Algebra (RatFunc k) E] {a : Atlas k E} {d : L → ℕ}

namespace Fold

variable (u : Device K (a.ι × Slots d))

abbrev Digit (l : L) := Fin (d l * Fintype.card u.Copy)

def layout (l : L) : Digit u l ≃ Fin (d l) × u.Copy :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def key (a : Atlas k E) (d : L → ℕ) (l : L) (i : Fin (d l)) :=
  a.first (I := Slots d) ⟨l,i⟩

open Classical in
def encode (w : (l : L) → Digit u l → Fin u.radix) : u.Word :=
  fun ((i,⟨l,j⟩),c) ↦ if i = a.base then w l ((layout u l).symm (j,c)) else 0

omit [NormedField K] in
theorem proj (w) (l : L) : encode u w ∘ Device.slot (key a d l) (layout u l) = w l := by
  funext j
  simp [Device.slot,key,Atlas.first,encode]
  exact congrArg _ ((layout u l).symm_apply_apply j)

omit [NormedField K] in
theorem diff (w v) (i) (l) (j) (c)
    (h : encode u w ((i,⟨l,j⟩),c) ≠ encode u v ((i,⟨l,j⟩),c)) :
    i = a.base ∧ w l ≠ v l := by
  by_cases e : i = a.base
  · exact ⟨e,fun eq ↦ h (by simp [encode,eq])⟩
  · simp [encode,e] at h

variable [Fintype L]

def tape : Tape K d where
  r := u.radix
  copies := Fintype.card u.Copy
  shift w := u.shift (encode u w)

variable {u} {η G : ℝ}

theorem valid (v : u.Valid η G) : (tape u).Valid G := by
  constructor
  · exact Fintype.card_pos
  · exact v.big
  · apply le_trans _ v.cap
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [Fintype.card_prod,Nat.cast_mul]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) a.dim_lower
  · intro w
    exact (v.shifts _).trans (exp_le_exp.mpr (show _ ≤ -u.g by linarith [u.g_pos]))
  · change u.shift (encode u 0) = 0
    unfold Device.shift
    apply Finset.sum_eq_zero
    rintro ⟨⟨i,l,j⟩,c⟩ _
    simp [encode]
  let column l (m : Digit u l) := u.coef (key a d l (layout u l m).1, (layout u l m).2)
  refine ⟨column,fun _ _ ↦ (v.coef _).trans
    (exp_le_exp.mpr (show _ ≤ -8*u.g by linarith [u.g_pos])),?_⟩
  change ∀ w : (l : L) → Digit u l → Fin u.radix,
    u.shift (encode u w) = ∑ l, ∑ i, column l i * (w l i).val
  intro w
  rw [Device.shift,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_eq_single a.base]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    rw [← Fintype.sum_prod_type']
    symm
    apply Fintype.sum_equiv (layout u l)
    intro i
    simp [column,key,Atlas.first,encode,mul_comm]
  · intro i _ ne
    apply Finset.sum_eq_zero
    rintro ⟨l,j⟩ _
    simp [encode,ne]
  · simp

theorem sensors [Algebra k E] [IsScalarTower k (RatFunc k) E]
    {b : PhaseBase K} {s : Seq K} {y : Nat.Primes → E} {Y : Finset Nat.Primes}
    {P : Slots d → k[X]} {budget depth : ℝ}
    (v : u.Valid η G)
    (watches : u.Watches b k (fun p : Y ↦ s p 1)
      (effects (a.slots P) (fun p ↦ y p.val)) budget)
    (le : budget ≤ depth/2) (i : a.ι) :
    (tape u).sensors b s (fun p ↦ a.coord i (y p)) Y P depth := by
  intro l D st clean h
  let V := D.comap ((a.coord i).restrictScalars k)
  have free (p : Y) (ps : st p) : Device.FreeMod V
      (fun j ↦ y p * a.slots P (key a d l j)) := by
    intro c mem
    apply funext (h _ ps c ?_)
    rw [← a.coord_effects]
    exact mem
  have inj : Function.Injective (key a d l) := by
    intro i j e
    simpa [key,Atlas.first] using e
  obtain ⟨θ,cost,kill,read⟩ := watches.panel v V (key a d l) inj (layout u l)
    {p : Y | st p} free
  have inc (p n) (hp : clean p n) (j) : y p * a.slots P (a.base,⟨n,j⟩) ∈ V := by
    change a.coord i (y p * a.slot _ a.base) ∈ D
    rw [a.coord_effect]
    exact hp j
  refine ⟨θ,fun j ↦ (cost j).trans (exp_le_exp.mpr le),?_,?_⟩
  · intro p mp w w' hw
    apply kill ⟨p,mp⟩ (encode u w) (encode u w')
    rintro ⟨⟨i,n,j⟩,c⟩ ne
    obtain ⟨rfl,ne'⟩ := diff u w w' i n j c ne
    exact inc _ _ (hw n ne') j
  intro p mp ps
  obtain ⟨e,e0,t⟩ := read ⟨p,mp⟩ ps
  refine ⟨e,e0,fun w w' hw ↦ ?_⟩
  specialize t (encode u w) (encode u w')
  erw [proj,proj] at t
  apply t
  rintro ⟨⟨i,n,j⟩,c⟩ ne off
  obtain ⟨rfl,ne'⟩ := diff u w w' i n j c ne
  exact inc _ _ (hw n (by rintro rfl; exact off ⟨j,rfl⟩) ne') j

end Fold

theorem budget (a : Atlas k E) {x : ℝ} (hx : 1 ≤ x) :
    4000 * (a.dim*((a.dim+2)*x + a.overhead)+1) ≤ a.fee * x := by
  have h : a.dim ≤ a.dim*((a.dim+2)*x + a.overhead) :=
    le_mul_of_one_le_right a.dim_pos.le (by
      nlinarith [a.dim_lower,a.overhead_lower])
  have t := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by linarith [a.overhead_lower] : 0 ≤ a.overhead) hx) a.dim_pos.le
  unfold Atlas.fee
  linarith only [a.dim_lower,h,t]

omit [Algebra (RatFunc k) E] in
theorem plus_empty {I : Type} [Algebra k E] {w : I → E}
    (h : LinearIndependent k w) (x : E) :
    LinearIndependent k (plus w (fun i : Empty ↦ i.elim) x) := by
  let e : I ⊕ Empty → I := Sum.elim id (fun i ↦ i.elim)
  have inj : Function.Injective e := by
    rintro (i|⟨⟩) (j|⟨⟩)
    · exact congrArg _
    all_goals contradiction
  have eq : plus w (fun i : Empty ↦ i.elim) x = w ∘ e := by
    funext i
    rcases i with _|i
    · rfl
    · exact i.elim
  rw [eq]
  exact h.comp e inj

variable [Fintype L] [Algebra k E] [IsScalarTower k (RatFunc k) E]

/-- Realize polynomial tape. -/
public theorem Paired.tape
    {b : PhaseBase K} {s : Seq K} {y : Nat.Primes → E} (h : Paired k b s y)
    {Y A : Finset Nat.Primes} {M F η : ℝ}
    (spot : a.Spot y Y M)
    (fp : 1 ≤ F) (far : ∀ p ∈ A, (a.H (y p) : ℝ) ≤ F)
    (ηp : 0 < η) (ηs : η ≤ 1) (G : ℝ)
    (dp : 0 < width d) {P : Slots d → k[X]} (ind : LinearIndependent k P)
    (deg : ∀ i, (P i).natDegree ≤ width d) :
    ∃ (t : Tape K d) (B : Box K),
      let depth := a.fee*(width d + M)*t.unit
      t.Valid G ∧ (∀ i, t.sensors b s (fun p ↦ a.coord i (y p)) Y P depth) ∧
      B.Valid ∧ width d * t.unit ≤ B.m ∧ B.m ≤ 2*a.dim*(width d)*t.unit ∧
      B.err ≤ η*t.unit ∧ (∀ w, t.shift w ∈ B.pts) ∧
      ∀ p ∈ A, B.Small depth (a.fee*F*t.unit) (s p 1) B.carrier := by
  obtain ⟨R,sim,pair⟩ := h
  obtain ⟨mp,height,e,cheap,cover⟩ := spot
  have : Nonempty (Slots d) := Fintype.card_pos_iff.mp dp
  let W := a.slots P
  have zone (i c) : a.Zone (W i) (width d) c :=
    a.slot_zone (deg _) _ _
  let n : ℝ := width d
  have np : 1 ≤ n := by unfold n; exact_mod_cast dp
  let D := a.fee*(n+M)
  obtain ⟨u,v,_,friendly,watches⟩ := sim η G D ηp W _ _ _ (pair ⟨2,Nat.prime_two⟩)
    (plus_empty (a.slots_ind ind) _)
    _ _ (fun p : A ↦ pair p) _ _ (fun p : Y ↦ pair p)
  have card : (Fintype.card (a.ι × Slots d) : ℝ) = a.dim*n := by
    rw [Fintype.card_prod,Nat.cast_mul]; rfl
  have d1 := a.dim_lower
  refine ⟨Fold.tape u,u.box,Fold.valid v,?_,v.box,?_,?_,v.err,fun _ ↦ v.mem _,?_⟩
  · refine Fold.sensors v watches ?_
    rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ u.unit_pos.le
    have high (p : Y) : a.H (y p) ≤ ⌊M⌋₊ := Nat.le_floor (height _ p.property)
    have est := a.price_effects W (fun p : Y ↦ y p) (fun i ↦ zone i 0) high
      (fun p ↦ cover _ p.property)
    apply le_trans _ (div_le_div_of_nonneg_right (budget a (x := n+M) (by linarith)) (by norm_num))
    rw [mul_div_right_comm]
    norm_num
    gcongr
    apply est.trans
    apply mul_le_mul_of_nonneg_left _ a.dim_pos.le
    change n + _ + _ + _ ≤ _
    nlinarith only [d1,np,mp,cheap,Nat.floor_le (show 0 ≤ M by linarith)]
  · apply le_trans _ v.scale
    rw [card]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) d1) u.unit_pos.le
  · apply v.upper.trans
    rw [card]
    exact mul_le_mul_of_nonneg_right (show a.dim*n+η ≤ 2*a.dim*n by nlinarith only [d1,np,ηs]) u.unit_pos.le
  intro p pm
  apply friendly ⟨p,pm⟩ _ le_rfl
  apply mul_le_mul_of_nonneg_right _ u.unit_pos.le
  rw [card]
  have est := a.price_plus W (y p) zone
  change price k (plus W id (y p)) + η - _ ≤ _
  apply le_trans _ (budget a fp)
  have dpos := a.dim_pos
  have oh : 0 < a.overhead := lt_of_lt_of_le one_pos a.overhead_lower
  have : 0 < F := lt_of_lt_of_le one_pos fp
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
  have coarse : price k (plus W id (y p)) ≤ a.dim*(n + (a.dim+2)*F + a.overhead) := by
    apply est.trans
    change a.dim*(n + _ + _) ≤ _
    rw [add_comm 1 a.dim]
    gcongr
    · norm_num
    · exact far p pm
  linarith only [coarse,ηs]

end OAI.ArithmeticGeometry.Langlands.Pack.FF
