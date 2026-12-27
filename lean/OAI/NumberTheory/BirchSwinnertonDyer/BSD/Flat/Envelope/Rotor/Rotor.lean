module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Interleave

/-! Three-cycle of wires; twisting a row, viewed as a matrix calculation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open BSD.H
open Equiv

open Real
namespace Rotor

abbrev R := Fin 3

variable {P K H J B : Type} [Field K]

/-- Cycle of wires with alphabet H. -/
@[instance_reducible] def ring (K : Type) [Field K] (x : R → P)
    (H : Type) [Finite H] : Ten P K :=
  Ten.pi fun p => Ten.wire K (x p) (x (p + 1)) H

lemma on [Finite H] {x : R → P} {S : Finset P} (h : ∀ p, x p ∈ S) :
    (ring K x H).On S :=
  Box.pi_on fun _ => Box.On.prod (Format.leg_on (h _) H) (Format.leg_on (h _) H)

lemma binary_nz (x : R → P) : (ring K x Bool).NZ := by
  rw [ring, Ten.pi_nz]
  exact fun _ => Ten.wire_nz _ _ _

lemma binary_real (F : TF P K) (x : R → P) :
    F.real (ring K x Bool) =
      (∑ p, F.dist (x p) (x (p+1))) * log 2 := by
  rw [ring, F.real_pi _ (fun _ => Ten.wire_nz _ _ _)]
  simp [finsum_eq_sum_of_fintype,F.real_wire,Nat.card_eq_fintype_card,Finset.sum_mul]

lemma reduce [Finite H] (x : R → P) (l : LogVal K) {L : ℕ}
    (h : Nat.card H ≤ 2 ^ L) :
    l.Restr (ring K x H) (ring K x Bool ^ L) := by
  classical
  obtain ⟨e⟩ : Nonempty (H ↪ (Fin L → Bool)) :=
    embedding_of_card_le (by simpa [Nat.card_eq_fintype_card, Fintype.card_fun])
  let f (i : (ring K x H).I) : (ring K x Bool ^ L).I :=
    fun k p => (e (i p).1 k, e (i p).2 k)
  have hf : (ring K x H).fmt.Morph (ring K x Bool ^ L).fmt f :=
    fun _ _ _ hh _ p =>
      ⟨fun h => congrFun (congrArg e ((hh p).1 h)) _,
       fun h => congrFun (congrArg e ((hh p).2 h)) _⟩
  refine ⟨_, (l.allows_delta f hf).transpose, funext fun i => ?_⟩
  rw [Ker.transpose_delta_act, Ten.pow_val]
  simp only [ring,Ten.pi_val,Ten.wire_val,f,finprod_eq_prod_of_fintype]
  rw [Finset.prod_comm]
  simp [Finset.prod_boole,← funext_iff]

variable [Fintype B]

omit [Field K] in
lemma per_page [CommMonoid K] (g : R → Perm B) (f : B → R → K) :
    ∏ b, ∏ p, f b p = ∏ b, ∏ p, f (g p b) p := by
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun p _ => (Equiv.prod_comp (g p) (fun b => f b p)).symm

abbrev Tape (B H : Type) := B → R → H × H

variable [Fintype H]

open Classical in
lemma independent (x : R → P) (tail head : B → R → H → K) :
    (∑ᶠ i : Tape B H, (∏ b, (ring K x H).val (i b)) *
      ∏ b, ∏ p, tail b p (i b p).1 * head b p (i b p).2) =
      ∏ b, ∏ p, ∑ h, tail b p h * head b p h := by
  have e (b p) : (∑ h, tail b p h * head b p h) =
      ∑ z : H × H, (if z.1 = z.2 then (1:K) else 0) *
        (tail b p z.1 * head b p z.2) := by
    simp [Fintype.sum_prod_type,ite_mul]
  simp only [e,Fintype.prod_sum,finsum_eq_sum_of_fintype,ring,Ten.pi_val,
    finprod_eq_prod_of_fintype,Ten.wire_val,← Finset.prod_mul_distrib]

lemma contract (x : R → P) (g : P → Perm B) (tail head : B → R → H → K) :
    (∑ᶠ i : Tape B H,
      (∏ b, (ring K x H).val (play (ring K x H).toBox g i b)) *
      ∏ b, ∏ p, tail b p (i b p).1 * head b p (i b p).2) =
      ∏ b, ∏ p, ∑ h, tail (g (x p) b) p h * head (g (x (p+1)) b) p h := by
  refine Eq.trans ?_ (independent x (fun b p => tail (g (x p) b) p)
    (fun b p => head (g (x (p+1)) b) p))
  refine finsum_eq_of_bijective (play (ring K x H).toBox g)
    (playPerm _ _).bijective fun i => ?_
  congr 1
  simp only [Finset.prod_mul_distrib]
  congr 1
  · rw [per_page (fun p => g (x p))]
    exact Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun p _ =>
      congrArg _ (((play_at (ring K x H).toBox g i b (x p) p).1 rfl).symm)
  · rw [per_page (fun p => g (x (p+1)))]
    exact Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun p _ =>
      congrArg _ (((play_at (ring K x H).toBox g i b (x (p+1)) p).2 rfl).symm)

/-! Mask rotations -/

abbrev Mask (C : Type) := C × C → R

abbrev Slot (C : Type) (n : ℕ) := Mask C × Fin n

abbrev Word (C : Type) (n : ℕ) := Fin n → C × C

abbrev Letter (C : Type) (n : ℕ) := R → Mask C → Word C n

variable {C : Type} {n : ℕ}

def symbol (w : Letter C n) (p : R) (b : Slot C n) : C × C :=
  w p b.1 b.2

def Good (ref : Word C n) (w : Letter C n) : Prop :=
  ∀ p m, hist (w p m) = hist ref

open Classical in
def slide (ref d : Word C n) : Perm (Fin n) :=
  if h : hist d = hist ref then
    (histSort ref _ rfl).symm.trans (histSort d _ h)
  else .refl _

lemma slide_eq {ref d : Word C n} (h : hist d = hist ref) (i) :
    d (slide ref d i) = ref i := by
  obtain ⟨⟨l,j⟩,rfl⟩ := (histSort ref _ rfl).surjective i
  rw [slide, _root_.dite_eq_left h, trans_apply,symm_apply_apply,histSort_ok d,histSort_ok ref]

variable [DecidableEq C]

def delta (c : C × C) (p : R) : Mask C :=
  fun i => if i=c then p else 0

def shift (ref : Word C n) (p : R) : Perm (Slot C n) where
  toFun b := (b.1 + delta (ref b.2) p,b.2)
  invFun b := (b.1 - delta (ref b.2) p,b.2)
  left_inv _ := by simp
  right_inv _ := by simp

def turn (ref : Word C n) (w : Letter C n) (p : R) : Perm (Slot C n) :=
  (shift ref p).trans
    { toFun := fun b => (b.1, slide ref (w p b.1) b.2)
      invFun := fun b => (b.1, (slide ref (w p b.1)).symm b.2)
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp }

lemma symbol_turn {ref : Word C n} {w : Letter C n} (hw : Good ref w)
    (p : R) (b : Slot C n) : symbol w p (turn ref w p b) = ref b.2 :=
  slide_eq (hw _ _) _

variable (code : R ↪ K) (ref : Word C n)

def rate (b : Slot C n) (p : R) : K :=
  code (b.1 (ref b.2) + p) - code (b.1 (ref b.2) + (p+1))

omit [DecidableEq C] in
lemma rate_ne_zero (b p) : rate code ref b p ≠ 0 := by
  rw [rate, Ne, sub_eq_zero, EmbeddingLike.apply_eq_iff_eq]
  simp

variable [Fintype C] (v : C → J → K)

def block (m : Mask C) (a d : J) : K :=
  ∑ c : C × C, code (m c) * (v c.1 a * v c.2 d)

lemma block_turn (w : Letter C n) (b : Slot C n) (p : R) (a d : J) :
    block code v (turn ref w p b).1 a d -
      block code v (turn ref w (p+1) b).1 a d =
        rate code ref b p * (v (ref b.2).1 a * v (ref b.2).2 d) := by
  unfold block
  have hm (p) (c) : (turn ref w p b).1 c =
      b.1 c + if c = ref b.2 then p else 0 := rfl
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem (ref b.2) (Finset.mem_univ _)]
  · rw [hm,hm,_root_.ite_eq_left rfl,_root_.ite_eq_left rfl,← sub_mul,rate]
  · intro i _ hi
    rw [hm,hm,_root_.ite_eq_right hi,_root_.ite_eq_right hi,sub_self]

open Classical in
def tail (b : Slot C n) (a : J) : J ⊕ J → K
  | .inl j => block code v b.1 a j
  | .inr j => if j = a then 1 else 0

open Classical in
def head (b : Slot C n) (d : J) : J ⊕ J → K
  | .inl j => if j = d then 1 else 0
  | .inr j => -block code v b.1 j d

lemma connect [Fintype J] (w : Letter C n) (b : Slot C n) (p : R) (a d : J) :
    ∑ h, tail code v (turn ref w p b) a h * head code v (turn ref w (p+1) b) d h =
      rate code ref b p * (v (ref b.2).1 a * v (ref b.2).2 d) := by
  classical
  rw [← block_turn code ref v w]
  simp [Fintype.sum_sum_type,tail,head,sub_eq_add_neg]

def factor := ∏ b, ∏ p, rate code ref b p

lemma factor_ne_zero : factor code ref ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ =>
    Finset.prod_ne_zero_iff.mpr fun _ _ => rate_ne_zero _ _ _ _

def decoder (i : Tape (Slot C n) (J ⊕ J)) (y : Tape (Slot C n) J) : K :=
  (∏ b, ∏ p,
    tail code v b (y b p).1 (i b p).1 *
    head code v b (y b (p+1)).2 (i b p).2) *
  (factor code ref)⁻¹

def value (w : Letter C n) (y : Tape (Slot C n) J) : K :=
  ∏ b, ∏ p, v (symbol w p b).1 (y b p).1 * v (symbol w p b).2 (y b p).2

lemma value_turn {w : Letter C n} (hw : Good ref w) (y : Tape (Slot C n) J) :
    value v w y =
      ∏ b, ∏ p,
        v (ref b.2).1 (y (turn ref w p b) p).1 *
        v (ref b.2).2 (y (turn ref w (p+1) b) (p+1)).2 := by
  rw [value, per_page (turn ref w)]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [symbol_turn hw, Finset.prod_mul_distrib]
  congr 1
  exact (Equiv.prod_comp (Equiv.addRight (1:R))
    (fun p => v (ref b.2).2 (y (turn ref w p b) p).2)).symm

lemma decode [Finite J] (x : R → P) (g : P → Perm (Slot C n))
    (w : Letter C n) (hw : Good ref w) (hg : ∀ p, g (x p) = turn ref w p)
    (y : Tape (Slot C n) J) :
    (∑ᶠ i : Tape (Slot C n) (J ⊕ J),
      (∏ b, (ring K x (J ⊕ J)).val (play (ring K x (J ⊕ J)).toBox g i b)) *
        decoder code ref v i y) =
      value v w y := by
  let := Fintype.ofFinite J
  simp only [decoder, ← mul_assoc]
  rw [← finsum_mul,
    contract x g (fun b p => tail code v b (y b p).1)
      (fun b p => head code v b (y b (p+1)).2),
    mul_inv_eq_iff_eq_mul₀ (factor_ne_zero code ref), mul_comm _ (factor code ref),
    value_turn ref v hw, factor]
  simp only [← Finset.prod_mul_distrib,hg,connect]

@[instance_reducible] def plan (ref : Word C n) (page : P → R) (s : Scene P) :
    Plan page s where
  W := Letter C n
  nw := ⟨fun _ _ => ref⟩
  J := s.U
  label := id
  B _ := Slot C n
  perm w p _ := turn ref w p

variable {page : P → R} {s : Scene P} [Finite J]

theorem display (F : TF s.Q K) (hF : F.Triv) (x : R → P)
    (hx : ∀ p, page (x p) = p)
    (u : s.U → s.Q) (hu : ∀ i p, s.fold i (x p) = u i)
    (a : s.U → C → J → K) (L : ℕ) (hJ : 2 * Nat.card J ≤ 2 ^ L)
    (code : R ↪ K) :
    let b := (Box.leg s.o (Letter C n)).prod
      (Box.legs u (fun _ => Tape (Slot C n) J))
    ∃ t : b.I → K,
      F (b.tensor t) ≤ F ((plan ref page s).twist (fun _ => L) (ring K x Bool)) ∧
      ∀ w, Good ref w → ∀ y, t (w,y) = ∏ i, value (a i) w (y i) := by
  intro b
  let A := plan ref page s
  let z := ring K x (J ⊕ J)
  let src (i : s.U) := Box.pi fun _ : Slot C n => z.toBox.push (s.fold i)
  let dst (i : s.U) := Box.leg (u i) (Tape (Slot C n) J)
  let k (i : s.U) : Ker (src i) (dst i) K :=
    ⟨decoder code ref (a i), Format.Local.sep (p := u i) fun _ _ h => by
      congr 1
      · exact funext fun b => funext fun p => Prod.ext
          ((h.1 b (x p) (hu ..) p).1 rfl)
          ((h.1 b (x (p+1)) (hu ..) p).2 rfl)
      · exact h.2 rfl⟩
  let r := A.film fun _ => z
  let f : Ker r.toBox b K := (Ker.id _ K).prod (Ker.pi k)
  refine ⟨f.act r.val, le_trans (b := F r) ?_ ?_, ?_⟩
  · exact hF.monotone ⟨f,rfl⟩
  · exact A.film_le F fun _ => reduce x _ (by rw [Nat.card_sum,← two_mul]; exact hJ)
  intro w hw y
  unfold f
  rw [act_row]
  let row (i : s.U) (j) := ∏ b, z.val (play z.toBox (A.g w i) j b)
  refine (act_many k row y).trans (Finset.prod_congr rfl fun i _ => ?_)
  exact decode code ref (a i) x (A.g w i) w hw
    (fun p => by rw [Plan.g,hx]; rfl) (y i)

end Rotor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
