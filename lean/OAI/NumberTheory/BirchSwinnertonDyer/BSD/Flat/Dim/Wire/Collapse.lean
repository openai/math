module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BV
import Mathlib.Tactic.Linarith

/-! # Selector reduction

For use in both accelerations, we keep the number of choices in a
template very small even for the low/high correction families: polynomial,
essentially the number of possible width vectors and exponents. This is
possible by increasing wire widths to make room for a broadcast choice
label. We can do it using only a connected subset of the supply links
(the "trunk"), if desired.

First we do this for a family of raw summands with common power and widths,
fusing them into one. We then give the result at template level. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

namespace Wire

variable {P D S : Type} {dem : D → Bool → P} {sup : S → Bool → P} {w : D → ℕ}

def Connected (sup : S → Bool → P) (t : S → Bool) : Prop :=
  ∀ f : P → Bool, (∀ s, t s → f (sup s false) = f (sup s true)) → ∀ p q, f p = f q

variable {t : S → Bool}

theorem Connected.incident [Nontrivial P] (h : Connected sup t) (p : P) :
    ∃ s b, t s ∧ sup s b = p := by
  classical
  by_contra! hn
  obtain ⟨q,hq⟩ := exists_ne p
  simpa [hq] using h (fun x => decide (x = p)) (fun s hs => by
    simp [hn s false hs, hn s true hs]) q p

theorem Connected.same (h : Connected sup t) {ι : Type} (c : P → ι)
    (hc : ∀ s, t s → c (sup s false) = c (sup s true)) (p q) : c p = c q := by
  classical
  simpa using h (fun x => decide (c x = c q)) (fun s hs => by rw [hc s hs]) p q

namespace Fuse

variable {ι : Type}

/-- Storing injections. On trunk, ranges disjoint (store choice too). -/
structure Code (m : ι → Move dem sup w) (t : S → Bool) (v : S → ℕ) where
  enc : (i : ι) → (s : S) → BitVec ((m i).width s) ↪ BitVec (v s)
  unique {s} : t s → ∀ {i j z}, z ∈ Set.range (enc i s) → z ∈ Set.range (enc j s) → i = j

variable {m : ι → Move dem sup w}

theorem coding [Fintype ι] {b : ℕ} (hc : Fintype.card ι ≤ 2^b)
    (t : S → Bool) {w₀} (hw : ∀ i, (m i).width = w₀) :
    Nonempty (Code m t (fun s => w₀ s + if t s then b else 0)) := by
  let v s := w₀ s + if t s then b else 0
  have h (s) : ∃ f : (i : ι) → BitVec ((m i).width s) ↪ BitVec (v s),
      t s → ∀ i j z, z ∈ Set.range (f i) → z ∈ Set.range (f j) → i = j := by
    by_cases hs : t s
    · obtain ⟨e⟩ : Nonempty ((Σ i, BitVec ((m i).width s)) ↪ BitVec (v s)) := by
        apply Function.Embedding.nonempty_of_card_le
        simpa [v,hw,hs,pow_add,mul_comm] using Nat.mul_le_mul_right (2 ^ w₀ s) hc
      refine ⟨fun i => (Function.Embedding.sigmaMk i).trans e, ?_⟩
      rintro _ i j _ ⟨x,rfl⟩ ⟨y,h⟩
      exact (Sigma.mk.inj (e.injective h.symm)).1
    · refine ⟨fun i => (Function.Embedding.nonempty_of_card_le ?_).some, fun h => (hs h).elim⟩
      simp [v,hw,hs]
  choose enc he using h
  exact ⟨⟨fun i s => enc s i, fun {s} hs => he s hs _ _ _⟩⟩

namespace Code

open Classical

variable {v : S → ℕ} (C : Code m t v)

def ok (y : Ends v) (p : P) (i : ι) : Prop :=
  ∀ s b, sup s b = p → y s b ∈ Set.range (C.enc i s)

def unpack (i : ι) (y : Ends v) : Ends (m i).width :=
  fun s b => Function.invFun (C.enc i s) (y s b)

def factor (x : Ends w) (y : Ends v) (p : P) (i : ι) : ℚ :=
  if C.ok y p i then (m i).ker p x (C.unpack i y) else 0

theorem ok_of_ne (x y p i) (h : C.factor x y p i ≠ 0) : C.ok y p i := by
  contrapose! h
  simp [factor,h]

variable [Nontrivial P] [Fintype ι] (hc : Connected sup t)

def fused (power : ℤ) (hc : Connected sup t) : Move dem sup w where
  power := power
  width := v
  ker p x y := ∑ i, C.factor x y p i
  loc := by
    intro p x x' y y' hx hy
    apply Finset.sum_congr rfl
    intro i _
    have e : C.ok y p i ↔ C.ok y' p i := by
      unfold ok
      exact forall_congr' fun s => forall_congr' fun b => forall_congr' fun h => by rw [hy s b h]
    have k : (m i).ker p x (C.unpack i y) = (m i).ker p x' (C.unpack i y') :=
      (m i).loc hx (fun s b h => congrArg _ (hy s b h))
    simp only [factor,e,k]
  digit p x y := by
    by_cases h : ∃ i, C.ok y p i
    · obtain ⟨i,hi⟩ := h
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simpa [factor,hi] using (m i).digit p x (C.unpack i y)
      · intro j _ hne
        by_contra hn
        obtain ⟨s,b,hs,he⟩ := hc.incident p
        exact hne (C.unique hs (C.ok_of_ne _ _ _ _ hn s b he) (hi s b he))
    · push Not at h
      simp [factor,h]

variable [Fintype P]

theorem prod_fused (power : ℤ) (x) (y : Words v) :
    ∏ p, (C.fused power hc).ker p x y.ends = ∑ i, ∏ p, C.factor x y.ends p i := by
  change (∏ p, ∑ i, C.factor x y.ends p i) = _
  rw [Fintype.prod_sum]
  symm
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  refine Fintype.sum_of_injective (fun i _ => i) (fun _ _ h => congrFun h p) _ _ ?_ (fun _ => rfl)
  intro f h
  contrapose! h
  have hok q := C.ok_of_ne _ _ _ _ (Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _))
  exact ⟨f p,funext (hc.same f (fun s t =>
    C.unique t (hok _ s false rfl) (hok _ s true rfl)) p)⟩

variable [Fintype S] [DecidableEq S]

theorem eval_fused (power : ℤ) (x) :
    (C.fused power hc).eval x = ∑ i, (m i).eval x := by
  show ∑ y : Words v, ∏ p, (C.fused power hc).ker p x y.ends = _
  simp_rw [C.prod_fused]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  let e (y : Words (m i).width) : Words v := fun s => C.enc i s (y s)
  unfold Move.eval
  refine Fintype.sum_of_injective e (fun _ _ h =>
    funext fun s => (C.enc i s).injective (congrFun h s)) _ _ ?_ ?_
  · intro z h
    contrapose! h
    have hok q := C.ok_of_ne _ _ _ _ (Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _))
    choose y he using fun s => hok _ s false rfl
    exact ⟨y,funext he⟩
  · intro y
    refine Finset.prod_congr rfl fun p _ => ?_
    have ho : C.ok (e y).ends p i := fun s _ _ => ⟨y s,rfl⟩
    have hu : C.unpack i (e y).ends = y.ends :=
      funext fun s => funext fun _ => Function.leftInverse_invFun (C.enc i s).injective _
    simp [factor,ho,hu]


end Code

theorem fuse [Fintype P] [Nontrivial P] [Fintype ι] [Fintype S] [DecidableEq S]
    {b : ℕ} (hc : Fintype.card ι ≤ 2^b)
    (ht : Connected sup t)
    {p} (hp : ∀ i, (m i).power = p) {w₀} (hw : ∀ i, (m i).width = w₀) :
    ∃ d : Move dem sup w, d.power = p ∧ d.width = (fun s => w₀ s + if t s then b else 0) ∧
      ∀ x, d.value x = ∑ i, (m i).value x := by
  obtain ⟨C⟩ := coding hc t hw
  refine ⟨C.fused p ht,rfl,rfl,fun x => ?_⟩
  simp only [Move.value,C.eval_fused,hp,← Finset.mul_sum]
  rfl

end Fuse

variable [Fintype P] [Fintype S] [DecidableEq S]

omit [Fintype P] in
/-- Keys for grouping into polynomially many uniform families. -/
private theorem groups (u : Template dem sup w)
    {m : ℕ} (hm : 3 ≤ m) (hp : ∀ i, (u.move i).power.natAbs ≤ m^2)
    (hw : ∀ i s, (u.move i).width s ≤ m^2) :
    ∃ (κ : Type) (_ : Fintype κ) (g : u.Choice → κ),
      Fintype.card κ ≤ m^(4+3*Fintype.card S) ∧ Function.Surjective g ∧
      ∀ i j, g i = g j → u.corr i = u.corr j ∧ (u.move i).power = (u.move j).power ∧
        (u.move i).width = (u.move j).width := by
  classical
  have hm' : 2*m^2 < m^3 := by
    rw [pow_succ, mul_comm 2]
    have : 0 < m := by omega
    exact Nat.mul_lt_mul_of_pos_left hm (by positivity)
  let k (i : u.Choice) : Option Bool × Fin (m^3) × (S → Fin (m^3)) :=
    (u.corr i, ⟨((u.move i).power + ↑(m^2:ℕ)).toNat, by have := hp i; omega⟩,
     fun s => ⟨(u.move i).width s, by have := hw i s; omega⟩)
  refine ⟨Set.range k, inferInstance, Set.rangeFactorization k, ?_,
    Set.rangeFactorization_surjective, ?_⟩
  · apply (Fintype.card_subtype_le _).trans
    simp
    rw [pow_add,pow_mul,pow_succ' m 3,mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  · intro i j h
    have e : k i = k j := congrArg Subtype.val h
    refine ⟨congrArg Prod.fst e, ?_, funext fun s => congrArg (fun x => (x.2.2 s).val) e⟩
    have p := congrArg (fun x => x.2.1.val) e
    dsimp only [k] at p
    have := hp i
    have := hp j
    omega

/-- Group template choices and fuse each group. Width increase only on trunk. -/
theorem collapse [Nontrivial P] (u : Template dem sup w) {R : ℕ} (h : u.Valid R)
    (ht : Connected sup t)
    {m : ℕ} (hm : 3 ≤ m) (hp : ∀ i, (u.move i).power.natAbs ≤ m^2)
    (hw : ∀ i s, (u.move i).width s ≤ m^2)
    {b : Option Bool → ℕ} (hb : ∀ c, Fintype.card {i // u.corr i = c} ≤ 2^(b c)) :
    ∃ v : Template dem sup w, v.size = u.size ∧ v.Valid R ∧
      Fintype.card v.Choice ≤ m^(4+3*Fintype.card S) ∧
      ∀ j, ∃ i, u.corr i = v.corr j ∧ (v.move j).power = (u.move i).power ∧
        (v.move j).width = (fun s => (u.move i).width s + if t s then b (u.corr i) else 0) := by
  classical
  obtain ⟨κ,_,g,hcard,hg,eq⟩ := groups u hm hp hw
  choose rep he using hg
  have hc (j) : Fintype.card {i // g i = j} ≤ 2^(b (u.corr (rep j))) := by
    apply le_trans _ (hb _)
    exact Fintype.card_le_of_injective
      (fun i => ⟨i.val,(eq _ _ (i.property.trans (he _).symm)).1⟩)
      (fun _ _ e => Subtype.ext (by have hh := congrArg Subtype.val e; exact hh))
  choose move hpow hw' heq using fun j =>
    Fuse.fuse (m:=fun i => u.move i.val) (hc j) ht
      (fun i => (eq _ _ (i.property.trans (he j).symm)).2.1)
      (fun i => (eq _ _ (i.property.trans (he j).symm)).2.2)
  let v : Template dem sup w := {
    Choice := κ
    corr := fun j => u.corr (rep j)
    size := u.size
    pos := u.pos
    move := move }
  refine ⟨v,rfl,?_,hcard,fun j => ⟨rep j,rfl,hpow j,hw' j⟩⟩
  intro x
  have pc (c) : v.piece (fun j => (v.move j).value x) c =
      u.piece (fun i => (u.move i).value x) c := by
    change (∑ j, if u.corr (rep j) = c then (move j).value x else 0) = _
    unfold Expansion.piece
    rw [← Fintype.sum_fiberwise g]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e (i : {i // g i = j}) := (eq _ _ (i.property.trans (he j).symm)).1
    simp_rw [e,heq]
    split <;> simp
  obtain ⟨hd,hs,hl,hh,hn⟩ := h x
  refine ⟨hd,?_, by rwa [pc], by rwa [pc], by rwa [pc]⟩
  change (∑ j, (move j).value x) = _
  simp_rw [heq]
  exact (Fintype.sum_fiberwise g (fun i => (u.move i).value x)).trans hs

/-! ## Menu widths and quality specification -/

variable {J : Type}
variable (menu : J → S → ℕ) (t : S → Bool) (r M R m : ℕ)

/-- Add one bit to each trunk link, to support selector broadcast. -/
def plus (v : S → ℕ) (t : S → Bool) (s : S) : ℕ :=
  v s + if t s then 1 else 0

/-- Template guarantee at m-fold power, size r*m. Structural constant M,
accuracy R. Wire widths in ordinary terms controlled by m choices from
the (one-bit widened on trunk links) menu; in correction terms, all wires
are on trunk. -/
structure Quality (u : Template dem sup w) : Prop where
  size : u.size = r*m
  valid : u.Valid R
  power (i) : (u.move i).power.natAbs ≤ R^3*(r*m)
  power_sq (i) : (u.move i).power.natAbs ≤ m^2
  card : Fintype.card u.Choice ≤ m^M
  width (i s) : (u.move i).width s ≤ M*m
  ordinary (i) (hi : u.corr i = none) :
    ∃ f : Fin m → J, ∀ s, (u.move i).width s ≤ ∑ a, plus (menu (f a)) t s
  trunk (i) (hi : u.corr i ≠ none) (s : S) (h : t s = false) : (u.move i).width s = 0

/-- Before selector reduction. Correction terms use no wires. -/
structure Raw (u : Template dem sup w) : Prop where
  size : u.size = r*m
  valid : u.Valid R
  power (i) : (u.move i).power.natAbs ≤ R^3*(r*m)
  card (c) : Fintype.card {i // u.corr i = c} ≤ 2^(if c = none then m else M*m)
  ordinary (i) (hi : u.corr i = none) :
    ∃ f : Fin m → J, ∀ s, (u.move i).width s = ∑ a, menu (f a) s
  correction (i) (hi : u.corr i ≠ none) : (u.move i).width = 0

variable {menu t r M R m}

theorem Raw.collapse [Nontrivial P] {u : Template dem sup w}
    (h : Raw menu r M R m u) (ht : Connected sup t)
    (hM : 4+3*Fintype.card S ≤ M) (he : ∀ j s, menu j s + 1 ≤ M)
    (hm : M ≤ m) (hm' : R^3*r ≤ m) :
    ∃ v : Template dem sup w, Quality menu t r M R m v := by
  let b (c : Option Bool) := if c = none then m else M*m
  have bw (i s) : (u.move i).width s + b (u.corr i) ≤ M*m := by
    unfold b
    split
    · rename_i hi
      obtain ⟨f,hf⟩ := h.ordinary i hi
      rw [hf]
      simpa [Finset.sum_add_distrib,mul_comm] using
        Finset.sum_le_sum (s:=Finset.univ) (fun a _ => he (f a) s)
    · rename_i hi
      simp [h.correction i hi]
  have pw : R^3*(r*m) ≤ m^2 := by
    rw [← mul_assoc,sq]
    exact Nat.mul_le_mul_right m hm'
  have ww (i s) : (u.move i).width s ≤ m^2 :=
    le_trans ((Nat.le_add_right ..).trans (bw i s)) (by rw [sq]; exact Nat.mul_le_mul_right m hm)
  obtain ⟨v,sz,hv,cd,eq⟩ := Wire.collapse u h.valid ht (by omega)
    (fun i => (h.power i).trans pw) ww (b:=b) h.card
  have p (j) : (v.move j).power.natAbs ≤ R^3*(r*m) := by
    obtain ⟨i,_,e,_⟩ := eq j
    rw [e]
    exact h.power i
  refine ⟨v, sz.trans h.size, hv, p, fun j => (p j).trans pw,
    cd.trans (Nat.pow_le_pow_right (by omega) hM), ?_, ?_, ?_⟩
  · intro j s
    obtain ⟨i,_,_,e⟩ := eq j
    rw [e]
    apply le_trans _ (bw i s)
    cases h : t s <;> simp [h]
  · intro j hj
    obtain ⟨i,hi,_,e⟩ := eq j
    obtain ⟨f,hf⟩ := h.ordinary i (hi.trans hj)
    refine ⟨f,fun s => ?_⟩
    rw [e]
    cases hs : t s <;> simp [plus,Finset.sum_add_distrib,hs,hf,b,hi,hj]
  · intro j hj s hs
    obtain ⟨i,hi,_,e⟩ := eq j
    simp [e,hs,h.correction i (by rwa [hi])]

omit [Fintype P] [Fintype S] [DecidableEq S] in
theorem digit (x : Ends w) : Dig (wireId x) := by
  unfold wireId
  split <;> simp

theorem singleton [Unique P] [Nonempty J] (hr : 0 < r) (hm : 0 < m) :
    ∃ v : Template dem sup w, Quality menu t r M R m v := by
  let a : Move dem sup w := {
    power := 0
    width := fun _ => 0
    ker := fun _ x _ => wireId x
    loc := by
      intro p x x' y y' hx _
      exact congrArg _ (funext fun e => funext fun b => hx e b (Subsingleton.elim ..))
    digit := fun _ x _ => digit x }
  let v : Template dem sup w := {
    Choice := Unit
    corr := fun _ => none
    size := r*m
    pos := Nat.mul_pos hr hm
    move := fun _ => a }
  have val x : a.value x = wireId x := by
    simp [Move.value,Move.eval,a]
  refine ⟨v,rfl,?_,fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,?_,
    fun _ _ => Nat.zero_le _,
    fun _ _ => ⟨Classical.ofNonempty,fun _ => Nat.zero_le _⟩,
    fun _ _ _ _ => rfl⟩
  · intro x
    refine ⟨digit x,?_,?_,?_,?_⟩ <;> simp [v,val,Expansion.piece]
  · exact (show Fintype.card v.Choice = 1 from Fintype.card_unit).trans_le (pow_pos hm _)

end Wire
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
