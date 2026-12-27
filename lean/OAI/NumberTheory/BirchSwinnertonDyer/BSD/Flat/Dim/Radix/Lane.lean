module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.MatcherAPI

/-!
# Radix recursion and terminal case

A route can sort by a key (on the promise keys bijective) if we can bin
by the top digit (on the promise of exact balance), then recursively
sort by remaining digits.

Includes binary recursion for exact elimination of tag.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix
noncomputable section

variable {A C I J : Type} [View A] {r : Rate} {m n g k : ℕ}

/-- Bin records of given colors, on promise there is a reordering giving
the target color array. -/
def Bins (r : Rate) (n : ℕ) (c : A → C) (t : I → C) : Prop :=
  ∃ f : (I → A) → (I → A), Route r n f ∧
    ∀ x, Shuffle (fun i ↦ c (x i)) t → ∀ i, c (f x i) = t i

lemma Bins.mono {c : A → C} {t : I → C} (h : Bins r m c t) (l : m ≤ n) :
    Bins r n c t := by
  obtain ⟨f,h,k⟩ := h
  exact ⟨f,h.mono l,k⟩

/-- Sort by address on bijectivity promise. -/
def Sorts (r : Rate) (n : ℕ) (a : A → I) : Prop :=
  ∃ f : (I → A) → (I → A), Route r n f ∧
    ∀ x, Function.Bijective (fun i ↦ a (x i)) → ∀ i, a (f x i) = i

lemma Sorts.mono {a : A → I} (h : Sorts r m a) (l : m ≤ n) :
    Sorts r n a := by
  obtain ⟨f,h,k⟩ := h
  exact ⟨f,h.mono l,k⟩

variable [Fintype A] [Fintype I]

lemma Bins.reindex {c : A → C} {t : I → C} (h : Bins r n c t) (e : J ≃ I) :
    Bins r n c (fun j ↦ t (e j)) := by
  obtain ⟨f,h,k⟩ := h
  refine ⟨_, (h.post e).pre e.symm, fun x hx j ↦ k _ ?_ _⟩
  exact (Shuffle.relabel _ e.symm).symm.trans
    (hx.trans (Shuffle.relabel t e).symm)

lemma Sorts.reindex (a : A → J) (e : J ≃ I) (h : Sorts r n (fun x ↦ e (a x))) :
    Sorts r n a := by
  obtain ⟨f,h,k⟩ := h
  exact ⟨_, (h.post e).pre e.symm, fun x hx j ↦
    e.injective (k _ (e.bijective.comp (hx.comp e.symm.bijective)) _)⟩

lemma Sorts.prod [Fintype J] (a : A → I × J)
    (p : Bins r m (fun x ↦ (a x).1) (Prod.fst : I × J → I))
    (s : Sorts r n (fun x ↦ (a x).2)) :
    Sorts r (m + Fintype.card I * n) a := by
  obtain ⟨f,h,p⟩ := p
  obtain ⟨g,k,s⟩ := s
  refine ⟨_, h.trans (k.pow I), fun x hx ij ↦ ?_⟩
  have hi : ∀ t, (a (f x t)).1 = t.1 :=
    p x (Shuffle.relabel Prod.fst (Equiv.ofBijective _ hx)).symm
  have hy := ((h.shuffle x).map a).bij hx
  refine Prod.ext ?_ (s _ ?_ _)
  · exact (k.shuffle _).all (p := fun r ↦ (a r).1 = ij.1) (fun j ↦ hi (_,j)) _
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun j j' e ↦ congrArg Prod.snd
      (hy.injective (Prod.ext ((hi (_,j)).trans (hi (_,j')).symm) e)), rfl⟩

abbrev Word (g : ℕ) := Fin (2^g)

/-- One level of the radix recursion, on g+k bits of address. -/
lemma Sorts.step (g k : ℕ) {a : A → Word (g+k)} (w : Wired a)
    (p : ∀ c : A → Word g, Wired c → Bins r m c (Prod.fst : Word g × Word k → Word g))
    (s : ∀ b : A → Word k, Wired b → Sorts r n b) :
    Sorts r (m + 2^g * n) a := by
  let e : Word (g+k) ≃ Word g × Word k :=
    (finCongr (pow_add ..)).trans finProdFinEquiv.symm
  have hi : Wired (fun i ↦ (e i).1) :=
    .of_finVal ((Wired.div_pow_two k).comp Wired.finVal)
  have lo : Wired (fun i ↦ (e i).2) :=
    .of_finVal ((Wired.mod_pow_two k).comp Wired.finVal)
  exact Sorts.reindex _ e ((Sorts.prod (fun x ↦ e (a x))
    (p _ (hi.comp w)) (s _ (lo.comp w))).mono (by simp [Word]))

abbrev Record (g v : ℕ) := Word g × BitVec v

lemma boxRecord (g v : ℕ) : Box (g+v) (Record g v) :=
  (Box.fin g).prod (Box.bitVec v)

/-- A sorter suffices for a tag: require its graph on the records of
the receiving side to the addressed sender-side records. -/
lemma Sorts.light {v : ℕ}
    (s : Sorts r n (Prod.fst : Record g v → Word g)) :
    Light r n (TagTape.wt (g := g) (w := v)) := by
  obtain ⟨f,k,s⟩ := s
  let u (t : TagTape g v) :=
    ((fun i ↦ (t.addr i,t.recv i)), fun i ↦ (i,t.send i))
  let l (p : (Word g → Record g v) × (Word g → Record g v)) :=
    ((fun i ↦ (p.1 i).1), (fun i ↦ (p.2 i).2), fun i ↦ (p.1 i).2)
  have hu : Wired u :=
    .pair (.pi fun i ↦ (Wired.id.fst.app i).pair (Wired.id.snd.snd.app i))
      (.pi fun i ↦ (Wired.const i).pair (Wired.id.snd.fst.app i))
  have hl : Wired l :=
    .pair (.pi fun i ↦ (Wired.id.fst.app i).fst)
      (.pair (.pi fun i ↦ (Wired.id.snd.app i).snd) (.pi fun i ↦ (Wired.id.fst.app i).snd))
  refine (Light.pull k.maps hu hl (fun _ ↦ rfl)).congr fun t ↦ ?_
  have sh := k.shuffle (u t).1
  suffices e : f (u t).1 = (u t).2 ↔ t.Valid by simp [TagTape.wt,e]
  let good (x : Record g v) := x.2 = t.send x.1
  constructor
  · intro h
    rw [h] at sh
    exact ⟨(sh.symm.map Prod.fst).bij Function.bijective_id,
      sh.symm.all (p := good) (fun _ ↦ rfl)⟩
  · rintro ⟨hb,h⟩
    funext i
    have e := s (u t).1 hb i
    exact Prod.ext e ((sh.all (p := good) h i).trans (congrArg t.send e))

/-- Overall price multiplier. -/
def factor := 4096 + matchConst * 3

/-- Price per unit enough for record/key widths ≤ p. -/
structure Priced (r : Rate) : Prop where
  pos : 1 ≤ r.p
  price : factor * r.p ≤ r.price

lemma Priced.plenty (h : Priced r) : 4096 * r.p ≤ r.price :=
  (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans h.price

lemma Priced.ok (h : Priced r) : r.p ≤ r.price := by have := h.plenty; omega

private lemma Priced.calc_match (h : Priced r) (l : n ≤ 2^r.p) :
    n*r.p + (n*(128*r.p) + matchConst*n*(r.p + n.log2 + 1)) ≤ n*r.price := by
  have l' : n.log2 ≤ r.p := by
    by_cases hn : n = 0
    · simp [hn]
    exact Nat.lt_succ_iff.mp ((Nat.log2_lt hn).mpr
      (lt_of_le_of_lt l (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
  calc
    _ ≤ n*r.p + (n*(128*r.p) + matchConst*n*(3*r.p)) :=
      Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (by have := h.pos; omega)) _) _
    _ = n*((129 + matchConst * 3)*r.p) := by ring
    _ ≤ n*r.price :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by unfold factor; omega)).trans h.price)

/-- Primitive: correct a binary cut using Matcher. -/
lemma binary (h : Priced r) (b : Box r.p A) {mask : A → Bool}
    (w : Runs (128*r.p) mask) (t : I → Bool) (l : Fintype.card I ≤ 2^r.p) :
    ∃ f : (I → A) → (I → A), Route r (Fintype.card I) f ∧ ∀ x,
      (∑ i, (mask (x i)).toNat) = ∑ i, (t i).toNat → ∀ i, mask (f x i) = t i := by
  classical
  have pre : Runs (Fintype.card I * (128*r.p))
      (fun x : I → A ↦ ((fun i ↦ mask (x i)), t, x)) := by
    refine Reads.pair (Reads.pi_const ?_) (Reads.wired _ ((Wired.const _).pair Wired.id))
    intro i
    simpa using (Reads.wired _ (Wired.id.app i)).trans (w.reads _)
  refine ⟨_, ⟨Maps.runs (b.fun_type I) (pre.trans (runs_matchMasks b.thin))
    (h.calc_match l), fun _ ↦ .relabel _ _⟩, ?_⟩
  intro x e i
  simpa using matchMasks_spec (fun j ↦ mask (x j)) t e
    (matchMasks (fun j ↦ mask (x j)) t i)

lemma Bins.bit (h : Priced r) (b : Box r.p A) {c : A → Word 1}
    (w : Wired c) (t : I → Word 1) (l : Fintype.card I ≤ 2^r.p) :
    Bins r (Fintype.card I) c t := by
  let bit (a : Word 1) := finBits 1 a 0
  have inj : Function.Injective bit := fun i j e ↦ (finBits 1).injective
    (funext fun k ↦ by rw [Subsingleton.elim k 0]; exact e)
  obtain ⟨f,k,p⟩ := binary h b (mask := fun x ↦ bit (c x))
    ((Reads.wired _ (((wired_finBits 1).app 0).comp w)).mono (Nat.zero_le _))
    (fun i ↦ bit (t i)) l
  exact ⟨f,k,fun x s i ↦ inj (p x (s.symm.sum fun j ↦ (bit j).toNat) i)⟩

lemma exact_sorts (h : Priced r) (b : Box r.p A) (g : ℕ) (l : g ≤ r.p) :
    ∀ a : A → Word g, Wired a → Sorts r (2^g * (g+1)) a := by
  induction g with
  | zero =>
    intro a _
    exact ⟨_, (Route.refl b h.ok).mono (by simp [Word]),
      fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩
  | succ g ih =>
    rw [show g+1 = 1+g by omega]
    intro a w
    refine (Sorts.step 1 g w
      (fun c w ↦ Bins.bit h b w _ ?_)
      (ih (by omega))).mono ?_
    · simpa [Word,pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 2) l
    · simp [Word, pow_add]; exact le_of_eq (by ring)

lemma exact_elimination : ∃ C : ℕ, ∀ g v : ℕ, 1 ≤ g → g ≤ v →
    Easy (C * 2^g * v * g) (TagTape.wt (g := g) (w := v)) := by
  refine ⟨4*factor,fun g v hg hv ↦ ?_⟩
  let r : Rate := ⟨0,2*v,0,factor * (2*v)⟩
  have h : Priced r := ⟨by dsimp [r]; omega,le_rfl⟩
  have b := (boxRecord g v).mono (show g+v ≤ 2*v by omega)
  refine ((exact_sorts h b g (by dsimp [r]; omega) _ Wired.id.fst).light.close rfl).mono ?_
  calc
    _ ≤ 2^g * (2*g) * (factor * (2*v)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

/-- Rates compatible with use of short calls. -/
structure Ready (r : Rate) : Prop extends Priced r where
  fan : 1 ≤ r.fan
  width : r.g ≤ r.p

/-- Goal for the leaf sorter. -/
def Leaf : Prop :=
  ∀ {r : Rate}, Ready r → ∀ {A : Type} [View A] [Fintype A],
    Box r.p A → ∀ a : A → Word r.g, Wired a → Sorts r (2^r.g) a

/-- Layout conditions with radix 2^b and chunk size t; record width w. -/
structure Scale (r : Rate) (t b w : ℕ) : Prop extends Ready r where
  tpos : 1 ≤ t
  bpos : 1 ≤ b
  span : r.g = b*4
  dvd : t ∣ 2^b
  large : 2*t*(1+8*t) ≤ 2^b
  color : b+1 ≤ w
  chunk : t*w ≤ r.p

lemma Scale.wle {t b w} (s : Scale r t b w) : w ≤ r.p := by
  simpa using (Nat.mul_le_mul_right w s.tpos).trans s.chunk

/-- Goal for partition. k digits *besides* the one we partition on.
Budget: 8 units per slot. -/
def Partition : Prop :=
  ∀ {r : Rate} {t b w}, Scale r t b w →
    ∀ {A : Type} [View A] [Fintype A], Box w A → ∀ c : A → Word b,
      Wired c → ∀ k, k+1 ≤ 4*t → b + (b*k+r.g) ≤ r.p →
        Bins r (2^b * 2^(b*k+r.g) * 8) c
          (Prod.fst : Word b × Word (b*k+r.g) → Word b)

lemma radix_sorts (leaf : Leaf) (part : Partition)
    {t b w : ℕ} (s : Scale r t b w) (box : Box w A)
    (k : ℕ) (l : k ≤ 4*t) (l' : b*k+r.g ≤ r.p) :
    ∀ a : A → Word (b*k+r.g), Wired a →
      Sorts r (2^(b*k+r.g) * (8*k+1)) a := by
  induction k with
  | zero => rw [mul_zero,zero_add]; simpa using leaf s.toReady (box.mono s.wle)
  | succ k ih =>
    rw [show b*(k+1)+r.g = b+(b*k+r.g) by ring] at l' ⊢
    intro a wa
    exact (Sorts.step b (b*k+r.g) wa
      (fun c wc ↦ part s box c wc k l l')
      (ih (by omega) (by omega))).mono (le_of_eq (by ring))

lemma radix_tag (leaf : Leaf) (part : Partition)
    {t b w : ℕ} (s : Scale r t b w)
    (g v : ℕ) (eq : g = t*r.g) (hv : g+v ≤ w) :
    Light r (256*t*2^g) (TagTape.wt (g := g) (w := v)) := by
  let k := 4*(t-1)
  have tp := s.tpos
  have lk : k ≤ 4*t := by unfold k; omega
  have e : g = b*k+r.g := calc
    _ = ((t-1)+1)*r.g := by rw [eq, Nat.sub_add_cancel tp]
    _ = _ := by unfold k; rw [s.span]; ring
  clear eq
  subst g
  refine (radix_sorts leaf part s ((boxRecord _ _).mono hv) k lk
    ((by omega : b*k+r.g ≤ w).trans s.wle) _ Wired.id.fst).light.mono ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

open Filter in
theorem radix_elimination (leaf : Leaf) (part : Partition) (t : ℕ)
    (h : ∃ b : ℕ, t = 2^b) (ht : 2^20 ≤ t) :
    ∃ K C : ℕ, (∃ b : ℕ, K = 2^b) ∧ (∃ b : ℕ, C = 2^b) ∧
    ∀ᶠ g' : ℕ in atTop, (∃ b : ℕ, g' = 2^b) → ∀ g v : ℕ, g = t*g' → g ≤ v →
      ∃ X : TagTape g v × (Fin (256*t * (2^g / 2^g')) → TagTape g' (K*v)) → ℚ,
        Easy (C * 2^g * v) X ∧
        ∀ t : TagTape g v, t.wt = ∑ y, X (t,y) * ∏ i, (y i).wt := by
  obtain ⟨j,hj⟩ := h
  let K := t*2
  have tp : 1 ≤ t := by omega
  refine ⟨K, 2^(256*t*(factor*K)), ⟨j+1, by unfold K; rw [hj,pow_succ]⟩,
    ⟨_,rfl⟩, (eventually_ge_atTop (4*(2*t*(1+8*t) + j + 1))).mono ?_⟩
  rintro g' L ⟨i,hi⟩ g v eq hv
  let b := g'/4
  have span : g' = b*4 := by
    have two : 2 ≤ i := by
      by_contra! h
      rcases i with _|_|i <;> omega
    exact (Nat.div_mul_cancel (by rw [hi]; exact pow_dvd_pow 2 two)).symm
  have gh : g' ≤ g := by rw [eq]; simpa using Nat.mul_le_mul_right g' tp
  have vp : v ≤ K*v := by simpa using Nat.mul_le_mul_right v (by unfold K; omega : 1 ≤ K)
  let r : Rate := ⟨g',K*v,1,factor*(K*v)⟩
  have rd : Ready r :=
    ⟨⟨by change 1 ≤ K*v; omega, le_rfl⟩, le_rfl, gh.trans (hv.trans vp)⟩
  have dvd : t ∣ 2^b := by rw [hj]; exact pow_dvd_pow _ (by omega)
  have lg : 2*t*(1+8*t) ≤ 2^b := by have := Nat.lt_two_pow_self (n := b); omega
  have s : Scale r t b (2*v) :=
    ⟨rd, tp, by omega, span, dvd, lg, by omega, (mul_assoc t 2 v).symm.le⟩
  have cnt : 256*t*2^g * r.fan ≤ 256*t*(2^g / 2^g') * 2^r.g := by
    dsimp [r]
    rw [mul_one, mul_assoc (256*t) _ (2^g'), Nat.div_mul_cancel (pow_dvd_pow _ gh)]
  exact ((radix_tag leaf part s g v eq (by omega)).openMany _ cnt).mono (by
    calc
      _ = (256*t*(factor*K)) * 2^g * v := by dsimp [r]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix
