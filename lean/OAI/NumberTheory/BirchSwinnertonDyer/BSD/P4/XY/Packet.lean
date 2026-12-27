module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.YStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BetaSense
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Lookout


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY

open _root_.CategoryTheory CategoryTheory Filter P2 Log Bead Y P5.Lie

variable {C : Context}

section Width

/-- Simultaneous reading height at infinity. -/
def atHeight (P : Width) (h : ℝ) : Width :=
  P + Finsupp.single infinity (max 0 (h - P infinity))

lemma le_atHeight (P : Width) (h : ℝ) : P ≤ atHeight P h :=
  le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (le_max_left ..))

lemma atHeight_inf {P : Width} {h : ℝ} (hp : P infinity ≤ h) :
    atHeight P h infinity = h := by
  simp [atHeight, max_eq_right (sub_nonneg.mpr hp)]

lemma atHeight_eq {P : Width} {h : ℝ} (hp : P infinity = h) :
    atHeight P h = P := by
  simp [atHeight, hp]

/-- Ordinary scalar expansion, raising to arch height h first (use only if high enough). -/
def wireRead (B : Bead C) (P : Width) (h : ℝ) (k : ℕ) : B.wireSec P ⟶ B.paneObj h k :=
  B.moreWire (le_atHeight P h) ≫ B.expandS _ h k

lemma wireRead_eq (B : Bead C) {P : Width} {h : ℝ} (hp : P infinity = h) (k : ℕ) :
    wireRead B P h k = B.expandS P h k := by
  have gen (Q : Width) (le : P ≤ Q) (e : Q = P) :
      B.moreWire le ≫ B.expandS Q h k = B.expandS P h k := by
    subst Q
    have id : B.moreWire le = 𝟙 _ := by
      rw [moreWire, CategoryTheory.Functor.go_refl]; rfl
    rw [id, Category.id_comp]
  exact gen _ _ (atHeight_eq hp)

abbrev atTwo : Place ℚ := .finite (ratPlace dyad)

/-- Enlargement for y, ample even though o(g). -/
def yFee (n : ℕ) : Width := Finsupp.single atTwo ((g n : ℝ) / d n)

lemma yFee_nonneg (n : ℕ) : 0 ≤ yFee n :=
  Finsupp.single_nonneg.mpr (by positivity)

@[simp]
lemma yFee_inf (n : ℕ) : yFee n infinity = 0 :=
  Finsupp.single_eq_of_ne (by intro e; cases e)

end Width

section Inscribe

/-- Write a column into panes by reading scalar pages, with sector labels
coding global v modulo 2^k. We allow sums and track the unlabelled total.

Used for Q not exceeding h at infinity. The restriction L on the global
labels is used to distinguish x columns modulo 2. -/
inductive Inscribed (B : Bead C) (V : Primary) (Q : Width) (h : ℝ) (k : ℕ)
    (L : (V.obj.ι → ℤ) → Prop) {T : Raw C.R.A} :
    (T ⟶ B.wireSec Q) → (V.obj.ι → (T ⟶ B.paneObj h k)) → Prop
  | single (u : T ⟶ B.wireSec Q)
      (v : V.obj.ι → ℤ) (hv : L v)
      (φ : V.obj.ι → LocallyConstant ArchSector ℤ)
      (code : ∀ i, V.Codes dyad k v i (φ i)) :
      Inscribed B V Q h k L u
        (fun i => u ≫ wireRead B Q h k ≫ B.paneSector h k (φ i))
  | sum {α : Type} [Fintype α] {u : α → (T ⟶ B.wireSec Q)} {x : α → _}
      (write : ∀ j, Inscribed B V Q h k L (u j) (x j)) :
      Inscribed B V Q h k L (∑ j, u j) (fun i => ∑ j, x j i)

def Recorded (B : Bead C) (V : Primary) (Q : Width) (h : ℝ) (k : ℕ)
    {T : Raw C.R.A} (x : V.obj.ι → (T ⟶ B.paneObj h k)) : Prop :=
  ∃ u : T ⟶ B.wireSec Q, Inscribed B V Q h k (fun _ => True) u x

abbrev Marked (B : Bead C) (V : Primary) {P Q : Width} (le : P ≤ Q) (h : ℝ) (k : ℕ)
    (v : V.obj.ι → ℤ) (x : V.obj.ι → (B.wireSec P ⟶ B.paneObj h k)) : Prop :=
  Inscribed B V Q h k (fun w => ∀ i, w i ≡ v i [ZMOD 2]) (B.moreWire le) x

variable {B : Bead C} {V : Primary} {Q : Width} {h : ℝ} {k : ℕ}
  {L : (V.obj.ι → ℤ) → Prop} {T : Raw C.R.A}
  {u u' : T ⟶ B.wireSec Q} {x x' : V.obj.ι → (T ⟶ B.paneObj h k)}

lemma Inscribed.recorded (hx : Inscribed B V Q h k L u x) : Recorded B V Q h k x := by
  refine ⟨u, ?_⟩
  induction hx with
  | single u v _ φ code => exact .single u v trivial φ code
  | sum _ ih => exact .sum ih

lemma Inscribed.pre {T' : Raw C.R.A} (hx : Inscribed B V Q h k L u x)
    (a : T' ⟶ T) : Inscribed B V Q h k L (a ≫ u) (fun i => a ≫ x i) := by
  induction hx with
  | single u v hv φ code =>
    simp_rw [← Category.assoc a]
    exact .single _ v hv φ code
  | sum _ ih =>
    simp_rw [Preadditive.comp_sum]
    exact .sum ih

lemma Inscribed.zero : Inscribed B V Q h k L (T := T) 0 (fun _ => 0) := by
  have hz (i : Empty) : Inscribed B V Q h k L (T := T) 0 (fun _ => 0) := i.elim
  simpa using Inscribed.sum hz

lemma Inscribed.add (hx : Inscribed B V Q h k L u x) (hx' : Inscribed B V Q h k L u' x') :
    Inscribed B V Q h k L (u + u') (fun i => x i + x' i) := by
  have hx2 (i : Bool) : Inscribed B V Q h k L (cond i u u') (cond i x x') := by
    cases i; exact hx'; exact hx
  simpa using Inscribed.sum hx2

lemma Inscribed.neg (hx : Inscribed B V Q h k L u x) :
    Inscribed B V Q h k L (-u) (fun i => - x i) := by
  simpa using hx.pre (-𝟙 T)

lemma Recorded.pre {T' : Raw C.R.A} (hx : Recorded B V Q h k x)
    (a : T' ⟶ T) : Recorded B V Q h k (fun i => a ≫ x i) := by
  obtain ⟨_,hx⟩ := hx
  exact ⟨_,hx.pre a⟩

lemma Recorded.zero : Recorded B V Q h k (T := T) (fun _ => 0) :=
  ⟨_,.zero⟩

lemma Recorded.add (hx : Recorded B V Q h k x) (hx' : Recorded B V Q h k x') :
    Recorded B V Q h k (fun i => x i + x' i) := by
  obtain ⟨_,hx⟩ := hx; obtain ⟨_,hx'⟩ := hx'
  exact ⟨_,hx.add hx'⟩

lemma Recorded.neg (hx : Recorded B V Q h k x) :
    Recorded B V Q h k (fun i => - x i) := by
  simpa using hx.pre (-𝟙 T)

lemma Recorded.sum {α : Type} [Fintype α] {x : α → V.obj.ι → (T ⟶ B.paneObj h k)}
    (hx : ∀ j, Recorded B V Q h k (x j)) :
    Recorded B V Q h k (fun i => ∑ j, x j i) := by
  choose _ hx using hx
  exact ⟨_,.sum hx⟩

end Inscribe

structure Packet (B : Bead C) (V : Primary) (r : V.obj.ι → ℂ) (v : V.obj.ι → ℤ)
    (P : Width) (h : ℝ) {I : Type} (n : I → ℕ) where
  x (a : I) (i : V.obj.ι) : B.wireSec P ⟶ B.paneObj h (g (n a))
  y (a : I) (j : letter.obj.ι) : B.wireSec P ⟶ B.paneObj h (g (n a))
  F : Width
  F_nonneg : 0 ≤ F
  U : Width
  U_inf : U infinity = h
  marks : ∀ᶠ a in comap n atTop, ∀ (Q : Width) (le : P ≤ Q),
    Q infinity ≤ h →
    P + (d (n a) : ℝ)⁻¹ • F ≤ Q →
    Marked B V le h (g (n a)) v (x a)
  records : ∀ᶠ a in comap n atTop, ∀ (W : Width),
    W infinity = h →
    U + yFee (n a) ≤ W →
    Recorded B letter W h (g (n a)) (y a)
  cheapX (i) : (C.R.lie dyad).Cheap n (fun a => am (x a i))
  tameY (j) : (C.R.lie dyad).Tame (fun a => (d (n a) : ℝ)) (fun a => am (y a j))
  cheapY (j) : (C.R.lie dyad).Cheap n (fun a =>
    (scale (n a))⁻¹ • am (y a j ≫ B.paneCrop h (g (n a)) (t (n a))))
  discrepancy (j) : (C.R.lie dyad).Ultra n (fun a =>
    (∑ i, (Y.period.symm (r i) j) • am (x a i ≫ B.paneCrop h (g (n a)) (d (n a)))) -
    (scale (n a))⁻¹ • am (y a j ≫ B.paneCrop h (g (n a)) (d (n a))))

/-! ## The expansion test -/

section Page

variable (B : Bead C) (V : Primary)

abbrev pageGo {P Q : Width} (hp : B.roof V ≤ P) (le : P ≤ Q) :
    B.sec V P ⟶ B.sec V Q :=
  ((B.book V).go hp le).raw B.x

/-- Expansion from a V page. Use when h is high enough. -/
def pageRead (Q : Width) (hq : B.roof V ≤ Q) (h : ℝ) (k : ℕ) (i : V.obj.ι) :
    B.sec V Q ⟶ B.paneObj h k :=
  pageGo B V hq (le_atHeight Q h) ≫ B.expand V i _ h k

/-- Also a page expansion, in possibly different gauge. -/
def IsPageRead (Q : Width) (hq : B.roof V ≤ Q) (h : ℝ) (k : ℕ) {A : Raw C.R.A}
    (e : V.obj.ι → (A ⟶ B.paneObj h k)) : Prop :=
  ∃ u : B.sec V Q ≅ A, ∀ i, u.hom ≫ e i = pageRead B V Q hq h k i

end Page

section Code

abbrev red (R : Realization) (m : ℕ) := Raw.baseChange (R.reduce m)

variable {R : Realization} {ι : Type} {T A U : Raw R.A}

def decode [Fintype ι] (ℓ : ι → (U ⟶ A)) (x : ι → (T ⟶ U)) : T ⟶ A :=
  ∑ i, x i ≫ ℓ i

/-- Reduction of x to precision k belongs to the page code:
decoding yields a page expanding back to x there. -/
def OnCode [Fintype ι] (k : ℕ) (e : ι → (A ⟶ U)) (ℓ : ι → (U ⟶ A))
    (x : ι → (T ⟶ U)) : Prop :=
  ∀ i, (red R (2^k)).map (decode ℓ x ≫ e i) = (red R (2^k)).map (x i)

/-- Columns split mono mod two. -/
def TwoSplit [DecidableEq ι] (x : ι → (T ⟶ A)) : Prop :=
  ∃ p : ι → ((red R 2).obj A ⟶ (red R 2).obj T),
    ∀ i j, (red R 2).map (x i) ≫ p j = if i = j then 𝟙 _ else 0

end Code

/-- Cost negligible at sublinear log radius (in g). -/
def SubG {p : Nat.Primes} (O : Ops p)
    {a b : ℕ → Type} [∀ n, Finite (a n)] [∀ n, Finite (b n)]
    (X : ∀ n, Matrix (a n) (b n) O.R) : Prop :=
  ∀ ε : ℝ, 0 < ε → Negligible id (fun n => O.cost (X n) (ε * g n))

/-- The expansion code, its integral splitting (both estimates on splitting and
identification with pages to be specified separately), and the evaluation identity. -/
structure Codec {B : Bead C} (V : Primary) {h : ℝ}
    (v : B.Evaluation 1 h) (A : ℕ → Raw C.R.A)
    (z : ∀ n, (A n).real ⟶ (B.F V).real) where
  e (n : ℕ) (i : V.obj.ι) : A n ⟶ B.paneObj h (g n)
  ℓ (n : ℕ) (i : V.obj.ι) : B.paneObj h (g n) ⟶ A n
  retract : ∀ᶠ n in atTop, ∑ i, e n i ≫ ℓ n i = 𝟙 _
  tame (i) : (C.R.lie dyad).Tame pc (fun n => am (e n i))
  eval (i) : (C.R.lie dyad).Decay pc g (fun n =>
    ((e n i).real ≫ v.E (g n) - z n ≫ (B.incF V).real ≫ B.psi V i).matrix)

/-- Supply of codecs, both cases:

* any fixed sufficiently wide page pole;
* width growing by yFee (height tight).

Here s specifies the low cutoff; u a threshold. -/
structure Codecs {B : Bead C} (V : Primary) (s : Bead.Spec) (u : Width) {h : ℝ}
    (v : B.Evaluation 1 h) : Prop where
  fixed (Q : Width) (hq : (s.on C B.x).roof V ≤ Q) (hu : u ≤ Q) (hh : Q infinity ≤ h) :
    ∃ (z : ((s.on C B.x).sec V Q).real ⟶ (B.F V).real)
      (c : Codec V v (fun _ => (s.on C B.x).sec V Q) (fun _ => z)),
      IsSplitEpi z ∧
      (∀ n, c.e n = pageRead (s.on C B.x) V Q hq h (g n)) ∧
      ∀ i, (C.R.lie dyad).Cheap id (fun n => am (c.ℓ n i))
  growing (Q : Width) (hq : (s.on C B.x).roof V ≤ Q) (hu : u ≤ Q) (hh : Q infinity = h) :
    ∃ A z, ∃ (c : Codec V v A z),
      (∀ n, IsPageRead (s.on C B.x) V (Q + yFee n)
        (hq.trans (le_add_of_nonneg_right (yFee_nonneg n))) h (g n) (c.e n)) ∧
      ∀ i, SubG (C.R.lie dyad) (fun n => am (c.ℓ n i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
