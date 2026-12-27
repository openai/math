module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BNLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Deep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.BoseAPI

/-!
# Pressure bounds and worlds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

/-- `Cap z f g b d`: at most `d` increment, in the limit, over the baseline `b`. -/
def Cap {ι : Type} (z : Zoom ι) (f g : ι → EReal) (b : ι → ℝ) (d : ℝ) : Prop :=
  ∀ a, d < a → ∀ᶠ i in z.ul, f i ≤ g i + ↑(b i + a)

namespace Cap

variable {ι : Type} {z : Zoom ι} {f g h : ι → EReal} {b c : ι → ℝ} {d e : ℝ}

lemma mono (w : Cap z f g b d) (l : d ≤ e) : Cap z f g b e :=
  fun a h => w a (lt_of_le_of_lt l h)

lemma of_limit {k : ι → ℝ} (l : Tendsto k z.ul (𝓝 d))
    (w : ∀ᶠ i in z.ul, f i ≤ g i + ↑(b i + k i)) :
    Cap z f g b d := by
  intro a ha
  filter_upwards [w,l.eventually_le_const ha] with i hi le
  exact hi.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl le)))

lemma of_le_base (w : ∀ᶠ i in z.ul, f i ≤ g i + ↑(b i)) :
    Cap z f g b 0 :=
  .of_limit tendsto_const_nhds (by simpa)

lemma of_le (w : f ≤ᶠ[z.ul] g) : Cap z f g 0 0 :=
  .of_le_base (by simpa [EventuallyLE] using w)

lemma refl (z : Zoom ι) (f : ι → EReal) : Cap z f f 0 0 :=
  .of_le (by exact Eventually.of_forall fun _ => le_rfl)

lemma trans (w : Cap z f g b d) (v : Cap z g h c e) :
    Cap z f h (b+c) (d+e) := by
  intro a ha
  let x := (a+d-e)/2
  have xd : d < x := by dsimp [x]; linarith
  have ye : e < a-x := by dsimp [x]; linarith
  filter_upwards [w _ xd,v _ ye] with i we ve
  apply (we.trans (add_le_add ve le_rfl)).trans
  rw [add_assoc, ← EReal.coe_add, Pi.add_apply]
  rw [show c i + (a - x) + (b i + x) = b i + c i + a by ring]

lemma trans_zero (w : Cap z f g b d) (v : Cap z g h 0 0) :
    Cap z f h b d := by simpa using w.trans v

lemma zero_trans (w : Cap z f g 0 0) (v : Cap z g h b d) :
    Cap z f h b d := by simpa using w.trans v

lemma congr {f' g'} (w : Cap z f g b d) (a : f =ᶠ[z.ul] f') (r : g =ᶠ[z.ul] g') :
    Cap z f' g' b d :=
  (Cap.of_le a.symm.le).zero_trans (w.trans_zero (.of_le r.le))

lemma of_all_gt (w : ∀ d' : ℝ, d < d' → Cap z f g b d') :
    Cap z f g b d := by
  intro a ha
  obtain ⟨x,hx,hxa⟩ := exists_between ha
  exact w x hx a hxa

end Cap

abbrev Row := Pair Point × ℕ
def loc (r : Row) : Pair Point := r.1
abbrev Tape (K L : Type) [CommSemiring K] := Bose Point Row K L
abbrev Vec (K L : Type) [CommSemiring K] := Signal Row K L

/-- Sample at a single index. -/
structure Shot (K : Type) [NontriviallyNormedField K] where
  L : Type
  [finite : Finite L]
  p : Flat.TF Point K
  bg : Factor Point K L

attribute [instance] Shot.finite

/-- Setting to take ultrafilter limits; worlds are ordered by incorporating more taps.
Each `v` has fixed label-types, tensor functional samples and background factors. -/
structure View {ι : Type} (K : Type) [NontriviallyNormedField K] (z : Zoom ι) where
  s : ι → Shot K
  ok : ∀ᶠ i in z.ul, LocalTF (z.t i) (s i).p

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι}

@[ext] structure World (v : View K z) where
  t : ∀ i, Tape K (v.s i).L

abbrev Run (v : View K z) := ∀ i, Vec K (v.s i).L
abbrev Sym (v : View K z) := ∀ i, (v.s i).L → K

variable {v : View K z}

def sym (v : View K z) : Sym v →ₐ[K] Run v where
  toFun a i := Signal.C (a i)
  map_add' _ _ := by ext i : 1; simp
  map_zero' := by ext i : 1; simp
  map_mul' _ _ := by ext i : 1; simp
  map_one' := by ext i : 1; simp
  commutes' _ := by
    ext i l : 2
    simp [MvPolynomial.algebraMap_eq]

@[simp] lemma sym_apply (a : Sym v) (i) : sym v a i = Signal.C (a i) := rfl

lemma scalar_signal (c : K) (i) :
    algebraMap K (Run v) c i = Signal.C (fun _ => c) := by
  rw [← AlgHom.commutes (sym v)]
  rfl

def tap (x : Run v) (a : ι → Pair Point) : World v := ⟨fun i => [(x i,a i)]⟩

namespace World

variable {w r s : World v}

instance : Preorder (World v) where
  le a b := ∀ᶠ i in z.ul, a.t i ⊆ b.t i
  le_refl _ := .of_forall fun _ => List.Subset.refl _
  le_trans _ _ _ h k := (h.and k).mono fun _ p => List.Subset.trans p.1 p.2

lemma le : w ≤ r ↔ ∀ᶠ i in z.ul, w.t i ⊆ r.t i := Iff.rfl

instance : OrderBot (World v) where
  bot := ⟨fun _ => []⟩
  bot_le _ := le.mpr (.of_forall fun _ => List.nil_subset _)

instance : Append (World v) where
  append a b := ⟨fun i => a.t i ++ b.t i⟩

@[simp] lemma bot_t (i) : (⊥ : World v).t i = [] := rfl
@[simp] lemma tap_t (x : Run v) (a) (i) : (tap x a).t i = [(x i,a i)] := rfl
@[simp] lemma append_t (w r : World v) (i) : (w ++ r).t i = w.t i ++ r.t i := rfl
@[simp] lemma append_bot (w : World v) : w ++ ⊥ = w := by ext; simp
@[simp] lemma bot_append (w : World v) : ⊥ ++ w = w := by ext; simp

lemma assoc (w r s : World v) : w ++ r ++ s = w ++ (r ++ s) := by ext; simp

lemma left : w ≤ w ++ r :=
  le.mpr (.of_forall fun _ _ h => List.mem_append_left _ h)

lemma right : r ≤ w ++ r :=
  le.mpr (.of_forall fun _ _ h => List.mem_append_right _ h)

lemma lub (h : w ≤ s) (k : r ≤ s) : w ++ r ≤ s := by
  rw [le] at *
  filter_upwards [h,k] with i l r _ h
  exact (List.mem_append.mp h).elim (fun h => l h) (fun h => r h)

lemma both {t : World v} (h : w ≤ r) (k : s ≤ t) : w ++ s ≤ r ++ t :=
  lub (h.trans left) (k.trans right)

lemma tap_le {x : Run v} {a} : tap x a ≤ w ↔ ∀ᶠ i in z.ul, (x i,a i) ∈ w.t i := by
  simp [le]

def vars (w : World v) (i) := Bose.vars (w.t i)

lemma finite (w : World v) (i) : (w.vars i).Finite := Bose.finite_vars _

@[simp] lemma append_vars (w r : World v) (i) :
    (w ++ r).vars i = w.vars i ∪ r.vars i :=
  Bose.vars_append _ _

@[simp] lemma tap_vars (x : Run v) (a) (i) :
    (tap x a).vars i = Signal.vars (x i) := by simp [vars]

def factor (w : World v) (i) : Factor Point K (v.s i).L :=
  Bose.fac (z.t i) loc (w.t i)

def joint (w : World v) (i) : Factor Point K (v.s i).L :=
  (v.s i).bg * w.factor i

@[simp] lemma bot_factor (i) : (⊥ : World v).factor i = 1 := Bose.fac_nil _ _
@[simp] lemma bot_joint (i) : (⊥ : World v).joint i = (v.s i).bg := by simp [joint]

lemma joint_append {i} (h : Disjoint (s.vars i) (w.vars i)) :
    (s ++ w).joint i = w.joint i * s.factor i := by
  unfold joint factor
  rw [append_t, Bose.fac_append _ _ h]
  ac_rfl

def price (w : World v) (i : ι) : EReal :=
  (w.joint i).price (v.s i).p

lemma price_mono (h : w ≤ r) : w.price ≤ᶠ[z.ul] r.price := by
  filter_upwards [le.mp h] with i h
  exact Bose.price_mono _ _ _ _ h

lemma cap (h : w ≤ r) : Cap z w.price r.price 0 0 :=
  .of_le (price_mono h)

def Sound (w : World v) : Prop :=
  ∀ᶠ i in z.ul, (w.joint i).Bdd (v.s i).p

end World

open World

variable {w r s : World v} {b c : ι → ℝ} {d e : ℝ}

/-- Cost of extending `w` with taps `s`. -/
def Toll (w s : World v) (b : ι → ℝ) (d : ℝ) : Prop :=
  Cap z (s ++ w).price w.price b d

namespace Toll

lemma weaken (h : Toll w s b d) (l : d ≤ e) : Toll w s b e :=
  Cap.mono h l

lemma of_le (h : s ≤ w) : Toll w s 0 0 :=
  cap (lub h le_rfl)

lemma of_smaller (h : Toll w s b d) (l : r ≤ s ++ w) : Toll w r b d :=
  (cap (lub l right)).zero_trans h

lemma sound (h : Toll w s b d) (hw : w.Sound) : (s ++ w).Sound := by
  obtain ⟨a,ha⟩ := exists_gt d
  filter_upwards [hw,price_mono (right (w := s) (r := w)),h a ha] with i ok lo hi
  have nb : w.price i ≠ ⊥ := ok.ne_bot
  have nt : w.price i ≠ ⊤ := ok.ne_top
  exact ⟨ne_bot_of_le_ne_bot nb lo,
    ne_top_of_le_ne_top (EReal.add_ne_top nt (EReal.coe_ne_top _)) hi⟩

lemma before (h : Toll (s ++ w) r c e) (k : Toll w s b d) :
    Toll w (r ++ s) (c+b) (e+d) := by
  rw [Toll, assoc]
  exact Cap.trans h k

lemma both_free (h : Toll (s ++ w) r c 0) (k : Toll w s b 0) :
    Toll w (r ++ s) (c+b) 0 := by simpa using h.before k

lemma drop (h : Toll (s ++ w) r b d) (k : Toll w s 0 0) :
    Toll w r b d := by
  simpa using (h.before k).of_smaller (show r ≤ _ from left.trans left)

end Toll

/-- Lower bound on the cost. -/
def Bill (w s : World v) (b : ι → ℝ) : Prop :=
  Cap z w.price (s ++ w).price (-b) 0

lemma Bill.free (w s : World v) : Bill w s 0 := by
  rw [Bill, neg_zero]
  exact cap right

lemma Bill.before (h : Bill (s ++ w) r c) (k : Bill w s b) :
    Bill w (r ++ s) (c+b) := by
  rw [Bill, assoc, neg_add_rev]
  simpa using Cap.trans k h

lemma Toll.peel (h : Toll (s ++ w) r b d)
    (k : Toll w s c 0) (l : Bill (r ++ w) s c) :
    Toll w r b d := by
  have c₁ := h.before k
  have c₂ : s ++ (r ++ w) ≤ r ++ s ++ w :=
    lub (right.trans left) (lub (left.trans left) right)
  have e := Cap.trans l ((cap c₂).zero_trans c₁)
  rw [show -c+(b+c) = b by abel, add_zero, zero_add] at e
  exact e

/-- Universally free auxiliary taps. -/
def Free (w s : World v) : Prop :=
  ∀ ⦃r⦄, w ≤ r → Toll r s 0 0

namespace Free

lemma mono (h : Free w s) (l : w ≤ r) : Free r s :=
  fun _ le => h (l.trans le)

lemma toll (h : Free w s) : Toll w s 0 0 := h le_rfl

lemma of_le (l : s ≤ w) : Free w s :=
  fun _ le => Toll.of_le (l.trans le)

lemma self (w : World v) : Free w w := .of_le le_rfl

lemma append (h : Free w r) (k : Free w s) : Free w (r ++ s) := by
  intro t l
  simpa using (h (l.trans right)).before (k l)

/-- To prove taps free one may import previously free taps as premises. -/
lemma import_taps (h : Free w s)
    (k : ∀ t : World v, w ≤ t → s ≤ t → Toll t r 0 0) : Free w r := by
  intro t l
  exact (k _ (l.trans right) left).drop (h l)

end Free

/-- `Peel S w r`: one can transfer cost estimates at `r` back to `w` for goals
using variables in `S`, and even if supported off just some finite obstruction.
This flexibility allows new goals in fresh variables of their own. -/
def Peel (S : ι → Set Row) (w r : World v) : Prop :=
  w ≤ r ∧ ∃ R : ι → Set Row,
    (∀ i, (R i).Finite) ∧ (∀ᶠ i in z.ul, Disjoint (S i) (R i)) ∧
    ∀ t : World v, (∀ᶠ i in z.ul, Disjoint (t.vars i) (R i)) →
      ∀ ⦃b d⦄, Toll r t b d → Toll w t b d

namespace Peel

variable {S : ι → Set Row}

lemma le (p : Peel S w r) : w ≤ r := p.1

lemma refl : Peel S w w :=
  ⟨le_rfl, fun _ => ∅, fun _ => Set.finite_empty, by simp, fun _ _ _ _ => id⟩

lemma trans (p : Peel S w r) (q : Peel S r s) : Peel S w s := by
  rcases p with ⟨l,R,f,d,k⟩
  rcases q with ⟨l',R',f',d',k'⟩
  refine ⟨l.trans l', fun i => R i ∪ R' i, fun i => (f i).union (f' i), ?_, ?_⟩
  · simpa [Set.disjoint_union_right] using d.and d'
  · intro t e b a h
    simp only [Set.disjoint_union_right, eventually_and] at e
    exact k t e.1 (k' t e.2 h)

lemma toll (p : Peel S w r) (v : ∀ i, s.vars i ⊆ S i)
    (h : Toll r s b d) : Toll w s b d := by
  obtain ⟨_,R,_,dis,k⟩ := p
  exact k s (dis.mono fun i hi => hi.mono_left (v i)) h

lemma tap {x : Run v} {a} (p : Peel (fun i => Signal.vars (x i)) w r)
    (h : Toll r (BN.tap x a) b d) : Toll w (BN.tap x a) b d :=
  p.toll (by simp) h

end Peel

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
