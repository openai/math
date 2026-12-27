module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.EdgeC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian

/-!
# Transport condition and fee

For a compact effective seam with first axis i and second axis j,
we will construct transport of a primary A from j to i when `Forward`.
The pole P may be at i (`atFirst = true`) or j, but is paid at that
one axis across all places. The bound `Pays` uses:

* `s` bounding the time span;
* `b` bounding thickness in the units of the paying endpoint;
* `A.edgeC q`, a constant depending only on the primary and the rational
  prime q in question. Equal to 2 at good primes.

At good q the fee can be omitted when only a single winding appears;
in particular if s ≤ log q. So only finitely many places are involved.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Common

/-- On positive thickness, the receiving cutoff (measured in the first
axis units) covers the seam and the appropriately rescaled source cutoff. -/
def Forward (E : Seam) (ci cj : ℝ) : Prop :=
  ∀ t, 0 < E t → E t ≤ Real.exp ci ∧ cj ≤ ci + t.t

def edgeOrient (E : Seam) (atFirst : Bool) : Seam :=
  if atFirst then E else E.transpose

/-- Upper bound for the span, stated on the open positive set. -/
def HasSpan (E : Seam) (s : ℝ) : Prop :=
  ∀ t u, 0 < E t → 0 < E u → t.t - u.t < s

def GaussConstant (E : Seam) : Prop :=
  ∀ t u, 0 < E t → 0 < E u → gaussChar t.g = gaussChar u.g

def SingleWinding (E : Seam) (q : Nat.Primes) : Prop :=
  ∀ t u, 0 < E t → 0 < E u → ∀ k : ℤ,
    t.t - u.t = k * Real.log q → k = 0

open Classical in
def Primary.edgeC (A : Primary) (q : Nat.Primes) : ℝ :=
  if A.obj.GoodAt q then 2 else 2 + max 0 (A.edgeExtra q)

/-- Cost criterion in the displayed bounds. -/
structure PaysWith (A : Primary) (E : Seam) (atFirst : Bool) (P : Pole) (s b : ℝ) : Prop where
  nonneg : 0 ≤ P
  pin : P.IsPin
  s_nonneg : 0 ≤ s
  b_nonneg : 0 ≤ b
  span : HasSpan E s
  height (t) : edgeOrient E atFirst t ≤ b
  arch : GaussConstant E ∨ (b * s) • Pole.H ≤ P
  finite (q : Nat.Primes) :
    A.obj.GoodAt q ∧ SingleWinding E q ∨
    (b * (s + A.edgeC q * Real.log q)) • Pole.atBase (.finite (ratPlace q)) ≤ P

/-- Cost criterion for transport. -/
def Pays (A : Primary) (E : Seam) (atFirst : Bool) (P : Pole) : Prop :=
  ∃ s b, PaysWith A E atFirst P s b

variable {A : Primary} {E E' : Seam} {w : Bool} {P P' : Pole}
variable {ci cj ci' cj' s b : ℝ} {q : Nat.Primes}

lemma Primary.edgeC_good (h : A.obj.GoodAt q) : A.edgeC q = 2 :=
  _root_.ite_eq_left h

lemma Primary.two_le_edgeC (A : Primary) (q : Nat.Primes) : 2 ≤ A.edgeC q := by
  unfold edgeC
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (le_max_left ..)

lemma Forward.mono (h : Forward E ci cj) (he : E' ≤ E) (hi : ci ≤ ci') (hj : cj' ≤ cj) :
    Forward E' ci' cj' := by
  intro t ht
  obtain ⟨h1,h2⟩ := h t (ht.trans_le (he _))
  exact ⟨(he _).trans (h1.trans (Real.exp_le_exp.mpr hi)),
    hj.trans (h2.trans (by gcongr))⟩

lemma Forward.restrict (h : Forward E ci cj) (he : E' ≤ E) : Forward E' ci cj :=
  h.mono he le_rfl le_rfl

lemma HasSpan.restrict (h : HasSpan E s) (he : E' ≤ E) : HasSpan E' s :=
  fun _ _ ht hu => h _ _ (ht.trans_le (he _)) (hu.trans_le (he _))

lemma GaussConstant.restrict (h : GaussConstant E) (he : E' ≤ E) : GaussConstant E' :=
  fun _ _ ht hu => h _ _ (ht.trans_le (he _)) (hu.trans_le (he _))

lemma SingleWinding.restrict (h : SingleWinding E q) (he : E' ≤ E) : SingleWinding E' q :=
  fun _ _ ht hu => h _ _ (ht.trans_le (he _)) (hu.trans_le (he _))

lemma edgeOrient_mono (he : E' ≤ E) : edgeOrient E' w ≤ edgeOrient E w := by
  cases w
  · intro t
    simp only [edgeOrient, Bool.false_eq_true, _root_.ite_false, Seam.toProfile_transpose,
      Profile.transpose_apply]
    exact mul_le_mul_of_nonneg_left (he _) (inv_nonneg.mpr (Real.exp_nonneg _))
  · exact he

lemma PaysWith.pays (h : PaysWith A E w P s b) : Pays A E w P := ⟨_, _, h⟩

lemma PaysWith.mono (h : PaysWith A E w P s b) (he : E' ≤ E) (hp : P ≤ P')
    (hpin : P'.IsPin) : PaysWith A E' w P' s b where
  nonneg := h.nonneg.trans hp
  pin := hpin
  s_nonneg := h.s_nonneg
  b_nonneg := h.b_nonneg
  span := h.span.restrict he
  height t := (edgeOrient_mono he _).trans (h.height t)
  arch := h.arch.imp (fun hg => hg.restrict he) (·.trans hp)
  finite q := (h.finite q).imp (fun hq => ⟨hq.1,hq.2.restrict he⟩) (·.trans hp)

lemma Pays.mono (h : Pays A E w P) (he : E' ≤ E) (hp : P ≤ P') (hpin : P'.IsPin) :
    Pays A E' w P' := by
  obtain ⟨_,_,h⟩ := h
  exact (h.mono he hp hpin).pays

lemma Pays.nonneg (h : Pays A E w P) : 0 ≤ P := by
  obtain ⟨_,_,h⟩ := h
  exact h.nonneg

lemma Pays.pin (h : Pays A E w P) : P.IsPin := by
  obtain ⟨_,_,h⟩ := h
  exact h.pin

lemma Pays.restrict (h : Pays A E w P) (he : E' ≤ E) : Pays A E' w P :=
  h.mono he le_rfl h.pin

lemma Pays.raise (h : Pays A E w P) (hp : P ≤ P') (hpin : P'.IsPin) : Pays A E w P' :=
  h.mono le_rfl hp hpin

private lemma positive {t} (ht : 0 < E.transpose t) : 0 < E (t⁻¹) := by
  rw [Seam.toProfile_transpose, Profile.transpose_apply] at ht
  exact pos_of_mul_pos_right ht (inv_nonneg.mpr (Real.exp_nonneg _))

lemma HasSpan.transpose (h : HasSpan E s) : HasSpan E.transpose s := by
  intro t u ht hu
  have hz := h _ _ (positive hu) (positive ht)
  change -u.t - -t.t < s at hz
  linarith

lemma GaussConstant.transpose (h : GaussConstant E) : GaussConstant E.transpose := by
  intro t u ht hu
  have hz := h _ _ (positive ht) (positive hu)
  change gaussChar t.g⁻¹ = gaussChar u.g⁻¹ at hz
  simpa only [map_inv, inv_inj] using hz

lemma SingleWinding.transpose (h : SingleWinding E q) : SingleWinding E.transpose q := by
  intro t u ht hu k hk
  apply h _ _ (positive hu) (positive ht)
  change -u.t - -t.t = _
  linarith

@[simp] lemma edgeOrient_transpose : edgeOrient E.transpose (!w) = edgeOrient E w := by
  cases w
  · rfl
  · exact Seam.transpose_transpose _

@[simp] lemma edgeOrient_true : edgeOrient E true = E := rfl
@[simp] lemma edgeOrient_false : edgeOrient E false = E.transpose := rfl

lemma PaysWith.transpose (h : PaysWith A E w P s b) : PaysWith A E.transpose (!w) P s b where
  nonneg := h.nonneg
  pin := h.pin
  s_nonneg := h.s_nonneg
  b_nonneg := h.b_nonneg
  span := h.span.transpose
  height := by rw [edgeOrient_transpose]; exact h.height
  arch := h.arch.imp_left GaussConstant.transpose
  finite q := (h.finite q).imp_left (fun hq => ⟨hq.1,hq.2.transpose⟩)

lemma Pays.transpose (h : Pays A E w P) : Pays A E.transpose (!w) P := by
  obtain ⟨_,_,h⟩ := h
  exact h.transpose.pays

lemma HasSpan.singleWinding (h : HasSpan E s) (hs : s ≤ Real.log q) : SingleWinding E q := by
  intro t u ht hu k hk
  have hlog : 0 < Real.log q := by
    exact Real.log_pos (by exact_mod_cast q.property.one_lt)
  have hupp : (k : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ hlog.le
    rw [one_mul, ← hk]
    exact (h _ _ ht hu).trans_le hs
  have hlow : -1 < (k : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hlog.le
    rw [neg_one_mul, ← hk, neg_lt, neg_sub]
    exact (h _ _ hu ht).trans_le hs
  have : k < 1 := by exact_mod_cast hupp
  have : -1 < k := by exact_mod_cast hlow
  omega

open Filter Topology in
lemma HasSpan.of_le (h : ∀ t u, 0 < E t → 0 < E u → t.t - u.t ≤ s) : HasSpan E s := by
  intro t u ht hu
  obtain ⟨_,_,he⟩ := E.smooth
  have hf : Continuous (E.signal t.g) := (he.decay.smooth _).continuous
  have hevt : ∀ᶠ x in 𝓝[>] t.t, 0 < E.signal t.g x :=
    hf.continuousAt.continuousWithinAt.eventually
      (lt_mem_nhds (mul_pos (Real.exp_pos _) ht))
  obtain ⟨x,hx,hx'⟩ := (hevt.and self_mem_nhdsWithin).exists
  have hx : 0 < E ⟨x,t.g⟩ := pos_of_mul_pos_right hx (Real.exp_nonneg _)
  exact (sub_lt_sub_right hx' _).trans_le (h _ _ hx hu)

lemma HasSpan.of_Icc {a b : ℝ} (h : ∀ t, 0 < E t → t.t ∈ Set.Icc a b) :
    HasSpan E (b-a) :=
  of_le fun _ _ ht hu => sub_le_sub (h _ ht).2 (h _ hu).1

lemma HasSpan.mono {s' : ℝ} (h : HasSpan E s) (hs : s ≤ s') : HasSpan E s' :=
  fun _ _ ht hu => (h _ _ ht hu).trans_le hs

lemma HasSpan.compact (h : HasSpan E s) (he : 0 ≤ E) : E.Compact := by
  by_cases h0 : ∃ t, 0 < E t
  · obtain ⟨t,ht⟩ := h0
    refine ⟨|t.t|+s, fun u hu => ?_⟩
    have hu : 0 < E u := lt_of_le_of_ne (he _) (Ne.symm hu)
    rw [abs_le]
    constructor <;> linarith [h _ _ ht hu, h _ _ hu ht, abs_le.mp (le_refl |t.t|)]
  · exact ⟨0, fun t ht => (h0 ⟨t, lt_of_le_of_ne (he _) (Ne.symm ht)⟩).elim⟩

lemma Pays.compact (h : Pays A E w P) (he : 0 ≤ E) : E.Compact := by
  obtain ⟨_,_,h⟩ := h
  exact h.span.compact he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
