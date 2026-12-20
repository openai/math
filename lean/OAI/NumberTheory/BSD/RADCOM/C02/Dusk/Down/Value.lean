module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxPrice
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Heights
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Saturate

/-!
# Box-request price

The available tests after branch records are encoded by two heights:
the maximum of the site profiles and the maximum including the branch
depth. The box-copy service buys the next *stamp* for the corresponding
height increment; then branch insertion at that site costs the remaining
height increment. This proves insertion bounds; the quote is then exact
by a saturation argument.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Down

open Filter MeasureTheory OAI.NumberTheory.RankCircuits Spectrum Momentum Topology
open scoped RealInnerProductSpace

open NumberField OAI.NumberTheory.HeckeWeil

section Geometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {p : Nat.Primes} (Ω : Set E)

structure Sky where
  h : E → ℝ
  j : E → ℝ
  le (u : E) : h u ≤ j u
  ih : IntegrableOn h Ω (Λ _)
  ij : IntegrableOn j Ω (Λ _)

namespace Sky

variable {Ω} (a b : Sky Ω)

def extend : Sky Ω where
  h u := max (a.h u) (b.h u)
  j u := max (a.j u) (b.j u)
  le u := max_le_max (a.le u) (b.le u)
  ih := a.ih.sup b.ih
  ij := a.ij.sup b.ij

def dueAt (G q : ℝ) (u : E) :=
  G * (b.h u - a.h u)⁺ + q * (b.j u - a.j u)⁺

def due (G q : ℝ) := ∫ u in Ω, a.dueAt b G q u ∂Λ _

lemma int (G q : ℝ) : IntegrableOn (a.dueAt b G q) Ω (Λ _) :=
  ((b.ih.sub a.ih).pos_part.const_mul _).add ((b.ij.sub a.ij).pos_part.const_mul _)


lemma roll_due (c : Sky Ω) (G q : ℝ) :
    a.due (b.extend c) G q = a.due b G q + (a.extend b).due c G q := by
  rw [due,due,due, ← integral_add (int ..) (int ..)]
  refine integral_congr_ae ?_
  filter_upwards with u
  simp only [dueAt,extend]
  have e (x y z : ℝ) : (max y z - x)⁺ = (y-x)⁺ + (z - max x y)⁺ := by
    simp only [posPart_def]
    grind
  rw [e,e (a.j u)]
  ring

def rel (Ω : Set E) (l : E → ℝ) (x : E) :=
  Ω.indicator fun u => l u - ⟪x,u⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
lemma rel_max (Ω : Set E) (l r : E → ℝ) (x : E) :
    rel Ω (fun u => max (l u) (r u)) x = fun u => max (rel Ω l x u) (rel Ω r x u) := by
  funext u
  simp only [rel,Set.indicator]
  split
  · exact (max_sub_sub_right ..).symm
  · exact (max_self _).symm

variable [BorelSpace E] (sh : Shell p Ω)

def spike (x : E) {f : E → ℝ} (i : Licit f) : Sky Ω where
  h u := ⟪x,u⟫
  j u := ⟪x,u⟫ + (f u)⁺
  le _ := le_add_of_nonneg_right (posPart_nonneg _)
  ih := sh.inner_int _
  ij := (sh.inner_int _).add (Integrable.integrableOn i)


include sh

lemma rel_ok {l : E → ℝ} (i : IntegrableOn l Ω (Λ _)) (x : E) :
    Licit (rel Ω l x) :=
  .of_int ((integrable_indicator_iff sh.meas).mpr (i.sub (sh.inner_int _)))


lemma bill_eq (K : Type) [Field K] [NumberField K] (M q : ℕ)
    {x : E} (hx : ∀ u, ⟪x,u⟫ ≤ a.h u) (y : E) :
    bill p K M q Ω (y-x) (rel Ω a.h x) (rel Ω a.j x) =
      a.due (spike sh y .zero) (gamma p K M q) q := by
  unfold bill due
  refine setIntegral_congr_fun sh.meas ?_
  intro u hu
  simp only [rel,Set.indicator_of_mem hu,dueAt,spike,inner_sub_left,
    Pi.zero_apply,posPart_zero,add_zero]
  rw [max_eq_right (sub_le_sub_right (a.le u) _),
    posPart_eq_self.mpr (sub_nonneg.mpr (hx u)),
    posPart_eq_self.mpr (sub_nonneg.mpr ((hx u).trans (a.le u))),
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

lemma due_spike (G q : ℝ) (y : E) {f : E → ℝ} (i : Licit f) (w : Within Ω f) :
    a.due (spike sh y i) G q =
    a.due (spike sh y .zero) G q + q * ∫ u, ((f u)⁺ - (rel Ω a.j y u)⁺)⁺ ∂Λ _ := by
  have j := rel_ok sh a.ij y
  have r : IntegrableOn (fun u => ((f u)⁺ - (rel Ω a.j y u)⁺)⁺) Ω (Λ _) :=
    (Integrable.sub i j).pos_part.integrableOn

  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ω),
    ← integral_const_mul, due, due, ← integral_add (int ..) (r.const_mul _)]
  · refine setIntegral_congr_fun sh.meas ?_
    intro u hu
    simp only [rel,Set.indicator_of_mem hu,dueAt,spike,Pi.zero_apply,posPart_zero,add_zero]
    rw [add_assoc, ← mul_add]
    congr 2
    simp only [posPart_def]
    grind
  · filter_upwards [w] with u hu he
    rw [posPart_eq_zero.mpr (hu he),
      posPart_eq_zero.mpr (sub_nonpos.mpr (posPart_nonneg _))]

end Sky
end Geometry

open Sky

variable {S : Scene} (F : Frame S) {p : Nat.Primes}
  {K : Type} [Field K] [NumberField K]
  (σ : K →+* Cp p) {M : ℕ} (q : ℕ)
  {Ω : Set F.M} (sh : Shell p Ω)

section
variable {α : Type} (z : α → 𝓞 K)

structure Holds (l : Ledger S p α) (a : Sky Ω) : Prop where
  ax (x : F.M) (k : ℕ) :
    axes F p x z k (rel Ω a.h x) ≤ l + stamp S p (F.site x) z
  br (x : F.M) :
    branch F σ x z q (rel Ω a.j x) ≤ l + stamp S p (F.site x) z
  anchor : ∃ x : F.M, (∀ u, ⟪x,u⟫ ≤ a.h u) ∧ stamp S p (F.site x) z ≤ l

variable [IsGalois ℚ K] [Finite α] [Nonempty α]
  [DigitAPI] [BranchAPI]

lemma holds_spike (y : F.M) {f} (i : Licit f) :
    Holds F σ q z (branch F σ y z q f) (spike sh y i) := by
  have b := (branchLaw F σ).stamp y z q i
  refine ⟨?_, ?_, y, fun _ => le_rfl, b⟩
  · intro x k
    refine (axes_move F p y x z k .zero (rel_ok sh (spike sh y i).ih x) ?_).trans ?_
    · filter_upwards with u
      simp only [rel,spike,Set.indicator,inner_sub_left,Pi.zero_apply,posPart_zero]
      split
      · rw [zero_sub, neg_sub]
        exact le_posPart _
      · exact posPart_nonneg _
    · rw [axes_zero]
      exact add_le_add_left b _
  · intro x
    refine (branchLaw F σ).move y x z q i (rel_ok sh (spike sh y i).ij x) ?_
    filter_upwards with u
    simp only [rel,spike,Set.indicator,inner_sub_left]
    split
    · exact le_trans (le_of_eq (by abel)) (le_posPart _)
    · exact posPart_nonneg _

variable {F σ q z}
namespace Holds
variable {l m : Ledger S p α} [Token m] {a b : Sky Ω}

include sh in
lemma union (hl : Holds F σ q z l a) (hm : Holds F σ q z m b) :
    Holds F σ q z (l+m) (a.extend b) := by
  obtain ⟨y,e,t⟩ := hl.anchor
  refine ⟨?_, ?_, y, fun u => (e u).trans (le_max_left ..),
    t.trans (le_add_of_nonneg_right (token_nn _))⟩
  · intro x k
    simp only [Sky.extend,rel_max]
    rw [← axes_join F p x z k (rel_ok sh a.ih x) (rel_ok sh b.ih x)]
    refine (add_le_add (hl.ax x k) (hm.ax x k)).trans ?_
    rw [add_add_add_comm,token_sq]
  · intro x
    simp only [Sky.extend,rel_max]
    rw [← (branchLaw F σ).join x z q (rel_ok sh a.ij x) (rel_ok sh b.ij x)]
    refine (add_le_add (hl.br x) (hm.br x)).trans ?_
    rw [add_add_add_comm,token_sq]

variable [BoxCopyAPI] [Token l] (dvd : p.val ^ q ∣ M) (fit : Fits M z)
include dvd fit

omit [DigitAPI] [BranchAPI] in
lemma postStamp (hl : Holds F σ q z l a) (y : F.M) :
    Deal l (stamp S p (F.site y) z) (a.due (spike sh y .zero) (gamma p K M q) q) := by
  obtain ⟨x,e,t⟩ := hl.anchor
  apply Purse.closed
  intro ε hε
  obtain ⟨k,h⟩ := boxCopy F σ dvd sh x y (rel_ok sh a.ih x) (rel_ok sh a.ij x) hε
  refine (h z fit).trans ?_
  rw [bill_eq _ sh _ _ _ e,add_assoc l, ← map_add]
  have cheap := add_le_token (hl.ax x k) (hl.br x)
  exact add_le_add_left (cheap.trans (add_le_token le_rfl t)) _

omit [DigitAPI] in
lemma addSpike (hl : Holds F σ q z l a) (y : F.M) {f} (i : Licit f) (w : Within Ω f) :
    Deal l (l + branch F σ y z q f)
      (a.due (spike sh y i) (gamma p K M q) q) := by
  rw [due_spike _ _ _ _ _ _ w]
  refine ((hl.postStamp sh dvd fit y).keep.trans ?_).keep
  apply Deal.before _ (hl.br y)
  exact Deal.after ((branchLaw F σ).pay y z q (rel_ok sh a.ij y) i)
    (le_add_of_nonneg_left (token_nn _))

def skyOf {s : Span F.M} (hs : s.OK Ω) : Sky Ω :=
  (spike sh s.x hs.1).extend (spike sh s.y hs.2.1)

lemma addSky (hl : Holds F σ q z l a) {s : Span F.M} (hs : s.OK Ω) :
    Deal l (l + s.tag F σ q z)
      (a.due (skyOf sh hs) (gamma p K M q) q) := by
  have h := hl.union sh (holds_spike F σ q sh z s.x hs.1)
  rw [skyOf, roll_due, Span.tag, ← add_assoc]
  exact (hl.addSpike sh dvd fit s.x hs.1 hs.2.2.1).trans
    (h.addSpike sh dvd fit s.y hs.2.1 hs.2.2.2)

end Holds
end

variable [DigitAPI] [BranchAPI] [BoxCopyAPI] [IsGalois ℚ K]

include sh in
lemma insertion (dvd : p.val ^ q ∣ M)
    {α : Type} [Finite α] [Nonempty α] {z : α → 𝓞 K} (fit : Fits M z)
    {a b : Span F.M} (ha : a.OK Ω) (hb : b.OK Ω) :
    Deal (a.tag F σ q z) (a.tag F σ q z + b.tag F σ q z) (a.extra b p K M q Ω) :=
  ((holds_spike F σ q sh z a.x ha.1).union sh
    (holds_spike F σ q sh z a.y ha.2.1)).addSky sh dvd fit hb

omit [DigitAPI] [BranchAPI] [BoxCopyAPI] [IsGalois ℚ K] in
lemma launch {a : Span F.M} (ha : a.OK Ω) :
    (spike sh a.x .zero).due (Holds.skyOf sh ha) (gamma p K M q) q =
      a.quote p K M q Ω := by
  let G := gamma p K M q
  calc
    _ = ∫ u in Ω, (G * a.h u + q * a.j u) - (G + q) * ⟪a.x,u⟫ ∂Λ _ := by
      unfold due
      refine integral_congr_ae ?_
      filter_upwards with u
      have e : ⟪a.x,u⟫ ≤ a.h u := le_max_left ..
      simp only [dueAt,spike,Pi.zero_apply,posPart_zero,add_zero]
      change G * (a.h u - _)⁺ + q * (a.j u - _)⁺ = _
      rw [posPart_eq_self.mpr (sub_nonneg.mpr e),
        posPart_eq_self.mpr (sub_nonneg.mpr (e.trans (a.h_le_j u)))]
      ring
    _ = _ := by
      have i : IntegrableOn (fun u => G * a.h u + q * a.j u) Ω (Λ _) :=
        ((a.integrable_h sh).const_mul _).add ((ha.integrable_j sh).const_mul _)
      rw [integral_sub i
        ((sh.inner_int _).const_mul _), integral_const_mul, sh.inner_zero,mul_zero,sub_zero]
      rfl


variable [NeZero M]
local notation "readBox" => (Tile.read : Tile.Box K M → _)

omit [DigitAPI] [BranchAPI] [BoxCopyAPI] [IsGalois ℚ K] in
lemma markBox (s : S.Site) : stamp S p s readBox = stamp S p s id :=
  stamp_congr _ _ _ fun _ _ => Tile.read_inj.eq_iff

include sh in
lemma upper (d : Day S p) (dvd : p.val ^ q ∣ M) {a : Span F.M} (ha : a.OK Ω) :
    cost d (a.tag F σ q readBox) ≤ ↑(a.quote p K M q Ω) := by
  have h := (holds_spike F σ q sh readBox a.x .zero).addSky sh dvd (fits_read K M) ha
  rw [launch, (branchLaw F σ).zero, markBox] at h
  have g := cost_mono d ((le_add_of_nonneg_left (token_nn _)).trans h)
  rwa [cost_cash, cost_stamp_id, zero_add] at g

omit [DigitAPI] [BranchAPI] [BoxCopyAPI] in
lemma fee_dom (G q r h j : ℝ) (hr : 0 ≤ r) :
    |(G + q) * r - (G * (r - h)⁺ + q * (r - j)⁺)| ≤ |G| * |h| + |q| * |j| := by
  have s (t : ℝ) : |r - (r - t)⁺| ≤ |t| := by
    simp only [abs_eq_max_neg,posPart_def]
    grind
  rw [add_mul,add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (s _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (s _) (abs_nonneg _))

include sh in
lemma lower (d : Day S p) (dvd : p.val ^ q ∣ M) {a : Span F.M} (ha : a.OK Ω) :
    ↑(a.quote p K M q Ω) ≤ cost d (a.tag F σ q readBox) := by
  let G := gamma p K M q
  unfold Span.quote
  refine saturate F d sh 0 _ _ (G + q) ?_
    (fun v u => G * (|⟪v,u⟫| - a.h u)⁺ + q * (|⟪v,u⟫| - a.j u)⁺) ?_ ?_
    (fun u => |G| * |a.h u| + |(q:ℝ)| * |a.j u|) ?_
    (fun _ _ _ => fee_dom _ _ _ _ _ (abs_nonneg _)) ?_
  · unfold G gamma
    rw [Tile.log_card_box, sub_add_cancel]
    rfl
  · intro v
    have i := (sh.inner_int v).abs
    exact ((i.sub (a.integrable_h sh)).pos_part.const_mul _).add
      ((i.sub (ha.integrable_j sh)).pos_part.const_mul _)
  · intro v
    rw [zero_add, zero_sub]
    let b : Span F.M := ⟨v,-v,0,0⟩
    have hb : b.OK Ω := ⟨.zero,.zero,.zero _,.zero _⟩
    have e : b.tag F σ q readBox =
        stamp S p (F.site v) id + stamp S p (F.site (-v)) id := by
      simp only [Span.tag,b,(branchLaw F σ).zero,markBox]
    rw [← e]
    refine le_trans (le_add_of_nonneg_left (token_nn (a.tag F σ q readBox))) ?_
    refine Deal.more (insertion F σ q sh dvd (fits_read K M) ha hb) (le_of_eq ?_)
    unfold Span.extra
    have eh : ∀ u, b.h u = |⟪v,u⟫| := by
      simp only [b,Span.h,inner_neg_left,abs_eq_max_neg,implies_true]
    have ej : ∀ u, b.j u = b.h u := by simp [Span.j,Span.h,b]
    simp only [ej,eh,G]
  · exact ((a.integrable_h sh).abs.const_mul _).add ((ha.integrable_j sh).abs.const_mul _)
  · intro u _
    refine ⟨a.j u, fun v hv => ?_⟩
    rw [posPart_eq_self.mpr (sub_nonneg.mpr hv),
      posPart_eq_self.mpr (sub_nonneg.mpr ((a.h_le_j u).trans hv))]
    unfold G
    ring

public theorem boxPriceService : BoxPriceAPI where
  cost_tag F _ _ _ _ _ σ d _ q _ dvd _ sh _ ha :=
    le_antisymm (upper F σ q sh d dvd ha) (lower F σ q sh d dvd ha)
  tag_extra F _ _ _ _ _ σ _ q dvd _ _ _ _ fit _ sh _ _ ha hb :=
    insertion F σ q sh dvd fit ha hb

end OAI.NumberTheory.BSD.RADCOM.Dusk.Down
