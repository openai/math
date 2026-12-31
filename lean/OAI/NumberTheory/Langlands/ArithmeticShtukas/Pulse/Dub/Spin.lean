module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Deck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Source
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.SpinAPI
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Contact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Harvest
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Rhythm
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Fee calculus and Ember transport
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

open TimeGroup _root_.MeasureTheory
open scoped Analysis.Langlands.Frobenius ENNReal

private lemma square {A : Type} [SeminormedAddCommGroup A] (x y : A) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  have h : ‖x+y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [norm_add_le x y,norm_nonneg (x+y),sq_nonneg (‖x‖-‖y‖)]
  simpa [ENNReal.ofReal_add (by positivity : 0 ≤ ‖x‖^2) (by positivity : 0 ≤ ‖y‖^2),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using ENNReal.ofReal_le_ofReal h

private lemma swell (M : UDual E.G → Measure ℝ) {f g : TimeGroup E.G → ℂ}
    (hf : Integrable f (kappa E.G)) (hg : Integrable g (kappa E.G)) :
    spectralEnergy M (f+g) ≤ 2 * (spectralEnergy M f + spectralEnergy M g) := by
  simp only [spectralEnergy_eq]
  rw [← mul_add,mul_left_comm 2,← ENNReal.tsum_add,← ENNReal.tsum_mul_left (a := 2)]
  gcongr 1
  apply ENNReal.tsum_le_tsum
  intro ρ
  rw [← mul_add,mul_left_comm 2]
  gcongr 1
  rw [← lintegral_add_left ((continuous_sample hf ρ).enorm.measurable.pow_const _),
    ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono fun t => by rw [sample_add hf hg]; exact square ..

private def vol (f : Profile E.G) := Price.energy E f

private lemma scale (c : NNReal) (f : Profile E.G) :
    (vol (c • f)).toReal = (c : ℝ)^2 * (vol f).toReal := by
  have e : (fun z => ((c • f) z : ℂ)) = (c : ℂ) • (fun z => (f z : ℂ)) := by
    ext; simp
  unfold vol Price.energy
  rw [e,spectralEnergy_smul,ENNReal.toReal_mul,ENNReal.toReal_pow]
  simp

lemma fee_scale (c : NNReal) (f : Profile E.G) :
    fee (c • f) = (c : ℝ)^2 * fee f := by
  rw [fee,Profile.signal_smul]
  exact scale _ _

private lemma left (f : Profile E.G) (a : TimeGroup E.G) :
    vol (f.left a) = vol f :=
  spectralEnergy_mul_left _ f.integrable.ofReal a⁻¹

lemma fee_left (f : Profile E.G) (a : TimeGroup E.G) :
    fee (f.left a) = exp a.1.toAdd * fee f := by
  change (vol ((f.left a).weight (1/2))).toReal = _ * (vol (f.weight (1/2))).toReal
  rw [Profile.weight_left,scale,left,coe_toNNReal _ (exp_pos _).le,pow_two,← exp_add]
  ring_nf

set_option backward.isDefEq.respectTransparency.types false in
lemma fees (fin : ∀ f : Profile E.G, f.Step → Price.energy E f.signal ≠ ⊤) : Fees E where
  smul c _ := fee_scale c _
  add := by
    intro f g hf hg
    have h : Price.energy E (f+g).signal ≤
        2 * (Price.energy E f.signal + Price.energy E g.signal) := by
      unfold Price.energy
      have e : (fun z => ((f+g).signal z : ℂ)) =
          (fun z => (f.signal z : ℂ)) + (fun z => (g.signal z : ℂ)) := by
        rw [Profile.signal_add]
        ext
        simp only [Profile.add_apply,Complex.ofReal_add,Pi.add_apply]
      rw [e]
      exact swell _ f.signal.integrable.ofReal g.signal.integrable.ofReal
    have p := fin _ hf
    have q := fin _ hg
    rw [fee,fee,fee]
    simpa [ENNReal.toReal_mul,ENNReal.toReal_add p q] using ENNReal.toReal_mono (by finiteness) h
  spread l := by
    let f : Profile E.G := .colored 0 l {1} 1
    refine ⟨fee f + 1, add_pos_of_nonneg_of_pos (fee_nn _) one_pos, ?_⟩
    rintro b rfl x g
    let c : NNReal := ⟨b.age,b.thick.le⟩
    have i : b.tile x g = c • f.left (.ofAdd x,g) := by
      ext ⟨p,h⟩
      simp [Bar.tile,f,Profile.colored, Profile.coe_bar, c, Set.indicator,
        max_eq_left b.thick.le]
      have e : ((Multiplicative.ofAdd x)⁻¹ * p, g⁻¹ * h) ∈ rect 0 b.len {1} ↔
          (p,h) ∈ rect x (x+b.len) {g} := by
        rw [mem_rect,mem_rect]
        simp [inv_mul_eq_one,eq_comm]
      split <;> split
      · rfl
      · rename_i a b; exact False.elim (b (e.mpr a))
      · rename_i a b; exact False.elim (a (e.mp b))
      · rfl
    rw [i,fee_scale,fee_left]
    change b.age^2 * (exp x * fee f) ≤ _
    nlinarith [mul_nonneg (sq_nonneg b.age) (exp_pos x).le]

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Static tape law on an actual spindle
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

open Price

namespace Contact

variable {v : FinPlace E} {j : ℤ} {b c : Bar} {x y d : ℝ} {g h : E.G}
  (k : Contact v j b x g c y h d)
include k

lemma thin : ThinOrbits v (b.tile x g) := by
  intro s t rel u w
  apply orbit_close_unram k.ordinary rel
  obtain ⟨⟨_,_⟩,_⟩ := b.locate _ _ u
  obtain ⟨⟨_,_⟩,_⟩ := b.locate _ _ w
  exact abs_lt.mpr ⟨by linarith [k.narrow],by linarith [k.narrow]⟩

lemma through {a} (l : a ≤ d) : MatchedThrough v (b.tile x g) (c.tile y h) a := by
  intro s p
  have f := b.locate _ _ p
  obtain ⟨⟨lo,hi⟩,e⟩ := f
  let t : TimeGroup E.G := (.ofAdd (s.1.toAdd + j * logPrime v.p),h)
  have q : t.1.toAdd = s.1.toAdd + j * logPrime v.p := rfl
  have m : Matched v j s.2 t.2 :=
    (matched_unram k.ordinary).mpr ((show s.2 = g from e) ▸ k.frob)
  refine ⟨t,l.trans (k.width.trans ?_)⟩
  rw [contact_eq q,m.coeff_nonzero_shift k.ne,k.ordinary,Nat.cast_one,div_one,
    b.inside _ _ (b.locate _ _ p),c.inside (z := t) y h
      (⟨⟨by linarith [k.left],by linarith [k.right]⟩,Set.mem_singleton _⟩)]
  have := sub_nonneg.mpr k.thicker
  have := logPrime_pos v.p
  simp only [mul_assoc]
  gcongr

end Contact

lemma finite_fee {D : Deck B E} (bill : Priced E D.X 1 D.w D.slot)
    {f} (fit : D.Fits f) : Price.energy E f.signal ≠ ⊤ := by
  intro n
  have k := (bill.exact_price f fit.lt).symm.trans (bill.affine f fit.step fit.lt)
  rw [Price.price,n] at k
  rw [EReal.coe_ennreal_top,EReal.coe_add_top,EReal.coe_one,one_mul] at k
  exact EReal.coe_ne_top _ k.symm

lemma end_price {D : Deck B E} (bill : Priced E D.X 1 D.w D.slot)
    {f} (fit : D.Fits f) :
    D.X.Rational (D.slot f) ∧
    -D.X.rd (D.slot f) = D.room f * f.moment + fee f := by
  have k := bill.affine f fit.step fit.lt
  have e := congrArg Neg.neg k
  rw [neg_neg,← EReal.coe_neg] at e
  refine ⟨Bundle.d_ne_bot.mp (by rw [e]; exact EReal.coe_ne_bot _), ?_⟩
  rw [Bundle.rd,e,EReal.toReal_coe,neg_neg,Deck.room,fee,intercept]
  ring

variable [B.Regular] [Full B.R] [HaveCanSpec] [Excess B.R]

variable [Source E] [Ambient B.R] [PricingTheory] [ApertureTheory]

lemma spun {s : Mixed.Spindle B.R} (good : s.Valid B.pal Set.univ 1) : Spun B s E := by
  have p : (B.pal E).Good := Base.Regular.pal_good B E HaveCanSpec.good
  have active (w) (m : 1 ≤ w) : IsActive (B.pal E) (record B s E w).X 1 w
      (record B s E w).slot :=
    (good.holds (zero_le_one.trans m)).active trivial
  refine ⟨(active _ le_rfl).spectrum p one_pos one_pos,?_,fee_left⟩
  have costs : Fees E := fees (fun f hf => by
    let w := max 1 (f.mass + 1)
    exact finite_fee ((active w (le_max_left ..)).priced p)
      (D := record B s E w) ⟨hf,(lt_add_one _).trans_le (le_max_right ..)⟩)
  intro w ok
  have song := active w ok
  have bill := song.priced p
  have : (record B s E w).Static :=
    { song.toIsSlots with
      fees := costs
      width := ok
      rational := fun fit => (end_price bill fit).1
      price := fun fit => (end_price bill fit).2
      aperture := fun {v} _ _ _ _ _ _ _ _ h _ ha hb _ _ small =>
        (song.aperture p v).through ha hb h.thin (h.through small) }
  exact Deck.sound

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
