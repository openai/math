module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BasinNominal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Finite

/-!
# The arithmetic deck

We use the nominal Ribbon and a single p-band at each venue.
A turn is admitted if the source pin is deep enough to pay for the
target pin under the switch fee. We switch to a high enough cutoff
and undo that cutoff increase; this gives the step, an arithmetic
arrow in Wallet (not necessarily integral).

Sector data is not fixed in this file: a parameter `Chime`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Log P3.Stars P4
variable {s : Setting} {S T : Venue s.k}

abbrev Setting.v (s : Setting) : Place ℚ := .finite s.p
abbrev Setting.C (s : Setting) := s.B.toContext

namespace Venue
variable (S)

/-- The nominal ribbon. -/
abbrev base := s.C.nominal S.toAster

lemma valid : S.base.Valid s.C :=
  s.C.valid_nominal ((s.C.stars_valid _).mpr S.live)

abbrev prim (c) := S.base.prim s.Y c

lemma valid_prim (c) : (S.prim c).Valid s.C := S.valid.tag _

abbrev band (c) := ((S.prim c).wide s.C).band s.v

/-- Upper endpoint of pin band. -/
def rim : ℤ := (S.n : ℤ) + 1

lemma rim_cast : (S.rim : ℝ) = (S.n : ℝ) + 1 := by simp [rim]

lemma rim_pos : 0 < (S.rim : ℝ) := by rw [rim_cast]; positivity

/-- The pin at log cutoff c. -/
abbrev pin (c) := (S.band c).B (0 : ℤ) S.rim

abbrev fee (T : Venue s.k) :=
  S.base.star.primaryFee T.base.star s.Y

variable {S}

lemma Short.wind (h : S.Short) (i : ℝ) (hi : S.Leaf i) :
    ShortWind s.k.span (S.base.star.spoke i) :=
  let ⟨a,b,e,p⟩ := h i hi
  ⟨a,b,e,fun _ => p ()⟩

lemma Short.span (h : S.Short) (i : ℝ) (hi : S.Leaf i) :
    (S.base.star.spoke i).span < Real.log s.p := by
  have e : 0 < s.k.span := lt_of_lt_of_le one_pos s.k.roomy
  have w : (S.base.star.spoke i).Valid := .const _
  change _ < s.k.l
  exact ((w.span_lt_iff _ e).mpr (h.wind i hi)).trans_le
    (by linarith [s.k.margin])

open Filter

namespace Turn

variable (t : S.Turn T)
include t

lemma base_le : S.base.star ≤ T.base.star := (Aster.uniform_le ..).mpr t.le

lemma cost : S.base.star.cost T.base.star s.Y s.v = 0 := by
  by_cases e : S.base.star.root = T.base.star.root
  · rw [Aster.cost_same _ e]; rfl
  rw [Aster.cost_move _ e]
  exact Spoke.cost_good _ s.good (t.target.span _ ⟨t.sub S.root_mem, e⟩).le

lemma fee_zero : S.fee T s.v 0 = 0 :=
  (Spoke.primaryFee_at_zero ..).trans t.cost

lemma high : ∃ c, 0 ≤ c ∧ S.base.star.CanSwitch T.base.star 0 c :=
  ((eventually_ge_atTop 0).and (T.valid.arithmetic.switch_eventually t.base_le 0)).exists

lemma repin (n) : (S.repin n).Turn T := ⟨t.source,t.target,t.kin,t.le⟩

end Turn

/-- A short turn with sufficient input depth. -/
structure Strike (S T : Venue s.k) : Prop where
  turn : S.Turn T
  pay : S.fee T s.v (-(S.rim : ℝ)) ≤ -(T.rim : ℝ)

lemma Turn.strike (t : S.Turn T) :
    ∀ᶠ n in atTop, (S.repin n).Strike T := by
  obtain ⟨x,h⟩ := (S.fee T s.v).low (-(T.rim : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-x))]
    with n hn
  refine ⟨t.repin n, ((S.fee T s.v).mono (show -((S.repin n).rim : ℝ) ≤ x from ?_)).trans h⟩
  rw [rim_cast]
  change -((n : ℝ)+1) ≤ x
  change -x ≤ (n : ℝ) at hn
  linarith

namespace Strike

variable (u : S.Strike T)

/-- Chosen cutoff at the target. -/
def top := u.turn.high.choose

lemma nonneg : 0 ≤ u.top := u.turn.high.choose_spec.1

lemma can : S.base.star.CanSwitch T.base.star 0 u.top :=
  u.turn.high.choose_spec.2

lemma switch : (S.prim 0).Switch (T.prim u.top) :=
  .primary u.turn.base_le le_rfl u.can s.Y

abbrev spin := Ribbon.res s.C (S.prim 0) (T.prim u.top)

lemma fits : u.spin.Fits (S.fee T) :=
  Ribbon.primary_fits S.valid T.valid u.turn.base_le le_rfl u.can s.Y

lemma lower : (u.spin.localMap s.v).Allows (0 : ℤ) (0 : ℤ) :=
  (u.fits s.v).allows (by simp [Wide.Toll.edge,u.turn.fee_zero])

lemma upper : (u.spin.localMap s.v).Allows S.rim T.rim :=
  (u.fits s.v).allows (by simpa [Wide.Toll.edge,le_neg] using u.pay)

/-- Integral turn to the raised target. -/
def enter : S.pin 0 ⟶ T.pin u.top :=
  (u.spin.localMap s.v).app u.lower u.upper

end Strike

abbrev res (S T : Venue s.k) (a b) := Ribbon.res s.C (S.prim a) (T.prim b)

section Rise

variable (S) {a b : ℝ} (h : a ≤ b)
include h

lemma res_fits : (S.res S a b).Fits 1 :=
  Ribbon.primary_le_fits S.valid h s.Y

lemma res_allows (r) : ((S.res S a b).localMap s.v).Allows r r :=
  (S.res_fits h s.v).refl _

/-- Increase log cutoff. -/
def rise (h : a ≤ b) : S.pin a ⟶ S.pin b :=
  ((S.res S a b).localMap s.v).app (S.res_allows h _) (S.res_allows h _)

/-- Inverse with support, on this band. -/
lemma rise_inv :
    ∃ f, (Wallet.add s.W).map (S.rise h) ≫ f = 𝟙 _ ∧
      f ≫ (Wallet.add s.W).map (S.rise h) = 𝟙 _ ∧
      f.hom.over (SWallet.ringQ s.B) := by
  obtain ⟨g,f,i,u⟩ := Ribbon.primary_le_finite S.valid h s.Y s.p (0 : ℤ) S.rim
  obtain ⟨n,f,i,p⟩ : ∃ n : ℕ, S.rise h ≫ g = n • 𝟙 _ ∧ g ≫ S.rise h = n • 𝟙 _ ∧ 0 < n :=
    ⟨_,f,i,pow_pos s.p.prop.pos _⟩
  have np : (n : ℚ) ≠ 0 := (Nat.cast_pos.mpr p).ne'
  refine ⟨(n : ℚ)⁻¹ • (Wallet.add s.W).map g, ?_, ?_, ?_⟩
  · rw [Linear.comp_smul, ← Functor.map_comp, f, Functor.map_nsmul, (Wallet.add s.W).map_id,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ np]
  · rw [Linear.smul_comp, ← Functor.map_comp, i, Functor.map_nsmul, (Wallet.add s.W).map_id,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ np]
  · intro j k
    exact (s.R.aqSupport _).smul_mem
      (show ((Wallet.add s.W).map g).hom.matrix j k ∈ SWallet.ringQ s.B from
        s.C.inBlock_mono S.valid.subset (u j k))
      (n : ℚ)⁻¹

lemma rise_iso : IsIso ((Wallet.add s.W).map (S.rise h)) := by
  obtain ⟨g,f,i,-⟩ := S.rise_inv h
  exact ⟨g,f,i⟩

lemma fall_over [IsIso ((Wallet.add s.W).map (S.rise h))] :
    (inv ((Wallet.add s.W).map (S.rise h))).hom.over (SWallet.ringQ s.B) := by
  obtain ⟨g,f,-,u⟩ := S.rise_inv h
  rwa [IsIso.eq_inv_of_hom_inv_id f |>.symm]

end Rise

abbrev drum (S : Venue s.k) := (Wallet.add s.W).obj (S.pin 0)

namespace Strike

variable (u : S.Strike T)

/-- Turn: switch and then undo the cutoff rise. -/
def beat : S.drum ⟶ T.drum :=
  have := T.rise_iso u.nonneg
  (Wallet.add s.W).map u.enter ≫ inv ((Wallet.add s.W).map (T.rise u.nonneg))

@[reassoc]
lemma beat_rise :
    u.beat ≫ (Wallet.add s.W).map (T.rise u.nonneg) = (Wallet.add s.W).map u.enter := by
  unfold beat
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

end Strike

section Alpha
variable (S) (i : s.J)

abbrev coeff := Ribbon.arrow s.C (S.prim 0) (S.prim 0) i.matrix

lemma coeff_fits : (S.coeff i).Fits 1 :=
  Ribbon.primary_arrow_fits S.valid i 0

lemma coeff_allows (r) : ((S.coeff i).localMap s.v).Allows r r :=
  (S.coeff_fits i s.v).refl _

/-- Coefficient action. -/
def tap : S.pin 0 ⟶ S.pin 0 :=
  ((S.coeff i).localMap s.v).app (S.coeff_allows i _) (S.coeff_allows i _)

end Alpha

namespace Shrink

variable (e : S.Shrink T)
include e

lemma rim : S.rim = T.rim := by rw [Venue.rim, Venue.rim, e.n]

lemma restrict : (S.prim 0).Restrict (T.prim 0) :=
  ⟨(Aster.uniform_le ..).mpr e.le, e.root, rfl, le_rfl⟩

lemma fits : (S.res T 0 0).Fits 1 :=
  e.restrict.fits (S.valid_prim 0) (T.valid_prim 0)

lemma lower : ((S.res T 0 0).localMap s.v).Allows (0 : ℤ) (0 : ℤ) :=
  (e.fits s.v).refl _

lemma upper : ((S.res T 0 0).localMap s.v).Allows S.rim T.rim := by
  rw [e.rim]
  exact (e.fits s.v).refl _

/-- Restrict to a shrink. -/
def trim : S.pin 0 ⟶ T.pin 0 :=
  ((S.res T 0 0).localMap s.v).app e.lower e.upper

end Shrink

lemma pin_over (S : Venue s.k) (c) : (S.pin c).over (SWallet.ring s.B) :=
  ((((S.valid_prim c).wide_over.mono (s.C.inBlock_mono S.valid.subset)).band s.v)).B _ _

lemma tap_over (S : Venue s.k) (i) : (S.tap i).over (SWallet.ring s.B) :=
  (((Ribbon.primary_arrow_over S.valid i 0).mono (s.C.inBlock_mono S.valid.subset)).localMap s.v).app
    (S.coeff_allows i _) (S.coeff_allows i _)

lemma Shrink.trim_over (e : S.Shrink T) : e.trim.over (SWallet.ring s.B) :=
  (((e.restrict.over (S.valid_prim 0) (T.valid_prim 0)).mono
    (s.C.inBlock_mono (Set.union_subset S.valid.subset T.valid.subset))).localMap s.v).app e.lower e.upper

lemma Strike.enter_over (u : S.Strike T) : u.enter.over (SWallet.ring s.B) :=
  (((u.switch.over (S.valid_prim 0) (T.valid_prim _)).mono
    (s.C.inBlock_mono (Set.union_subset S.valid.subset T.valid.subset))).localMap s.v).app u.lower u.upper

lemma Strike.beat_over (u : S.Strike T) : u.beat.hom.over (SWallet.ringQ s.B) := by
  have := T.rise_iso u.nonneg
  have e : ((Wallet.add s.W).map u.enter).hom.over (SWallet.ringQ s.B) := u.enter_over
  exact e.comp (T.fall_over u.nonneg)

end Venue

/-- Choice of arithmetic sector projections, correctness to be
specified separately. -/
structure Chime (s : Setting) where
  cut (S : Venue s.k) (σ : Set (ℝ → ℝ)) : S.pin 0 ⟶ S.pin 0
  footprint (S σ) : (cut S σ).over (SWallet.ring s.B)

/-- The explicit deck on the chosen sector projections. -/
abbrev Chime.deck (c : Chime s) : s.SeatPlan where
  star S := SWallet.make _ _ (S.pin_over 0)
  admits := Venue.Strike
  turn := Venue.Strike.turn
  often := Venue.Turn.strike
  step u := SWallet.hom u.beat u.beat_over
  cut S σ := (SWallet.add _).map (RawOver.liftHom _ (c.footprint S σ))
  coeff i S := (SWallet.add _).map (RawOver.liftHom _ (S.tap_over i))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
