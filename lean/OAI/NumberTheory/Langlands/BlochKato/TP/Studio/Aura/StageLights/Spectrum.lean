module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Inks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Quarto
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Ounce
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreFits

/-!
# Length and purity in the finite-stage spectra
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h

theorem raw_ok {U} (u : Ounce U) : (A.raw U).OK :=
  A.fixed.raw_ok _ _ h.fixture.decorated.signed (fun _ => ENNReal.ofReal_ne_top) u.wt

lemma ink_ok : A.ink.OK :=
  h.raw_ok ounce_dark

lemma length_fixed (U) {d} (hd : A.P.Null d) :
    A.E.length (A.fixed.X U d) = ENNReal.ofReal
      (Real.log (Nat.card U) * Raw.vol A.P A.b d) :=
  ((h.fixture.decorated.signed U).length hd).trans
    (congrArg _ (A.fixed.weighted_vol ..))

lemma length (U) (d) :
    A.E.length (A.D.X U d) = ENNReal.ofReal
      (Real.log (Nat.card U) * boxVol A.b d) := by
  refine (A.E.length_equiv ((h.fixture.jacket U).iso.equiv d)).trans
    ((h.length_fixed U (A.P.null_rect d)).trans ?_)
  rw [← boxVol_eq (by rfl)]
  rfl

lemma scalar (m : ℕ) [NeZero m] : A.E.length (A.D.scalar m) = ENNReal.ofReal (Real.log m) := by
  have z : boxVol A.b (0 : ℕ →₀ Pole K) = 1 := by
    simp [boxVol, boxWidth, max_eq_left (A.D.pos _).le, (A.D.pos _).ne']
  refine (h.length _ _).trans ?_
  change ENNReal.ofReal (Real.log (Nat.card (ZMod m)) * _) = _
  rw [z, Nat.card_eq_fintype_card, ZMod.card, mul_one]

def lampOf (P : ∀ (m : ℕ) [NeZero m], ℝ → Set (A.D.scalar m)) (good : A.D.Oiled P) :
    A.Lamp :=
  A.lampOf h.fixture.equipped.vertical h.scalar good

lemma fits (m : ℕ) [NeZero m] (d) :
    Fits A.E (A.D.X (Coef.pair m) d) m (2 * boxVol A.b d) := by
  refine A.D.fits_pair d h.fixture.equipped.vertical (mul_nonneg (by norm_num) ?_) ?_
  · exact finprod_nonneg (fun _ => div_nonneg (le_max_right ..) (A.D.pos _).le)
  · intro a _
    refine (h.length _ _).trans ?_
    rw [log_card_pair, mul_right_comm]

lemma fits_ink (n : ℕ) (d) (hd : Quarto A.P A.b d) :
    Fits A.E (A.ink.X n d) (mg n) (2 * Raw.vol A.P A.b d) := by
  rw [← boxVol_eq hd.1]
  obtain ⟨d,rfl⟩ := exists_rect_of_snd hd.1
  let e := ((h.fixture.jacket (dark n)).iso.equiv d).symm
  exact (h.fits (mg n) d).pull e.toLinearMap e.bijective

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
