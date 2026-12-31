module

public import OAI.NumberTheory.Langlands.PulseScene
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram

/-!
# Good sectors cofinite
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Matrix.GeneralLinearGroup Filter Period

variable {ι E κ : Type} [Fintype ι] [DecidableEq ι] [Field E] [NumberField E]

private lemma over {Q : FinPlace E → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∀ᶠ p in cofinite, ∀ v : AbovePrime E p, Q v.val := by
  rw [eventually_cofinite] at h ⊢
  exact (h.image FinPlace.p).subset fun p n => by
    obtain ⟨v,hv⟩ := not_forall.mp n
    exact ⟨_,hv,v.property⟩

lemma Scene.good (s : Scene ι E κ) :
    ∀ᶠ p in cofinite, ∀ v : AbovePrime E p, s.Good v := by
  have w (g : GL ι E) :
      ∀ᶠ v : FinPlace E in cofinite, Whole (map (algebraMap _ v.Comp) g) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (Place.eventually_iff_finite.mp (Place.eventually_algebraMap_mem_ring (g i j))).mono
        fun _ h => (Place.mem_finite_ring ..).mp h
  filter_upwards [over (FinPlace.almost_every_ramIdx (algebraMap ℚ E)),
    over (w s.L.coeff), over (w s.L.coeff⁻¹),
    Subtype.val_injective.tendsto_cofinite.eventually s.Λ.restricted] with p r m n u v
  refine ⟨r v, ?_⟩
  refine Lines.Splits.congr (g := 1) ?_ ((same_iff_lat_eq ..).mpr u.symm)
  refine ⟨1,?_⟩
  simpa [Lines.chart,Lines.loc,Same] using And.intro (n v) (m v)

private lemma mono {Λ Λ' : Period ι} (h : Λ.rat ≤ Λ'.rat)
    (p : ℕ) [Fact p.Prime] : lat (Λ.fin p) ≤ lat (Λ'.fin p) := by
  intro x hx
  exact closure_minimal (Set.image_subset_iff.mpr fun _ hy => (h hy) p) (isCompact_lat _).isClosed
    (Λ.denseRat hx)

lemma Scene.Good.move {s s' : Scene ι E κ} {p : Nat.Primes} {v : AbovePrime E p}
    (h : s.Good v) (l : s.L = s'.L) (e : s.Λ.rat = s'.Λ.rat) : s'.Good v := by
  constructor
  · exact h.unram
  · rw [← l]
    exact h.splits.congr ((same_iff_lat_eq ..).mpr ((mono e.le _).antisymm (mono e.ge _)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
