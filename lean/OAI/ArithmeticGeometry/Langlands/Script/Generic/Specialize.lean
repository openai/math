module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeatTranslate
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Plug
public import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Recovery
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Detect

/-!
# Uniform specialization of kernel estimates
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
open Filter
open scoped Ac Scalar
variable [TorsionLaws] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]
variable {W : Width d}

/-- Small kernel fraction after translation-specialization implies small
kernel fraction ordinarily. -/
def Specializes (W : Width d) (V : Submodule K0 (Param d → K0)) (κ δ : ℝ) : Prop :=
  ∀ {l : Ultrafilter (Param d)} (_ : Uni l)
    {R : Type} [CommRing R] [Algebra K0 R]
    {C : Ac.{0}} [Abel C] [Measured C] [Scalar C]
    {X : C} (r : Rep R X) (x : Seat d R)
    {f : Param d → Mor X X} (_ : Based V f) (_ : ∀ t, r.Over r (f t)),
    (∀ᶠ t in (l : Filter _), (len C).sb (plug r (x.translate t) W f).ker ≤ κ * len C X) →
      ∀ᶠ t in (l : Filter _), (len C).sb (f t).ker ≤ δ * len C X

theorem specialization (hw : W.Nonneg) (V : Submodule K0 (Param d → K0))
    [Module.Finite K0 V] (hv : V ≤ gamma W) {δ : ℝ} (hd : 0 < δ) :
    ∃ κ > 0, Specializes W V κ δ := by
  obtain ⟨m,hm⟩ := nursery_extend hw hv
  obtain ⟨n,sl⟩ := slow m.space (half_pos hd)
  have nw := nonneg_nsmul hw n
  have incl := pow_gamma m.sub n
  have := (power_bound m.space n).1
  obtain ⟨a,ha,rc⟩ := recovery nw _ incl
  refine ⟨a * (δ/4), by positivity, ?_⟩
  intro l uni R _ _ C _ _ _ X r x f hf over h
  rw [← Ultrafilter.frequently_iff_eventually]
  intro bad

  have hx : 0 < len C X :=
    let ⟨_,h⟩ := bad.exists
    (mul_nonneg hd.le ((len C).nonneg X)).trans_lt
      ((lt_of_not_ge h).trans_le ((len C).sb_le _))
  obtain ⟨Y,p,hp,hz,hi⟩ := m.harvest sl (hf.mono hm) uni _ bad
  obtain ⟨c,hc⟩ := (hi (aid X) (δ * len C X)
    (fun _ h => by rw [Mor.aid_push]; exact (lt_of_not_ge h).le) l uni).exists
  rw [Mor.seq_aid, ← sub_mul, sub_half] at hc
  obtain ⟨t,ht,ht'⟩ := (h.and (rc uni r x hp c)).exists
  let y := x.translate t
  have hz' : plug r y (n • W) p ≫ₐ plug r y W f = 0 := by
    obtain ⟨u,hu⟩ := y.mul _ _ nw hw
    apply r.cancel_unit u
    rw [Mor.seq_assoc, ← plug_seq _ _ _ hu (hp.mono incl) (hf.mono hv) over,
      show (fun t => p t ≫ₐ f t) = 0 from funext hz, map_zero]
  have hle := ((mul_le_mul_of_nonneg_left hc ha.le).trans ht').trans
    (((len C).sb_mono (Mor.range_le_ker_iff.mpr hz')).trans ht)
  rw [← mul_assoc] at hle
  exact (show δ/4 < δ/2 by linarith).not_ge
    (le_of_mul_le_mul_left (le_of_mul_le_mul_right hle hx) ha)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
