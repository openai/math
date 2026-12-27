module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit

/-!
# Single-place tests in imaginary quadratic fields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

/-- Nontrivial unramified local extension (finite place). -/
def inert (w : FPlace F) : Prop :=
  w.inertiaOver ℚ = ⊥ ∧ w.frobOver ℚ ≠ 1

/-- Test setup over a rational place: imaginary quadratic inert there. -/
structure Glass (w : Place F) : Prop where
  two : F.degree = 2
  at_prime (v) : w = .finite v → inert v

lemma Glass.arch (w : IPlace F) (two : F.degree = 2) : Glass (.infinite w) :=
  ⟨two,by simp⟩

lemma Glass.prime (w : FPlace F) (two : F.degree = 2) (h : inert w) : Glass (.finite w) :=
  ⟨two,by rintro v ⟨⟩; exact h⟩

variable {w : Place F}

lemma conj_distinct (v : IPlace F) : v.conjOver ℚ ≠ 1 :=
  Guard.conj_ne_one v

namespace Glass
variable (h : Glass w)
include h

lemma pair {g : F.G} (ne : g ≠ 1) (k : F.G) : k = 1 ∨ k = g := by
  change k ∈ ({1,g} : Set F.G)
  rw [eq_of_subset_of_ncard_le (subset_univ {1,g})
    (by rw [ncard_pair ne.symm, ncard_univ,Level.card_G,h.two])]
  exact mem_univ _

lemma fixed (g : F.G) : g • w = w := by
  cases w with
  | finite v =>
    rcases h.pair (h.at_prime v rfl).2 g with rfl|rfl
    · exact one_smul _ _
    · rw [Place.smul_finite, FPlace.mem_decompOver.mp (v.frobOver_mem ℚ)]
  | infinite v => rw [Place.smul_infinite,IPlace.smul_eq_iff.mpr (h.pair (conj_distinct v) g)]

lemma unique {v : Place F} (e : v.below ℚ = w.below ℚ) : v = w := by
  obtain ⟨g,rfl⟩ := Place.exists_smul_eq e.symm
  exact h.fixed g

lemma mass : F.mass w = 1 := by
  have eq : {x : AbsPlace | x.res F = w} = {x | x.base = w.below ℚ} := by
    ext x
    simp only [_root_.Set.mem_ofPred_eq, ← x.below F]
    exact ⟨fun e => by rw [e], fun e => h.unique e⟩
  have m := AbsPlace.measure_res F w
  rw [eq,AbsPlace.measure_base] at m
  rw [← ENNReal.toReal_ofReal (F.mass_pos w).le, ← m,ENNReal.toReal_one]

lemma total : Agree (gammaTotal F) (gamma F w) (box F (window (w.below ℚ))) := by
  apply Agree.ext (box_meas (window_meas _))
  intro s _ sub
  rw [gammaTotal_apply, tsum_eq_single w, h.mass, ENNReal.ofReal_one, one_mul]
  intro v hv
  rw [measure_mono_null sub (gamma_wrong v (fun e => hv (h.unique e))), mul_zero]

end Glass

/-- Shape of the law on the corresponding window, at one level. -/
def Clear (C : Casting) (ω : Sample) (w : Place F) (r : ℝ) : Prop :=
  Agree (C.xi F ω) (ENNReal.ofReal r • gamma F w) (box F (window (w.below ℚ)))

def Clears (C : Casting) (w : Place F) : Prop :=
  ∃ c, UnitPaid C.P c ∧ ∀ᵐ ω ∂C.P, C.Clear ω w (c ω)

/-- A positive witness in a nonidentity color, in some compact axis test. -/
def Detect (w : Place F) : Prop :=
  ∃ s : Set ℝ, IsCompact s ∧ s ⊆ window (w.below ℚ) ∧
    gamma F w (box F s ∩ {x | x.g ≠ 1}) ≠ 0

lemma Clear.axis {r} (cl : C.Clear ω w r) (glass : Glass w) (S : C.Scene ω) (L : Level)
    {s} (hs : MeasurableSet s) (sub : s ⊆ window (w.below ℚ)) :
    C.xi L ω (box L s) = ENNReal.ofReal r * gammaTotal L (box L s) := by
  have pos := sub.trans (window_pos _)
  rw [S.axis L F hs pos,axis_total L F hs pos,glass.total.apply (box_mono sub)]
  exact Agree.apply cl (box_mono sub)

lemma Clear.unique {r r'} {v : Place L}
    (cl : C.Clear ω w r) (glass : Glass w) (det : Detect w)
    (cl' : C.Clear ω v r') (glass' : Glass v) (S : C.Scene ω)
    (below : v.below ℚ = w.below ℚ) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    r = r' := by
  obtain ⟨s,hs,sub,ne⟩ := det
  have e := (cl.axis glass S F hs.measurableSet sub).symm.trans
    (cl'.axis glass' S F hs.measurableSet (by rwa [below]))
  rw [glass.total.apply (box_mono sub)] at e
  have nz : gamma F w (box F s) ≠ 0 := fun z => ne (measure_mono_null inter_subset_left z)
  have b : Good (box F s) := box_good hs fun m => lt_irrefl (0 : ℝ) (window_pos _ (sub m))
  exact (ENNReal.ofReal_eq_ofReal_iff hr hr').mp
    ((ENNReal.mul_left_inj nz (gamma_lt_top F w b.1 b.2).ne).mp e)

lemma window_arch (w : IPlace F) : window ((Place.infinite w).below ℚ) = clean := rfl
lemma window_finite (w : FPlace F) : window ((Place.finite w).below ℚ) = bells (w.below ℚ) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
