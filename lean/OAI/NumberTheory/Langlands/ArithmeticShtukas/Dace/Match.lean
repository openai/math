module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Swell
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Batch match
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Supply PIT Cuisine Filter


open scoped Topology

variable {I : Type} {M : Machine I} {U : UFrame I} {a b : Batch M.N}

structure Match (U : UFrame I) (f : Tape M a b) : Prop where
  grades : Dace.grades b = Dace.grades a
  rate : ∃ r : I → ℝ, Tendsto r U.f (𝓝 1) ∧
    ∀ᶠ i in U.f, weight M b i = r i * weight M a i
  half : ∀ᶠ i in U.f, HalfIso M i (f.val i)

variable {f : Tape M a b}

lemma Match.swell {s : Station I} {x y m c} (h : Match s.U f)
    (p : Swell M s x a y m c) :
    Swell M s x b y m c := by
  obtain ⟨_,hr,hw⟩ := h.rate
  exact swell_ratio p h.grades hr hw

lemma Match.wr (h : Match U f) (c : Batch M.N) : Match U (f.wr c) where
  grades := by
    funext i
    rw [grades_mul, grades_mul, h.grades]
  rate := by
    obtain ⟨r,hr,hw⟩ := h.rate
    refine ⟨_, hr, ?_⟩
    filter_upwards [hw] with i hi
    rw [weight_mul, weight_mul, hi, mul_assoc]
  half := by
    filter_upwards [h.half] with i hi
    obtain ⟨g,e⟩ := hi
    change HalfIso M i ((f.val i).wr (c i))
    refine ⟨g.wr _, ?_⟩
    rw [← Mat.wr_seq, ← Mat.wr_seq]
    exact Or.imp (fun x => by rw [x,Mat.wr_id]) (fun x => by rw [x,Mat.wr_id]) e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
