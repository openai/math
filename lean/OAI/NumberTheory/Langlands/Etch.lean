module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Shutter.Mica
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Quote
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-! Cuts written cellwise. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Shutter
open scoped Ac

variable {ι : Type*}

def Shutter.Facets.extend {C D : Ac} [Abel C] [Abel D] {X : C} {Y : D}
    [Ranked (Sb X)] [Ranked (Sb Y)] [RankCC (Sb X)] [RankCC (Sb Y)]
    (r : Facets X ι) (g : RankHom (Sb X) (Sb Y)) : Facets Y ι :=
  Shutter.Facets.Persists.after (p:=r) (fun _ => persists_hom g _)

namespace FundamentalCurve.Comp
variable {R : Arith} [Coherent R] (A E : R.Bundle) (r : Facets A.gen ι)

abbrev mount := r.extend (ambL A E)
def etch (x : ι → E.Cut) : (A.tensor E).Cut :=
  ⨆ i, (r.part i).tensor (x i)

namespace Etch

lemma bound (x : ι → E.Cut) (i) :
    (r.part i).tensor (x i) ≤ (mount A E r).part i :=
  (Sb.tensor_mono le_rfl le_top).trans (ambL_eq A E _).ge

lemma part (x) (i) :
    (mount A E r).part i ⊓ etch A E r x = (r.part i).tensor (x i) :=
  (mount A E r).piece (bound A E r x) i

lemma holds (x) : (mount A E r).Holds (etch A E r x) :=
  (mount A E r).holds_iSup (bound A E r x)

lemma size [Fintype ι] (x) :
    rk (etch A E r x) = ∑ i, rk (r.part i) * rk (x i) :=
  ((mount A E r).rk_iSup (bound A E r x)).trans
    (Finset.sum_congr rfl fun _ _ => Sb.rk_tensor ..)

lemma mono : Monotone (etch A E r) :=
  fun _ _ h => iSup_mono fun i => Sb.tensor_mono le_rfl (h i)

lemma top : etch A E r (fun _ => ⊤) = ⊤ := by
  simpa only [etch,←ambL_eq A E] using! (mount A E r).full

lemma bot : etch A E r (fun _ => ⊥) = ⊥ := by simp [etch]

lemma move (A' E' : R.Bundle) (r' : Facets A'.gen ι)
    (f : Mor A.gen A'.gen) (g : Mor E.gen E'.gen) (x y)
    (m : ∀ i, f.push (r.part i) ≤ r'.part i)
    (k : ∀ i, g.push (x i) ≤ y i) :
    (f ⊗ₐ g).push (etch A E r x) ≤ etch A' E' r' y := by
  rw [Mor.push_le_iff]
  refine iSup_le fun i => Mor.push_le_iff.mp ?_
  rw [Sb.push_tensor]
  exact le_iSup_of_le i (Sb.tensor_mono (m i) (k i))

variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)

lemma persists (p : r.Persists (s.spMono a b A)) :
    (mount A E r).Persists (s.spMono a b (A.tensor E)) := by
  intro i
  apply persists_of_sup
  change s.sp a b (A.tensor E) (ambL A E (r.tab i).lit) ⊔
    s.sp a b (A.tensor E) (ambL A E (r.tab i).dim) = ⊤
  rw [ambL_eq,ambL_eq,s.sp_lft,s.sp_lft,←Place.lft_sup]
  have h : s.sp a b A (r.tab i).lit ⊔ s.sp a b A (r.tab i).dim = ⊤ :=
    (p i).codisjoint.eq_top
  rw [h,v.lft_top]

lemma sp [Complete R] (p : r.Persists (s.spMono a b A)) (x) :
    s.sp a b (A.tensor E) (etch A E r x) = ⨆ i,
      s.sp a b (A.tensor E) ((r.part i).tensor (x i)) :=
  (persists A E r s a b p).map_sum (bound A E r x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Etch
