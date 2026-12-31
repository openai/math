module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Scores
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# Middle-pattern lines

Seam templates (without sharp requests); physical sensors,
slotwise steering, coarse shield.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

variable {N X : Type} [Finite X]

/-- Template heat at the origin time with duration D, scaled by t. -/
def heatPack (B : Samples N) (a : Apt N) (X : Type) [Finite X] (D t : ℝ) :
    B.Pack X :=
  fun p i => (putHeat (B.loc p i) a X 0 (t*D)).val

lemma heatPack_eq (B : Samples N) (a : Apt N) (D t : ℝ) :
    heatPack B a X D t = B.record 0 id * B.record (a.site (t • (D : Plane))) id := by
  have he : a.site (t • (D : Plane)) = a.atTime 0 ↑(t*D) := by
    simp [Apt.site, Apt.atTime]
  rw [he]; rfl

section
variable {B : Samples N} [Nontrivial N] [VerticalSystem] (M : PF.Market B) [M.Law]

lemma compatible_heat (R : ℝ) (a : Apt N) (D : ℝ) :
    M.Compatible R (heatPack B a X D) (heatPack B a X D) := by
  rw [funext (heatPack_eq (X := X) B a D)]
  simpa using (compatible_record M R a 0 (id : X → X)).mul
    (compatible_record M R a D id)

end

namespace Line

variable (g : Show) (x : Story) (s : ℕ)

def baseline : x.Slot s → ℝ
  | .inl i => (x.phys i.1).M
  | .inr (.inl i) => (boxJob (x.box i.1) i.2.1).M
  | .inr (.inr i) => (x.heat i).M

variable (B : Samples N) (a : Apt N)

/-- Top for one slot; top time is zero. -/
def high (i : x.Slot s) :=
  heatPack B a (x.lab i) (baseline x s i)

/-- Assemble slots. -/
def collect (f : ∀ i : x.Slot s, B.Pack (x.lab i)) : B.Pack (x.Word s) :=
  ∏ᶠ i, B.pull (fun w => w i) (f i)

def top (t : ℝ) :=
  collect x s B (fun i => high x s B a i t)

variable [VerticalSystem] [Nontrivial N]

/-- Bottom for one slot, centered at zero. Strips a box reading to short-seam heat. -/
def stripped : (i : x.Slot s) → ℝ → B.Pack (x.lab i)
  | .inl i => Photo.pack (x.phys i.1) g s B a
  | .inr (.inl i) => heatPack B a _ (boxJob (x.box i.1) i.2.1).M
  | .inr (.inr i) => heatPack B a _ ((x.heat i).M + g.κ*(x.heat i).T)

def bottom (t : ℝ) :=
  collect x s B (fun i => stripped g x s B a i t)

variable {B}

def lintel (wire : ℝ → B.Pack (x.Word s × x.Word s)) (t : ℝ) :=
  B.vert (t * g.h s) (wire t * B.pull Prod.snd (top x s B a t))

def line (wire : ℝ → B.Pack (x.Word s × x.Word s)) (t : ℝ) :=
  lintel g x s a wire t * B.pull Prod.fst (bottom g x s B a t)

variable {M : PF.Market B} [M.Law] {S : Story.Schedule} {l : Filter ℕ}

private lemma steer_heat (D) :
    Steer M g.R (heatPack B a X D) (heatPack B a X D) id 0 0 := by
  have base t : heatPack B a X D t * B.record 0 id = heatPack B a X D t := by
    rw [heatPack_eq, mul_right_comm]
    congr 1
    exact B.record_mul_score _ _ 0
  have c := compatible_heat (X := X) M g.R a D
  refine ⟨c.left,c.right,base,fun E γ he hg hs => ?_⟩
  apply (c.compare E γ he hg hs).mono _ (fun _ _ => le_rfl) le_rfl
  refine .of_forall fun δ => ?_
  simp only [Pi.zero_apply, mul_zero]
  exact (base _).symm

lemma compatible_top : M.Compatible g.R (top x s B a) (top x s B a) := by
  let := Fintype.ofFinite (x.Slot s)
  unfold top collect
  simp only [finprod_eq_prod_of_fintype]
  refine PF.Market.Compatible.prod _ fun i _ => ?_
  exact (compatible_heat ..).pull _

variable {g x s} {w : Wire B (x.Word s)} {C : ℝ}

lemma compatible_lintel (hw : w.Valid M g s C) :
    M.Compatible g.R (lintel g x s a w.support) (lintel g x s a w.long) :=
  (hw.compat.mul ((compatible_top ..).pull Prod.snd)).vert _

lemma steer_slot (h : x.Valid S g.E l g.e) (i : x.Slot s) :
    Steer M g.R (stripped g x s B a i) (stripped g x s B a i) id (slotScore g x s i)
      (slotFee g x s i) := by
  rcases i with i | (i | i)
  · exact Photo.steer _ _ _ _ _ (Photo.valid _ _ (h.phys _) _) _
  · exact steer_heat ..
  · exact steer_heat ..

section
variable (g x s)

def guardFee : x.Slot s → ℝ :=
  bySlot (fun i => (physJob (x.phys i)).spanFee g (x.phys i).r.lab) 0 0

def coverFee := ∑ᶠ i, guardFee g x s i

lemma shield_slot [ProfileAPI] (i : x.Slot s) :
    Shield M g.E (stripped g x s B a i 1) (stripped g x s B a i 1)
      (guardFee g x s i) := by
  rcases i with i | (i | i)
  · exact Photo.shield ..
  · exact .of_compatible (compatible_heat ..)
  · exact .of_compatible (compatible_heat ..)
end

omit [VerticalSystem] in
lemma growth (h : x.Valid S g.E l g.e) : Growth l (coverFee g x) :=
  slot_growth h _ _ (fun _ _ => 0) (fun _ => ⟨0, by simp⟩)

lemma shield [ProfileAPI] (hw : w.Valid M g s C) :
    Shield M g.E (line g x s a w.support 1) (line g x s a w.long 1) (coverFee g x s) := by
  have h : Shield M g.E (bottom g x s B a 1) (bottom g x s B a 1) (coverFee g x s) :=
    .finprod fun i => (shield_slot g x s a i).pull _
  rw [← zero_add (coverFee ..)]
  exact (Shield.of_compatible (compatible_lintel a hw)).mul (h.pull Prod.fst)

end Line

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
