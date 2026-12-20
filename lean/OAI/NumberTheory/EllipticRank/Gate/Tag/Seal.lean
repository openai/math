module
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Ink
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Competition

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Theater

def face (t : Theater) := (t.N:ℝ)^10 * (3/4)
def edge (t : Theater) := t.s^5 * (3/4)

lemma face_lo {b} (h : b ≤ 1) (i : t.Row) : t.room b i ≤ t.face := by
  have a : (i.val:ℝ)*(t.N:ℝ)^8 ≤ (t.N:ℝ)^10 / 4 := by gpay t [i.isLt]
  have c : 1 ≤ (t.N:ℝ)^10 / 4 := by gpay t
  unfold Stage.room face
  linarith only [h,a,c]

lemma edge_lo (i : t.Row) : t.tagTrim i ≤ t.edge := by
  have a : (i.val:ℝ)*t.s^6 ≤ t.s^5 / 2 := by gpay t [i.isLt]
  unfold Stage.tagTrim edge
  linarith only [a]

variable {F : t.Frame r}

/-- Dye-ready with spare allowances. -/
def Seal (A : t.Item) (x : F.Track (t.Pair r)) :=
  ∀ (i : t.RowLabel r) z,
    A.Ink F (t.area i z) t.face t.edge (t.block i z ∘ x.sig)

lemma Item.Entry.seal [WAPI] (est : Estate t.kit) {A : t.Item} (p : A.Entry r)
    (w : p.x.Seat) (l : F.τ.Live F.deck w.note) :
    t.Seal A (F := F) ⟨w.note,w.tuned,l⟩ := by
  have m : A.Marked (fun _ => t.face) (fun _ => t.edge) p.x := fun i z =>
    (p.tag i z).mono (face_lo p.le _) (edge_lo _)
  exact m.ink est (fun _ => by gpay t unfold [face]) w l

lemma edge_hi (t : Theater) : t.edge + 2*t.eps ≤ t.s^5 := by
  have e : 2*t.eps ≤ t.s^5/4 := by gpay geometry t
  unfold edge; linarith only [e]

def bulk (t : Theater) := Real.exp (t.face + t.N/2)

lemma face_bulk (t : Theater) : Real.exp t.face ≤ t.bulk :=
  Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))

lemma bulk_hi (t : Theater) :
    Real.exp t.face + t.eps⁻¹*t.bulk ≤ Real.exp ((t.N:ℝ)^10) := by
  have eps : 1+t.eps⁻¹ ≤ (t.eps⁻¹)^2 := by gpay geometry t
  have n : 2*Real.log t.eps⁻¹ + (t.N:ℝ)/2 ≤ (t.N:ℝ)^10/4 := by
    have pos : 0 ≤ Real.log t.eps⁻¹ := Real.log_nonneg (by gpay geometry t)
    gpay t [pos,t.eps_N]
  refine (add_le_add t.face_bulk le_rfl).trans ?_
  rw [← one_add_mul]
  refine (mul_le_mul_of_nonneg_right eps (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_log (inv_pos.mpr t.eps_pos), ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp]
  unfold face; push_cast
  linarith only [n]

/-- Shaded within allowances so we can still add a sealed pair. -/
def Poster (A : t.Item) (x : F.Track (t.Pair r)) :=
  ∀ (i : t.RowLabel r) z,
    A.Draft F (t.area i z) (t.edge + 2*t.eps) (t.eps⁻¹*t.bulk) (t.eps⁻¹*t.mist r)
      (t.block i z ∘ x.sig)

/-- Publish sum and apply capacity guard. -/
lemma Poster.fee [WAPI] [PrismAPI] (est : Estate t.kit)
    {A : t.Item} {x y : F.Track (t.Pair r)} (hx : Poster A x) (hy : Seal A y)
    {b} (lim : t.Limit r A b) : (y+x).H ≤ b + t.eps^16 := by
  have m : A.Manuscript F (fun _ => (t.N:ℝ)^10) (fun _ => t.s^5) (y+x).sig := by
    intro i z
    rw [show t.block i z ∘ (y+x).sig = (t.block i z ∘ y.sig) + t.block i z ∘ x.sig from
      funext fun _ => map_add ..]
    have j := (hy i z).draft.mono
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤2) t.eps_pos.le)) le_rfl le_rfl
    refine (j.add (hx i z) F.good).mono t.edge_hi t.bulk_hi ?_
    rw [zero_add,mist,fog,t.DZ]
    gpay geometry t [t.E_pos r]
  obtain ⟨p,tag,_,e⟩ := A.publish F est (by norm_num) (one_mul _).symm (fun _ => le_rfl)
    (y+x).live m
  rw [one_mul] at e
  exact e.trans (add_le_add (lim p.packet ⟨p.tone,fun i z => (tag i z).fit⟩) le_rfl)

/-- Allowance for a single term of Poster. -/
abbrev Glyph (A : t.Item) (F : t.Frame r) (k) :=
  A.Draft F k (t.edge + 2*t.eps) t.bulk (t.mist r)

variable {A : t.Item} {k : Sector (Housing.Axis t.d)}

lemma glyph_trit {n : ℤ} (trit : |n| ≤ 1) {x} (h : n ≠ 0 → Glyph A F k x) :
    Glyph A F k (n • x) := by
  rw [abs_le] at trit
  rcases show n = 0 ∨ n = 1 ∨ n = -1 by omega with rfl|rfl|rfl
  · rw [zero_smul]
    exact (Shaded.zero F.good).mono le_rfl (Real.exp_pos _).le (t.mist_nn _)
  · rw [one_smul]
    exact h (by decide)
  · rw [neg_smul,one_smul]
    exact (h (by decide)).neg F.good

lemma glyph_sum {I : Type} [Finite I]
    (card : (Nat.card I : ℝ) ≤ t.eps⁻¹) {x : I → t.Ω r → t.Lane → t.R} (h : ∀ i : I, Glyph A F k (x i)) :
    A.Draft F k (t.edge+2*t.eps) (t.eps⁻¹*t.bulk) (t.eps⁻¹*t.mist r) (∑ᶠ i, x i) :=
  (Shaded.finsum F.good x h).mono le_rfl
    (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right card (t.mist_nn r))
