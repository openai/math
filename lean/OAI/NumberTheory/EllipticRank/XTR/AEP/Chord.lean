module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Duet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

variable (h : Horn E V)

@[internal] def rest (s t : MaskBits E) : MaskBits E :=
  XTR.oppSet (★(s ∪ t) : MaskBits E)

/-- Negative indicator on s reexpressed via negative ray for disjoint t
and positive ray on the remaining bits. -/
lemma chord {s t : MaskBits E} (d : Apart s t) (g : Recoder E) :
    note h g (blue s) = note h g (shade t) + sun h (ipair g (rest s t)) := by
  rw [sun_ipair]
  apply note_add h g (shade_box _) (red_box _) (blue_box _)
  standardize with d
  intro i
  by_cases a : i ∈ s
  · simp [a,Finset.disjoint_left.mp d a]
  · by_cases b : i ∈ t <;> simp [a,b]

variable {I B C : Obj.{0}}

/-- Masks and frame. -/
abbrev Lineup (E : EC.Env) (I : Obj.{0}) :=
  (I ⟶ᵢ MaskBits E) ×ᵢ (MaskBits E ×ᵢ Recoder E)

/-- Route temperatures to masks. -/
@[internal] def dial (p : Lineup E I) (a : Vec I) : Temp E :=
  ★(drive p.1 a)

variable [f : HFinite I]

@[internal] def span (p : Lineup E I) (s : IPred I) : MaskBits E :=
  ★(letI := f; stack p.1 s)

/-- Joint framing. -/
@[internal] def Together (X : Source E ⟶ᵢ I ⟶ᵢ B)
    (Y : Source E ⟶ᵢ C) (p : Lineup E I) : Prop :=
  ★[b:=aepBatch, q:=pad, i:=(inferInstance : HFinite (Source E)),
    n:=(inferInstance : Nonempty (Source E))]
    (letI := f; letI := i; letI := n; Slots b q X Y p.1 p.2.1 p.2.2)

variable {X : Source E ⟶ᵢ I ⟶ᵢ B} {Y : Source E ⟶ᵢ C} {p : Lineup E I}

open scoped Classical

namespace Together
variable (k : Together X Y p)
include k

lemma bounded {a} (ma : InBox a) : InBox (dial p a) := by
  have u : 0 ≤ U := by trop
  standardize with f k ma u; exact k.bounded ma u

/-- Pairing RHS can use entropy rates. -/
lemma dot_eq (n : (hcard I : ℝˢ) ≤ Q 1160000)
    {a b} (ma : InBox a) (mb : InBox b) :
    mass (dot (dial p a) (dial p b)) =
    mass (hsum fun i => a i * b i * hH (coord X i)) := by
  have x :
      |dot (dial p a) (dial p b) - hsum (fun i => a i * b i * hH (coord X i))| ≤
      hcard I * (U*U*(4/pad)) := by
    standardize with f k ma mb
    let := Fintype.ofFinite I
    simpa [tsum_fintype] using k.cross ma mb
  xrtrop +cash [dot_size (k.bounded ma) (k.bounded mb)]

lemma light (s : IPred I) :
    dial p (bulb s) = red (span p s) := by
  standardize with f k; exact k.light s

lemma dark (s : IPred I) :
    dial p (minus (bulb s)) = blue (span p s) := by
  have x : dial p (minus (bulb s)) = minus (dial p (bulb s)) := by
    standardize; funext i
    simp [drive,← tsum_neg]
    apply tsum_congr; intro j; split_ifs <;> norm_num
  rw [x,k.light]; standardize; ext; simp; split_ifs <;> norm_num

lemma apart (s : IPred I) : Apart (span p s) (ifst (isnd p)) := by
  standardize with f k; exact k.separate s

lemma plays_face (s : IPred I) :
    Plays (face X s) (ipair (isnd (isnd p)) (span p s)) := by
  standardize with f k; exact k.face s

lemma plays_y :
    Plays Y (ipair (isnd (isnd p)) (ifst (isnd p))) := by
  standardize with f k; exact k.endpt

end Together

/-- Joint framing exists by coding lemma. -/
lemma together (n : (hcard I : ℝˢ) ≤ Q 1160000)
    (i : Broad I) (b : Broad B) (x : WideArrow X) (y : WideArrow Y)
    (m : hMutual X) (j : hIndep X Y) :
    ∃ p, Broad p ∧ Together X Y p := by
  have w : ∃ p, Together X Y p := by
    have r := ready E
    have z : hcard I + 1 ≤ pad := by trop
    standardize with f r m j z
    obtain ⟨s,t,g,k⟩ := r.slots X Y m j z
    exact ⟨(s,t,g),k⟩
  exact ⟨★(Classical.choose w), by brief, ★(Classical.choose_spec w)⟩
