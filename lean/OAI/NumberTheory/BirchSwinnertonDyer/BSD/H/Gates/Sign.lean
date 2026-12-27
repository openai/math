module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Clock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Ink

@[expose] public section
noncomputable section

/-!
# Sign splitting on a tripod

Split into pieces of positive and negative slope. After reversing, either
can serve as positive slope piece with ray A. To juxtapose a negative
piece split the second input on the complementary line (two other
rays). Either piece has slope negative on a line with negative ray A;
since the first piece's lower slope bound transfers, they have opposite
signs on this line.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

namespace Line

/-- Orient this way (true) or the reverse (false). -/
def dir (l : Line) : Bool → Line
  | true => l
  | false => l.rev

@[simp] lemma dir_axis (l : Line) (s : Bool) : (l.dir s).axis = l.axis := by cases s <;> rfl

def around (i : Fin 3) : TLine :=
  ⟨i+1,i+2,by fin_cases i <;> decide⟩

/-- Line on the two legs other than this negative leg. -/
def other (l : Line) : Line := ⟨l.axis, around l.line.neg⟩

@[simp] lemma other_axis (l : Line) : l.other.axis = l.axis := rfl

lemma other_ne (l : Line) (s : Bool) :
    (l.other.dir s).line.neg ≠ l.line.neg := by
  cases s
  · change l.line.neg + 1 ≠ l.line.neg
    generalize l.line.neg = i; fin_cases i <;> decide
  · change l.line.neg + 2 ≠ l.line.neg
    generalize l.line.neg = i; fin_cases i <;> decide

/-- Paired line: original negative leg and chosen positive leg. -/
def paired (l : Line) (s : Bool) : Line :=
  ⟨l.axis, ⟨(l.other.dir s).line.neg,l.line.neg,l.other_ne s⟩⟩

@[simp] lemma paired_axis (l : Line) (s : Bool) : (l.paired s).axis = l.axis := rfl

end Line

variable {R : Type} [CommRing R] [Spectra R]

def signCut (l : Line) (δ : ℝ) : Bool → (R →+ R)
  | true => up l 0 δ
  | false => down l 0 δ

protected lemma Stroke.signCut (l : Line) (δ s) {A} (hl : l.axis ∈ A) :
    Stroke A (R := R) (signCut l δ s) := by
  cases s
  · exact .down _ _ _ hl
  · exact .up _ _ _ hl

def Signed (l : Line) (T : ℝ) (x : R) (F : Bool → R) :=
  CutPair l 0 T x (F true) (F false)

namespace Signed

variable {l : Line} {T : ℝ} {x : R} {F : Bool → R} (h : Signed l T x F)
include h

lemma pair : CutPair l 0 T x (F true) (F false) := h

lemma sum : ∑ s, F s = x := by
  simpa [add_comm] using h.pair.eq_add.symm

lemma short (s) : Short (F s) T := by
  cases s
  · exact h.pair.short_z
  · exact h.pair.short_y

variable [Spectral R]

lemma mono {U} (e : T ≤ U) : Signed l U x F := h.pair.mono e

lemma zone {k} (hk : Compat {l,k}) {a b} (hx : Zone k x a b) (s) :
    Zone k (F s) a b := by
  cases s
  · exact (h.pair.zone hk hx).2
  · exact (h.pair.zone hk hx).1

lemma dir (s) : Below (l.dir s) (F s) (1/T) := by
  cases s
  · simpa [Line.dir] using h.pair.low.rev
  · simpa [Line.dir] using h.pair.high

lemma plus (s b) : Zone ((l.dir s).paired b) (F s) (1/T) T :=
  ⟨(h.dir s).transfer rfl rfl, (h.short s _).2⟩

open Filter Topology

lemma proj (I : Band) (s) :
    ∀ᶠ δ in 𝓝[>] 0, listen I (F s) = signCut l δ s (listen I x) := by
  filter_upwards [h.pair.eventually_listen I] with _ h
  cases s
  · exact h.2.symm
  · exact h.1.symm

omit h in
lemma minus (h' : Signed l.other T x F) (s) :
    Zone (l.paired s) (F s) (-T) (-(1/T)) :=
  ⟨(h'.short s _).1, (h'.dir s).rev.transfer (by simp) rfl⟩

end Signed

lemma Clock.Fits.sign {W : Type} [CommRing W] [Shop W] {M : Clock W} {i j}
    {x : W} {B} (h : M.Fits i x B) (l : Line) (e : i < j) :
    M.Run i j (fun u => ∃ F : Bool → W, (∀ s, M.Fits j (F s) B) ∧
      ∀ t ∈ u, Signed l (M j) (t x) (fun s => t (F s))) :=
  (h.split l 0 e).map (by
    rintro u ⟨y,z,-,hy,hz,c⟩
    refine ⟨fun s => if s then y else z, ?_, c⟩
    rintro (_|_)
    · exact hz
    · exact hy)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
