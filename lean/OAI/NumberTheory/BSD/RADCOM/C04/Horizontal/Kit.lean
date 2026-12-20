module
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.FrameAPI
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Mold
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.BlockLA

/-!
# Internal geometry interface for literal horizontal realization

We use the chosen coordinate frames to produce literal shapes
(`Mold`) and matrices. Service `Kit` supplies the main geometric
bounds, independently of categorical realizations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

open Budget Filter AG Space CategoryTheory

abbrev Op (E : Curve) := ℕ → E.world.Fn →ₗ[KB] E.world.Fn

structure Reg (E : Curve) where
  m : Mold
  f (D : ℕ) : Frame E.world (m.ix D)

namespace Reg

variable {E : Curve}

@[expose] def ofFrames (k : ℕ) (G : ℕ → FinFrame E.world) : Reg E where
  m := .atom k (fun D => (G D).size) (fun D => (G D).frame.proj)
  f D := (G D).frame

lemma ofFrames_plain (k : ℕ) {n : ℕ → ℕ} (G : (D : ℕ) → Frame E.world (Fin (n D)))
    (h : ∀ D, (G D).proj = 1) :
    ofFrames k (fun D => ⟨n D, G D⟩) = ⟨.plain k n, G⟩ := by
  exact congrArg (fun e => Reg.mk (.atom k n e) G) (funext h)

/-- Coordinate matrix operation with independent shape and frame arguments. -/
@[expose] def mat (X Y : Reg E) (g : Op E) : X.m.Mat Y.m :=
  fun D => (X.f D).mat (Y.f D) (g D)

end Reg

variable (E : Curve) {s t : Finset ℕ} {A B : HMat ℕ}

/-- Raw coordinate package at a width. Grouping these data lets us
rewrite all dependent indices in one go at unary widths. -/
def reg (A : HMat ℕ) : Reg E :=
  .ofFrames (Classical.epsilon A.PD).card (E.frame A)

lemma reg_eq (ha : A.PD s) : reg E A = .ofFrames s.card (E.frame A) := by
  rw [reg, ha.epsilon]

@[expose] section

abbrev sh (A : HMat ℕ) := (reg E A).m
abbrev fr (A : HMat ℕ) := (reg E A).f

lemma grade (ha : A.PD s) : (sh E A).grade = s.card := by
  rw [sh, reg_eq E ha]; rfl

end

lemma proj (A D) : (sh E A).id D = (fr E A D).proj := by unfold sh fr reg; rfl

@[expose] def mat (A B : HMat ℕ) (g : Op E) : (sh E A).Mat (sh E B) :=
  (reg E A).mat (reg E B) g

lemma mat_apply (A B g D) : mat E A B g D = (fr E A D).mat (fr E B D) (g D) := rfl

lemma mat_id (A) : mat E A A (fun _ => LinearMap.id) = (sh E A).id := funext fun D => (proj E A D).symm

lemma mat_add (A B) (g k : Op E) : mat E A B (g+k) = mat E A B g + mat E A B k :=
  funext fun D => map_add ((fr E A D).mat (fr E B D)) ..

lemma mat_smul (A B) (x : KB) (g : Op E) : mat E A B (x • g) = x • mat E A B g :=
  funext fun D => map_smul ((fr E A D).mat (fr E B D)) ..

@[expose] section

def unit : Mold.Mat 1 (sh E 0) :=
  fun D => Matrix.of fun k _ => (fr E 0 D).coord 1 k

def join (A B C : HMat ℕ) : Mold.Mat (sh E A * sh E B) (sh E C) :=
  fun D => Matrix.of fun k ij =>
    (fr E C D).coord ((fr E A D).sec ij.1 * (fr E B D).sec ij.2) k

def pull (A : HMat ℕ) (P : QMat ℕ ℕ) : Op E :=
  fun D => E.widthPull kbI color color (D^2 • A) P

def deck (A : HMat ℕ) (t : pt KB ⟶ E.world) : Op E :=
  fun D => E.deck kbI color (D^2 • A) t

variable {E} in
def mul (x : LitMult E) : Op E :=
  fun D => LinearMap.mulLeft KB (x D)

/-- Finite-level map on sections. -/
def Runs (A B : HMat ℕ) (g : Op E) : Prop :=
  ∀ᶠ D in divFilter, ∀ x ∈ (E.dLine D A).sects, g D x ∈ (E.dLine D B).sects

/-- Arithmetic bounds for coordinate matrices. -/
structure Cost {X Y : Mold} (M : X.Mat Y) (c : ℝ) : Prop where
  based : Based ⊤ (entries M)
  pays : Pays (c • Bill.atRP none) (entries M)

class Kit : Prop where
  unit (E : Curve) : Cost (unit E) 0
  proj (E : Curve) {s A} : HMat.PD A s → Cost (sh E A).id 0
  join (E : Curve) {s t A B} :
    HMat.PD A s → HMat.PD B t → Cost (join E A B (A+B)) 0
  mul {E : Curve} {s A B} {x : LitMult E} {c} :
    HMat.PD A s → HMat.PD B s → LitMult.Good (B-A) x c →
    Runs E A B (mul x) ∧ Cost (mat E A B (mul x)) c
  pull (E : Curve) {s t A} {P : QMat ℕ ℕ} :
    HMat.PD A s → HMat.PD (A.pull P) t → P.Integral True color color →
    Runs E A (A.pull P) (pull E A P) ∧ Cost (mat E A (A.pull P) (pull E A P)) 0
  deck (E : Curve) {s A} {u : pt KB ⟶ E.world} :
    HMat.PD A s → IsOfFinAddOrder u →
    Runs E A A (deck E A u) ∧ Cost (mat E A A (deck E A u)) 0

end

variable [FrameAPI]

lemma frame_for (ha : A.PD s) :
    ∀ᶠ D in divFilter, (fr E A D).For (E.dLine D A) :=
  E.frame_for ha.width ha.pd

lemma frame_over (ha : A.PD s) :
    ∀ᶠ D in divFilter, (fr E A D).Over iField :=
  E.frame_over ha.width ha.pd

lemma frame_loss (ha : A.PD s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D in divFilter, ∀ {r} (v : Abs r),
      (fr E A D).Loss v (E.dLine D A) (E.clip r (Real.exp (C * D))) := by
  obtain ⟨C, h, H⟩ := E.frame_good ha.width ha.pd
  exact ⟨C, h, H.mono fun _ h' => h'.loss⟩

lemma frame_loss_good (ha : A.PD s) {p} (hp : E.Good p) (v : Abs (some p)) :
    ∀ᶠ D in divFilter, (fr E A D).Loss v (E.dLine D A) 1 :=
  (E.frame_loss_good ha.width ha.pd hp).mono fun _ h => h v

lemma rank (ha : A.PD s) :
    ∀ᶠ D in divFilter, (((sh E A).id D).rank : ℝ) =
      (A.restr s).det * D ^ (2 * s.card) :=
  FrameAPI.rank E ha.width ha.pd

lemma good_of_cost (ha : A.PD s) (h : Cost (sh E A).id 0) :
    (sh E A).Good ⊤ := by
  refine ⟨?_, h.based, ?_, (frame_for E ha).mono fun _ hf => hf.proj_mul_proj⟩
  · obtain ⟨C, _, H⟩ := E.frame_good ha.width ha.pd
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, H.mono fun D hf => ?_⟩
    have b := hf.size_le.trans (mul_le_mul_of_nonneg_right hn.le (by positivity))
    rw [pow_mul] at b
    rw [ha.epsilon]
    exact_mod_cast b
  · simpa only [zero_smul] using! h.pays

lemma good [Kit] (ha : A.PD s) : (sh E A).Good ⊤ :=
  good_of_cost E ha (Kit.proj E ha)

end OAI.NumberTheory.BSD.RADCOM.HFrame
