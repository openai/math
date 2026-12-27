module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {U : P.C} {X Y Z : P.RAb}

/-- Closed subgroup of an LC group. -/
def LCClosed (S : Subobject X) : Prop := LC (cokernel S.arrow)

/-- A lattice is a discrete cocompact closed subgroup. -/
structure LCLattice (S : Subobject X) : Prop where
  lc : LC X
  discrete : LCDiscrete (S : P.RAb)
  compact : LCCompact (cokernel S.arrow)

theorem LCLattice.closed {S : Subobject X} (hS : LCLattice S) : LCClosed S := hS.compact.lc

/-- Lattice normalization on `X`: combine counting and probability. -/
def latticeOrigin (S : Subobject X) : ℝ :=
  counting (S : P.RAb) + probability (cokernel S.arrow) - defect S.arrow (cokernel.π S.arrow)

/-- Integral measure normalization on `Y`: image lattice plus kernel length. -/
def integralOrigin (f : X ⟶ Y) : ℝ :=
  latticeOrigin (imageSubobject f) + (kernel f).entropy.toReal

/-- Also consider forms with general LC target. -/
structure IsLCForm (f : X ⟶ Y) : Prop where
  src : LCDiscrete X
  tgt : LC Y
  ker : LCFinite (kernel f)
  coker : LCCompact (cokernel f)

theorem IsForm.ker {f : X ⟶ Y} (hf : IsForm f) : LCFinite (kernel f) :=
  hf.kernel' _ (limit.isLimit _)

theorem IsForm.coker {f : X ⟶ Y} (hf : IsForm f) : LCCompact (cokernel f) :=
  hf.cokernel' _ (colimit.isColimit _)

theorem IsForm.isLCForm {f : X ⟶ Y} (hf : IsForm f) : IsLCForm f :=
  ⟨hf.src, hf.tgt.lc, hf.ker, hf.coker⟩

theorem FiniteBan.isIso_nat (hX : FiniteBan X) (n : ℕ) (hn : 0 < n) :
    IsIso (n • 𝟙 X) := by
  rw [← hX.banach.scalar.natCast]
  exact hX.banach.scalar.isIso (isUnit_iff_ne_zero.mpr (by positivity))

theorem IsLatticeMap.mono_nat {f : X ⟶ Y} (hf : IsLatticeMap f) (n : ℕ) (hn : 0 < n) :
    Mono (n • 𝟙 X) := by
  have := hf.mono
  have := hf.isForm.tgt.isIso_nat n hn
  have : Mono ((n • 𝟙 X) ≫ f) := by
    simpa using (inferInstance : Mono (f ≫ (n • 𝟙 Y)))
  exact mono_of_mono _ f

namespace Balls

variable (B : Balls X) {r s : ℝ}

def Closed (A : X.Part) : Prop := B.cl A ≤ A
def IsClosed (S : Subobject X) : Prop := B.Closed S.part

theorem cl_apply (A : X.Part) (x : X U) :
    B.cl A x ↔ ∀ r > 0, (A + B.ball r) x := by simp [cl]

theorem le_cl (A : X.Part) : A ≤ B.cl A :=
  le_iInf fun _ => le_iInf fun _ => Part.le_add_l ..

theorem cl_le (A : X.Part) (hr : 0 < r) : B.cl A ≤ A + B.ball r :=
  iInf_le_of_le r (iInf_le _ hr)

theorem cl_mono : Monotone B.cl := fun _ _ h =>
  iInf_mono fun _ => iInf_mono fun _ => add_le_add h le_rfl

@[simp] theorem cl_top : B.cl ⊤ = ⊤ := top_unique (B.le_cl _)
@[simp] theorem cl_bot : B.cl ⊥ = ⊥ := by simp only [cl, Part.bot_add]; exact B.sep

theorem cl_neg (A : X.Part) : B.cl (-A) = -B.cl A := by
  simp only [cl, Part.neg_iInf, neg_add, B.neg_ball]

theorem closed_cl (A : X.Part) : B.Closed (B.cl A) := by
  refine le_iInf fun r => le_iInf fun hr => (B.cl_le _ (half_pos hr)).trans ?_
  refine (add_le_add (B.cl_le A (half_pos hr)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (by simpa using B.add_ball (half_pos hr).le (half_pos hr).le)

@[simp] theorem cl_cl (A : X.Part) : B.cl (B.cl A) = B.cl A :=
  le_antisymm (B.closed_cl _) (B.le_cl _)

theorem add_cl_le (A D : X.Part) : B.cl A + B.cl D ≤ B.cl (A + D) := by
  refine le_iInf fun r => le_iInf fun hr => ?_
  refine (add_le_add (B.cl_le A (half_pos hr)) (B.cl_le D (half_pos hr))).trans ?_
  rw [add_add_add_comm]
  exact add_le_add le_rfl (by simpa using B.add_ball (half_pos hr).le (half_pos hr).le)

theorem isGroup_cl {A : X.Part} (hA : A.IsGroup) : (B.cl A).IsGroup := by
  refine Part.IsGroup.of_eq (le_antisymm ?_ (Part.le_add_l ..)) ?_
  · simpa only [hA.add_self] using B.add_cl_le A A
  · rw [← B.cl_neg, hA.neg_eq]

/-- Closure of a subgroup. -/
def closure (S : Subobject X) : Subobject X := (B.isGroup_cl S.isGroup_part).subobject

@[simp] theorem part_closure (S : Subobject X) : (B.closure S).part = B.cl S.part :=
  Part.IsGroup.part_subobject _

theorem le_closure (S : Subobject X) : S ≤ B.closure S := by
  rw [← Subobject.part_le_iff, B.part_closure]; exact B.le_cl _

theorem isClosed_closure (S : Subobject X) : B.IsClosed (B.closure S) := by
  rw [IsClosed, B.part_closure]; exact B.closed_cl _

theorem closure_mono : Monotone B.closure := by
  intro S T h
  rw [← Subobject.part_le_iff, B.part_closure, B.part_closure]
  exact B.cl_mono (Subobject.part_mono h)

theorem cl_ball_le (hr : 0 ≤ r) (hs : r < s) : B.cl (B.ball r) ≤ B.ball s := by
  refine (B.cl_le _ (sub_pos.mpr hs)).trans ?_
  simpa using B.add_ball hr (sub_pos.mpr hs).le

theorem closed_bot : B.Closed ⊥ := B.cl_bot.le
theorem closed_top : B.Closed ⊤ := le_top
theorem isClosed_bot : B.IsClosed ⊥ := by
  rw [IsClosed, Subobject.part_bot]; exact B.closed_bot
theorem isClosed_top : B.IsClosed ⊤ := by
  rw [IsClosed, Subobject.part_top]; exact B.closed_top

variable {B} {A D : X.Part} {S T : Subobject X}

theorem Closed.cl_eq (h : B.Closed A) : B.cl A = A := le_antisymm h (B.le_cl _)

theorem Closed.cl_le_iff (h : B.Closed D) : B.cl A ≤ D ↔ A ≤ D :=
  ⟨(B.le_cl _).trans, fun h' => (B.cl_mono h').trans h⟩

theorem IsClosed.closure_eq (h : B.IsClosed S) : B.closure S = S := by
  apply Subobject.part_injective
  rw [B.part_closure]; exact Closed.cl_eq h

theorem IsClosed.closure_le_iff (h : B.IsClosed T) : B.closure S ≤ T ↔ S ≤ T := by
  rw [← Subobject.part_le_iff, B.part_closure, Closed.cl_le_iff h, Subobject.part_le_iff]

theorem Closed.inf (hA : B.Closed A) (hD : B.Closed D) : B.Closed (A ⊓ D) :=
  le_inf (hA.cl_le_iff.mpr inf_le_left) (hD.cl_le_iff.mpr inf_le_right)

theorem Closed.iInf {ι : Sort*} {A : ι → X.Part} (h : ∀ i, B.Closed (A i)) :
    B.Closed (⨅ i, A i) := le_iInf fun i => (h i).cl_le_iff.mpr (iInf_le _ i)

theorem IsClosed.inf (hS : B.IsClosed S) (hT : B.IsClosed T) : B.IsClosed (S ⊓ T) := by
  rw [IsClosed, Subobject.part_inf]; exact Closed.inf hS hT

theorem IsClosed.iInf {ι : Sort*} {S : ι → Subobject X} (h : ∀ i, B.IsClosed (S i)) :
    B.IsClosed (⨅ i, S i) := by
  rw [IsClosed, Subobject.part_iInf]; exact Closed.iInf h

theorem RightCont.closed (h : B.RightCont) (r : ℝ) : B.Closed (B.ball r) := by
  rcases le_total r 0 with hr | hr
  · rw [B.ball_nonpos hr]; exact B.closed_bot
  show B.cl _ ≤ _
  conv_rhs => rw [← h]
  exact le_iInf fun _ => le_iInf fun hs => B.cl_ball_le hr hs

end Balls

theorem Banach.closed_ball (B : Banach 𝕜 X) (r : ℝ) : B.Closed (B.ball r) :=
  B.rightCont.closed r

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
