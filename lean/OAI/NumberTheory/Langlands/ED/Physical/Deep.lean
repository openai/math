module

public import OAI.NumberTheory.Langlands.ED.Physical.Mild
public import OAI.NumberTheory.Langlands.ED.Physical.Descent
public import OAI.NumberTheory.Langlands.ED.Physical.Torches
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open CategoryTheory.Langlands

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

/-- Pencil on widths after positive definite completion
(not necessarily upper-open). -/
structure Deep (s : Scalar R) (X : Cargo R d) : Prop where
  pencil : IsPencil s.target X.D X.A
  done : completed X.D = X.D

def Soft (X : Cargo R d) : Prop :=
  ∀ W ∈ X.D, Mild (X.A W)

structure View (s : Scalar R) (X Y : Cargo R d) : Prop where
  left : Deep s X
  right : Deep s Y
  sub : X.D ⊆ Y.D
  iso : X.A.IsoOn Y.A X.D

variable {X X' : Cargo R d} {Y Y' : Cargo R e}

lemma Deep.refl (h : Deep s X) : View s X X :=
  ⟨h,h,Set.Subset.rfl,.refl ..⟩

def chamber (D : Set (Width d)) : Set (Width d) :=
  {W | ∃ V ∈ D, Width.Positive (W - V)}

def heart (X : Cargo R d) : Cargo R d :=
  ⟨chamber X.D,X.A⟩

lemma Deep.upper (h : Deep s X) : Upper (heart X).D :=
  Upper.strictUpper h.pencil.domain.nonempty

lemma Deep.sub (h : Deep s X) : (heart X).D ⊆ X.D :=
  fun _ hw => h.done ▸ show _ ∈ completed X.D from Or.inr hw

lemma Deep.layer (h : Deep s X) : Layered X.D :=
  ⟨_,h.upper,h.sub⟩

lemma Deep.main (h : Deep s X) : View s (heart X) X :=
  ⟨⟨h.pencil.mono h.upper.domain h.sub,h.upper.completed_eq⟩,h,h.sub,.refl ..⟩

variable (v : s.Valid) [PencilExtension.{0}]
include v

lemma View.table (h : View s X X') {f} (hf : AdditiveFor s.target f) :
    euler f X.D X.A = euler f X'.D X'.A := by
  have q := h.right.layer.euler v.effective hf h.right.pencil
  apply h.left.layer.unique (h.left.layer.euler v.effective hf h.left.pencil) q.poly
  intro W hw
  rw [hf.iso v.effective (h.iso.app hw).some]
  exact q.agrees W (h.sub hw)

lemma View.rank (h : View s X X') : X.rk = X'.rk :=
  h.table v s.additive_brank

lemma View.degree (h : View s X X') : X.deg = X'.deg :=
  h.table v s.additive_bdeg

variable [Division.Laws]

lemma Deep.box (h : Deep s X) (k : Deep s Y) :
    IsBox s.target (tensorBi _) X.D Y.D X.A Y.A (pair s X Y).A :=
  isBox_tensor v.effective s.preservesTensor h.pencil k.pencil

lemma Deep.pairing (h : Deep s X) (k : Deep s Y) : Deep s (pair s X Y) :=
  ⟨(h.box v k).pencil,completed_completed⟩

lemma joint_view (h : Deep s X) (k : Deep s Y)
    {D E} (hd : IsDomain D) (he : IsDomain E) (sd : D ⊆ X.D) (se : E ⊆ Y.D)
    {A B} (a : Diagram.IsoOn A X.A D) (b : Diagram.IsoOn B Y.A E)
    {Z} (z : IsBox s.target (tensorBi _) D E A B Z) :
    View s ⟨joint D E,Z⟩ (pair s X Y) :=
  ⟨⟨z.pencil,completed_completed⟩,h.pairing v k,joint_mono sd se,
    (z.congr a b).unique ((h.box v k).mono hd he sd se) v.effective hd he⟩

lemma View.jointly (h : View s X X') (k : View s Y Y') :
    View s (pair s X Y) (pair s X' Y') :=
  joint_view v h.right k.right h.left.pencil.domain k.left.pencil.domain
    h.sub k.sub h.iso k.iso (h.left.box v k.left)

lemma soft_joint [R.NeutralTensor] (h : Deep s X) (k : Deep s Y)
    (a : Soft X) (b : Soft Y) : Soft (pair s X Y) := by
  have t := h.box v k
  obtain ⟨z⟩ := t.splits
  refine mild_done v (h.pencil.domain.split k.pencil.domain) t.pencil ?_
  rintro _ ⟨W,hw,V,hv,rfl⟩
  exact Mild.ret (Arith.Bundle.Neutral.tensor (a W hw) (b V hv)) _ _ (z.hom_inv hw hv)

end OAI.NumberTheory.Langlands.ED.Physical

namespace OAI.NumberTheory.Langlands.ED.Physical
variable {d e : Type} {D : Set (Width d)} {E : Set (Width e)}

private lemma below (h : Upper (completed D)) {W} (hw : W ∈ completed D) :
    ∃ V ∈ D, Width.Positive (W - V) := by
  obtain ⟨V,hv,p⟩ := h.down hw
  rcases hv with j | ⟨U,hu,q⟩
  · exact ⟨V,j,p⟩
  · exact ⟨U,hu,by simpa using p.add q⟩

lemma joint_at_full [Fintype d] [Fintype e] (h : Upper (completed D)) (k : Upper (completed E)) :
    joint (completed D) (completed E) = joint D E := by
  refine Set.Subset.antisymm ?_ (joint_mono subset_completed subset_completed)
  change completed _ ⊆ completed _
  conv_rhs => rw [← completed_completed]
  apply completed_mono
  rintro _ ⟨X,hx,Y,hy,rfl⟩
  obtain ⟨U,hu,p⟩ := below h hx
  obtain ⟨V,hv,q⟩ := below k hy
  right
  exact ⟨_,sum_mem_split hu hv,by rw [← Width.sum_sub]; exact p.sum q⟩

end OAI.NumberTheory.Langlands.ED.Physical
