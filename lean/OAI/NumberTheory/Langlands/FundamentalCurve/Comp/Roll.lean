module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Blend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Stage

/-! Rotation of Motifs. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} [Coherent B.R]
open Shutter Toric
variable {A C : B.R.Bundle} {ι : Type}
open Motif

lemma push_iSup {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {X Y : C} {ι : Sort*} (f : Mor X Y) (x : ι → Sb X) :
    f.push (⨆ i, x i) = ⨆ i, f.push (x i) :=
  GaloisConnection.l_iSup (α := Sb X) (β := Sb Y) f.gc

def Roll (A : B.R.Bundle) (r : Rack A.gen ι) :=
  ∀ p : ι → DyadRoot, ∃ f, A.Integral A f ∧
    ∀ q z, f.push (r.shape (root q) z) = r.shape (root (p*q)) z

lemma Roll.empty (A : B.R.Bundle) : Roll A (rack0 A) :=
  fun _ => ⟨_, A.integral_aid, fun q _ => by rw [Mor.aid_push]; congr 2; exact Subsingleton.elim ..⟩

lemma shape_one (a : MDS A.gen) (P z) :
    (rack1 a).shape P z = a.pkt (P 0) (z 0) := by
  rw [Rack.shape, iInf_unique]; rfl

lemma HB.roll {w : ℝ} {H : HB B.R w} (pos : 0 < w) (h : H.Law) :
    Roll H.E (rack1 (HB.axis pos h)) :=
  fun p => ⟨_, h.integral_rot (p 0), fun _ _ => by
    rw [shape_one,shape_one]
    exact h.rot_pkt ..⟩

lemma Roll.cons {d} {a : MDS A.gen} {r : Rack C.gen (Fin d)}
    (h : Roll A (rack1 a)) (k : Roll C r) :
    Roll (A.tensor C) (consRack a r) := by
  intro p
  obtain ⟨f,m,g⟩ := h (fun _ => p 0)
  obtain ⟨f',m',g'⟩ := k (Fin.tail p)
  refine ⟨_,m.tensor m', fun q z => ?_⟩
  rw [cons_shape,cons_shape,Sb.push_tensor]
  specialize g (fun _ => q 0) (fun _ => z 0)
  rw [shape_one,shape_one] at g
  exact congrArg₂ Sb.tensor g (g' (Fin.tail q) (Fin.tail z))

lemma HB.stack_roll {w : ℝ} {H : HB B.R w} (pos : 0 < w) (h : H.Law) (d) :
    Roll (H.panel d) (HB.stack pos h d) := by
  induction d with
  | zero => exact Roll.empty _
  | succ d ih => exact (HB.roll pos h).cons ih

variable [Fintype ι] {r : Rack A.gen ι}

lemma Roll.plain (h : Roll A r) : (Motif.plain r).Rolls := by
  intro p
  obtain ⟨f,m,g⟩ := h p
  exact ⟨_,m,fun _ => by simp only [Motif.plain,push_iSup,g,mul_one]⟩

lemma Roll.blend (h : Roll A r) {J : Type*} (a : J → ι → DyadRoot) (k : J → C.Cut) :
    (Blend.bud r C a k).Rolls := by
  intro p
  obtain ⟨f,m,g⟩ := h p
  refine ⟨_,m.tensor C.integral_aid,fun _ => ?_⟩
  simp only [Blend.formula,push_iSup,Sb.push_tensor,Mor.aid_push]
  refine iSup_congr fun j => iSup_congr fun z => iSup_congr fun _ => iSup_congr fun _ =>
    congrArg (Sb.tensor · (k j)) ?_
  change f.push (r.shape (root (a j * 1)) z) = r.shape (root (a j * p)) z
  rw [g,mul_one,mul_comm]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
