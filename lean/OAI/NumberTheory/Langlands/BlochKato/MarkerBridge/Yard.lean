module

public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.CRef
public import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled

/-!
# Yard for references
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.MarkerBridge

open Geometry.Langlands

open ArithmeticIntersections Packet Mega Mark

open scoped Pointwise Ac

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
variable (m : MarkerBridge r M)
variable {a b : Word} {A B : Lab finiteKit} {z : Set Wire}
variable {c : Circuit}
variable [M.Quality] [LMS.CompletionTheory.{0}]
variable {v : M.S.Place} (s : Arith.Specialization v)
variable (d : PosReal)

theorem centered_mark (p : Place A) (x) :
    (m.mark s p x).Centered ↔ v.system.Centered x :=
  Port.centered_sys ..

/-- Rescaled centered references, with circuit action via the marker bridge. -/
def Yard (_m : MarkerBridge r M) (s : Arith.Specialization v) (d : PosReal) :=
  Rescaled d (M.CRef s)

variable {s} [s.Good]

theorem centered_drive (c) (x : M.Ref s) :
    (m.drive c x).Centered ↔ x.Centered :=
  Port.centered_sys ..

namespace Yard

section
omit [s.Good]

instance : MetricSpace (m.Yard s d) :=
  inferInstanceAs (MetricSpace (Rescaled _ _))
instance : Zero (m.Yard s d) :=
  inferInstanceAs (Zero (Rescaled _ _))
instance : CAT0 (m.Yard s d) :=
  inferInstanceAs (CAT0 (Rescaled _ _))
instance : CompleteSpace (m.Yard s d) :=
  inferInstanceAs (CompleteSpace (Rescaled _ _))

variable {m d}

def ref (x : m.Yard s d) : M.Ref s := x.1.ref

theorem centered (x : m.Yard s d) : x.ref.Centered := x.1.centered

def mk (x : M.Ref s) (hx : x.Centered) : m.Yard s d := ⟨⟨x,hx⟩⟩

@[simp] theorem ref_mk (x : M.Ref s) (hx) : (mk (m := m) (d := d) x hx).ref = x := rfl

@[ext] theorem ext {x y : m.Yard s d} (h : x.ref = y.ref) : x = y :=
  Rescaled.ext (CRef.ext h)

@[simp] theorem ref_zero : (0 : m.Yard s d).ref = 0 := rfl

theorem dist_eq (x y : m.Yard s d) : dist x y = d * dist x.ref y.ref := rfl

@[simp] theorem ref_interp (x y : m.Yard s d) (t) :
    (interp x y t).ref = interp x.ref y.ref t :=
  (congrArg CRef.ref (Rescaled.val_interp x y t)).trans (CRef.ref_interp ..)

end

variable {m d}

instance : MulAction Sym (m.Yard s d) where
  smul g x := mk _ (x.centered.smul g)
  one_smul x := ext (one_smul Sym x.ref)
  mul_smul g h x := ext (mul_smul g h x.ref)

instance : MulAction Circuit (m.Yard s d) where
  smul c x := mk _ ((m.centered_drive c x.ref).mpr x.centered)
  one_smul x := ext (m.drive_one x.ref)
  mul_smul c c' x := ext (m.drive_mul c c' x.ref)

@[simp] theorem ref_smul (g : Sym) (x : m.Yard s d) : (g • x).ref = g • x.ref := rfl
@[simp] theorem ref_circuit (c : Circuit) (x : m.Yard s d) :
    (c • x).ref = m.drive c x.ref := rfl

instance : Compatible (m.Yard s d) where
  conj g c d he x := ext (m.conj_drive g c d he x.ref)
  rename _ hs hm _ hg _ h x :=
    ext (Cell.ext (((m.gate_rename _ hs hm _ hg _ h).turn x.ref).symm))

def tensor (x y : m.Yard s d) : m.Yard s d :=
  mk _ (x.centered.tensor y.centered)

@[simp] theorem ref_tensor (x y : m.Yard s d) :
    (x.tensor y).ref = x.ref.tensor y.ref := rfl

@[simp] theorem supports_ref {x : m.Yard s d} : Supports z x.ref ↔ Supports z x :=
  ⟨fun h _ hg => ext (h _ hg), fun h _ hg => congrArg ref (h _ hg)⟩

theorem holds_iff (lz : Local z) {x : m.Yard s d} :
    Holds z x ↔ Supports z x.ref :=
  ⟨fun h => supports_ref.mpr h.1, fun h =>
    ⟨supports_ref.mp h,fun _ hc => ext (m.drive_local lz hc h)⟩⟩

@[simp] theorem smul_zero (g : Sym) : g • (0 : m.Yard s d) = 0 :=
  ext (Ref.smul_zero g)

@[simp] theorem circuit_zero (c : Circuit) : c • (0 : m.Yard s d) = 0 :=
  ext (m.drive_zero c)

@[simp] theorem dist_smul (g : Sym) (x y : m.Yard s d) :
    dist (g • x) (g • y) = dist x y :=
  congrArg (fun t : ℝ => d * t) (((Ref.similarity_smul g).isometry rfl).dist_eq x.ref y.ref)

@[simp] theorem dist_circuit (c : Circuit) (x y : m.Yard s d) :
    dist (c • x) (c • y) = dist x y :=
  congrArg (fun t : ℝ => d * t) (((m.similarity_drive s c).isometry rfl).dist_eq x.ref y.ref)

end Yard

end OAI.NumberTheory.Langlands.BlochKato.MarkerBridge
