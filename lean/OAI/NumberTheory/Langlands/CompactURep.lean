module

public import OAI.NumberTheory.Langlands.CompactUnitary
public import OAI.NumberTheory.Langlands.FRep.ClassDefs

/-!
# Unitary representation classes and dual

Here "unitary dual" refers only to **finite-dimensional** continuous unitary
representations; our principal use is compact groups.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The underlying finite-dimensional representation. -/
def URep.rep (X : URep G) : FRep ℂ G :=
  FRep.of X.act

/-- Is the underlying representation simple? -/
def URep.Simple (X : URep G) : Prop := X.rep.Simple

/-- Unitarizable **and continuous**. -/
def FRep.UNITARY (X : FRep ℂ G) : Prop :=
  ∃ Y : URep G, X.Iso Y.rep

lemma URep.rep_UNITARY (X : URep G) : X.rep.UNITARY := ⟨X, .refl _⟩

lemma FRep.Iso.unitary {X Y : FRep ℂ G} (h : X.Iso Y) : X.UNITARY ↔ Y.UNITARY :=
  ⟨fun ⟨Z, i⟩ ↦ ⟨Z, h.symm.trans i⟩, fun ⟨Z, i⟩ ↦ ⟨Z, h.trans i⟩⟩

/-- Unitarizable and continuous. -/
def FRep.Class.UNITARY (x : FRep.Class ℂ G) : Prop := x.out.UNITARY

namespace URep

variable (G) in
/-- Classes of finite-dimensional continuous unitary representations. -/
def Class := {x : FRep.Class ℂ G // x.UNITARY}

/-- The class of the representation. -/
def cl (X : URep G) : Class G :=
  ⟨X.rep.cl, X.rep.out_cl.unitary.mpr X.rep_UNITARY⟩

namespace Class

/-- The underlying class. -/
def toClass (x : Class G) : FRep.Class ℂ G := x.1

@[ext]
lemma ext {x y : Class G} : x.toClass = y.toClass → x = y :=
  Subtype.ext

lemma unitary (x : Class G) : x.toClass.UNITARY := x.2

variable (x : Class G)

/-- Chosen unitary representative. -/
@[no_expose] def urep : URep G := x.unitary.choose

/-- Underlying representation of the chosen representative. -/
abbrev rep := x.urep.rep

lemma rep_iso : x.rep.Iso x.toClass.out := x.unitary.choose_spec.symm

@[simp] lemma rep_cl : x.rep.cl = x.toClass := x.rep_iso.cl.trans x.toClass.cl_out

@[simp] lemma urep_cl : x.urep.cl = x := ext x.rep_cl

/-- Simplicity of the class via the chosen representative. -/
abbrev Simple := x.rep.Simple

/- Shortcuts for data on the chosen representative. -/
abbrev dim := x.urep.dim
abbrev Space := x.urep.Space
abbrev ρ := x.urep.ρ
abbrev coeff := x.urep.coeff
abbrev act := x.urep.act
abbrev isom := x.urep.isom
abbrev char := x.urep.char

end Class

lemma cl_eq_iff {X Y : URep G} : X.cl = Y.cl ↔ X.rep.Iso Y.rep :=
  Iff.trans ⟨congrArg Class.toClass, Class.ext⟩ FRep.cl_eq_iff

lemma cl_iso (X : URep G) : X.cl.rep.Iso X.rep :=
  FRep.cl_eq_iff.mp X.cl.rep_cl

end URep

variable (G) in
/-- Classes of simple finite-dimensional continuous unitary representations. -/
def UDual := {x : URep.Class G // x.Simple}

namespace UDual

/-- The unitary representation class. -/
def val (x : UDual G) : URep.Class G := x.1

@[ext]
lemma ext {x y : UDual G} : x.val = y.val → x = y :=
  Subtype.ext

variable (x : UDual G)

/- Shortcuts for data on the chosen representative. -/
abbrev urep := x.val.urep
abbrev rep := x.val.rep
abbrev dim := x.urep.dim
abbrev Space := x.urep.Space
abbrev ρ := x.urep.ρ
abbrev coeff := x.urep.coeff
abbrev act := x.urep.act
abbrev isom := x.urep.isom
abbrev char := x.urep.char

lemma simple : x.rep.Simple := x.2

lemma iso_iff (y : UDual G) : x.rep.Iso y.rep ↔ x = y := by
  change x.val.urep.rep.Iso y.val.urep.rep ↔ _
  rw [← URep.cl_eq_iff, URep.Class.urep_cl, URep.Class.urep_cl]
  exact ⟨ext, congrArg val⟩

end UDual

end

end OAI.NumberTheory.Langlands
