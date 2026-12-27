module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CommSq.HCart
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.KernelSES
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable (C : Type*) [Category* C] [Abelian C]

structure Flag where
  G : CochainComplex C ℤ
  B : CochainComplex C ℤ
  T : CochainComplex C ℤ
  R : CochainComplex C ℤ
  N : CochainComplex C ℤ
  J : CochainComplex C ℤ
  arch : G ⟶ B
  residue : T ⟶ R
  n : N ⟶ J
  g : G ⊞ T ⟶ J
  mono : Mono n
  epi : Epi g

namespace Flag
variable {C} (A : Flag C)

attribute [instance] mono epi

abbrev h := biprod.map A.arch A.residue
abbrev D := Arrow.mk A.arch
abbrev L := Arrow.mk (biprod.lift A.h A.g)

abbrev k := biprod.desc A.g (-A.n)
abbrev X' := kernel A.k
def readN : A.X' ⟶ A.N := kernel.ι _ ≫ biprod.snd
def pair : A.X' ⟶ A.G ⊞ A.T := kernel.ι _ ≫ biprod.fst

instance epi_k : Epi A.k :=
  epi_of_epi_fac (biprod.inl_desc ..)

lemma kernel_series : IsSES (kernel.ι A.k) A.k := .kernel _

lemma lift : biprod.lift A.pair A.readN = kernel.ι A.k := by
  apply biprod.hom_ext <;> simp [pair, readN]

lemma square : CommSq A.readN A.pair A.n A.g := by
  have h := kernel.condition A.k
  rw [← A.lift] at h
  unfold k at h
  rw [biprod.lift_desc, comp_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  exact ⟨h.symm⟩

lemma cart : A.square.HCart := by
  rw [← A.square.hCart_flip_iff]
  apply CommSq.hCart_of_ses
  rw [A.lift]
  exact A.kernel_series

abbrev O := Arrow.mk (biprod.lift (A.pair ≫ A.h) A.readN)

def enter : A.O ⟶ A.L :=
  Arrow.homMk A.pair (biprod.map (𝟙 _) A.n) (A.square.addRight A.h).w.symm

instance : QuasiIso (mf A.enter) :=
  (A.cart.addRight A.h).quasiIso

def forget : A.L ⟶ A.D :=
  Arrow.homMk (biprod.fst : A.G ⊞ A.T ⟶ A.G)
    ((biprod.fst : (A.B ⊞ A.R) ⊞ A.J ⟶ A.B ⊞ A.R) ≫ (biprod.fst : A.B ⊞ A.R ⟶ A.B))
    (by change biprod.fst ≫ A.arch = biprod.lift (biprod.map A.arch A.residue) A.g ≫ _; simp)

section compact
open scoped ZeroObject
variable {A} {Z : CochainComplex C ℤ} {z : Z ⟶ A.G ⊞ A.T}

/-- Map from the compact source into the open one. -/
def tighten (e : IsSES z A.g) : Z ⟶ A.X' :=
  kernel.lift _ (z ≫ biprod.inl) (by rw [assoc, k, biprod.inl_desc, e.zero])

@[reassoc]
lemma tighten_pair (e : IsSES z A.g) : tighten e ≫ A.pair = z := by
  rw [tighten, pair, kernel.lift_ι_assoc, assoc, biprod.inl_fst, comp_id]

lemma series (e : IsSES z A.g) : IsSES (tighten e) A.readN :=
  IsSES.nine_left e A.kernel_series (.id_zero _) (.biprod_inl ..) (.id_zero _)
    (kernel.lift_ι ..).symm
    (by rw [comp_id, k, biprod.inl_desc])
    (comp_id _).symm
    (by simp)
end compact

instance : Mono A.pair where
  right_cancellation {_} f g h := by
    rw [← cancel_mono (kernel.ι A.k), ← A.lift]
    apply biprod.hom_ext
    · rw [assoc, biprod.lift_fst, assoc, biprod.lift_fst, h]
    · rw [assoc, biprod.lift_snd, assoc, biprod.lift_snd,
        ← cancel_mono A.n, assoc, assoc, A.square.w, ← assoc, h, assoc]

lemma mono_open (m : Mono A.L.hom) : Mono A.O.hom := by
  have : Mono (A.O.hom ≫ A.enter.right) := by
    rw [← Arrow.w]
    change Mono (A.pair ≫ _)
    infer_instance
  exact mono_of_mono _ A.enter.right

structure Hom (A' : Flag C) where
  G : A.G ⟶ A'.G
  B : A.B ⟶ A'.B
  T : A.T ⟶ A'.T
  R : A.R ⟶ A'.R
  N : A.N ⟶ A'.N
  J : A.J ⟶ A'.J
  arch : G ≫ A'.arch = A.arch ≫ B
  residue : T ≫ A'.residue = A.residue ≫ R
  n : N ≫ A'.n = A.n ≫ J
  g : biprod.map G T ≫ A'.g = A.g ≫ J

variable {A} {A' A'' : Flag C}

namespace Hom
variable (f : Hom A A')

def D : A.D ⟶ A'.D := Arrow.homMk f.G f.B f.arch

@[reassoc] lemma h :
    biprod.map f.G f.T ≫ A'.h = A.h ≫ biprod.map f.B f.R := by
  apply biprod.hom_ext <;> simp [Flag.h, f.arch, f.residue]

def L : A.L ⟶ A'.L :=
  Arrow.homMk (biprod.map f.G f.T) (biprod.map (biprod.map f.B f.R) f.J) (by
    apply biprod.hom_ext <;> simp [Flag.L, f.g, f.h])

lemma k :
    A.k ≫ f.J = biprod.map (biprod.map f.G f.T) f.N ≫ A'.k := by
  apply biprod.hom_ext' <;> simp [Flag.k, f.g, f.n]

def X' : A.X' ⟶ A'.X' := kernel.map _ _ _ _ f.k

@[reassoc]
lemma X'_pair : f.X' ≫ A'.pair = A.pair ≫ biprod.map f.G f.T := by
  simp [X', pair]

lemma X'_readN : f.X' ≫ A'.readN = A.readN ≫ f.N := by
  simp [X', readN]

def O : A.O ⟶ A'.O :=
  Arrow.homMk f.X' (biprod.map (biprod.map f.B f.R) f.N) (by
    apply biprod.hom_ext <;> simp [Flag.O, f.X'_pair_assoc, f.X'_readN, f.h])

lemma enter : A.enter ≫ f.L = f.O ≫ A'.enter := by
  apply Arrow.hom_ext
  · exact f.X'_pair.symm
  · apply biprod.hom_ext <;> simp [Flag.enter, O, L, f.n]

lemma forget : A.forget ≫ f.D = f.L ≫ A'.forget := by
  apply Arrow.hom_ext
  · exact (biprod.map_fst _ _).symm
  · change (biprod.fst ≫ biprod.fst) ≫ f.B =
      biprod.map (biprod.map f.B f.R) f.J ≫ biprod.fst ≫ biprod.fst
    simp

end Hom

structure SES (i : Hom A A') (p : Hom A' A'') : Prop where
  G : IsSES i.G p.G
  B : IsSES i.B p.B
  T : IsSES i.T p.T
  R : IsSES i.R p.R
  N : IsSES i.N p.N
  J : IsSES i.J p.J

namespace SES
variable {i : Hom A A'} {p : Hom A' A''} (s : SES i p)
include s

lemma D : ArrowSES i.D p.D := ⟨s.G, s.B⟩

lemma L : ArrowSES i.L p.L :=
  ⟨s.G.biprod_map s.T, (s.B.biprod_map s.R).biprod_map s.J⟩

lemma O : ArrowSES i.O p.O :=
  ⟨((s.G.biprod_map s.T).biprod_map s.N).kernel_map s.J i.k p.k inferInstance,
   (s.B.biprod_map s.R).biprod_map s.N⟩

end SES
end Flag
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
