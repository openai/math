module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.Square.Axis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.BlochKato.Square.Triangle

/-!
# Compound constraints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Surface-independent compound constraint; used with nonnegative relative
part. -/
abbrev Compound (A : Slots G ι S) :=
  Age G × (Bool → A.Divisor)

variable {A : Slots G ι S} {M : Age.Score G}

/-- Total weight of a compound. -/
def load (c : Compound A) : Width :=
  Surface.moment c.1 + fun i => (c.2 i).deg

/-- Compound constraint kernel on a packet. -/
def Post.compound (P : Post G ι) (c : Compound A) : Cut S :=
  P.triAge A c.1 ⊔ P.axis false (c.2 false) ⊔ P.axis true (c.2 true)

theorem load_nonneg {c : Compound A} (hc : 0 ≤ c.1) : 0 ≤ load c :=
  add_nonneg ((map_zero _).symm.le.trans (Surface.moment_mono hc))
    (fun i => (c.2 i).nonneg)

namespace Post

variable (P : Post G ι)

theorem has_compound (c : Compound A) : (P.box A).Has (P.compound c) :=
  ((P.has_triAge ..).sup (P.has_axis ..)).sup (P.has_axis ..)

theorem compound_eq (i : Bool) (c : Compound A) :
    P.compound c = P.triAge A c.1 ⊔ P.axis i (c.2 i) ⊔ P.axis (!i) (c.2 (!i)) := by
  cases i
  · rfl
  · exact sup_right_comm ..

end Post

section

variable [A.DivisorAlgebra]

@[simp] theorem load_zero : load (0 : Compound A) = 0 := by
  ext i; simp [load]

theorem load_add (c d : Compound A) :
    load (c + d) = load c + load d := by
  ext i; simp [load,add_add_add_comm]

@[simp] theorem load_rel (f) :
    load ((f,0) : Compound A) = Surface.moment f := by ext; simp [load]

def singleAxis (i : Bool) (D : A.Divisor) : Compound A :=
  (0,Pi.single i D)

@[simp] theorem load_singleAxis (i) (D : A.Divisor) :
    load (singleAxis i D) = Pi.single i D.deg := by
  funext j
  obtain rfl|h := eq_or_ne j i <;> simp [load,singleAxis, *]

theorem load_total (c : Compound A) :
    c = singleAxis false (c.2 false) + singleAxis true (c.2 true) + (c.1,0) := by
  apply Prod.ext
  · simp [singleAxis]
  · funext i
    cases i <;> simp [singleAxis]

namespace Post

variable (P : Post G ι)

theorem compound_rel (f) :
    P.compound ((f,0) : Compound A) = P.triAge A f := by
  simp [compound,P.axis_zero,(P.has_triAge A f).1]

@[simp] theorem compound_zero : P.compound (0 : Compound A) = (P.box A).lo :=
  (P.compound_rel ..).trans (P.triAge_zero ..)

theorem compound_singleAxis (i) (D : A.Divisor) :
    P.compound (singleAxis i D) = P.axis i D := by
  rw [P.compound_eq i]
  simp [singleAxis,P.axis_zero,(P.has_axis i D).1]

end Post
end

variable [T2Space G] [SecondCountableTopology G]
variable [Uncountable ι] [GeometryTheory]
variable {P Q : Post G ι} {a : Cut S} (h : Payload A M)
include h

theorem Post.smul_compound (P : Post G ι) (g : Sym) (c : Compound A) :
    g • P.compound c = (g • P).compound c := by
  unfold compound
  rw [Cut.smul_sup,Cut.smul_sup,h.geometry.triAge_smul,
    P.smul_axis _ h.toSeams,P.smul_axis _ h.toSeams]

variable [DivisorTheory]

theorem Post.compound_sup (P : Post G ι) (c d : Compound A) :
    P.compound (c ⊔ d) = P.compound c ⊔ P.compound d := by
  let := h.toScene.divisorAlgebra
  unfold compound
  change P.triAge A (c.1 ⊔ d.1) ⊔ P.axis false (c.2 false ⊔ d.2 false)
    ⊔ P.axis true (c.2 true ⊔ d.2 true) = _
  rw [h.geometry.triAge_sup,P.axis_sup _ h.toScene,P.axis_sup _ h.toScene]
  ac_rfl

theorem Arrow.compound (ha : Arrow A P Q a) (c : Compound A) :
    a.image (P.compound c) ≤ Q.compound c := by
  unfold Post.compound
  rw [ha.hom.image_sup ((P.has_triAge ..).sup (P.has_axis ..)),
    ha.hom.image_sup (P.has_triAge ..)]
  exact sup_le_sup (sup_le_sup (h.geometry.arrow_triAge ha _) (ha.axis h.toScene ..))
    (ha.axis h.toScene ..)

theorem Twin.compound_eq (ha : Twin A P Q a) (c : Compound A) :
    a.image (P.compound c) = Q.compound c :=
  le_antisymm (ha.toArrow.compound h c)
    (((ha.rev_arrow.hom.image_le_iff (Q.has_compound c) (P.has_compound c)).mp
      (ha.rev_arrow.compound h c)))

end OAI.NumberTheory.Langlands.BlochKato.Square
