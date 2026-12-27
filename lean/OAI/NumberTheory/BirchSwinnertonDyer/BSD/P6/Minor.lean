module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Redepth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthDetect

/-!
# Reading the target on a subquotient

Work over `ℝ` with a flagged Ban object W. We descend any
regular-matrix target preserving those flags to the subquotient.
E.g., the homotopy equations go through unchanged.
Realize such targets on disk germs. Read the image of
the resulting idempotent on cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.Depth

namespace BSD.P6

open P3 Vol

section
variable {P : Probe} [P.Saturated] (W : FlagBan ℝ P)
open FlagBan

abbrev flagOps : Set (End W.obj) := {f | W.Pres W f}

namespace RM

variable {X Y Z : RList}

section
variable (f : RM W.obj X Y) (h : f.Supported (flagOps W))

/-- The flagged map on reduced depths, above f. -/
def flagged : X.ent W ⟶ Y.ent W :=
  EntPres.lift (f := f.place) h

lemma flagged_U : (entU ℝ P).map (flagged W f h) = f.place := rfl

def subMat : RMat W.Y X Y :=
  fun i j => ((entQ ℝ P).map (flagged W f h)) i j


lemma subMat_decay {a g} (hf : f.mat.Decay a g) :
    (subMat W f h).Decay a g := by
  obtain ⟨b,c,d,l,hf⟩ := hf
  refine ⟨b,c,d,l,fun z hz hz' => ?_⟩
  let F (i : Y × X) : End (Formal.of W) := flagged W f h i.1 i.2
  have hb : PMWeight (RMat.size X Y) (fun _ => a) (fun _ => b)
      (fun i => -z * g i.1 i.2)
      (fun i => (Formal.map (U ℝ P)).map (F i)) :=
    hf z hz hz'
  exact (Q_preserves ℝ P).map_pmweight
    (show PMWeight (RMat.size X Y) (fun _ => a) (fun _ => b)
      (fun i => -z * g i.1 i.2) F from
      (PMWeight.map_iff (fun _ => U ℝ P)).mp hb)

/-- Matrix on the subquotient. -/
def minor : RM W.Y X Y where
  mat := subMat W f h
  regular := subMat_decay W f h f.regular

lemma minor_apply (i j n) :
    f.minor W h i j n = (Pres.lift (h i j n)).minor := rfl

lemma minor_decay {a g} (hf : f.mat.Decay a g) : (f.minor W h).mat.Decay a g :=
  subMat_decay W f h hf

lemma minor_flat (hf : f.Flat) : (f.minor W h).Flat :=
  let ⟨a,u,v⟩ := hf
  ⟨a,u,minor_decay W f h v⟩

end


/-- Graph of the partially defined minor operation. -/
def HasMinor (f : RM W.obj X Y) (f' : RM W.Y X Y) : Prop :=
  ∃ F : X.ent W ⟶ Y.ent W,
    (entU ℝ P).map F = f.place ∧
    (entQ ℝ P).map F = f'.place

lemma hasMinor (f : RM W.obj X Y) (h : f.Supported (flagOps W)) :
    HasMinor W f (f.minor W h) :=
  ⟨flagged W f h, rfl, rfl⟩

namespace HasMinor

variable {W} {f g : RM W.obj X Y} {f' g' : RM W.Y X Y}

lemma zero : HasMinor W (0 : RM W.obj X Y) 0 := ⟨0, rfl, rfl⟩

lemma add (hf : HasMinor W f f') (hg : HasMinor W g g') :
    HasMinor W (f + g) (f' + g') := by
  obtain ⟨F,a,a'⟩ := hf
  obtain ⟨G,b,b'⟩ := hg
  refine ⟨F + G, congrArg₂ (· + ·) a b, congrArg₂ (· + ·) a' b'⟩

lemma sub (hf : HasMinor W f f') (hg : HasMinor W g g') :
    HasMinor W (f - g) (f' - g') := by
  obtain ⟨F,a,a'⟩ := hf
  obtain ⟨G,b,b'⟩ := hg
  refine ⟨F - G, congrArg₂ (· - ·) a b, congrArg₂ (· - ·) a' b'⟩


lemma mul {k : RM W.obj Y Z} {k' : RM W.Y Y Z}
    (hk : HasMinor W k k') (hf : HasMinor W f f') :
    HasMinor W (k * f) (k' * f') := by
  obtain ⟨F,a,a'⟩ := hf
  obtain ⟨K,b,b'⟩ := hk
  refine ⟨F ≫ K, ?_, ?_⟩
  · rw [Functor.map_comp, a, b]; rfl
  · rw [Functor.map_comp, a', b']; rfl

lemma eq_of_eq (hf : HasMinor W f f') (hg : HasMinor W g g') (h : f = g) :
    f' = g' := by
  subst g
  obtain ⟨F,a,a'⟩ := hf
  obtain ⟨G,b,b'⟩ := hg
  cases (entU ℝ P).map_injective (a.trans b.symm)
  exact place_injective (a'.symm.trans b')

end HasMinor
end RM

namespace Target

variable (T : Target W.obj) (h : T.Supported (flagOps W))

/-- The target descends through every invariant subquotient. -/
@[instance_reducible]
def minor : Target W.Y where
  X₁ := T.X₁
  X₂ := T.X₂
  X₃ := T.X₃
  d := T.d.minor W h.d
  e := T.e.minor W h.e
  P₁ := T.P₁.minor W h.P₁
  P₂ := T.P₂.minor W h.P₂
  P₃ := T.P₃.minor W h.P₃
  H := T.H.minor W h.H
  K := T.K.minor W h.K
  zero := ((T.e.hasMinor W h.e).mul (T.d.hasMinor W h.d)).eq_of_eq .zero T.zero
  comm_d :=
    ((T.P₂.hasMinor W h.P₂).mul (T.d.hasMinor W h.d)).eq_of_eq
      ((T.d.hasMinor W h.d).mul (T.P₁.hasMinor W h.P₁)) T.comm_d
  comm_e :=
    ((T.P₃.hasMinor W h.P₃).mul (T.e.hasMinor W h.e)).eq_of_eq
      ((T.e.hasMinor W h.e).mul (T.P₂.hasMinor W h.P₂)) T.comm_e
  idem :=
    let p := T.P₂.hasMinor W h.P₂
    ((p.mul p).sub p).eq_of_eq
      (((T.d.hasMinor W h.d).mul (T.H.hasMinor W h.H)).add
        ((T.K.hasMinor W h.K).mul (T.e.hasMinor W h.e))) T.idem
  flat₁ := T.P₁.minor_flat W h.P₁ T.flat₁
  flat₂ := T.P₂.minor_flat W h.P₂ T.flat₂
  flat₃ := T.P₃.minor_flat W h.P₃ T.flat₃

end Target
end


namespace Target
section

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
  {W : C}

abbrev test (T : Target W) : ShortComplex (EntCat C) :=
  .mk T.d.place T.e.place (congrArg RM.place T.zero)

abbrev arrow (T : Target W) : T.test ⟶ T.test :=
  ShortComplex.homMk T.P₁.place T.P₂.place T.P₃.place
    (congrArg RM.place T.comm_d.symm) (congrArg RM.place T.comm_e.symm)

end

open Precision Germ

variable {P : Probe} [P.Saturated] {W : Ban ℝ P}
  (T : Target W) (i : Index) (D : Disk)

abbrev panel :=
  (EntCat.complexify P ⋙ growth (O i D)).mapShortComplex.obj T.test

/-- Induced map on cohomology (at the specified precision, on the specified disk). -/
def read : (T.panel i D).homology ⟶ (T.panel i D).homology :=
  ShortComplex.homologyMap
    ((EntCat.complexify P ⋙ growth (O i D)).mapShortComplex.map T.arrow)

lemma read_idem : T.read i D ≫ T.read i D = T.read i D :=
  ShortSlack.idempotentOnH_map (p := T.arrow) (EntCat.complexify P ⋙ growth (O i D))
    T.H.place T.K.place (congrArg RM.place T.idem)

/-- The part cut out on disk cohomology. -/
abbrev packet := image (T.read i D)

end Target

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
