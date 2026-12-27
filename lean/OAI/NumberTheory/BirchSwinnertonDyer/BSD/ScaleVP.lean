module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log

open _root_.CategoryTheory CategoryTheory

variable {I J : Type} {R : Type*} [Ring R]

section
variable (K : Type*) [Field K] [Algebra K R]

/-- Plot admits constant scalars throughout. -/
class Plot.AdmitsScalars (L : Plot R) : Prop where
  tame (a : K) {I : Type} (b : Budget I) : L.Tame b (fun _ => algebraMap K R a)

/-- Scalars are supported. -/
class HoldsScalars (S : Subring R) : Prop where
  mem (a : K) : algebraMap K R a ∈ S

end

variable {K : Type*} [Field K] [Algebra K R]

lemma Presentation.encode_smul {X Y : Raw R} (x : Presentation X) (y : Presentation Y)
    (a : K) (f : X ⟶ Y) :
    x.encode y (a • f) = a • x.encode y f := by
  simp [Presentation.encode]

variable {L : Plot R} [L.AdmitsScalars K] {b : Budget I}


lemma Plot.Good.smul_const {m n : I → Shape} {x : CMat R m n}
    (h : L.Good b x) (a : K) :
    L.Good b (fun i => a • x i) := by
  refine ⟨h.row, h.col, ?_⟩
  simp only [Matrix.smul_apply, Algebra.smul_def]
  exact (Plot.AdmitsScalars.tame a _).mul h.tame

lemma Proj.Hom.over_smul {S : Subring R} [HoldsScalars K S] {X Y : Raw R}
    {f : X ⟶ Y} (hf : f.over S) (a : K) :
    (a • f).over S := by
  intro i j
  rw [Proj.Hom.matrix_smul, Matrix.smul_apply, Algebra.smul_def]
  exact S.mul_mem (HoldsScalars.mem a) (hf i j)

namespace VP

variable {S : I → Subring R} [∀ i, HoldsScalars K (S i)]

local instance (X Y : VP L b S) : SMul K (X ⟶ Y) where
  smul a f :=
    { raw := fun i => a • f.raw i
      over := fun i => Proj.Hom.over_smul (f.over i) a
      good := fun p q hp hq =>
        ((f.good hp hq).smul_const a).congr fun i =>
          ((p i).encode_smul (q i) a (f.raw i)).symm }

instance : Linear K (VP L b S) where
  homModule X Y := Function.Injective.module K
    ({ toFun := Hom.raw
       map_zero' := rfl
       map_add' _ _ := rfl } : (X ⟶ Y) →+ ∀ i, (X.raw i ⟶ Y.raw i))
    (fun _ _ h => Hom.ext (congrFun h))
    (fun _ _ => rfl)
  smul_comp _ _ _ a f g := Hom.ext fun i => Linear.smul_comp _ _ _ a (f.raw i) (g.raw i)
  comp_smul _ _ _ f a g := Hom.ext fun i => Linear.comp_smul _ _ _ (f.raw i) a (g.raw i)

instance (i : I) : (eval (L := L) (b := b) (S := S) i).Linear K where
  map_smul _ _ := rfl

instance {T : J → Subring R} [∀ j, HoldsScalars K (T j)]
    (r : J → I) {c : Budget J} (le : (b.comp r).Le c) (h : ∀ j, S (r j) ≤ T j) :
    (pull (L := L) r le h).Linear K where
  map_smul _ _ := rfl

lemma Hom.raw_smul {X Y : VP L b S} (f : X ⟶ Y) (a : K) (i) :
    (a • f).raw i = a • f.raw i := rfl

end VP
end BSD.Log

namespace BSD.P2.Realization

open Log

variable (R : Realization) (p : Nat.Primes)

instance : (R.plotF p).AdmitsScalars ℚ_[p] where
  tame _ _ _ := R.plotF_tame_const p _ _

instance (s : Set ℝ) : HoldsScalars ℚ_[p] (R.paletteF p s) where
  mem a := (R.Fsupport p s).algebraMap_mem a

instance [R.World] (s : Set ℝ) : HoldsScalars ℚ_[p] (R.paletteFPlus p s) where
  mem a := (R.FsupportPlus p s).algebraMap_mem a

instance (s : Set ℝ) : HoldsScalars ℚ_[p] ((R.paletteF p).live s) where
  mem a := (R.Fsupport p _).algebraMap_mem a

instance [R.World] (s : Set ℝ) : HoldsScalars ℚ_[p] ((R.paletteFPlus p).live s) where
  mem a := (R.FsupportPlus p _).algebraMap_mem a

end BSD.P2.Realization

namespace BSD.P3.Vol.Lat

open Probe Log
instance {P : Probe} [P.Saturated] (X : Lat P) : X.plotAQ.AdmitsScalars ℚ where
  tame a _ b := X.plotAQ_tame_algebraMap b a

end BSD.P3.Vol.Lat

namespace BSD.P2.Realization

open Log
instance (R : Realization) (s : Set ℝ) : HoldsScalars ℚ (R.paletteAQ s) where
  mem a := (R.aqSupport s).algebraMap_mem a

instance (R : Realization) (s : Set ℝ) : HoldsScalars ℚ (R.paletteAQ.live s) where
  mem a := (R.aqSupport _).algebraMap_mem a

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
