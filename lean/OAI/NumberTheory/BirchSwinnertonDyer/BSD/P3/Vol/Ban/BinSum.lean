module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Blocks

/-!
# Product as an explicit binary sum

The two APIs use different normal forms (e.g. `(bin X Y).fst` vs
`Ban.fst X Y`).  Switch explicitly to the latter using
`bin_fst`, `bin_lift`, etc., when needed.  These rewrites are *not*
simp lemmas, as reducing the legs could prevent the BinSum simp rules
from applying.

`Ban.sums` is the corresponding choice for paired constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Vol.Ban

variable {P : Probe} {𝕜 : Type} [RCLike 𝕜]
variable {X Y A B : Ban 𝕜 P}

/-- Binary sum with the product balls. -/
@[instance_reducible]
def bin (X Y : Ban 𝕜 P) : BinSum X Y :=
  ⟨prodBicone X Y, prod_total ..⟩

theorem bin_pt : (bin X Y).pt = X.prod Y := rfl

theorem bin_real :
    (bin X Y).image (forgetReal 𝕜 P) = bin X.real Y.real := rfl


theorem bin_fst : (bin X Y).fst = fst X Y := rfl

theorem bin_snd : (bin X Y).snd = snd X Y := rfl

theorem bin_inl : (bin X Y).inl = inl X Y := rfl

theorem bin_inr : (bin X Y).inr = inr X Y := rfl

theorem bin_lift (f : A ⟶ X) (g : A ⟶ Y) :
    (bin X Y).lift f g = lift f g := by
  apply (bin X Y).hom_ext <;> simp <;> rfl

theorem bin_desc (f : X ⟶ A) (g : Y ⟶ A) :
    (bin X Y).desc f g = desc f g := rfl

theorem bin_map (f : X ⟶ A) (g : Y ⟶ B) :
    (bin X Y).map (bin A B) f g = prodMap f g := by
  apply (bin A B).hom_ext <;> simp <;> rfl

theorem bin_mat (a : X ⟶ A) (b : Y ⟶ A) (c : X ⟶ B) (d : Y ⟶ B) :
    (bin X Y).mat (bin A B) a b c d =
      lift (desc a b) (desc c d) := by
  rw [BinSum.mat, bin_lift, bin_desc, bin_desc]

section
variable [P.Saturated]


@[simp]
theorem ocost_bin_fst : ocost (bin X Y).fst 0 = 0 := ocost_fst

@[simp]
theorem ocost_bin_snd : ocost (bin X Y).snd 0 = 0 := ocost_snd

@[simp]
theorem ocost_bin_inl : ocost (bin X Y).inl 0 = 0 := ocost_inl

@[simp]
theorem ocost_bin_inr : ocost (bin X Y).inr 0 = 0 := ocost_inr

end

variable {I : Type*} [AddCommGroup I] [One I]

/-- Preferred choice of sums for paired complexes. -/
@[instance_reducible]
def sums (R : I → Ban 𝕜 P) : Paired.Sums R :=
  fun _ => bin _ _

@[simp]
theorem sums_apply (R : I → Ban 𝕜 P) (i : I) :
    sums R i = bin (R (i-1)) (R i) := rfl

end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
