module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease.Hinge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryFiber

/-!
# Relative suspension

On relative cohomology, restriction is bijective by purity.
Forgetting to absolute cohomology then gives a bijection on summands
for the projector (reset to time 1). Here are the arguments with an
arbitrary diagram present.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Function

namespace Lease

variable {C : Type*} [Category C]

section

open Dia

variable {Q : Type*} [Category Q] (D : Dia C)
variable {F G F' G' F'' G'' : C ⥤ Q}
variable {i : F ⟶ G} {j : F' ⟶ G'} {l : F'' ⟶ G''}
variable (a : F ⟶ F') (b : G ⟶ G') (h : i ≫ b = a ≫ j)

def across (h : i ≫ b = a ≫ j) : (D.nat i).cone ⟶ᵈ (D.nat j).cone :=
  coneMap (D.nat a) (D.nat b) (by rw [← nat_comp, ← nat_comp, h])

lemma across_sq (a' : F' ⟶ F'') (b' : G' ⟶ G'') (h' : j ≫ b' = a' ≫ l) :
    across D a b h ≫ᵈ across D a' b' h' =
      across D (a ≫ a') (b ≫ b') (by rw [← Category.assoc,h,Category.assoc,
        Category.assoc,h']) := by
  unfold across
  simp only [coneMap_coneMap, nat_comp]

include h in
lemma sq_ctrl (T : Theory Q) (c : C) (x : T.obj (G'.obj c)) :
    T.pull (i.app c) (T.pull (b.app c) x) = T.pull (a.app c) (T.pull (j.app c) x) := by
  rw [← T.pull_comp, ← T.pull_comp, ← NatTrans.comp_app, h]
  rfl

lemma across_bijective (T : Theory Q)
    (g : ∀ c, ((T.pull (j.app c)).fiberMap (T.pull (i.app c))
      (T.pull (b.app c)) (T.pull (a.app c)) (sq_ctrl a b h T c)).QI) :
    Bijective ((across D a b h).ev T) := by
  let i₀ := (D.nat i).view
  let j₀ := (D.nat j).view
  rw [across, coneMap_eq]
  refine ((j₀.fiberEv_bijective T).of_comp_iff _).mp ?_
  have transfer {α β : Type} {x y : α → β} (u : Bijective x) (v : ∀ z, x z = y z) :
      Bijective y := funext v ▸ u
  exact transfer
    ((i₀.fiberEv_bijective T).comp
      ((T.nat j).eval_fiberMap_qi D (T.nat i) (T.nat b) (T.nat a)
        (sq_ctrl a b h T) (fun _ => g _)).bijective)
    (fun x => (i₀.square_fiberEv T j₀ (D.nat a) (D.nat b)
      (by rw [← nat_comp, ← nat_comp, h]) x).symm)

end

open Step Dia
open scoped Common.Analytic

variable {k : Type} [Field k]

abbrev beth (s : k →+* ℂ) :=
  (Sing ℚ).pre (QP.ptFunctor s)

namespace Step

variable (S T : Step C k) (D : Dia C)

/-- Pair. -/
abbrev Pair := (D.nat S.i).cone

/-- Closed relative cone for the deformation. -/
abbrev Court := (D.nat S.j).cone

/-- Open relative cone. -/
abbrev Yard := (D.nat (cylMap S.i)).cone

/-- Restrict. -/
def crossIn : S.Yard D ⟶ᵈ S.Court D :=
  across D _ _ S.comm

/-- Back to court at time 1. -/
def crossBack : S.Court D ⟶ᵈ S.Yard D :=
  across D _ _ S.j_rx

def courtReset := S.crossBack D ≫ᵈ S.crossIn D

def yardReset := S.crossIn D ≫ᵈ S.crossBack D

lemma yardReset_eq : S.yardReset D =
    across D (crush S.Y) (crush S.X) (by rfl) := by
  rw [yardReset, crossIn, crossBack, across_sq]
  simp only [f_rx]
  rfl

lemma yardReset_idem : S.yardReset D ≫ᵈ S.yardReset D = S.yardReset D := by
  rw [yardReset_eq, across_sq]
  rfl

lemma in_reset :
    S.crossIn D ≫ᵈ S.courtReset D = S.yardReset D ≫ᵈ S.crossIn D :=
  (Hom.post_assoc ..).symm

lemma e_ι : D.nat S.e ≫ᵈ (D.nat S.j).ι =
    (D.nat S.j).ι ≫ᵈ S.courtReset D := by
  rw [courtReset, crossBack, crossIn, across_sq, across, ι_coneMap, e_eq]

variable (s : k →+* ℂ)

lemma in_bijective : Bijective ((S.crossIn D).ev (beth s)) :=
  across_bijective D _ _ S.comm _ (fun c => (S.hinge c).link.rel s)


theorem ev_ev {A B C : Dia (QP k)} (a : A ⟶ᵈ B) (b : B ⟶ᵈ C) (x) :
    a.ev (beth s) (b.ev (beth s) x) = (a ≫ᵈ b).ev (beth s) x := by
  rw [Hom.ev_post]; rfl

private lemma aff_id (Y : C ⥤ QP k) (x) :
    (D.nat (ry Y ≫ bridge Y)).ev (beth s) x = x := by
  have h : Bijective ((D.nat (affProj Y)).ev (beth s)) :=
    D.ev_nat_bijective _ _ (fun _ => QP.B_prodFst ..)
  obtain ⟨y,rfl⟩ := h.surjective x
  rw [ev_ev, ← nat_comp]; rfl

private lemma reset_boundary (x) :
    (S.courtReset D).ev (beth s) ((D.nat S.j).π.ev (beth s) x) =
      (D.nat S.j).π.ev (beth s) x := by
  have sq : ((D.nat S.j).π).pre (S.courtReset D) =
      (D.nat S.j).π ≫ᵈ D.nat (ry S.Y ≫ bridge S.Y) := by
    rw [courtReset,crossIn,crossBack,across_sq,across,coneMap_π]
  rw [← DG.Hom.composeLeft_apply, ← Hom.ev_pre, sq,
    Hom.ev_post, DG.Hom.composeRight_apply, aff_id]

private lemma read_e (x) :
    (D.nat S.j).ev (beth s) ((D.nat S.e).ev (beth s) x) =
      (D.nat S.j).ev (beth s) x := by
  rw [ev_ev, ← nat_comp, S.e_eq, ← Category.assoc, j_rx, Category.assoc,
    comm, ← Category.assoc,nat_comp, ← ev_ev,aff_id]


lemma project_iff (x) :
    ((S.yardReset D).ev (beth s) ((S.crossIn D).ev (beth s) x) = 0) ↔
      (S.courtReset D).ev (beth s) x = 0 := by
  rw [ev_ev, ← in_reset, ← ev_ev]
  exact ((S.in_bijective D s).injective.eq_iff' (map_zero _))

lemma forget_detect (x) (h : (S.courtReset D).ev (beth s) x = 0)
    (z : (D.nat S.j).ι.ev (beth s) x = 0) :
    x = 0 := by
  obtain ⟨a,rfl⟩ := ((D.nat S.j).les (beth s)).right _ |>.mp z
  rwa [← S.reset_boundary]

lemma forget_e (x) :
    (D.nat S.e).ev (beth s) ((D.nat S.j).ι.ev (beth s) x) =
      (D.nat S.j).ι.ev (beth s) ((S.courtReset D).ev (beth s) x) := by
  rw [ev_ev,e_ι,← ev_ev]

lemma forget_range (z) (h : (D.nat S.e).ev (beth s) z = 0) :
    ∃ x, (S.courtReset D).ev (beth s) x = 0 ∧ (D.nat S.j).ι.ev (beth s) x = z := by
  have k : (D.nat S.j).ev (beth s) z = 0 := by
    rw [← read_e,h,map_zero]
  obtain ⟨x,rfl⟩ := ((D.nat S.j).les (beth s)).left _ |>.mp k
  refine ⟨x - (S.courtReset D).ev (beth s) x, ?_, ?_⟩
  · rw [← project_iff,map_sub,map_sub,ev_ev s (S.crossIn D),in_reset,← ev_ev,
      ev_ev s (S.yardReset D) (S.yardReset D),yardReset_idem,sub_self]
  · rw [map_sub,← forget_e,h,sub_zero]


namespace Pass

variable {S T} (g : Pass S T)

def pair : S.Pair D ⟶ᵈ T.Pair D :=
  across D _ _ g.ix

def yard : S.Yard D ⟶ᵈ T.Yard D :=
  across D (cylMap g.y) (cylMap g.x) (by
    exact congrArg cylMap g.ix)

def court : S.Court D ⟶ᵈ T.Court D :=
  across D _ _ g.jz

lemma natural_in :
    S.crossIn D ≫ᵈ g.court D = g.yard D ≫ᵈ T.crossIn D := by
  rw [crossIn,court,across_sq,yard,crossIn,across_sq]
  simp only [g.fz]
  rfl

lemma natural_ι :
    (D.nat S.j).ι ≫ᵈ g.court D = D.nat g.z ≫ᵈ (D.nat T.j).ι := by
  rw [court,across,ι_coneMap]

end Pass
end Step
end Lease
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
