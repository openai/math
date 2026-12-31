module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.QC.QSum
public import OAI.NumberTheory.Langlands.QCProd

/-! # Finite direct sums of equivariant modules -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EQC
open CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}

@[instance_reducible]
def prod (M N : EQC G) : EQC G where
  val := QC.prod M.val N.val
  act h := (M.act h).prodMap (N.act h)
  act_bij h := (M.act_bij h).prodMap (N.act_bij h)
  act_act h i j e _ := Prod.ext (M.act_act h i j e _) (N.act_act h i j e _)
  map_act _ _ _ _ _ e _ := Prod.ext (M.map_act _ _ _ _ _ e _) (N.map_act _ _ _ _ _ e _)

section

variable (M N : EQC G)

def fst : prod M N ⟶ M := ⟨QC.fst _ _,fun _ _ => rfl⟩
def snd : prod M N ⟶ N := ⟨QC.snd _ _,fun _ _ => rfl⟩
def inl : M ⟶ prod M N :=
  ⟨QC.inl _ _,fun h _ => Prod.ext rfl (map_zero (N.act h)).symm⟩
def inr : N ⟶ prod M N :=
  ⟨QC.inr _ _,fun h _ => Prod.ext (map_zero (M.act h)).symm rfl⟩

variable {M N} {P Q : EQC G}

def pair (f : P ⟶ M) (g : P ⟶ N) : P ⟶ prod M N :=
  ⟨QC.pair f.hom g.hom,fun h _ => Prod.ext (f.app_act h _) (g.app_act h _)⟩


def copair (f : M ⟶ P) (g : N ⟶ P) : prod M N ⟶ P :=
  ⟨QC.copair f.hom g.hom,fun h v =>
    (congrArg₂ (·+·) (f.app_act h v.1) (g.app_act h v.2)).trans (map_add ..).symm⟩

def prodHom (f : M ⟶ P) (g : N ⟶ Q) : prod M N ⟶ prod P Q :=
  ⟨QC.prodHom f.hom g.hom,fun h _ => Prod.ext (f.app_act h _) (g.app_act h _)⟩

end

variable {I : Type} [Finite I] {M N : I → EQC G} {P : EQC G}

@[instance_reducible]
def qsum (M : I → EQC G) : EQC G where
  val := QC.qsum fun i => (M i).val
  act h := LinearMap.pi fun i => ((M i).act h).comp (LinearMap.proj i)
  act_bij h := by
    refine ⟨fun _ _ e => funext fun i => ((M i).act_bij h).1 (congrFun e i), ?_⟩
    intro v
    choose u e using fun i => ((M i).act_bij h).2 (v i)
    exact ⟨u,funext e⟩
  act_act h i j e _ := funext fun k => (M k).act_act h i j e _
  map_act _ _ _ _ _ e _ := funext fun k => (M k).map_act _ _ _ _ _ e _

def sumProj (M : I → EQC G) (i) : qsum M ⟶ M i :=
  ⟨QC.sumProj _ _,fun _ _ => rfl⟩

def sumLift (f : ∀ i, P ⟶ M i) : P ⟶ qsum M :=
  ⟨QC.sumLift (fun i => (f i).hom),fun h v => funext fun i => (f i).app_act h v⟩


def incl (M : I → EQC G) (i) : M i ⟶ qsum M :=
  ⟨QC.incl (fun i => (M i).val) i, by
    classical
    intro A x y a h v
    rw [QC.incl_app, QC.incl_app]
    funext j
    change _ = (M j).act h ((Pi.single i v : ∀ j, (M j).val.obj x) j)
    by_cases e : j = i
    · subst j; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, map_zero]⟩

def sumDesc (f : ∀ i, M i ⟶ P) : qsum M ⟶ P :=
  ⟨QC.sumDesc (fun i => (f i).hom), by
    let := Fintype.ofFinite I
    intro A x y a h v
    rw [QC.sumDesc_app, QC.sumDesc_app, map_sum]
    exact Finset.sum_congr rfl (fun i _ => (f i).app_act h _)⟩


def qsumHom (f : ∀ i, M i ⟶ N i) : qsum M ⟶ qsum N :=
  ⟨QC.qsumHom (fun i => (f i).hom),fun h _ => funext fun i => (f i).app_act h _⟩

variable {f : X ⟶ Y}

lemma pull_prod (u : GD.Map G H f) (M N : EQC H) :
    (pull u).obj (prod M N) = prod ((pull u).obj M) ((pull u).obj N) := rfl

lemma pull_qsum (u : GD.Map G H f) (M : I → EQC H) :
    (pull u).obj (qsum M) = qsum (fun i => (pull u).obj (M i)) := rfl

end OAI.NumberTheory.Langlands.AG.EQC
