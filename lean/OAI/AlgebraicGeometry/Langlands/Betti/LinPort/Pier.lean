module

public import OAI.AlgebraicGeometry.Langlands.Betti.Single.Lift
public import OAI.AlgebraicGeometry.Langlands.Betti.LinPort.Linear
import OAI.AlgebraicGeometry.Langlands.Betti.ExactBox.Flat

/-! The constant-factor tensor port still has Mayer–Vietoris. -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.LinPort

open EtaleTheory FCx Single TopologicalSpace
open scoped TensorProduct

variable {X K : Type} [TopologicalSpace X] [Field K]
variable (P : LinPort X K) (R : LinCx K)
variable {U V W : Opens X}

@[expose] public section

def prodRes (h : V ≤ U) :=
  (route (P.res h)).tensor (pad R).id

lemma prodRes_id (U : Opens X) : P.prodRes R (le_refl U) = FCx.id _ := by
  have h : route (P.res (le_refl U)) = FCx.id _ := FCx.Hom.eq (P.id U)
  rw [prodRes,h,tensor_id]

lemma prodRes_comp (h : V ≤ U) (k : W ≤ V) :
    (P.prodRes R k).comp (P.prodRes R h) = P.prodRes R (k.trans h) := by
  have e : (route (P.res k)).comp (route (P.res h)) = route (P.res (k.trans h)) :=
    FCx.Hom.eq (P.comp h k)
  rw [prodRes,prodRes,tensor_comp,e]
  rfl

def tensor : Port X where
  obj U := ((pad (P.obj U)).tensor (pad R)).cx
  res h := (P.prodRes R h).cx
  id U i x := by rw [prodRes_id]; rfl
  comp h k i x := by rw [← prodRes_comp _ _ h k]; rfl

end

abbrev Row (U : Opens X) {n} (s : GMod.Split n) :=
  ((P.obj U).term s.i) ⊗[K] R.term s.j

def step (h : V ≤ U) {n} (s : GMod.Split n) :
    P.Row R U s →ₗ[K] P.Row R V s :=
  ((P.res h).term s.i).rTensor _

lemma pure (U : Opens X) {i j n} (e : i+j=n) (x y) :
    (pad (P.obj U)).pureT (pad R) e x y =
      (Pi.single (M := P.Row R U) (⟨i,j,e⟩ : GMod.Split n)
        ((show (P.obj U).term i from x) ⊗ₜ[K] (show R.term j from y))) := rfl

lemma step_apply (h : V ≤ U) {n} (s : GMod.Split n) (x) :
    (((P.tensor R).res h).f n x : ∀ s, P.Row R V s) s = P.step R h s (x s) := by
  change (P.prodRes R h).f n x s = _
  induction x using inductionT with
  | zero => rw [map_zero]; exact (map_zero _).symm
  | add _ _ a b =>
    rw [map_add]
    exact (congrArg₂ (· + ·) a b).trans (map_add ..).symm
  | tmul e x y =>
    rw [prodRes,tensor_pure,pure,pure]
    by_cases d : s = ⟨_,_,e⟩
    · subst s
      rw [Pi.single_eq_same,Pi.single_eq_same]
      exact (LinearMap.rTensor_tmul ..).symm
    · rw [Pi.single_eq_of_ne d,Pi.single_eq_of_ne d,map_zero]

lemma boxes (g : P.port.Good) (U V : Opens X) {n} (s : GMod.Split n) :
    ExactBox (P.step R (le_sup_left (a := U) (b := V)) s) (P.step R le_sup_right s)
      (P.step R inf_le_left s) (P.step R inf_le_right s) := by
  unfold step
  refine ExactBox.tensor _ ?_
  have f := P.port.good_iff.mp g s.i
  refine ⟨fun {_ _} => f.sep _ _, fun x y => ⟨f.glue _ _,?_⟩, f.split⟩
  rintro ⟨z,rfl,rfl⟩
  exact (P.comp le_sup_left inf_le_left s.i z).trans
    (P.comp le_sup_right inf_le_right s.i z).symm

lemma empty (g : P.port.Good) (n) : Subsingleton (((P.tensor R).obj ⊥).X n) := by
  have z (x : ((pad (P.obj ⊥)).tensor (pad R)).X n) : x = 0 := by
    induction x using inductionT with
    | zero => rfl
    | add _ _ h k => rw [h,k,zero_add]
    | tmul e x y =>
      have ex : x = 0 := (g.empty _).allEq _ _
      rw [ex,map_zero,LinearMap.zero_apply]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

public lemma tensor_good (g : P.port.Good) : (P.tensor R).Good := by
  rw [Port.good_iff]
  intro n
  refine ⟨empty P R g n, ?_, ?_, ?_⟩
  · intro U V x y l r
    funext s
    apply (P.boxes R g U V s).sep
    · rw [← step_apply, ← step_apply,l]
    · rw [← step_apply, ← step_apply,r]
  · intro U V x y e
    choose z a b using fun s => ((P.boxes R g U V s).glue (x s) (y s)).mp
      (by rw [← step_apply, ← step_apply,e])
    exact ⟨z, funext fun s => (P.step_apply ..).trans (a s),
      funext fun s => (P.step_apply ..).trans (b s)⟩
  · intro U V z
    choose x y e using fun s => (P.boxes R g U V s).split (z s)
    exact ⟨x,y,funext fun s =>
      (congrArg₂ (· - ·) (P.step_apply R inf_le_left s x)
        (P.step_apply R inf_le_right s y)).trans (e s)⟩

end OAI.AlgebraicGeometry.Langlands.Betti.LinPort
