module
public import OAI.NumberTheory.EllipticRank.HX.LittleSig
public import OAI.NumberTheory.EllipticRank.HX.ActZ

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Little

attribute [local implicit_reducible] prod

variable {D : Scale} (h : D ≤ G) (X : C.Obj)

/-- Can be enabled locally with `[Fact (D ≤ G)]`. -/
theorem Wire.bigger [e : Fact (D ≤ G)] (A : Wire D) : G.Small A.ix :=
  A.small.mono e.out

/-- Realize an index wire as a power. -/
abbrev on (A : Wire D) : C.Obj :=
  haveI := A.small.mono h; X.pow A.ix

/-- Realize an integer matrix arrow by `actZ`. -/
def run {A B : Wire D} (f : Arr A B) : on h X A ⟶ₕ on h X B :=
  haveI := A.small.mono h; haveI := B.small.mono h
  Hom.actZ h X f

@[legal] theorem legal_on : Legal (@on G kx C D) := by unfold on; legal
@[legal] theorem legal_run : Legal (@run G kx C D) := by unfold run; legal

variable {A B F : Wire D}
attribute [local instance] Wire.bigger

@[simp] theorem run_zero : run h X (0 : Arr A B) = 0 := by simp [run]
@[simp] theorem run_id : run h X (id A) = Hom.id _ := by simp [run,id]
@[simp] theorem run_comp (g : Arr B F) (f : Arr A B) :
    run h X (g.comp f) = (run h X g).comp (run h X f) := by
  have : Fact (D ≤ G) := ⟨h⟩
  exact Hom.actZ_comp ..
@[simp] theorem run_add (f g : Arr A B) :
    run h X (f+g) = run h X f + run h X g := by simp [run]

@[simp] theorem run_neg (f : Arr A B) :
    run h X (-f) = -(run h X f) := by simp [run]
@[simp] theorem run_sub (f g : Arr A B) :
    run h X (f-g) = run h X f - run h X g := by simp [run]

/-- Realizing the product wire agrees with taking the product of realizations. -/
def onProd (A B : Wire D) :
    on h X (prod A B) ≃ₕ (on h X A ×ₕ on h X B) :=
  haveI : Fact (D ≤ G) := ⟨h⟩
  X.powSum A.ix B.ix

@[legal] theorem legal_onProd : Legal (@onProd G kx C D) := by unfold onProd; legal

@[simp] theorem run_fst (x : (on h X (prod A B)).El s) :
    run h X (fst A B) x = ((onProd h X A B) x).fst := by
  have : Fact (D ≤ G) := ⟨h⟩
  have eqn : run h X (fst A B) = (Hom.fst _ _).comp (onProd h X A B).hom := by
    ext; simp [run,fst,onProd]
  simp only [eqn,Hom.comp_apply,Hom.fst_apply]

@[simp] theorem run_snd (x : (on h X (prod A B)).El s) :
    run h X (snd A B) x = ((onProd h X A B) x).snd := by
  have : Fact (D ≤ G) := ⟨h⟩
  have eqn : run h X (snd A B) = (Hom.snd _ _).comp (onProd h X A B).hom := by
    ext; simp [run,snd,onProd]
  simp only [eqn,Hom.comp_apply,Hom.snd_apply]

variable [D.Small I] [G.Small I] (W : I → Wire D)

def readOut (hw : Legal W) (z : (pi W).ix) : (Πₕ i, on h X (W i)) ⟶ₕ X :=
  haveI : Fact (D ≤ G) := ⟨h⟩
  let r := splitSlot W hw z
  (Hom.eval (fun _ => X) r.2).comp (Hom.eval _ r.1)

@[legal] theorem legal_readOut : Legal (fun I => @readOut G kx C I D) := by unfold readOut; legal

theorem readOut_slot [Fact (D ≤ G)] (hw : Legal W) (i : I) (j) (y : (Πₕ i, on h X (W i)).El s) :
    readOut h X W hw (slot W hw i j) y = (y.eval i).eval j := by
  simpa only [readOut,Hom.comp_apply,Hom.eval_apply] using
    congrArg (fun u : Σ i, (W i).ix => (y.eval u.1).eval u.2) (splitSlot_slot W hw i j)

/-- Realizing the product wire agrees with taking the product of realizations. -/
def onPi (hw : Legal W) :
    on h X (pi W) ≃ₕ (Πₕ i, on h X (W i)) where
  hom := Hom.pi (fun i => run h X (eval W i))
  bijective := by
    have : Fact (D ≤ G) := ⟨h⟩
    apply Hom.bijective_of_inverse (Hom.pi (readOut h X W hw))
    · intro x; ext z
      obtain ⟨i,j,rfl⟩ := slot_cases W hw z
      rw [Hom.eval_pi,readOut_slot,Hom.eval_pi]
      simp [run,eval_eq_pick hw]
    · intro y; ext i j
      rw [Hom.eval_pi]
      simp (disch := licit) [run,eval_eq_pick hw, readOut_slot]

@[legal] theorem legal_onPi : Legal (fun I => @onPi G kx C I D) := by unfold onPi; legal

theorem run_eval (hw : Legal W) (x : (on h X (pi W)).El s) (i : I) :
    run h X (eval W i) x = (onPi h X W hw x).eval i := by
  simp (disch := licit) [onPi]

end Little
end OAI.NumberTheory.RankCircuits.HX
