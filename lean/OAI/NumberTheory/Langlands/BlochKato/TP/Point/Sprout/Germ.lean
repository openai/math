module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Marginal

/-!
# The Henkin model as germs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set Filter

variable (W : Field)

abbrev World := Σ i, Var W → W.D i

variable {W} {α β : Type}

def holds (A : Obs W (Var W)) (ω : World W) : Prop := ω.2 ∈ A.test ω.1

def env (W : Field) : Filter (World W) where
  sets := {s | ∃ A, Need (full W) A ∧ {ω | holds A ω} ⊆ s}
  univ_sets := ⟨_,need_top,subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨_,a,l⟩ h; exact ⟨_,a,l.trans h⟩
  inter_sets := by
    rintro _ _ ⟨_,a,l⟩ ⟨_,b,r⟩
    exact ⟨_,a.meet b,fun _ h => ⟨l h.1,r h.2⟩⟩

theorem eventual (A : Obs W (Var W)) :
    (∀ᶠ ω in env W, holds A ω) ↔ Need (full W) A := by
  constructor
  · rintro ⟨_,b,l⟩
    exact b.up fun i x h => l (show (⟨i,x⟩ : World W) ∈ _ from h)
  · exact fun h => ⟨_,h,Subset.rfl⟩

instance : (env W).NeBot := ⟨fun e => solvent ((eventual (W := W) _).mp (by rw [e]; simp))⟩

theorem projection (W : Field) : (env W).map Sigma.fst = (W.u : Filter W.I) := by
  refine W.u.unique ?_
  intro s hs
  exact (eventual (W := W) (constant (· ∈ s))).mpr
    (need_top.next (fee_zero' (mem_of_superset hs fun _ h _ _ => h)))

def sameVal (W : Field) : Setoid (Var W) where
  r v w := ∀ᶠ ω in env W, ω.2 v = ω.2 w
  iseqv := by
    constructor
    · intro x
      exact .of_forall fun _ => rfl
    · intro x y h
      exact h.mono fun _ => Eq.symm
    · intro x y z h k
      filter_upwards [h,k] with ω a b
      exact a.trans b

def X (W : Field) : Type := Quotient (sameVal W)

def var : Var W → X W := Quotient.mk _

def name (x : X W) := Quotient.out x

theorem named (x : X W) : var (name x) = x := Quotient.out_eq x

def X.rep (x : X W) (ω : World W) := ω.2 (name x)

theorem ext {x y : X W} (h : ∀ᶠ ω in env W, x.rep ω = y.rep ω) : x = y :=
  (named x).symm.trans ((Quotient.sound h).trans (named y))

def eval (A : Obs W α) : Set (α → X W) :=
  {x | ∀ᶠ ω in env W, (fun j => (x j).rep ω) ∈ A.test ω.1}

variable {A B : Obs W α} {x : α → X W}

theorem eval_mono (le : A ≤ B) : eval A ⊆ eval B := by
  intro _
  simp only [eval,mem_ofPred_eq]
  intro h
  exact h.mono (fun ω h => le ω.1 h)

theorem eval_inf : x ∈ eval (A ⊓ B) ↔ x ∈ eval A ∧ x ∈ eval B := by
  simp only [eval,mem_ofPred_eq,← eventually_and]; rfl

theorem eval_top : x ∈ eval ⊤ := by
  simp only [eval,mem_ofPred_eq]; exact .of_forall fun _ => trivial

theorem eval_sub {f : β → α} {A : Obs W β} :
    x ∈ eval (A.sub f) ↔ x ∘ f ∈ eval A := Iff.rfl

theorem eval_same (a b : α) : x ∈ eval (same a b) ↔ x a = x b := by
  refine ⟨ext,fun h => ?_⟩
  change ∀ᶠ ω in env W, (x a).rep ω = (x b).rep ω
  rw [h]; exact .of_forall fun _ => rfl

theorem eval_var {C : Obs W (Var W)} : (var : Var W → X W) ∈ eval C ↔ Need (full W) C := by
  rw [← eventual]
  obtain ⟨s,fin,on⟩ := C.small
  change (∀ᶠ ω in env W, (fun j => (var j).rep ω) ∈ C.test ω.1) ↔ _
  refine eventually_congr ?_
  have := fin.to_subtype
  have h : ∀ᶠ ω in env W, ∀ v : s, (var v.val).rep ω = ω.2 v.val :=
    eventually_all.mpr fun v => Quotient.exact (named (var v.val))
  exact h.mono fun _ e => ⟨on (fun _ hv => e ⟨_,hv⟩),on (fun _ hv => (e ⟨_,hv⟩).symm)⟩

theorem eval_inst (f : α → Var W) :
    var ∘ f ∈ eval A ↔ Need (full W) (A.sub f) :=
  (eval_sub (f := f)).symm.trans eval_var

theorem eval_need {Γ : Set (Obs W α)} (sat : ∀ A ∈ Γ, x ∈ eval A)
    (h : Need Γ B) : x ∈ eval B := by
  let f := name ∘ x
  have e : var ∘ f = x := funext fun _ => named _
  rw [← e] at sat ⊢
  exact (eval_inst f).mpr (need_sub f (fun _ a => (eval_inst f).mp (sat _ a)) h)

theorem eval_possible (h : x ∈ eval A) : A.Possible := by
  unfold Obs.Possible
  rw [← projection]
  simp only [eval,mem_ofPred_eq] at h
  exact h.mono (fun _ t => ⟨_,t⟩)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
