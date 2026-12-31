module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ESeed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Push
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Batch

/-! # Slots in adic systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory GAlg

variable {ℓ : ℕ} {S : Site} {X Y : Spc} {ι : Type 1} {d : ι → ℕ}

namespace ProCoeff

variable (A : ProCoeff ℓ X) {B : ProCoeff ℓ X}

@[instance_reducible]
def total (i : ℕ) : Tower ℓ where
  obj n := (A.obj n).Ob.H i
  step n := (A.step n).atX.H i
  killed n := (A.killed n).H i _

def Hom.total {A : ProCoeff ℓ X} (f : A.Hom B) (i) : (A.total i).Hom (B.total i) where
  app n := (f.app n).atX.H i
  comm n x := by
    have h := congrArg (·.H i) (f.comm n)
    rw [Coeff.Hom.comp_H,Coeff.Hom.comp_H] at h
    exact congrArg (fun t => t.atX x) h

def toPush (f : X ⟶ Y) (i) : (A.total i).Hom ((A.push f).total i) where
  app n := ((A.obj n).pushX f).H i
  comm n x := by
    induction x using (A.obj (n+1)).Ob.induction with
    | cls x hx =>
      change (((A.step n).push f).atX.H i) _ = ((A.obj n).pushX f).H i
        ((A.step n).atX.H i _)
      simp only [Cx.Hom.H_cls]
      exact Cx.cls_congr _ ((A.step n).pushX ..).symm

lemma toPush_bijective (f : X ⟶ Y) (i) : (A.toPush f i).Bijective :=
  fun n => Cx.Hom.qi_of_bijective _ ((A.obj n).pushX_bijective f) i

@[instance_reducible]
def slot (d : ι → ℕ) : ProCoeff ℓ X where
  obj n := (A.obj n).slot d
  step n := (A.step n).slot d
  killed n := fun _ u _ x => funext fun s => A.killed n u s.j (x s)

def put {i} (s : Slot d i) : (A.total s.j).Hom ((A.slot d).total i) where
  app n := (A.obj n).Ob.putH s
  comm n := (A.step n).atX.slot_putH s

lemma put_Q [Fact ℓ.Prime] [Finite ι] (d : ι → ℕ) (i) :
    Function.Bijective (fun x : ∀ s : Slot d i, (A.total s.j).Q =>
      ∑ s, (A.put s).Q (x s)) :=
  Tower.bijective_sum_Q _ _ (fun n => (A.obj n).Ob.putH_bijective d i)

end ProCoeff

namespace Adic

variable (A : Adic ℓ S X) {B : Adic ℓ S X}

lemma descent_slot [Finite ι] (d : ι → ℕ) :
    (A.resolved.slot d).Descent S :=
  fun n => (A.obj n).descent_slot d

def seed {i} (j : Fiber d i) : A.Hom ((A.resolved.slot d).coh S i) where
  app n := (A.obj n).seed j
  comm n := (A.step n).seed j

lemma seed_Q [Fact ℓ.Prime] [Finite ι] (d : ι → ℕ) (i)
    [Fintype (Fiber d i)] (p : S.Pt X) :
    Function.Bijective (fun x : Fiber d i → (A.pt p).Q =>
      ∑ j, ((A.seed j).pt p).Q (x j)) :=
  Tower.bijective_sum_Q _ _ (fun n => (A.obj n).seed_bijective d i p)

lemma Hom.sum_app_pt [Fintype ι] {A : Adic ℓ S X} (f : ι → A.Hom B) (n p x) :
    ((∑ i, f i).app n).pt p x = ∑ i, ((f i).app n).pt p x :=
  map_sum (AddMonoidHom.mk' (fun g : A.Hom B => (g.app n).pt p x)
    (fun _ _ => rfl)) _ _

lemma seed_iso [Finite ι] (T : Tower ℓ) (d : ι → ℕ) (i) :
    (const S X (Tower.batch (fun _ : Fiber d i => T))).Iso
      (((const S X T).resolved.slot d).coh S i) := by
  let := Fintype.ofFinite (Fiber d i)
  let A := const S X T
  refine ⟨∑ j, (A.seed j).comp (constMap S X (Tower.idx _ j)),fun n p => ?_⟩
  apply (congrArg Function.Bijective _).mpr
    ((A.obj n).seed_bijective d i p)
  exact funext fun x => Hom.sum_app_pt _ n p x

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
