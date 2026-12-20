module

public import OAI.NumberTheory.BSD.C08.Replace.API
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
public import OAI.NumberTheory.BSD.C04.RF.UI
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C07.Cross.Spec
import OAI.NumberTheory.BSD.C08.Replace.Project

/-!
# Finishing replacement

First assemble renewal given a centered run, then uncenter via a criterion
depending on the actual widths only.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}
variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}
variable (K : ReSetting R R' S T)

namespace C08.Replace
open AC Masks

variable [A.Ambient] [R.Rich] [A'.Ambient] [T.IsLimit]
variable [BagAPI] [InduceAPI] [SlotAPI] [SharpAPI]
variable [StableAPI] [GenericAPI] [BarePlace.EvalGap]
variable [CoreAPI] [InterpolationAPI] [DiagTheory] [MasksKernel]
variable [RFUI]

/-! ## Renewal -/

variable (z : Scene R R' S T)

private theorem renew :
    ∃ r, z.K.Realizing z.c z.P z.shadow z.l r := by
  let d (x : MObj R) := (Compare.nonempty z x).some
  choose bag fits using fun x B k w => (d x).exists_fit (B := B) (k := k) w
  choose map rel using fun x y => (d x).arrow (d y)
  refine ⟨{
    obj x := (d x).obj
    rho x := (d x).rho
    link x := (d x).link
    gain x := (d x).gain
    transfer _ := rfl
    map := map _ _
    map_link := rel _ _ _
    respects := fun {x y f} hf => (d x).respects (d y) hf (rel x y f hf)
    bagGood x _ _ := (d x).bagGood
    bagLink := bag
    bag_proj := fits
    bag_rank x _ _ w h := (d x).bag_rank h w
    bag_mass x _ _ w h := (d x).bag_mass h w
  },⟨?_⟩⟩
  intro x B k w hk _ _ q _ m _ real
  obtain ⟨m',real'⟩ := (d x).realizes q (fits x B k w hk)
  exact ⟨m.change m', (real.relink_right (m.rel_change m').fiber).unique real'⟩

/-! ## Centering

UI and projection epi criterion formulated independently of the
center. Transport along the equality of width sequences.
-/

variable {C X X' : I → A.Bundle} {P : ∀ i, (C i).Pose (X i)} {P' : ∀ i, (C i).Pose (X' i)}
variable {c : I → ℝ}

private def make (h : R.Run u c 0 P P') {J} (l : T.Link X' J) : Scene R R' S T :=
  ⟨K,c,C,X,X',P,P',h,J,l,h.shadow_neutral l,h.shadow_rank l⟩

variable {t : ℝ} (h : R.Run u c t P P')
variable {x : MObj R} {B : Box} {k : SlotKey G} {w : ℝ}

private structure Criterion (T : AC.Transport u (fun _ => A) A') (x : MObj R) (B : Box)
    (k : SlotKey G) (P : ∀ i, (C i).Pose (X i)) (v : I → ℝ) : Prop where
  ui {Y : I → A.Bundle} {Q : ∀ i, (x.bag B k (v i) ⊗ᵦ C i).Pose (Y i)}
    (q : ∀ i, x.LiftPos B k (v i) (.refl _) (P i) (Q i)) : UI u Y
  epi {Y₀ Y : I → A.Bundle}
    {Q₀ : ∀ i, (x.bag B .full (v i) ⊗ᵦ C i).Pose (Y₀ i)}
    {Q : ∀ i, (x.bag B k (v i) ⊗ᵦ C i).Pose (Y i)}
    (q₀ : ∀ i, x.LiftPos B .full (v i) (.refl _) (P i) (Q₀ i))
    (q : ∀ i, x.LiftPos B k (v i) (.refl _) (P i) (Q i))
    {y₀ y} (m₀ : T.Link Y₀ y₀) (m : T.Link Y y) :
    ∃ (f : ∀ i, Y₀ i ⟶ᵦ Y i) (g : y₀ ⟶ᵦ y),
      (∀ i, (Q₀ i).Desc (Q i) (x.masks.bagProj B k (v i) ⊗ₕᵦ (C i).id) (f i)) ∧
      m₀.relHom m f g ∧ Function.Surjective g.obj

include K h in
private theorem centered : Criterion T x B k P (fun i => w + c i) := by
  rw [show (fun i => w+c i) = fun i => (w+t)+(c i-t) by funext; abel]
  obtain ⟨_,⟨l⟩⟩ := T.has h.shadow_ui
  obtain ⟨d⟩ := Compare.nonempty (make K h.center l) x
  exact ⟨fun q => d.ui q, fun q₀ q => d.project_epi q q₀⟩

private theorem replacement : K.Replacement where
  ui run _ _ _ _ _ _ q := (centered K run).ui q
  projection run _ _ _ _ _ _ _ _ q₀ q _ _ _ _ m₀ m _ _ real₀ real := by
    obtain ⟨_,_,desc,rel,sur⟩ := (centered K run).epi q₀ q m₀ m
    exact ⟨_,sur,real.proj real₀
      (run.shadow.juxtaposed run.eventually_nonneg q).law desc rel.fiber⟩
  renew run _ l := renew (make K run l)

public theorem replacementAPI : ReplacementAPI := ⟨fun K => replacement K⟩

end C08.Replace
end OAI.NumberTheory.BSD
