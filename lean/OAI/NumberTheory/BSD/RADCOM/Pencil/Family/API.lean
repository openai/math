module

public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain

/-!
# Elliptic families API

Family closure properties, rank and degree variation.
Interface: assume `[Pen.FamilyService]` to use.
With `hF : F.Family` can then write `hF.prod`, `hF.r` etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Eul

variable {T : Tower} {W : Coh}

/-- Degree increment (unnormalized). Use for families. -/
def delta (F : Pen T W.C) : HMat ℕ →L[ℝ] ℝ :=
  Classical.epsilon fun d => ∀ u, F.ep W.d u = W.d (F.obj 0) + d u

variable (T W)

/-- API for families at a given tower and coherent sheet. -/
class FamilyAPI : Prop where
  -- Rank constant, degree affine.
  r [W.Linear KB] {F : Pen T W.C} :
    F.Family → ∀ {u}, u ∈ F.dom → W.r (F.obj u) = F.rk
  d [W.Linear KB] {F : Pen T W.C} :
    F.Family → ∀ {u}, u ∈ F.dom → W.d (F.obj u) = W.d (F.obj 0) + F.delta u
  ep_r [W.Linear KB] {F : Pen T W.C} :
    F.Family → ∀ u, F.ep W.r u = F.rk
  ep_d [W.Linear KB] {F : Pen T W.C} :
    F.Family → ∀ u, F.ep W.d u = W.d (F.obj 0) + F.delta u
  delta_pins [W.Linear KB] {F : Pen T W.C} :
    F.Family → (Poly.lin F.delta).Pins F.supp
  delta_mono [W.Linear KB] {F : Pen T W.C} :
    F.Family → Monotone F.delta
  delta_nonneg [W.Linear KB] {F : Pen T W.C} :
    F.Family → ∀ {u}, 0 ≤ u → 0 ≤ F.delta u

  -- Products.
  constant [W.Linear KB] {X : W.C.Ob} :
    W.Bundle X →
      (Pen.constant T X).Family
  rk_constant [W.Linear KB] {X : W.C.Ob} :
    W.Bundle X →
      (Pen.constant T X).rk = W.r X
  delta_constant [W.Linear KB] {X : W.C.Ob} :
    W.Bundle X →
      (Pen.constant T X).delta = 0
  tensR [W.Linear KB] {F : Pen T W.C} {X : W.C.Ob} :
    F.Family → W.Bundle X →
      (F.tensR X).Family
  rk_tensR [W.Linear KB] {F : Pen T W.C} {X : W.C.Ob} :
    F.Family → W.Bundle X →
      (F.tensR X).rk = F.rk * W.r X
  delta_tensR [W.Linear KB] {F : Pen T W.C} {X : W.C.Ob} :
    F.Family → W.Bundle X →
      (F.tensR X).delta = W.r X • F.delta
  tensL [W.Linear KB] {F : Pen T W.C} {X : W.C.Ob} :
    F.Family → W.Bundle X →
      (F.tensL X).Family
  rk_tensL [W.Linear KB] {F : Pen T W.C} {X : W.C.Ob} :
    F.Family → W.Bundle X →
      (F.tensL X).rk = F.rk * W.r X
  delta_tensL [W.Linear KB] {F : Pen T W.C} {X : W.C.Ob} :
    F.Family → W.Bundle X →
      (F.tensL X).delta = W.r X • F.delta
  prod [W.Linear KB] {F G : Pen T W.C} :
    F.Family → G.Family → Disjoint F.supp G.supp →
      (F.prod G).Family
  rk_prod [W.Linear KB] {F G : Pen T W.C} :
    F.Family → G.Family → Disjoint F.supp G.supp →
      (F.prod G).rk = F.rk * G.rk
  delta_prod [W.Linear KB] {F G : Pen T W.C} :
    F.Family → G.Family → Disjoint F.supp G.supp →
      ∀ {u v : HMat ℕ}, u.On F.supp → v.On G.supp →
        (F.prod G).delta (u+v) = F.rk * G.delta v + F.delta u * G.rk

  ready [W.Linear KB] {F G : Pen T W.C} :
    F.Family → G.Family → Disjoint F.supp G.supp → F.Ready G
  product [W.Linear KB] {F G : Pen T W.C} :
    F.Family → G.Family → Disjoint F.supp G.supp → (F.prod G).Product F G
  obj_prod_zero [W.Linear KB] {F G : Pen T W.C} :
    F.Family → G.Family → Disjoint F.supp G.supp → (F.prod G).obj 0 = F.obj 0 * G.obj 0

  -- Substitutions.
  pull [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {P : QMat ℕ ℕ}
      {b : HMat ℕ} :
    F.Family → FitsPull S F.supp P →
    b.Width F.supp →
      (F.pull S P b).Family
  rk_pull [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {P : QMat ℕ ℕ}
      {b : HMat ℕ} :
    F.Family → FitsPull S F.supp P →
    b.Width F.supp →
      (F.pull S P b).rk = F.rk
  delta_pull [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {P : QMat ℕ ℕ}
      {b : HMat ℕ} :
    F.Family → FitsPull S F.supp P →
    b.Width F.supp →
      ∀ {u : HMat ℕ}, u.On S → (F.pull S P b).delta u = F.delta (u.pull P)
  slice [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ}
      {b : HMat ℕ} :
    F.Family → S ⊆ F.supp →
    b.Width F.supp →
      (F.slice S b).Family
  rk_slice [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ}
      {b : HMat ℕ} :
    F.Family → S ⊆ F.supp →
    b.Width F.supp →
      (F.slice S b).rk = F.rk
  delta_slice [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ}
      {b : HMat ℕ} :
    F.Family → S ⊆ F.supp →
    b.Width F.supp →
      ∀ {u : HMat ℕ}, u.On S → (F.slice S b).delta u = F.delta u
  ren [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {f : ℕ → ℕ} :
    F.Family → (∀ i ∈ S, color (f i) = color i) → (∀ i ∈ S, f i ∈ F.supp) →
      (F.ren S f).Family
  rk_ren [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {f : ℕ → ℕ} :
    F.Family → (∀ i ∈ S, color (f i) = color i) → (∀ i ∈ S, f i ∈ F.supp) →
      (F.ren S f).rk = F.rk
  delta_ren [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {f : ℕ → ℕ} :
    F.Family → (∀ i ∈ S, color (f i) = color i) → (∀ i ∈ S, f i ∈ F.supp) →
      ∀ {u : HMat ℕ}, u.On S → (F.ren S f).delta u = F.delta (u.ren f)
  renAdd [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {f : ℕ → ℕ}
      {b : HMat ℕ} :
    F.Family → (∀ i ∈ S, color (f i) = color i) → (∀ i ∈ S, f i ∈ F.supp) →
    b.Width F.supp →
      (F.renAdd S f b).Family
  rk_renAdd [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {f : ℕ → ℕ}
      {b : HMat ℕ} :
    F.Family → (∀ i ∈ S, color (f i) = color i) → (∀ i ∈ S, f i ∈ F.supp) →
    b.Width F.supp →
      (F.renAdd S f b).rk = F.rk
  delta_renAdd [W.Linear KB] {F : Pen T W.C} {S : Finset ℕ} {f : ℕ → ℕ}
      {b : HMat ℕ} :
    F.Family → (∀ i ∈ S, color (f i) = color i) → (∀ i ∈ S, f i ∈ F.supp) →
    b.Width F.supp →
      ∀ {u : HMat ℕ}, u.On S → (F.renAdd S f b).delta u = F.delta (u.ren f)

class FamilyService : Prop where
  api {T : Tower} {W : Coh} [T.Laws] [W.Metric] [W.Strict] :
    FamilyAPI T W

attribute [instance] FamilyService.api

namespace Family

export FamilyAPI (
  r d ep_r ep_d delta_pins delta_mono
  delta_nonneg constant rk_constant delta_constant tensR rk_tensR
  delta_tensR tensL rk_tensL delta_tensL prod rk_prod
  delta_prod ready product obj_prod_zero pull rk_pull
  delta_pull slice rk_slice delta_slice ren rk_ren
  delta_ren renAdd rk_renAdd delta_renAdd
)

end Family
end OAI.NumberTheory.BSD.RADCOM.Pen
