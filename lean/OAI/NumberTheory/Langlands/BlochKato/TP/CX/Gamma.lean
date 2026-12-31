module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Pop

/-!
# Graph span
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function DC Scale Studio Studio.Fabric

variable {E : Point} {ι J : Type} [Fintype ι]
variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {U P X : Hull E I K}
variable {s t : Set (HD I K)} {d e : HD I K} {i j : ℤ}


structure Rack (ι J : Type) (_m : Dock U P X) where
  r : HD I K
  allowed : HS I K → Prop
  cut : HS I K → HD I K
  gmP : ∀ A, Matrix J ι (P.F.Op P.F {cut A} r)
  gmX : ∀ A, Matrix J ι (X.F.Op X.F {cut A} r)

namespace Hull

abbrev τH (P : Hull E I K) (s d i) : P.co s d i →ₗ[E.R] P.co s d i :=
  (P.spin.act I.τ s d).H i

abbrev take (P : Hull E I K) {a r} (g : Matrix J ι (P.F.Op P.F {a} r)) (s d i) :
    (ι → P.co (insert a s) (d-r+a) (i-1)) →ₗ[E.R] (J → P.co s d i) :=
  LinearMap.piMap (fun _ => P.τH s d i) ∘ₗ Op.mpop g s d i

end Hull

namespace Rack

variable {m : Dock U P X} (k : Rack ι J m) {A : HS I K}

abbrev seed (Y : Hull E I K) (A : HS I K) (s : Set (HD I K)) (d : HD I K) (i : ℤ) :=
  ι → Y.co (insert (k.cut A) s) (d-k.r+k.cut A) (i-1)

def slice (A : HS I K) (s d i) :
    k.seed U A s d i →ₗ[E.R] (J → P.co s d i) × (J → X.co s d i) :=
  LinearMap.prod
    (P.take (k.gmP A) s d i ∘ₗ LinearMap.piMap (fun _ => m.pH ..))
    (X.take (k.gmX A) s d i ∘ₗ LinearMap.piMap (fun _ => m.xH ..))

def gamma (s d i) : Submodule E.R ((J → P.co s d i) × (J → X.co s d i)) :=
  ⨆ A : {A // k.allowed A}, LinearMap.range (k.slice A s d i)

/-- Γ functional both ways. -/
def Connect (s : Set (HD I K)) (d : HD I K) (i : ℤ) : Prop :=
  ∀ ⦃v w⦄, (v,w) ∈ k.gamma s d i → (v = 0 ↔ w = 0)

def Ports (s : Set (HD I K)) (d : HD I K) (i : ℤ) : Prop :=
  (∀ v : J → P.co s d i, (∀ a, v a ∈ P.dot s d i) → ∃ w, (v,w) ∈ k.gamma s d i) ∧
  (∀ w : J → X.co s d i, (∀ a, w a ∈ X.dot s d i) → ∃ v, (v,w) ∈ k.gamma s d i)

/-- This slice alone suffices on singleton X. -/
def Epic (A : HS I K) (s : Set (HD I K)) (d : HD I K) (i : ℤ) : Prop :=
  ∀ w : J → X.co s d i, (∀ a, w a ∈ X.dot s d i) → ∃ x, Op.mpop (k.gmX A) s d i x = w

theorem slice_mem (ha : k.allowed A) (z : k.seed U A s d i) :
    k.slice A s d i z ∈ k.gamma s d i :=
  (le_iSup (fun A : {A // k.allowed A} => LinearMap.range (k.slice A s d i)) ⟨A,ha⟩) ⟨_,rfl⟩

theorem lift (ha : k.allowed A) (z : k.seed U A s d i) :
    (P.take (k.gmP A) s d i (fun a => m.pH _ _ _ (z a)),
      X.take (k.gmX A) s d i (fun a => m.xH _ _ _ (z a))) ∈ k.gamma s d i :=
  k.slice_mem ha z

theorem layer (ha : k.allowed A) {v : k.seed P A s d i} {w : k.seed X A s d i}
    (h : ∀ a, m.Pair (v a) (w a)) :
    (P.take (k.gmP A) s d i v, X.take (k.gmX A) s d i w) ∈ k.gamma s d i := by
  choose z hv hw using h
  rw [← funext hv, ← funext hw]
  exact k.lift ha z

theorem span
    (C : (J → P.co s d i) × (J → X.co s d i) → Prop)
    (zero : C 0) (add : ∀ x y, C x → C y → C (x+y))
    (g : ∀ A, k.allowed A → ∀ z, C (k.slice A s d i z))
    {x} (h : x ∈ k.gamma s d i) : C x :=
  Submodule.iSup_induction (motive := C) _ h (by rintro ⟨A,h⟩ _ ⟨z,rfl⟩; exact g A h z) zero add

theorem dots (hs : Spread I.all s) (hd : Laid I.all d)
    {v w} (h : (v,w) ∈ k.gamma s d i) :
    (∀ a, v a ∈ P.dot s d i) ∧ (∀ a, w a ∈ X.dot s d i) := by
  refine k.span (fun t =>
    (∀ a, t.1 a ∈ P.dot s d i) ∧ (∀ a, t.2 a ∈ X.dot s d i)) ?_ ?_ ?_ h
  · exact ⟨fun _ => zero_mem _,fun _ => zero_mem _⟩
  · exact fun _ _ x y => ⟨fun a => add_mem (x.1 a) (y.1 a), fun a => add_mem (x.2 a) (y.2 a)⟩
  · exact fun _ _ _ =>
      ⟨fun _ => P.spin.act_τ_mem (hs.of_all _) (hd.of_all _) _,
       fun _ => X.spin.act_τ_mem (hs.of_all _) (hd.of_all _) _⟩

def Forward (p : P.co s d i →ₗ[E.R] P.co t e j) (x : X.co s d i →ₗ[E.R] X.co t e j) : Prop :=
  ∀ ⦃v w⦄, (v,w) ∈ k.gamma s d i → (p ∘ v, x ∘ w) ∈ k.gamma t e j

def Backward (p : P.co s d i →ₗ[E.R] P.co t e j) (x : X.co s d i →ₗ[E.R] X.co t e j) : Prop :=
  ∀ ⦃v w⦄, (v,w) ∈ k.gamma t e j →
    ∃ v' w', (v',w') ∈ k.gamma s d i ∧ p ∘ v' = v ∧ x ∘ w' = w


abbrev origin (Y : Hull E I K) (A : HS I K) (s) (d) (i : ℤ) :=
  Y.co (insert (k.cut A) s) (d-k.r+k.cut A) (i-1)

def Carries (p : P.co s d i →ₗ[E.R] P.co t e j) (x : X.co s d i →ₗ[E.R] X.co t e j)
    (u : ∀ A, k.allowed A → k.origin U A s d i →ₗ[E.R] k.origin U A t e j) : Prop :=
  ∀ A h z, k.slice A t e j ((u A h) ∘ z) =
    (p ∘ (k.slice A s d i z).1, x ∘ (k.slice A s d i z).2)

variable {k} {p : P.co s d i →ₗ[E.R] P.co t e j} {x : X.co s d i →ₗ[E.R] X.co t e j}
    {u : ∀ A, k.allowed A → k.origin U A s d i →ₗ[E.R] k.origin U A t e j}

theorem Carries.forward (h : k.Carries p x u) : k.Forward p x := by
  let f := (LinearMap.piMap (fun _ : J => p)).prodMap (LinearMap.piMap (fun _ : J => x))
  intro v w hv
  refine k.span (fun z => f z ∈ k.gamma t e j) (by simp)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) ?_ hv
  intro A ha z
  have hr : f (k.slice A s d i z) = k.slice A t e j ((u A ha) ∘ z) := (h A ha z).symm
  rw [hr]
  exact k.slice_mem ha _


theorem Carries.backward (h : k.Carries p x u)
    (hu : ∀ A ha, Surjective (u A ha)) : k.Backward p x := by
  let f := (LinearMap.piMap (fun _ : J => p)).prodMap (LinearMap.piMap (fun _ : J => x))
  intro v w hv
  suffices (v,w) ∈ (k.gamma s d i).map f by
    obtain ⟨⟨a,b⟩,h,he⟩ := this
    exact ⟨a,b,h,congrArg Prod.fst he,congrArg Prod.snd he⟩
  refine k.span (fun z => z ∈ (k.gamma s d i).map f) (zero_mem _)
    (fun _ _ => add_mem) ?_ hv
  intro A ha z
  choose y hy using fun a => hu A ha (z a)
  rw [← show (u A ha) ∘ y = z from funext hy, h A ha y]
  exact ⟨_,k.slice_mem ha y,rfl⟩

end Rack
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
