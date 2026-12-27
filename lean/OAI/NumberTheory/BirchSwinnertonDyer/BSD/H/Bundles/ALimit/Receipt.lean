module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Fam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Relax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SubOpt

/-!
# Arithmetic category limit: interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
open SharedCat P2.H
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Filter Topology

universe v
variable {I : Type v} {A : I → Arith.{v}} {u : Ultrafilter I}

variable [CountablyIncomplete u]

@[instance_reducible] def atObj (c : FiberCat (U A u).UL) (X : (U A u).UL)
    (x : c.Fiber X) : c.C := ⟨X, x⟩

structure Setup (A : I → Arith.{v}) (u : Ultrafilter I) [CountablyIncomplete u] where
  category : FiberCat (U A u).UL
  over : OverArith category
  fiber (X : Fam A u) : category.Fiber X.gen
  map {X Y} (f : X ⟶ Y) : atObj category _ (fiber X) ⟶ atObj category _ (fiber Y)
  map_id X : map (𝟙 X) = 𝟙 _
  map_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g

@[instance_reducible] def Setup.arith (s : Setup A u) := s.over.arith

@[instance_reducible] def Setup.F (s : Setup A u) : Fam A u ⥤ s.arith.C where
  obj X := ⟨_, s.fiber X⟩
  map := s.map
  map_id := s.map_id
  map_comp := s.map_comp

open Functor.LaxMonoidal

/-- Output of the limiting construction. Use via `r.arith` for the
arithmetic category and `r.F` for the integral realization on families.
The generic fiber category is definitionally the rank ultralimit, and the
generic fiber of the realization is definitionally the family of generic fibers.
-/
structure Receipt (A : I → Arith.{v}) (u : Ultrafilter I) [CountablyIncomplete u]
    [∀ i, FrameCompat (A i)] where
  r : Setup A u
  frameCompat' : FrameCompat r.arith
  additive' : r.F.Additive
  [braided' : r.F.Braided]
  [bundle' : ∀ X, Bundle (r.F.obj X)]
  relaxed' (X : Fam A u) :
    Relaxed (fun _ => 1) X.gen (fun i => cutD (X.rep i)) (cutD (r.F.obj X))
  generic_map' {X Y} (f : X ⟶ Y) :
    r.arith.η.map (r.F.map f) =
      (U A u).arrow X.gen Y.gen (fun i => (A i).η.map (f.rep i))
  span' (B : r.arith.C) [Bundle B] :
    ∃ (X : Fam A u) (M : r.arith.C)
      (i : M ⟶ r.F.obj X) (p : M ⟶ B), Mono i ∧ Bundle (cokernel i) ∧ Epi p
  generic_ε' :
    ε r.arith.η ≫ r.arith.η.map (ε r.F) =
      (U A u).arrow (𝟙_ _) (𝟙_ (Fam A u)).gen (fun i => ε (A i).η)
  generic_μ' (X Y : Fam A u) :
    μ r.arith.η (r.F.obj X) (r.F.obj Y) ≫ r.arith.η.map (μ r.F X Y) =
      (U A u).arrow (X.gen ⊗ Y.gen) (X ⊗ Y).gen
        (fun i => μ (A i).η (X.rep i) (Y.rep i))

namespace Receipt

variable [∀ i, FrameCompat (A i)] (r : Receipt A u)

/-- Limiting arithmetic category. -/
@[instance_reducible] def arith : Arith.{v} := r.r.arith

/-- Realization functor. -/
@[instance_reducible] def F : Fam A u ⥤ r.arith.C := r.r.F

instance : FrameCompat r.arith := r.frameCompat'
instance : r.F.Additive := r.additive'
instance : r.F.Braided := r.braided'
instance (X) : Bundle (r.F.obj X) := r.bundle' X

lemma span (B : r.arith.C) [Bundle B] :
    ∃ (X : Fam A u) (M : r.arith.C)
      (i : M ⟶ r.F.obj X) (p : M ⟶ B), Mono i ∧ Bundle (cokernel i) ∧ Epi p := r.span' B

lemma relaxed (X : Fam A u) :
    Relaxed (fun _ => 1) X.gen (fun i => cutD (X.rep i)) (cutD (r.F.obj X)) :=
  r.relaxed' X

lemma generic_map {X Y} (f : X ⟶ Y) :
    r.arith.η.map (r.F.map f) =
      (U A u).arrow X.gen Y.gen (fun i => (A i).η.map (f.rep i)) :=
  r.generic_map' f

lemma generic_ε :
    ε r.arith.η ≫ r.arith.η.map (ε r.F) =
      (U A u).arrow (𝟙_ _) (𝟙_ (Fam A u)).gen (fun i => ε (A i).η) :=
  r.generic_ε'

lemma generic_μ (X Y : Fam A u) :
    μ r.arith.η (r.F.obj X) (r.F.obj Y) ≫ r.arith.η.map (μ r.F X Y) =
      (U A u).arrow (X.gen ⊗ Y.gen) (X ⊗ Y).gen
        (fun i => μ (A i).η (X.rep i) (Y.rep i)) :=
  r.generic_μ' X Y

/-- Generic cut formed by any representatives. -/
@[instance_reducible] def cut (X : Fam A u) (P : ∀ i, Cut (X.rep i)) :
    Cut (r.F.obj X) :=
  (U A u).cut X.gen P

variable (X : Fam A u)

lemma tendsto_mass : Tendsto (fun i => mass (X.rep i)) u (𝓝 (mass (r.F.obj X))) :=
  X.mass_tends

lemma tendsto_deg :
    Tendsto (fun i => deg (X.rep i)) u (𝓝 (deg (r.F.obj X))) := by
  simp only [← cutD_top]
  simpa only [one_mul] using! (r.relaxed X).tendsto_top

lemma tendsto_H0 (a : ℝ) :
    Tendsto (fun i => H0 (X.rep i) a) u (𝓝 (H0 (r.F.obj X) a)) := by
  rw [← neg_neg a]
  simp only [← call_cutD]
  simpa only [one_mul] using! (r.relaxed X).tendsto_call (-a)

lemma tendsto_H1 (a : ℝ) :
    Tendsto (fun i => H1 (X.rep i) a) u (𝓝 (H1 (r.F.obj X) a)) := by
  rw [← neg_neg a]
  simp only [← put_cutD]
  simpa only [one_mul] using! (r.relaxed X).tendsto_put (-a)

/-- Lower bounds persist. -/
lemma le_cut (P : ∀ i, Cut (X.rep i)) {f : I → ℝ} {a : ℝ}
    (ht : Tendsto f u (𝓝 a))
    (h : ∀ᶠ i in u, Rational (P i) ∧ f i ≤ cutDeg (P i)) :
    Rational (r.cut X P) ∧ a ≤ cutDeg (r.cut X P) := by
  rw [← le_cutDegree, ← cutD_apply]
  refine (r.relaxed X).le P ht ?_
  refine h.mono fun i hi => ⟨(cutD_rat _).mpr hi.1, ?_⟩
  rw [one_mul, cutD_val hi.1]
  exact hi.2

/-- Rational cuts admit recovering representatives. -/
lemma recover (Q : Cut (r.F.obj X)) (h : Rational Q) :
    ∃ P, r.cut X P = Q ∧ (∀ᶠ i in u, Rational (P i)) ∧
      Tendsto (fun i => cutDeg (P i)) u (𝓝 (cutDeg Q)) := by
  obtain ⟨P,hP,hPr,t⟩ := (r.relaxed X).recover ((cutD_rat Q).mpr h)
  have hP' : ∀ᶠ i in u, Rational (X := X.rep i) (P i) :=
    hPr.mono fun i => (cutD_rat _).mp
  refine ⟨P,hP,hP',?_⟩
  rw [← cutD_val h]
  refine t.congr' ?_
  exact hP'.mono fun i hi => (one_mul _).trans (cutD_val hi)

lemma neutral_of_tendsto
    (h0 : Tendsto (fun i => H0 (X.rep i) 0) u (𝓝 0))
    (h1 : Tendsto (fun i => H1 (X.rep i) 0) u (𝓝 0)) :
    Neutral (r.F.obj X) := by
  apply Semistable.neutral
  constructor
  · rw [SlopesLE, neg_zero]
    exact tendsto_nhds_unique (r.tendsto_H0 X 0) h0
  · rw [SlopesGE, neg_zero]
    exact tendsto_nhds_unique (r.tendsto_H1 X 0) h1

lemma neutral (h : ∀ᶠ i in u, Neutral (X.rep i)) : Neutral (r.F.obj X) := by
  apply neutral_of_tendsto
  · apply tendsto_const_nhds.congr'
    filter_upwards [h] with i hi; simp [H0_neutral]
  · apply tendsto_const_nhds.congr'
    filter_upwards [h] with i hi; simp [H1_neutral _ le_rfl]

lemma clear [Neutral (r.F.obj X)] (P : ∀ i, Cut (X.rep i))
    (h : ∀ᶠ i in u, Clear (P i)) :
    Clear (r.cut X P) := by
  obtain ⟨h₁,h₂⟩ := r.le_cut X P tendsto_const_nhds
    (h.mono fun i hi => ⟨hi.rational, hi.cutDeg_zero.ge⟩)
  exact ⟨h₁, (cutDeg_nonpos _).antisymm h₂⟩

/-! ## Generic cuts -/

section
variable (P Q : ∀ i, Cut (X.rep i))

lemma tendsto_size :
    Tendsto (fun i => size (P i)) u (𝓝 (size (r.cut X P))) :=
  Ultra.std_tendsto_size X.gen P

lemma tendsto_dirDist :
    Tendsto (fun i => dirDist (P i) (Q i)) u
      (𝓝 (dirDist (r.cut X P) (r.cut X Q))) :=
  Ultra.std_tendsto_dirDist X.gen P Q

lemma tendsto_dist :
    Tendsto (fun i => dist (P i) (Q i)) u (𝓝 (dist (r.cut X P) (r.cut X Q))) :=
  Ultra.std_tendsto_dist X.gen P Q

lemma cut_top : r.cut X (fun _ => ⊤) = ⊤ := (U A u).cut_top X.gen
lemma cut_bot : r.cut X (fun _ => ⊥) = ⊥ := (U A u).cut_bot X.gen

lemma cut_inf : r.cut X (fun i => P i ⊓ Q i) = r.cut X P ⊓ r.cut X Q :=
  (U A u).cut_inf X.gen P Q

lemma cut_sup : r.cut X (fun i => P i ⊔ Q i) = r.cut X P ⊔ r.cut X Q :=
  (U A u).cut_sup X.gen P Q

lemma cut_surjective : Function.Surjective (r.cut X) :=
  (U A u).cut_surjective X.gen

variable {P Q}

lemma cut_le (h : ∀ᶠ i in u, P i ≤ Q i) : r.cut X P ≤ r.cut X Q :=
  (U A u).cut_le X.gen h

lemma cut_congr (h : ∀ᶠ i in u, P i = Q i) : r.cut X P = r.cut X Q :=
  (U A u).cut_congr X.gen h

end

lemma cut_tensor (Y : Fam A u) (P : ∀ i, Cut (X.rep i)) (Q : ∀ i, Cut (Y.rep i)) :
    pushCut (μ r.F X Y) (r.cut X P ⊗ₖ r.cut Y Q) =
      r.cut (X ⊗ Y) (fun i => P i ⊗ₖ Q i) := by
  rw [tensorCut_eq_push, pushCut, ← Subobject.push_comp, generic_μ]
  unfold cut
  rw [← (U A u).cut_tensor X.gen Y.gen P Q]
  refine ((U A u).cut_push (X.gen ⊗ Y.gen) (X ⊗ Y).gen _ _).symm.trans ?_
  exact congrArg _ (funext fun i => (tensorCut_eq_push (P i) (Q i)).symm)

variable {X} {Y : Fam A u}

lemma cut_pushCut (f : X ⟶ Y) (P : ∀ i, Cut (X.rep i)) :
    r.cut Y (fun i => pushCut (f.rep i) (P i)) = pushCut (r.F.map f) (r.cut X P) := by
  unfold pushCut
  rw [generic_map]
  exact (U A u).cut_push X.gen Y.gen _ P

lemma cut_pullCut (f : X ⟶ Y) (P : ∀ i, Cut (Y.rep i)) :
    r.cut X (fun i => pullCut (f.rep i) (P i)) = pullCut (r.F.map f) (r.cut Y P) := by
  unfold pullCut
  rw [generic_map]
  exact (U A u).cut_pull X.gen Y.gen _ P

lemma map_congr {f g : X ⟶ Y} (h : ∀ᶠ i in u, f.rep i = g.rep i) :
    r.F.map f = r.F.map g := by
  apply generic_map_injective
  rw [generic_map, generic_map]
  exact (U A u).arrow_congr X.gen Y.gen (h.mono fun i => congrArg _)

lemma mono_map (f : X ⟶ Y) (h : ∀ᶠ i in u, Mono (f.rep i)) :
    Mono (r.F.map f) := by
  rw [← mono_generic_iff, generic_map]
  exact (U A u).mono_arrow X.gen Y.gen (h.mono fun i _ => (A i).η.map_mono _)

lemma isIso_generic_map (f : X ⟶ Y)
    (h : ∀ᶠ i in u, IsIso ((A i).η.map (f.rep i))) :
    IsIso (r.arith.η.map (r.F.map f)) := by
  rw [generic_map]
  exact (U A u).isIso_arrow X.gen Y.gen h

lemma isIso_map (f : X ⟶ Y) (h : ∀ᶠ i in u, IsIso (f.rep i)) :
    IsIso (r.F.map f) := by
  classical
  let g : Y ⟶ X := ⟨fun i => if _ : IsIso (f.rep i) then inv (f.rep i) else 0⟩
  refine ⟨r.F.map g, ?_, ?_⟩
  · rw [← r.F.map_comp, ← r.F.map_id]
    apply map_congr
    filter_upwards [h] with i hi
    simp [g, hi]
  · rw [← r.F.map_comp, ← r.F.map_id]
    apply map_congr
    filter_upwards [h] with i hi
    simp [g, hi]

variable (X Y)

/-- A generic arrow obtained from a family. -/
@[instance_reducible] def arrow
    (f : ∀ i, (A i).η.obj (X.rep i) ⟶ (A i).η.obj (Y.rep i)) :
    r.arith.η.obj (r.F.obj X) ⟶ r.arith.η.obj (r.F.obj Y) :=
  (U A u).arrow X.gen Y.gen f

lemma arrow_id : r.arrow X X (fun _ => 𝟙 _) = 𝟙 _ := (U A u).arrow_id X.gen

lemma arrow_zero : r.arrow X Y (fun _ => 0) = 0 := (U A u).arrow_zero X.gen Y.gen

lemma arrow_add (f g : ∀ i, (A i).η.obj (X.rep i) ⟶ (A i).η.obj (Y.rep i)) :
    r.arrow X Y (fun i => f i + g i) = r.arrow X Y f + r.arrow X Y g :=
  (U A u).arrow_add X.gen Y.gen f g

lemma arrow_comp (Z : Fam A u)
    (f : ∀ i, (A i).η.obj (X.rep i) ⟶ (A i).η.obj (Y.rep i))
    (g : ∀ i, (A i).η.obj (Y.rep i) ⟶ (A i).η.obj (Z.rep i)) :
    r.arrow X Y f ≫ r.arrow Y Z g = r.arrow X Z (fun i => f i ≫ g i) :=
  (U A u).arrow_comp_arrow X.gen Y.gen Z.gen f g

lemma arrow_congr {f g : ∀ i, (A i).η.obj (X.rep i) ⟶ (A i).η.obj (Y.rep i)}
    (h : ∀ᶠ i in u, f i = g i) :
    r.arrow X Y f = r.arrow X Y g :=
  (U A u).arrow_congr X.gen Y.gen h

lemma generic_map_arrow (f : X ⟶ Y) :
    r.arith.η.map (r.F.map f) = r.arrow X Y (fun i => (A i).η.map (f.rep i)) :=
  r.generic_map f

end Receipt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit
