module

public import OAI.Analysis.AsymptoticField.NI
import OAI.Combinatorics.Fin.SmallCardinal
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

attribute [fun_prop] RegularOn RegularAt

variable [Scale]
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀]
variable [Model Z Z₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-! ### Finite orders -/

namespace RegularUpToOn
variable {S : Set X} {T : Set Y} {f g : X → Y} {n : ℕ}

theorem ni (hf : RegularUpToOn n f S) : NearlyInternalOn f S := by
  cases n with
  | zero => exact hf
  | succ => exact hf.1

theorem pred (hf : RegularUpToOn (n + 1) f S) : RegularUpToOn n f S := by
  induction n generalizing X X₀ with
  | zero => exact hf.1
  | succ n ih =>
    obtain ⟨h, D, hd, hr⟩ := hf
    exact ⟨h, D, hd, ih hr⟩

theorem mono (hf : RegularUpToOn n f S) {s : Set X} (hs : s ⊆ S) : RegularUpToOn n f s := by
  induction n generalizing X X₀ with
  | zero => exact hf.ni.mono hs
  | succ n ih =>
    obtain ⟨h, D, hd, hr⟩ := hf
    exact ⟨h.mono hs, D, fun x hx => (hd x (hs hx)).mono hs,
      ih hr (prod_mono hs Subset.rfl)⟩

theorem congr (hf : RegularUpToOn n f S) (he : EqOn g f S) : RegularUpToOn n g S := by
  cases n with
  | zero => exact hf.ni.congr he
  | succ =>
    obtain ⟨h, D, hd, hr⟩ := hf
    exact ⟨h.congr he, D, fun x hx => (hd x hx).congr he (he hx), hr⟩

theorem const (c : Y) : RegularUpToOn n (fun _ => c) S := by
  induction n generalizing X X₀ c with
  | zero => exact NearlyInternalOn.const _
  | succ n ih =>
    exact ⟨.const _, fun _ => 0, fun _ _ => hasFDerivWithinAt_const .., ih 0⟩

theorem linear (L : X →L[𝓡] Y) (h : NearlyInternal L) : RegularUpToOn n L S := by
  induction n generalizing X X₀ with
  | zero => exact h.onSet
  | succ n ih =>
    exact ⟨h.onSet, fun _ => L, fun _ _ => L.hasFDerivWithinAt,
      ih (L.comp (.snd 𝓡 X X)) (h.after NearlyInternalOn.id.snd)⟩

theorem id : RegularUpToOn n (fun x => x) S := linear (.id ..) NearlyInternalOn.id

theorem fst {s : Set (X × Y)} : RegularUpToOn n Prod.fst s :=
  linear (.fst 𝓡 X Y) NearlyInternalOn.id.fst

theorem snd {s : Set (X × Y)} : RegularUpToOn n Prod.snd s :=
  linear (.snd 𝓡 X Y) NearlyInternalOn.id.snd

theorem prod {g : X → Z} (hf : RegularUpToOn n f S) (hg : RegularUpToOn n g S) :
    RegularUpToOn n (fun x => (f x, g x)) S := by
  induction n generalizing X X₀ with
  | zero => exact hf.ni.prod hg.ni
  | succ n ih =>
    obtain ⟨f₀, f', fd, fr⟩ := hf
    obtain ⟨g₀, g', gd, gr⟩ := hg
    exact ⟨f₀.prod g₀, fun x => (f' x).prod (g' x),
      fun _ hx => (fd _ hx).prodMk (gd _ hx), ih fr gr⟩

theorem comp {g : Y → Z} (hg : RegularUpToOn n g T) (hf : RegularUpToOn n f S)
    (hm : MapsTo f S T) : RegularUpToOn n (fun x => g (f x)) S := by
  induction n generalizing X X₀ Y Y₀ Z Z₀ with
  | zero => exact hg.ni.comp hf.ni hm
  | succ n ih =>
    have h : RegularUpToOn n (fun p : X × X => f p.1) (S ×ˢ univ) :=
      ih hf.pred fst fun _ hp => hp.1
    obtain ⟨f₀, f', fd, fr⟩ := hf
    obtain ⟨g₀, g', gd, gr⟩ := hg
    exact ⟨g₀.comp f₀ hm, fun x => (g' (f x)).comp (f' x),
      fun x hx => (gd _ (hm hx)).comp x (fd _ hx) hm,
      ih gr (h.prod fr) fun _ hp => ⟨hm hp.1, trivial⟩⟩

theorem after {g : Y → Z} (hg : RegularUpToOn n g univ) (hf : RegularUpToOn n f S) :
    RegularUpToOn n (fun x => g (f x)) S := hg.comp hf (mapsTo_univ ..)

theorem first (hf : RegularUpToOn n f S) :
    RegularUpToOn n (fun p : X × X => f p.1) (S ×ˢ univ) :=
  hf.comp fst fun _ hp => hp.1

section

variable {ι : Type} {A : ι → Type} {A₀ : ι → ℕ → Type} [∀ j, Model (A j) (A₀ j)]
variable [Fintype ι] [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝓡 (A j)]

theorem pi {f : X → ∀ j, A j} (hf : ∀ j, RegularUpToOn n (fun x => f x j) S) :
    RegularUpToOn n f S := by
  induction n generalizing X X₀ with
  | zero => exact NearlyInternalOn.pi hf
  | succ n ih =>
    choose D hd hr using fun j => (hf j).2
    refine ⟨.pi (fun j => (hf j).ni), fun x => .pi (fun j => D j x), ?_, ih hr⟩
    exact fun x hx => hasFDerivWithinAt_pi.mpr fun j => hd j x hx

end

theorem add [ModelVectorSpace Y Y₀] (hf : RegularUpToOn n f S) (hg : RegularUpToOn n g S) :
    RegularUpToOn n (fun x => f x + g x) S :=
  (linear (ContinuousLinearMap.fst 𝓡 Y Y + ContinuousLinearMap.snd 𝓡 Y Y)
    (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd)).after (hf.prod hg)

theorem sum [ModelVectorSpace Y Y₀] {ι : Type} {F : ι → X → Y} {s : Finset ι}
    (h : ∀ i ∈ s, RegularUpToOn n (F i) S) : RegularUpToOn n (fun x => ∑ i ∈ s, F i x) S := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ (RegularUpToOn n · S) (fun _ _ => add) (const _) h

theorem neg [ModelVectorSpace Y Y₀] (hf : RegularUpToOn n f S) : RegularUpToOn n (fun x => -f x) S :=
  (linear (-ContinuousLinearMap.id 𝓡 Y) NearlyInternalOn.id.neg).after hf

private theorem bilin [ModelVectorSpace Z Z₀] {B : X × Y → Z} (hb : IsBoundedBilinearMap 𝓡 B)
    (h : NearlyInternal B) : RegularUpToOn n B univ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨h, hb.deriv, fun x _ => (hb.hasFDerivAt x).hasFDerivWithinAt, ?_⟩
    simp only [IsBoundedBilinearMap.deriv_apply]
    exact (ih.after ((fst.after fst).prod (snd.after snd))).add
      (ih.after ((fst.after snd).prod (snd.after fst)))

theorem smul [ModelVectorSpace Y Y₀] {a : X → 𝓡}
    (ha : RegularUpToOn n a S) (hf : RegularUpToOn n f S) :
    RegularUpToOn n (fun x => a x • f x) S :=
  (bilin (ContinuousLinearMap.lsmul 𝓡 (E := Y) 𝓡).isBoundedBilinearMap
    (NearlyInternalOn.id.fst.smul NearlyInternalOn.id.snd)).after (ha.prod hf)

variable {𝕜 : Type} [RCLike 𝕜]
attribute [local instance] colNormedAlgebra

theorem mul {f g : X → Col 𝕜} (hf : RegularUpToOn n f S) (hg : RegularUpToOn n g S) :
    RegularUpToOn n (fun x => f x * g x) S :=
  (bilin (ContinuousLinearMap.mul 𝓡 (Col 𝕜)).isBoundedBilinearMap
    (NearlyInternalOn.id.fst.mul NearlyInternalOn.id.snd)).after (hf.prod hg)

theorem inv : RegularUpToOn n (fun x : Col 𝕜 => x⁻¹) {x | x ≠ 0} := by
  induction n with
  | zero => exact NearlyInternalOn.id.inv fun _ h => h
  | succ n ih =>
    refine ⟨ih.ni, fun x => -ContinuousLinearMap.mulLeftRight 𝓡 _ x⁻¹ x⁻¹,
      fun _ hx => (hasFDerivAt_inv' hx).hasFDerivWithinAt, ?_⟩
    exact ((ih.first.mul snd).mul ih.first).neg

end RegularUpToOn

/-! ### Regular functions -/

theorem regular_dcLinear (L : X →L[𝓡] Y) (h : NearlyInternal L) : Regular L :=
  fun _ => RegularUpToOn.linear L h

-- Repackage without exposing the implementation of complex star.
def dcStarCLM : 𝓒 →L[𝓡] 𝓒 where
  toFun := star
  map_add' := star_add
  map_smul' r z := by simp
  cont := continuous_star

namespace RegularOn

variable {S : Set X} {T : Set Y}

theorem mono {f : X → Y} (hf : RegularOn f S) {s : Set X} (hs : s ⊆ S) : RegularOn f s :=
  fun n => (hf n).mono hs

theorem congr {f g : X → Y} (hf : RegularOn f S) (h : EqOn g f S) : RegularOn g S :=
  fun n => (hf n).congr h

@[fun_prop] theorem const (c : Y) : RegularOn (fun _ => c) S := fun _ => .const _

@[fun_prop] theorem id : RegularOn (fun x => x) S := fun _ => .id

@[fun_prop] theorem prod {f : X → Y} {g : X → Z} (hf : RegularOn f S) (hg : RegularOn g S) :
    RegularOn (fun x => (f x, g x)) S :=
  fun n => (hf n).prod (hg n)

@[fun_prop] theorem fst {f : X → Y × Z} (hf : RegularOn f S) :
    RegularOn (fun x => (f x).1) S :=
  fun n => RegularUpToOn.fst.after (hf n)

@[fun_prop] theorem snd {f : X → Y × Z} (hf : RegularOn f S) :
    RegularOn (fun x => (f x).2) S :=
  fun n => RegularUpToOn.snd.after (hf n)

@[fun_prop] theorem comp {g : Y → Z} {f : X → Y} (hg : RegularOn g T) (hf : RegularOn f S)
    (hm : MapsTo f S T) : RegularOn (fun x => g (f x)) S :=
  fun n => (hg n).comp (hf n) hm

@[fun_prop] theorem after {g : Y → Z} {f : X → Y} (hg : RegularOn g univ) (hf : RegularOn f S) :
    RegularOn (fun x => g (f x)) S :=
  hg.comp hf (mapsTo_univ ..)

section

variable {ι : Type} {A : ι → Type} {A₀ : ι → ℕ → Type} [∀ j, Model (A j) (A₀ j)]
variable [Fintype ι] [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝓡 (A j)]

@[fun_prop] theorem pi {f : X → ∀ j, A j} (hf : ∀ j, RegularOn (fun x => f x j) S) :
    RegularOn (fun x j => f x j) S :=
  fun n => .pi fun j => hf j n

theorem apply {f : X → ∀ j, A j} (hf : RegularOn f S) (j : ι) :
    RegularOn (fun x => f x j) S :=
  (regular_dcLinear (ContinuousLinearMap.proj (φ := A) j) (NearlyInternalOn.eval j)).after hf

@[fun_prop] theorem eval (j : ι) {s : Set (∀ j, A j)} : RegularOn (fun x => x j) s :=
  id.apply j

end

theorem vec3 {f g h : X → Y} (hf : RegularOn f S) (hg : RegularOn g S) (hh : RegularOn h S) :
    RegularOn (fun x => ![f x, g x, h x]) S :=
  pi (Combinatorics.Fin.cases_fin_three hf hg hh)

section
variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

section
variable {f g : X → Y}

@[fun_prop] theorem add (hf : RegularOn f S)
    (hg : RegularOn g S) : RegularOn (fun x => f x + g x) S :=
  fun n => (hf n).add (hg n)

@[fun_prop] theorem neg (hf : RegularOn f S) : RegularOn (fun x => -f x) S :=
  fun n => (hf n).neg

@[fun_prop] theorem sub (hf : RegularOn f S)
    (hg : RegularOn g S) : RegularOn (fun x => f x - g x) S := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop] theorem smul {a : X → 𝓡} (ha : RegularOn a S) (hf : RegularOn f S) :
    RegularOn (fun x => a x • f x) S :=
  fun n => (ha n).smul (hf n)

@[fun_prop] theorem sum {ι : Type} {F : ι → X → Y} {s : Finset ι}
    (h : ∀ i ∈ s, RegularOn (F i) S) : RegularOn (fun x => ∑ i ∈ s, F i x) S :=
  fun n => .sum fun i hi => h i hi n

theorem linear [FiniteDimensional 𝓡 Y] (hf : RegularOn f S) (L : Y →ₗ[𝓡] Z) :
    RegularOn (fun x => L (f x)) S :=
  (regular_dcLinear L.toContinuousLinearMap (NearlyInternalOn.id.linear L)).after hf

theorem clm [FiniteDimensional 𝓡 Y] (hf : RegularOn f S) (L : Y →L[𝓡] Z) :
    RegularOn (fun x => L (f x)) S := hf.linear L.toLinearMap

end

section
variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}

@[fun_prop] theorem mul (hf : RegularOn f S)
    (hg : RegularOn g S) : RegularOn (fun x => f x * g x) S :=
  fun n => (hf n).mul (hg n)

@[fun_prop] theorem inv (hf : RegularOn f S) (hn : ∀ x ∈ S, f x ≠ 0) :
    RegularOn (fun x => (f x)⁻¹) S :=
  fun n => RegularUpToOn.inv.comp (hf n) hn

@[fun_prop] theorem div (hf : RegularOn f S) (hg : RegularOn g S) (hn : ∀ x ∈ S, g x ≠ 0) :
    RegularOn (fun x => f x / g x) S := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem div_const (hf : RegularOn f S) (c : Col 𝕜) : RegularOn (fun x => f x / c) S := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (.const _)

@[fun_prop] theorem pow (hf : RegularOn f S) (n : ℕ) : RegularOn (fun x => f x ^ n) S := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end

@[fun_prop] theorem star {f : X → 𝓒} (hf : RegularOn f S) :
    RegularOn (fun x => star (f x)) S := hf.clm dcStarCLM

@[fun_prop] theorem ofReal {f : X → 𝓡} (hf : RegularOn f S) :
    RegularOn (fun x => (f x : 𝓒)) S := hf.linear (Algebra.linearMap 𝓡 𝓒)

theorem cre {f : X → 𝓒} (hf : RegularOn f S) : RegularOn (fun x => cre (f x)) S :=
  hf.clm _

theorem cim {f : X → 𝓒} (hf : RegularOn f S) : RegularOn (fun x => cim (f x)) S :=
  hf.clm _

attribute [fun_prop] linear clm

end

variable {f : X → Y}

theorem ni (hf : RegularOn f S) : NearlyInternalOn f S := hf 0

theorem diff (hf : RegularOn f S) : DifferentiableOn 𝓡 f S := by
  obtain ⟨-, D, hd, -⟩ := hf 1
  exact fun x hx => (hd x hx).differentiableWithinAt

theorem continuousOn (hf : RegularOn f S) : ContinuousOn f S := hf.diff.continuousOn

theorem tangent (hf : RegularOn f S) (hS : UniqueDiffOn 𝓡 S) :
    RegularOn (fun p : X × X => fderivWithin 𝓡 f S p.1 p.2) (S ×ˢ univ) := by
  intro n
  obtain ⟨-, D, hd, hr⟩ := hf (n + 1)
  refine hr.congr fun p hp => ?_
  rw [(hd _ hp.1).fderivWithin (hS _ hp.1)]

theorem tangent_open (hf : RegularOn f S) (hs : IsOpen S) :
    RegularOn (fun q : X × X => fderiv 𝓡 f q.1 q.2) (S ×ˢ univ) :=
  (hf.tangent hs.uniqueDiffOn).congr fun q hq => by
    dsimp only
    rw [fderivWithin_of_isOpen hs hq.1]

theorem regAt (hf : RegularOn f S) {x : X} (hs : S ∈ 𝓝 x) : RegularAt f x :=
  ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.mpr hs, hf.mono interior_subset⟩

theorem onSet (h : RegularOn f univ) {S} : RegularOn f S := h.mono (subset_univ _)

theorem atPoint (h : RegularOn f univ) {x} : RegularAt f x := h.regAt univ_mem

theorem cd (hf : RegularOn f S) (hS : UniqueDiffOn 𝓡 S) (v : X) :
    RegularOn (dirDerivWithin S v f) S :=
  (hf.tangent hS).comp (id.prod (const v)) fun _ hx => ⟨hx, trivial⟩

theorem cds (hf : RegularOn f S) (hS : UniqueDiffOn 𝓡 S) (vs : List X) :
    RegularOn (cds S vs f) S := by
  induction vs with
  | nil => exact hf
  | cons v _ ih => exact ih.cd hS v

theorem cds_univ (hf : RegularOn f S) (hS : IsOpen S) (vs : List X) :
    RegularOn (AsymptoticField.cds univ vs f) S := by
  induction vs with
  | nil => exact hf
  | cons v _ ih =>
    refine (ih.cd hS.uniqueDiffOn v).congr fun x hx => ?_
    rw [AsymptoticField.cds, AsymptoticField.dirDerivWithin,
      AsymptoticField.dirDerivWithin, fderivWithin_univ, fderivWithin_of_isOpen hS hx]

end RegularOn

section
variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] [ModelVectorSpace Z Z₀]
variable {W : Type} {W₀ : ℕ → Type} [Model W W₀] [NormedAddCommGroup W] [NormedSpace 𝓡 W]

theorem RegularOn.bilinear {s : Set W} {f : W → X} {g : W → Y}
    (hf : RegularOn f s) (hg : RegularOn g s) (B : X →L[𝓡] Y →L[𝓡] Z) :
    RegularOn (fun t => B (f t) (g t)) s :=
  fun n => (RegularUpToOn.bilin B.isBoundedBilinearMap
    (NearlyInternalOn.id.fst.bilinear NearlyInternalOn.id.snd B)).after ((hf n).prod (hg n))

end

theorem regularOn_iff_cds [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
    [FiniteDimensional 𝓡 X] {f : X → Y} {S : Set X}
    (hS : UniqueDiffOn 𝓡 S) :
    RegularOn f S ↔ ∀ vs, NearlyInternalOn (cds S vs f) S ∧ DifferentiableOn 𝓡 (cds S vs f) S := by
  refine ⟨fun h vs => ⟨(h.cds hS vs).ni, (h.cds hS vs).diff⟩, fun h n => ?_⟩
  -- Recompose the tangent map from partial derivatives, since coordinates are NI.
  suffices ∀ vs, RegularUpToOn n (cds S vs f) S from this []
  induction n with
  | zero => exact fun vs => (h vs).1
  | succ n ih =>
    intro vs
    refine ⟨(h vs).1, _, fun x hx => ((h vs).2 x hx).hasFDerivWithinAt, ?_⟩
    let D := fderivWithin 𝓡 (cds S vs f) S
    exact resolve_moving (f := Prod.snd) (fun f => RegularUpToOn n f (S ×ˢ univ))
      (fun p => (D p.1).isLinear)
      (fun _ _ u v => u.add v)
      (fun x _ l _ => (RegularOn.id.snd.clm l n).smul (ih (x :: vs)).first)

/-! ### Local regularity -/

namespace RegularAt
variable {p : X}

theorem localize {f : X → Y} {g : X → Z} (hf : RegularAt f p)
    (h : ∀ S, IsOpen S → RegularOn f S → RegularOn g S) : RegularAt g p := by
  obtain ⟨U, ho, hp, hf⟩ := hf
  exact ⟨U, ho, hp, h U ho hf⟩

theorem congr {f g : X → Y} (hf : RegularAt f p) (h : g =ᶠ[𝓝 p] f) : RegularAt g p := by
  obtain ⟨U, ho, hp, hf⟩ := hf
  have hs : U ∩ {x | g x = f x} ∈ 𝓝 p := inter_mem (ho.mem_nhds hp) h
  exact ((hf.mono inter_subset_left).congr (fun _ hx => hx.2)).regAt hs

@[fun_prop] theorem const (c : Y) : RegularAt (fun _ => c) p :=
  (RegularOn.const c).atPoint

@[fun_prop] theorem id : RegularAt (fun x => x) p := RegularOn.id.atPoint

@[fun_prop] theorem prod {f : X → Y} {g : X → Z} (hf : RegularAt f p) (hg : RegularAt g p) :
    RegularAt (fun x => (f x, g x)) p := by
  obtain ⟨U, hu, hpu, hf⟩ := hf
  obtain ⟨V, hv, hpv, hg⟩ := hg
  exact ⟨U ∩ V, hu.inter hv, ⟨hpu, hpv⟩,
    (hf.mono inter_subset_left).prod (hg.mono inter_subset_right)⟩

theorem localize₂ {W : Type} {W₀ : ℕ → Type} [Model W W₀]
    [NormedAddCommGroup W] [NormedSpace 𝓡 W]
    {f : X → Y} {g : X → Z} {k : X → W} (hf : RegularAt f p) (hg : RegularAt g p)
    (h : ∀ S, IsOpen S → RegularOn f S → RegularOn g S → RegularOn k S) : RegularAt k p :=
  (hf.prod hg).localize fun S hs r => h S hs r.fst r.snd

@[fun_prop] theorem fst {f : X → Y × Z} (hf : RegularAt f p) :
    RegularAt (fun x => (f x).1) p := hf.localize fun _ _ h => h.fst

@[fun_prop] theorem snd {f : X → Y × Z} (hf : RegularAt f p) :
    RegularAt (fun x => (f x).2) p := hf.localize fun _ _ h => h.snd

@[fun_prop] theorem comp {g : Y → Z} {f : X → Y} (hg : RegularAt g (f p)) (hf : RegularAt f p) :
    RegularAt (fun x => g (f x)) p := by
  obtain ⟨U, hu, hpu, hf⟩ := hf
  obtain ⟨V, hv, hpv, hg⟩ := hg
  exact ⟨U ∩ f ⁻¹' V, hf.continuousOn.isOpen_inter_preimage hu hv, ⟨hpu, hpv⟩,
    hg.comp (hf.mono inter_subset_left) fun _ hx => hx.2⟩

section

variable {ι : Type} {A : ι → Type} {A₀ : ι → ℕ → Type} [∀ j, Model (A j) (A₀ j)]
variable [Fintype ι] [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝓡 (A j)]

@[fun_prop] theorem pi {f : X → ∀ j, A j} (hf : ∀ j, RegularAt (fun x => f x j) p) :
    RegularAt (fun x j => f x j) p := by
  choose U ho hp hf using hf
  exact ⟨⋂ j, U j, isOpen_iInter_of_finite ho, mem_iInter.mpr hp,
    .pi fun j => (hf j).mono (iInter_subset U j)⟩

theorem apply {f : X → ∀ j, A j} (hf : RegularAt f p) (j : ι) :
    RegularAt (fun x => f x j) p := hf.localize fun _ _ h => h.apply j

@[fun_prop] theorem eval (j : ι) {a : ∀ j, A j} : RegularAt (fun x => x j) a :=
  id.apply j

end

theorem vec3 {f g h : X → Y} (hf : RegularAt f p) (hg : RegularAt g p) (hh : RegularAt h p) :
    RegularAt (fun x => ![f x, g x, h x]) p :=
  pi (Combinatorics.Fin.cases_fin_three hf hg hh)

section
variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

section
variable {f g : X → Y}

@[fun_prop] theorem add (hf : RegularAt f p)
    (hg : RegularAt g p) : RegularAt (fun x => f x + g x) p :=
  hf.localize₂ hg fun _ _ => RegularOn.add

@[fun_prop] theorem neg (hf : RegularAt f p) : RegularAt (fun x => -f x) p :=
  hf.localize fun _ _ h => h.neg

@[fun_prop] theorem sub (hf : RegularAt f p)
    (hg : RegularAt g p) : RegularAt (fun x => f x - g x) p :=
  hf.localize₂ hg fun _ _ => RegularOn.sub

@[fun_prop] theorem smul {a : X → 𝓡} (ha : RegularAt a p) (hf : RegularAt f p) :
    RegularAt (fun x => a x • f x) p :=
  ha.localize₂ hf fun _ _ => RegularOn.smul

@[fun_prop] theorem sum {ι : Type} {F : ι → X → Y} {s : Finset ι}
    (h : ∀ i ∈ s, RegularAt (F i) p) : RegularAt (fun x => ∑ i ∈ s, F i x) p := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ (RegularAt · p) (fun _ _ => add) (const _) h

theorem linear [FiniteDimensional 𝓡 Y] (hf : RegularAt f p) (L : Y →ₗ[𝓡] Z) :
    RegularAt (fun x => L (f x)) p := hf.localize fun _ _ h => h.linear L

theorem clm [FiniteDimensional 𝓡 Y] (hf : RegularAt f p) (L : Y →L[𝓡] Z) :
    RegularAt (fun x => L (f x)) p := hf.linear L.toLinearMap

end

section
variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}

@[fun_prop] theorem mul (hf : RegularAt f p)
    (hg : RegularAt g p) : RegularAt (fun x => f x * g x) p :=
  hf.localize₂ hg fun _ _ => RegularOn.mul

@[fun_prop] theorem inv (hf : RegularAt f p) (hn : f p ≠ 0) :
    RegularAt (fun x => (f x)⁻¹) p := by
  have hi : RegularOn (fun x : Col 𝕜 => x⁻¹) {0}ᶜ := RegularOn.id.inv fun _ h => h
  exact (hi.regAt (isOpen_compl_singleton.mem_nhds hn)).comp hf

@[fun_prop] theorem div (hf : RegularAt f p) (hg : RegularAt g p) (hn : g p ≠ 0) :
    RegularAt (fun x => f x / g x) p := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem div_const (hf : RegularAt f p) (c : Col 𝕜) : RegularAt (fun x => f x / c) p :=
  hf.localize fun _ _ h => h.div_const _

@[fun_prop] theorem pow (hf : RegularAt f p) (n : ℕ) : RegularAt (fun x => f x ^ n) p :=
  hf.localize fun _ _ h => h.pow n

end

@[fun_prop] theorem star {f : X → 𝓒} (hf : RegularAt f p) :
    RegularAt (fun x => star (f x)) p := hf.localize fun _ _ h => h.star

@[fun_prop] theorem ofReal {f : X → 𝓡} (hf : RegularAt f p) :
    RegularAt (fun x => (f x : 𝓒)) p := hf.localize fun _ _ h => h.ofReal

theorem cre {f : X → 𝓒} (hf : RegularAt f p) : RegularAt (fun x => cre (f x)) p :=
  hf.clm _

theorem cim {f : X → 𝓒} (hf : RegularAt f p) : RegularAt (fun x => cim (f x)) p :=
  hf.clm _

attribute [fun_prop] linear clm

end

theorem diff {f : X → Y} (hf : RegularAt f p) : DifferentiableAt 𝓡 f p := by
  obtain ⟨U, ho, hp, hf⟩ := hf
  exact (hf.diff p hp).differentiableAt (ho.mem_nhds hp)

theorem continuousAt {f : X → Y} (hf : RegularAt f p) : ContinuousAt f p :=
  hf.diff.continuousAt

theorem eventually {f : X → Y} (hf : RegularAt f p) : ∀ᶠ x in 𝓝 p, RegularAt f x := by
  obtain ⟨U, ho, hp, hf⟩ := hf
  exact (ho.eventually_mem hp).mono fun _ hx => ⟨U, ho, hx, hf⟩

theorem cd {f : X → Y} (hf : RegularAt f p) (v : X) : RegularAt (dirDerivWithin univ v f) p :=
  hf.localize fun _ ho h => h.cds_univ ho [v]

theorem cds {f : X → Y} (hf : RegularAt f p) (vs : List X) : RegularAt (cds univ vs f) p :=
  hf.localize fun _ ho h => h.cds_univ ho vs

end RegularAt

/-! ### Products -/

section

variable {f : X × Y → Z}

namespace RegularOn
variable {S : Set X} {T : Set Y}

theorem holdLeft (hf : RegularOn f (S ×ˢ T)) {x} (hx : x ∈ S) : RegularOn (fun y => f (x, y)) T :=
  hf.comp ((const x).prod id) (fun _ hy => ⟨hx, hy⟩)

theorem holdRight (hf : RegularOn f (S ×ˢ T)) {y} (hy : y ∈ T) : RegularOn (fun x => f (x, y)) S :=
  hf.comp (id.prod (const y)) (fun _ hx => ⟨hx, hy⟩)

theorem swapPair (hf : RegularOn f (S ×ˢ T)) : RegularOn (fun p => f (p.2, p.1)) (T ×ˢ S) :=
  hf.comp (id.snd.prod id.fst) (fun _ h => ⟨h.2, h.1⟩)

theorem liftLeft {g : X → Z} (hg : RegularOn g S) : RegularOn (fun p => g p.1) (S ×ˢ T) :=
  hg.comp id.fst (fun _ h => h.1)

theorem liftRight {g : Y → Z} (hg : RegularOn g T) : RegularOn (fun p => g p.2) (S ×ˢ T) :=
  hg.comp id.snd (fun _ h => h.2)

variable {W : Type} {W₀ : ℕ → Type} [Model W W₀] {U : Set W}
variable [NormedAddCommGroup W] [NormedSpace 𝓡 W]

theorem compLeft (hf : RegularOn f (S ×ˢ T)) {g : W → X} (hg : RegularOn g U) (hm : MapsTo g U S) :
    RegularOn (fun p => f (g p.1, p.2)) (U ×ˢ T) :=
  hf.comp (hg.liftLeft.prod id.snd) (fun _ h => ⟨hm h.1, h.2⟩)

theorem compRight (hf : RegularOn f (S ×ˢ T)) {g : W → Y} (hg : RegularOn g U) (hm : MapsTo g U T) :
    RegularOn (fun p => f (p.1, g p.2)) (S ×ˢ U) :=
  (hf.swapPair.compLeft hg hm).swapPair

end RegularOn

namespace RegularAt
variable {x : X} {y : Y}

theorem holdLeft (hf : RegularAt f (x, y)) : RegularAt (fun z => f (x, z)) y :=
  hf.comp (f := fun z => (x, z)) ((const x).prod id)

theorem holdRight (hf : RegularAt f (x, y)) : RegularAt (fun z => f (z, y)) x :=
  hf.comp (f := fun z => (z, y)) (id.prod (const y))

theorem swapPair (hf : RegularAt f (x, y)) : RegularAt (fun p => f (p.2, p.1)) (y, x) :=
  hf.comp (f := fun (p : Y × X) => (p.2, p.1)) (id.snd.prod id.fst)

theorem liftLeft {g : X → Z} (hg : RegularAt g x) : RegularAt (fun p => g p.1) (x, y) :=
  hg.comp (f := Prod.fst) id.fst

theorem liftRight {g : Y → Z} (hg : RegularAt g y) : RegularAt (fun p => g p.2) (x, y) :=
  hg.comp (f := Prod.snd) id.snd

end RegularAt

end

/-! ### Applications -/

section
variable [ModelVectorSpace X X₀]

/-- Regularity of one-parameter solutions to a regular ODE. -/
theorem NearlyInternalOn.regularOn_ode {y : 𝓡 → X} {v : 𝓡 × X → X} {I : Set 𝓡}
    (hy : NearlyInternalOn y I) (hv : RegularOn v (I ×ˢ univ))
    (hd : ∀ t ∈ I, HasDerivWithinAt y (v (t, y t)) I t) :
    RegularOn y I := by
  intro n
  induction n with
  | zero => exact hy
  | succ n ih =>
    have w := (hv n).comp (RegularUpToOn.id.prod ih) (fun _ ht => ⟨ht, trivial⟩)
    exact ⟨hy, _, fun t ht => (hd t ht).hasFDerivWithinAt,
      RegularUpToOn.snd.smul w.first⟩

end

def cOfRealCLM : 𝓡 →L[𝓡] 𝓒 :=
  (Algebra.linearMap 𝓡 𝓒).toContinuousLinearMap

theorem cOfRealCLM_apply (x : 𝓡) : cOfRealCLM x = (x : 𝓒) := rfl

theorem cOfReal_hasDerivAt {f : 𝓡 → 𝓡} {f' t : 𝓡} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s : 𝓒)) (f' : 𝓒) t :=
  cOfRealCLM.hasFDerivAt.comp_hasDerivAt t h

/-! ### Waves -/

private theorem wave_error (x h : 𝓡) (hh : ‖h‖ < 1) :
    ‖wave (x + h) - wave x - h • (cI * wave x)‖ ≤ ‖h‖ ^ 2 := by
  obtain ⟨u, hu⟩ := exists_represents x
  obtain ⟨v, hv⟩ := exists_represents h
  rw [← norm_pow]
  apply (((hu.add hv).wave.sub hu.wave).sub
    (hv.smul (represents_cI.mul hu.wave))).norm_le_norm_of_ev (hv.pow 2)
  apply (hv.eventually_lt (r := 0) (by simpa only [Real.exp_zero] using hh)).mono
  intro i hi
  simpa [Complex.real_smul, mul_assoc, add_mul] using
    Complex.exp_bound_sq (u i * Complex.I) (v i * Complex.I) (by simpa using hi.le)

theorem hasDerivAt_wave (x : 𝓡) : HasDerivAt wave (cI * wave x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [Metric.ball_mem_nhds 0 (lt_min zero_lt_one he)] with h hh
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hh
  exact (wave_error _ _ hh.1).trans (by rw [sq]; gcongr; exact hh.2.le)

theorem regular_wave : Regular wave :=
  NearlyInternalOn.id.wave.regularOn_ode ((RegularOn.const cI).mul RegularOn.id.snd)
    (fun x _ => (hasDerivAt_wave x).hasDerivWithinAt)

@[fun_prop] theorem RegularOn.wave {S : Set X} {f : X → 𝓡} (hf : RegularOn f S) :
    RegularOn (fun x => wave (f x)) S := regular_wave.after hf

@[fun_prop] theorem RegularAt.wave {p : X} {f : X → 𝓡} (hf : RegularAt f p) :
    RegularAt (fun x => wave (f x)) p := regular_wave.atPoint.comp hf

end AsymptoticField

end

end OAI.Analysis
