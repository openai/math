module
public import OAI.NumberTheory.BSD.AG.Coh.Clean
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.BSD.AG.Coh.CoreSolution
import OAI.NumberTheory.BSD.AG.Coh.Field
import OAI.NumberTheory.BSD.AG.Space.QCS
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Cohomology and base change

Assume that X is QCS and satisfies the positive coresolution hypothesis
`CBC A X` (every vector bundle embeds as a subbundle of a clean bundle).
We run the abstract argument of `CoreSolution` using the LES:

* vanishing in a degree on geometric fibers implies vanishing after
  every base change;
* vanishing in adjacent degrees on geometric fibers implies cohomology is
  finite projective and commutes with base change;
* finiteness and locally constant Euler characteristic at fields.

In particular:

* `CBC.stableSections`: if H¹ vanishes on geometric fibers, H⁰ is finite
  projective and commutes with base change;
* `CBC.clean`: acyclic on geometric fibers implies clean.

No Noetherian hypothesis is required.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG

open CoreSolution

variable {A B : Type} [CommRing A] [CommRing B]
  {X Y : Space} [Over A X] [Over B Y] {σ : A →+* B} {f : AG.Hom Y X}
  {E F G : VB X} {L : Line X} {n : ℕ}

namespace CBC

section Resolution

variable (A X)

private structure Test {B : Type} [CommRing B] (σ : A →+* B) where
  Y : Space
  [over : Over B Y]
  f : Hom Y X
  cart : f.CartOver σ

attribute [local instance] Test.over

private abbrev setup : Setup A where
  Test := Test A X
  root := { Y := X, f := Hom.id X, cart := Hom.CartOver.identity A X }

variable {X}

@[implicit_reducible] private def H (E : VB X) (n : ℕ) : CoreSolution.Family (setup A X) where
  obj t := (E.pull t.f).H n
  ext t := E.HpullBase t.cart.overMap n

@[implicit_reducible] private def action (u : E ⟶ᵥ F) (n : ℕ) :
    Arrow (H A E n) (H A F n) where
  app t := (u.pull t.f).Hbase _ n
  comm t x := u.Hpull_H t.f x

variable {u : E ⟶ᵥ F} {v : F ⟶ᵥ G}

@[implicit_reducible] private def boundary (s : VB.SES u v) (n : ℕ) :
    Arrow (H A G n) (H A E (n+1)) where
  app t := (s.pull t.f).δbase _ n
  comm t x := s.Hpull_δ t.f x

variable {A}

private theorem stable (h : F.Clean A) (n : ℕ) : Stable (H A F n) where
  bc t := h.bc_H t.cart n
  finite := h.finite_H n
  proj := h.projective_H n

private def shift (s : VB.SES u v) (h : F.Clean A) :
    Shift (H A E) (H A G) where
  step := {
    P := H A F 0
    stable := stable h 0
    i := action A u 0
    p := action A v 0
    q := boundary A s 0
    inj t := (s.pull t.f).injective_H
    exact₁ t := (s.pull t.f).exact₂ 0
    exact₂ t := (s.pull t.f).exact₃ 0
    surj t := Exact.surjective ((s.pull t.f).exact₁ 0) (h.acyclic_pull t.cart 0)
  }
  shift n := {
    toArrow := boundary A s (n+1)
    bij t := (s.pull t.f).shift (h.acyclic_pull t.cart) n
  }

private theorem exists_resolution (hc : CBC A X) (E : VB X) :
    Nonempty (Resolution (H A E)) := by
  choose F G u v s h using hc
  exact ⟨Shift.resolution (H A) G (fun V ↦ shift (s V) (h V)) E⟩

private def resolution (hc : CBC A X) (E : VB X) : Resolution (H A E) :=
  (exists_resolution hc E).some

end Resolution
end CBC

variable [QCS X]

public theorem VB.FiberZero.field (h : E.FiberZero A n)
    {K : Type} [Field K] [Over K Y] {σ : A →+* K} (c : f.CartOver σ) :
    Subsingleton ((E.pull f).H n) := by
  have : QCS Y := c.qcs
  have d := Space.baseChange.cartOver (algebraMap K (AlgebraicClosure K)) Y
  exact ((E.pull f).van_pull_field d n).mp (h (c.comp d) :)

namespace CBC

private abbrev test (c : f.CartOver σ) : (setup A X).Test σ :=
  { Y := Y, f := f, cart := c }

private theorem fiber (h : E.FiberZero A n) : FiberZero (H A E n) := by
  intro I hI
  let := Ideal.Quotient.field I
  have c := Space.baseChange.cartOver (algebraMap A (A ⧸ I)) X
  exact ⟨test c,h.field c⟩

section
variable (hc : CBC A X)
include hc

public theorem van_pull (h : E.FiberZero A n) (c : f.CartOver σ) :
    Subsingleton ((E.pull f).H n) :=
  (hc.resolution E).van (fiber h) (test c)

public theorem van (h : E.FiberZero A n) : Subsingleton (E.H n) :=
  (hc.van_pull h (Hom.CartOver.identity A X) :)

public theorem bc (h : E.FiberZero A (n+1)) (c : f.CartOver σ) :
    BC (E.HpullBase c.overMap n) :=
  (hc.resolution E).bc (fiber h) (test c)

public theorem finite (h : E.FiberZero A (n+1)) : Module.Finite A (E.H n) :=
  (hc.resolution E).finite (fiber h)

public theorem proj_zero (h : E.FiberZero A 1) : Module.Projective A (E.H 0) :=
  (hc.resolution E).proj_zero (fiber h)

public theorem proj_succ (h : E.FiberZero A n) (h' : E.FiberZero A (n+2)) :
    Module.Projective A (E.H (n+1)) :=
  (hc.resolution E).proj_succ (fiber h) (fiber h')

public theorem stableSections (h : E.FiberZero A 1) : E.StableSections A where
  finite := have := hc.finite h; .equiv (E.Hzero.restrictScalars A)
  proj := have := hc.proj_zero h; .of_equiv (E.Hzero.restrictScalars A)
  bc c := (E.bc_H_zero_iff _).mp (hc.bc h c)

public theorem clean (h : ∀ i, E.FiberZero A (i+1)) : E.Clean A where
  toStableSections := hc.stableSections (h 0)
  acyclic_pull c i := hc.van_pull (h i) c

public theorem clean_of_exists (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (σ : A →+* K),
      ∃ (Y : Space) (_ : Over K Y) (f : Hom Y X), f.CartOver σ ∧ (E.pull f).Acyclic) :
    E.Clean A :=
  hc.clean (fun i ↦ VB.FiberZero.of_exists fun K _ _ τ ↦
    let ⟨_,_,_,c,v⟩ := h K τ; ⟨_,_,_,c,v i⟩)

public theorem stableSections_line (h : L.FiberZero A 1) : L.StableSections A :=
  hc.stableSections h

public theorem clean_line (h : ∀ i, L.FiberZero A (i+1)) : L.Clean A :=
  hc.clean h

public theorem clean_line_of_exists (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (σ : A →+* K),
      ∃ (Y : Space) (_ : Over K Y) (f : Hom Y X), f.CartOver σ ∧ (L.pull f).Acyclic) :
    L.Clean A :=
  hc.clean_of_exists h

end

end CBC

public theorem VB.van_pull_cover (E : VB X) {d} (cover : QCS.CoverNum X d) (hn : d ≤ n)
    (c : f.CartOver σ) : Subsingleton ((E.pull f).H n) :=
  have : QCS Y := c.qcs
  (E.pull f).van_cover (cover.pre (c.isAff (AG.Hom.isAff_of_affine _))) hn

variable (A) in
public theorem VB.fiberZero_cover (E : VB X) {d} (cover : QCS.CoverNum X d) (hn : d ≤ n) :
    E.FiberZero A n :=
  fun c ↦ E.van_pull_cover cover hn c

namespace CBC

variable {K : Type} [Field K]

public theorem finiteCoh_pull (hc : CBC A X) [Over K Y] {τ : A →+* K}
    (E : VB X) (c : f.CartOver τ) : (E.pull f).FiniteCoh K where
  finite n := (hc.resolution E).finite_field (test c) n
  bounded := by
    obtain ⟨d,cover⟩ := QCS.exists_coverNum X
    exact ⟨d,fun _ hn ↦ E.van_pull_cover cover hn.le c⟩

public theorem finiteCoh_pull_line (hc : CBC A X) [Over K Y] {τ : A →+* K}
    (L : Line X) (c : f.CartOver τ) : (L.pull f).FiniteCoh K :=
  hc.finiteCoh_pull L.vb c

section
variable [Over K X] (hc : CBC K X)
include hc

public theorem finiteCoh (E : VB X) : E.FiniteCoh K :=
  (hc.finiteCoh_pull E (Hom.CartOver.identity K X) :)

public theorem finiteCoh_line (L : Line X) : L.FiniteCoh K :=
  hc.finiteCoh L.vb

public theorem finite_Γ (E : VB X) : Module.Finite K E.Γ :=
  (hc.finiteCoh E).finite_Γ

public theorem finite_Γ_line (L : Line X) : Module.Finite K L.Γ :=
  (hc.finiteCoh_line L).finite_Γ

public theorem stable_field (E : VB X) : E.StableSections K :=
  VB.stableSections_field (hc.finite_Γ E)

public theorem stable_field_line (L : Line X) : L.StableSections K :=
  hc.stable_field L.vb

public theorem clean_field (h : E.Acyclic) : E.Clean K :=
  h.clean_field (hc.finite_Γ E)

public theorem clean_field_line (h : L.Acyclic) : L.Clean K :=
  h.clean_field (hc.finite_Γ_line L)

end

/-- Euler characteristic at fields is given by a locally constant
function on Spec A. -/
public theorem euler (hc : CBC A X) (E : VB X) :
    ∃ g : PrimeSpectrum A → ℤ, IsLocallyConstant g ∧
      ∀ {K : Type} [Field K] {τ : A →+* K} {Y : Space} [Over K Y] {f : Hom Y X},
        f.CartOver τ → ∀ p : PrimeSpectrum K, g (p.comap τ) = (E.pull f).euler K := by
  obtain ⟨d,cover⟩ := QCS.exists_coverNum X
  obtain ⟨g,h,e⟩ := (hc.resolution E).euler (d+1)
    (fiber (E.fiberZero_cover A cover (Nat.le_succ d)))
  refine ⟨g,h,?_⟩
  intro K _ τ Y _ f c p
  exact (e (test c) p).trans
    (Sh.euler_eq_sum (M := (E.pull f).sh) K d (fun _ hn ↦ E.van_pull_cover cover hn.le c)).symm

public theorem euler_line (hc : CBC A X) (L : Line X) :
    ∃ g : PrimeSpectrum A → ℤ, IsLocallyConstant g ∧
      ∀ {K : Type} [Field K] {τ : A →+* K} {Y : Space} [Over K Y] {f : Hom Y X},
        f.CartOver τ → ∀ p : PrimeSpectrum K, g (p.comap τ) = (L.pull f).euler K :=
  hc.euler L.vb

end CBC
end OAI.NumberTheory.BSD.AG
