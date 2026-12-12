import OAI.Geometry.ExoticSphere.JetRealization.PositiveModel
import OAI.Geometry.ExoticSphere.JetRealization.ResolutionMatrices

/-!
The obstruction to commuting with the differential is tested on generators. Induction on weight
extends compatibility to products and diagram maps.
-/

/-! The resolution step, on a given Ω (`EquivariantCoordinates` O). -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1600
set_option genInjectivity false

namespace JetRealization.Resolution
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.CurrentAlgebra
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG

section Pointwise

/-! Pointwise obstruction calculus. -/

variable {A B C D : Cochain}

def InjectiveDiffAt (A : Cochain) (i : Degree) :=
  ∀ x ∈ A.G i, ∀ y ∈ A.G i, A.d x = A.d y → x = y

structure GradedMap (A B : Cochain) where
  map : A →ₗ[ℂ] B
  graded : RepresentationTheory.Graded.PreservesDegree A.cx.toGrading B.cx.toGrading map

namespace GradedMap
variable (F : GradedMap A B)

def chainLocus : Submodule ℂ A :=
  LinearMap.eqLocus (F.map ∘ₗ A.d) (B.d ∘ₗ F.map)

lemma mem_chainLocus {z : A} : z ∈ F.chainLocus ↔ F.map (A.d z) = B.d (F.map z) :=
  .rfl

def ExactImage (z : A) :=
  F.map (A.d z) ∈ LinearMap.range B.d

lemma exactImage_of_mem {z} (h : z ∈ F.chainLocus) : F.ExactImage z :=
  ⟨F.map z, (F.mem_chainLocus.mp h).symm⟩

variable (G : GradedMap C D) (p : Hom A C) (q : Hom B D)

def naturalityLocus : Submodule ℂ A :=
  LinearMap.eqLocus (G.map ∘ₗ p.map) (q.map ∘ₗ F.map)

lemma mem_naturalityLocus {z} : z ∈ F.naturalityLocus G p q ↔ G.map (p.map z) = q.map (F.map z) :=
  .rfl

lemma exactImage_map {z} (h : A.d z ∈ F.naturalityLocus G p q) (hz : z ∈ F.chainLocus) :
    G.ExactImage (p.map z) := by
  refine ⟨q.map (F.map z), ?_⟩
  rw [← p.comm, (F.mem_naturalityLocus ..).mp h, F.mem_chainLocus.mp hz, q.comm]

lemma exactImage_of_map (hq : q.QuasiIso)
    {z} (h : A.d z ∈ F.naturalityLocus G p q) (hc : A.d z ∈ F.chainLocus) (hz : p.map z ∈
        G.chainLocus) :
    F.ExactImage z := by
  have hcl : B.d (F.map (A.d z)) = 0 := by rw [← F.mem_chainLocus.mp hc,A.dd,map_zero]
  have exact_q : q.map (F.map (A.d z)) ∈ LinearMap.range D.d := by
    rw [← (F.mem_naturalityLocus ..).mp h, p.comm]
    exact G.exactImage_of_mem hz
  apply (B.cl_eq0 hcl).mp
  apply ((quasi_iff_total q).mp hq).1
  rw [mapH_cl]
  exact ((D.cl_eq0 _).mpr exact_q).trans (map_zero (mapH q).map).symm

lemma naturality_of_injectiveDiff {i} (hs : InjectiveDiffAt D i)
    {z} (h : A.d z ∈ F.naturalityLocus G p q) (hz : z ∈ F.chainLocus)
    (hc : p.map z ∈ G.chainLocus) (hg : z ∈ A.G i) :
    z ∈ F.naturalityLocus G p q := by
  rw [F.mem_naturalityLocus]
  refine hs _ (G.graded (p.preservesDegree hg)) _ (q.preservesDegree (F.graded hg)) ?_
  rw [← G.mem_chainLocus.mp hc, ← p.comm, (F.mem_naturalityLocus ..).mp h, F.mem_chainLocus.mp hz,
      q.comm]

lemma parity (x) : F.map (A.parity x) = B.parity (F.map x) := by
  rw [RepresentationTheory.Graded.parity_eq, RepresentationTheory.Graded.parity_eq]
  exact F.graded.scale ..

def tensor :
    GradedMap (CategoryTheory.BigradedDG.tensor A C) (CategoryTheory.BigradedDG.tensor B D) where
  map := TensorProduct.map F.map G.map
  graded := by
    intro i z hz
    refine Tensor.on_degree A C
      (fun v => TensorProduct.map F.map G.map v ∈ (CategoryTheory.BigradedDG.tensor B D).G i)
      (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_ hz
    · rintro _ _ rfl x hx y hy
      exact (product B D).deg (F.graded hx) (G.graded hy)
    · intro v w h k
      rw [map_add]
      exact Submodule.add_mem _ h k

lemma tensor_apply (x y) :
    (F.tensor G).map ((product A C).e x y) =
      (product B D).e (F.map x) (G.map y) := rfl

lemma pair_mem_chainLocus {X Y : Cochain} (K : GradedMap X Y) (p : Pairing A C X)
    (q : Pairing B D Y)
    (mul : ∀ x y, K.map (p.e x y) = q.e (F.map x) (G.map y))
    {x y} (hx : x ∈ F.chainLocus) (hy : y ∈ G.chainLocus) :
    p.e x y ∈ K.chainLocus := by
  rw [mem_chainLocus, p.deriv, map_add, mul, mul, mul, q.deriv, F.mem_chainLocus.mp hx,
    G.mem_chainLocus.mp hy, F.parity]

lemma tensor_mem_chainLocus {x y} (hx : x ∈ F.chainLocus) (hy : y ∈ G.chainLocus) :
    (product A C).e x y ∈ (F.tensor G).chainLocus :=
  F.pair_mem_chainLocus G _ _ _ (F.tensor_apply G) hx hy

end GradedMap

def SupportedDegree (i : Degree) := ∃ a b, i = bidegree a b ∧ a ≤ b ∧ (a = 0 → b = 0)

lemma GradedMap.letterDegree_le_chainLocus {n : ℕ}
    (F : GradedMap A B) (G : GradedMap C D)
    (hA : RepresentationTheory.Graded.SupportedIn A.cx.toGrading SupportedDegree)
      (hC : RepresentationTheory.Graded.SupportedIn C.cx.toGrading SupportedDegree)
    (hF₀ : A.G 0 ≤ F.chainLocus) (hG₀ : C.G 0 ≤ G.chainLocus)
    (hF : A.G (bidegree 1 n) ≤ F.chainLocus) (hG : C.G (bidegree 1 n) ≤ G.chainLocus) :
    (CategoryTheory.BigradedDG.tensor A C).G (bidegree 1 n) ≤ (F.tensor G).chainLocus := by
  intro z hz
  refine Tensor.on_degree A C (· ∈ (F.tensor G).chainLocus)
    (Submodule.zero_mem _) ?_ (fun _ _ => Submodule.add_mem _) hz
  intro i j e x hx y hy
  by_cases nx : x = 0
  · simp [nx]
  by_cases ny : y = 0
  · simp [ny]
  obtain ⟨a, b, rfl, hab, hb⟩ := hA hx nx
  obtain ⟨c, d, rfl, hcd, hd⟩ := hC hy ny
  rw [bidegree_add, bidegree_inj] at e
  have w : a = 0 ∧ b = 0 ∧ c = 1 ∧ d = n ∨ a = 1 ∧ b = n ∧ c = 0 ∧ d = 0 := by omega
  rcases w with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact F.tensor_mem_chainLocus G (hF₀ hx) (hG hy)
  · exact F.tensor_mem_chainLocus G (hF hx) (hG₀ hy)

/-! ## Graded multiplicative maps -/

variable {I K : Type} {U V : Morita.IndexedCategory I} {W X : Morita.IndexedCategory K}

structure GradedFunctor (U V : Morita.IndexedCategory I) where
  app : ∀ s t, GradedMap (U.homComplex s t) (V.homComplex s t)
  mul : ∀ s t u x y,
    (app s u).map ((U.compPair s t u).e x y) =
      (V.compPair s t u).e ((app t u).map x) ((app s t).map y)
  one : ∀ s, (app s s).map (U.id s) = V.id s

structure ChainFunctor (U : Morita.IndexedCategory I) (W : Morita.IndexedCategory K)
    (f : I → K) where
  app : ∀ s t, Hom (U.homComplex s t) (W.homComplex (f s) (f t))
  mul : ∀ s t u x y,
    (app s u).map ((U.compPair s t u).e x y) =
      (W.compPair _ (f t) _).e ((app t u).map x) ((app s t).map y)

namespace GradedFunctor
variable (F : GradedFunctor U V) (G : GradedFunctor W X)

lemma chainLocus_mul {s t u : I} {x y} (hx : x ∈ (F.app t u).chainLocus)
    (hy : y ∈ (F.app s t).chainLocus) :
    (U.compPair s t u).e x y ∈ (F.app s u).chainLocus :=
  GradedMap.pair_mem_chainLocus _ _ _ _ _ (F.mul s t u) hx hy

variable {f : I → K} (p : ChainFunctor U W f) (q : ChainFunctor V X f)

abbrev naturalityLocus (s t : I) :=
  (F.app s t).naturalityLocus (G.app (f s) (f t)) (p.app s t) (q.app s t)

lemma naturalityLocus_mul {s t u} {x y} (hx : x ∈ F.naturalityLocus G p q t u)
    (hy : y ∈ F.naturalityLocus G p q s t) :
    (U.compPair s t u).e x y ∈ F.naturalityLocus G p q s u := by
  rw [naturalityLocus, GradedMap.mem_naturalityLocus] at hx hy ⊢
  rw [p.mul, G.mul, hx, hy, F.mul, q.mul]

private lemma tensor_comp_rule (r s t : I × K) {i j : Degree}
    {u : W.homComplex s.2 t.2} {v : U.homComplex r.1 s.1}
    (hu : u ∈ (W.homComplex s.2 t.2).G i) (hv : v ∈ (U.homComplex r.1 s.1).G j)
    (x : U.homComplex s.1 t.1) (y : W.homComplex r.2 s.2) :
    ((U.tensor W).compPair r s t).e
      ((product _ _).e x u) ((product _ _).e v y) =
      koszulSign i j • (product (U.homComplex _ _) (W.homComplex _ _)).e
        ((U.compPair _ _ _).e x v) ((W.compPair _ _ _).e u y) :=
  CategoryTheory.DGCat.DGCategory.comp_prod (A := U.toCategory) (B := W.toCategory) r s t hu hv x y

def tensor : GradedFunctor (U.tensor W) (V.tensor X) where
  app s t := (F.app s.1 t.1).tensor (G.app s.2 t.2)
  mul s t r x y := by
    change CategoryTheory.BigradedDG.tensor (U.homComplex _ _) (W.homComplex _ _) at x
    change CategoryTheory.BigradedDG.tensor (U.homComplex _ _) (W.homComplex _ _) at y
    induction x using Tensor.ind with
    | ha x z h k => simp [h,k]
    | hp x x' i i' hx hx' =>
      induction y using Tensor.ind with
      | ha y z h k => simp [h,k]
      | hp y y' j j' hy hy' =>

        erw [tensor_comp_rule _ _ _ hx' hy, map_smul,
          (F.app s.1 r.1).tensor_apply (G.app s.2 r.2),
          (F.app t.1 r.1).tensor_apply (G.app t.2 r.2),
          (F.app s.1 t.1).tensor_apply (G.app s.2 t.2),
          tensor_comp_rule s t r ((G.app _ _).graded hx') ((F.app _ _).graded hy),
          F.mul, G.mul]
  one s := by
    change ((F.app s.1 s.1).tensor (G.app s.2 s.2)).map
      ((product _ _).e (U.id s.1) (W.id s.2)) = _
    rw [GradedMap.tensor_apply, F.one, G.one]
    rfl

end GradedFunctor

/-! ## Sharp in letter degree -/

attribute [local irreducible] Cochain.coh

def AcyclicAt (A : Cochain) (i : Degree) :=
  ∀ u : Morita.Cohomology A, Morita.Homogeneous i u → u = 0

lemma AcyclicAt.of_quasiIso {i} (h : AcyclicAt A i) (f : Hom A B) (hf : f.QuasiIso) :
    AcyclicAt B i := by
  let g := Morita.CohomologyMap.ofMap f
  have bij : Function.Bijective g := (quasi_iff_total f).mp hf
  intro y hy
  obtain ⟨x, rfl⟩ := bij.2 y
  rw [h x (g.reflects_degree bij.1 hy), map_zero]

lemma AcyclicAt.injectiveDiffAt {n : ℕ} (hn : 1 < n)
    (h : AcyclicAt A (bidegree 1 n))
    (pos : RepresentationTheory.Graded.SupportedIn A.cx.toGrading
        Truncation.SupportCone.evenDiagonalCone.contains) :
    InjectiveDiffAt A (bidegree 1 n) := by
  intro x hx y hy e
  have hm : x-y ∈ A.G (bidegree 1 n) := Submodule.sub_mem _ hx hy
  have dz : A.d (x-y) = 0 := by rw [map_sub,e,sub_self]
  obtain ⟨z, hz⟩ := (A.cl_eq0 dz).mp (h _ (A.cl_G dz hm))

  have vanish : A.cx.proj (bidegree 0 n) z = 0 := by
    by_contra hne
    have hq := (pos (A.cx.mem_component.mpr (A.cx.proj_idempotent _ _)) hne).2.2.2
    rw [bidegree_Q, δ_bidegree] at hq
    omega
  apply sub_eq_zero.mp
  rw [← A.cx.mem_component.mp hm, ← hz,
    ← bidegree_step 0 n, ← A.proj_d, vanish, map_zero]

end Pointwise

open Holonomy

attribute [local irreducible] Cochain.coh
attribute [local instance] DGCat.relativeDK

local notation "J" => ReflectionContexts diskReflections
local notation "Pal" => diskMatrixLabels (J)
variable {P : DiskOperations (J)} {p : PositiveModel P}
  {O : CoordinateRing FreeGroupOnNonzeroMatrices} {g : EquivariantCoordinates O}
    {x y a b : J} {f : x ⟶ y} {l : x ⟶ a} {r : x ⟶ b}
    {s t u : Label x}

section Warmth

abbrev targetCategory (p : PositiveModel P) (x : J) : Morita.IndexedCategory (Label x) :=
  Morita.IndexedCategory.ofCategory (p.relabeled.obj x)

abbrev ComparisonFamily (p : PositiveModel P) (g : EquivariantCoordinates O) :=
  ∀ x : J, GradedFunctor (matrixCategory g x) (targetCategory p x)

variable (g) (T : RepresentationTheory.Graded.DilationCharacter (J)) (p)

def activeMap (hf : Active f) :
    ChainFunctor (matrixCategory g x) (matrixCategory g y) ((Pal).tag f) where
  app := liftActive g T hf
  mul _ _ _ := ((coefficientDiagram g T).map hf).map_comp

def targetActive (hf : Active f) :
    ChainFunctor (targetCategory p x) (targetCategory p y) ((Pal).tag f) where
  app := (p.relabeled.map hf).map
  mul _ _ _ := (p.relabeled.map hf).map_comp

abbrev splitLabels (_c : Cuts l r) (s : Label x) := ((Pal).tag l s, (Pal).tag r s)

def cut (c : Cuts l r) :
    ChainFunctor (matrixCategory g x) ((matrixCategory g a).tensor (matrixCategory g b))
      (splitLabels c) where
  app := ((coefficientDiagram g T).split c).map
  mul _ _ _ := ((coefficientDiagram g T).split c).map_comp

def targetSplit (c : Cuts l r) :
    ChainFunctor (targetCategory p x) ((targetCategory p a).tensor (targetCategory p b))
      (splitLabels c) where
  app := (p.relabeled.split c).map
  mul _ _ _ := (p.relabeled.split c).map_comp

variable {p g} (F : ComparisonFamily p g)

abbrev homMap (s t : Label x) := (F x).app s t

abbrev tensorHomMap (c : Cuts l r) (s t : Label x) :=
  ((F a).tensor (F b)).app (splitLabels c s) (splitLabels c t)

structure CompatibleAt (z : matrixComplex g x s t) : Prop where
  mem_chainLocus : z ∈ (homMap F s t).chainLocus
  active {y : J} {f : x ⟶ y} (hf : Active f) :
    z ∈ (F x).naturalityLocus (F y) (activeMap g T hf) (targetActive p hf) s t
  split {a b : J} {l : x ⟶ a} {r : x ⟶ b} (c : Cuts l r) :
    z ∈ (F x).naturalityLocus ((F a).tensor (F b)) (cut g T c) (targetSplit p c) s t

variable {T F}

lemma CompatibleAt.zero : CompatibleAt T F (0 : matrixComplex g x s t) :=
  ⟨Submodule.zero_mem _, fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩

lemma CompatibleAt.add {z w : matrixComplex g x s t} (hz : CompatibleAt T F z)
    (hw : CompatibleAt T F w) :
    CompatibleAt T F (z+w) :=
  ⟨Submodule.add_mem _ hz.mem_chainLocus hw.mem_chainLocus,
    fun _ => Submodule.add_mem _ (hz.active _) (hw.active _),
    fun _ => Submodule.add_mem _ (hz.split _) (hw.split _)⟩

lemma CompatibleAt.mul {z : matrixComplex g x t u} {w : matrixComplex g x s t}
    (hz : CompatibleAt T F z) (hw : CompatibleAt T F w) :
    CompatibleAt T F (((matrixCategory g x).compPair s t u).e z w) :=
  ⟨(F x).chainLocus_mul hz.mem_chainLocus hw.mem_chainLocus,
    fun _ => (F x).naturalityLocus_mul _ _ _ (hz.active _) (hw.active _),
    fun _ => (F x).naturalityLocus_mul _ _ _ (hz.split _) (hw.split _)⟩

structure ExtensionLaws (T : RepresentationTheory.Graded.DilationCharacter (J))
    (F : ComparisonFamily p g) :
    Prop where
  scalar (x : J) (s t : Label x) (u : (Pal).scalarHom s t) :
    (homMap F s t).map (scalarMatrix g s t u) = RepresentationTheory.Graded.chainMap ((p.scalarInclusion.app x).map s t) u
  base {x : J} {s t : Label x} {i : Degree} {z : matrixComplex g x s t} :
    z ∈ (matrixComplex g x s t).G i → (i = 0 ∨ i = bidegree 1 1) → CompatibleAt T F z
  chain_of_exactImage {n : ℕ} {x : J} {s t : Label x} {z} :
    1 < n → z ∈ (matrixComplex g x s t).G (bidegree 1 n) →
      (homMap F s t).ExactImage z → z ∈ (homMap F s t).chainLocus

variable {n : ℕ}

/-- Precise hypothesis to go after the letter degree at weight n. -/
structure InductionStep (T : RepresentationTheory.Graded.DilationCharacter (J))
    (F : ComparisonFamily p g) (n : ℕ) :
    Prop extends ExtensionLaws T F where
  weight_gt_one : 1 < n
  compatible_degree_two {x : J} {s t : Label x} {z} :
    z ∈ (matrixComplex g x s t).G (bidegree 2 n) → CompatibleAt T F z

def CompatibleOnLetters (F : ComparisonFamily p g) (n : ℕ) (x : J) : Prop :=
  ∀ s t : Label x, (matrixComplex g x s t).G (bidegree 1 n) ≤ (homMap F s t).chainLocus

lemma matrixComplex_support (g : EquivariantCoordinates O) (s t : Label x) :
    RepresentationTheory.Graded.SupportedIn (matrixComplex g x s t).cx.toGrading
      SupportedDegree := by
  intro i z hz ne
  by_contra h
  exact ne (matrixComplex_ext fun a b => by
    by_contra nz
    exact h (positive_component (positive g x) False (matrixComplex_homogeneous_iff.mp hz a b) nz))

lemma chainLocus_scalar (h : ExtensionLaws T F) (s t : Label x) (u : (Pal).scalarHom s t) :
    scalarMatrix g s t u ∈ (homMap F s t).chainLocus :=
  (h.base (scalarMatrix_grade g u) (.inl rfl)).mem_chainLocus

private lemma acyclicAt_letter (p : PositiveModel P) (s t : Label x) (hn : 1 < n) :
    AcyclicAt ((targetCategory p x).homComplex s t) (bidegree 1 n) := by
  intro z hz
  by_contra nz
  have := p.one x s t (bidegree 1 n) z hz (by rw [δ_bidegree]; rfl) nz
  rw [bidegree_Q] at this
  omega

namespace InductionStep
variable (h : InductionStep T F n) {z : matrixComplex g x s t}
include h

lemma d_compatibleAt (hz : z ∈ (matrixComplex g x s t).G (bidegree 1 n)) :
    CompatibleAt T F ((matrixComplex g x s t).d z) := by
  have hd := (matrixComplex g x s t).cx.d_mem hz
  rw [bidegree_step] at hd
  exact h.compatible_degree_two hd

lemma compatible_image (hf : Active f) (hz : z ∈ (matrixComplex g x s t).G (bidegree 1 n))
    (hc : z ∈ (homMap F s t).chainLocus) :
    liftActive g T hf s t z ∈ (homMap F ((Pal).tag f s) ((Pal).tag f t)).chainLocus :=
  h.chain_of_exactImage h.weight_gt_one ((liftActive g T hf s t).preservesDegree hz)
    ((homMap F s t).exactImage_map _ _ _ ((h.d_compatibleAt hz).active hf) hc)

lemma compatibleOnLetters_of_active (hf : Active f) (hw : DGCat.QuasiFullyFaithful
      (p.relabeled.map hf))
    (k : CompatibleOnLetters F n y) :
    CompatibleOnLetters F n x := by
  intro s t z hz
  have hd := h.d_compatibleAt hz
  exact h.chain_of_exactImage h.weight_gt_one hz
    ((homMap F s t).exactImage_of_map _ ((activeMap g T hf).app s t)
      ((targetActive p hf).app s t) (hw s t) (hd.active hf) hd.mem_chainLocus
      (k _ _ (((activeMap g T hf).app s t).preservesDegree hz)))

lemma compatible_of_split (c : Cuts l r) (hz : z ∈ (matrixComplex g x s t).G (bidegree 1 n))
    (hc : splitMap g T c s t z ∈ (tensorHomMap F c s t).chainLocus) :
    z ∈ (homMap F s t).chainLocus :=
  let hd := h.d_compatibleAt hz
  h.chain_of_exactImage h.weight_gt_one hz
    ((homMap F s t).exactImage_of_map _ ((cut g T c).app s t)
      ((targetSplit p c).app s t) ((p.segal c).1 s t) (hd.split c) hd.mem_chainLocus hc)

lemma compatible_split (c : Cuts l r) (ha : CompatibleOnLetters F n a)
    (hb : CompatibleOnLetters F n b)
    (hz : z ∈ (matrixComplex g x s t).G (bidegree 1 n)) :
    splitMap g T c s t z ∈ (tensorHomMap F c s t).chainLocus :=
  GradedMap.letterDegree_le_chainLocus
    (homMap F ((Pal).tag l s) ((Pal).tag l t))
    (homMap F ((Pal).tag r s) ((Pal).tag r t))
    (matrixComplex_support ..) (matrixComplex_support ..)
    (fun _ hm => (h.base hm (.inl rfl)).mem_chainLocus)
    (fun _ hm => (h.base hm (.inl rfl)).mem_chainLocus)
    (ha _ _) (hb _ _) ((splitMap g T c s t).preservesDegree hz)

lemma compatibleOnLetters_of_cuts (c : Cuts l r) (ha : CompatibleOnLetters F n a)
    (hb : CompatibleOnLetters F n b) :
    CompatibleOnLetters F n x :=
  fun _ _ _ hz => h.compatible_of_split c hz (h.compatible_split c ha hb hz)

lemma compatibleOnLetters_empty (hx : IsEmpty (Slot x)) :
    CompatibleOnLetters F n x := by
  have : IsIso ((scalarMap g T).app x) := IsIso.of_isIso_fac_right ((scalarMap g T).unit hx)
  intro s t z _
  obtain ⟨u, rfl⟩ := (DGCat.chain_iso_bijective
    (DGCat.on ((scalarMap g T).app x) (a := s) (b := t) rfl rfl)).2 z
  exact chainLocus_scalar h.toExtensionLaws s t u

lemma compatibleAt_of_letters (k : ∀ x, CompatibleOnLetters F n x)
    (hz : z ∈ (matrixComplex g x s t).G (bidegree 1 n)) : CompatibleAt T F z := by
  have hc := k x s t hz
  have hd := h.d_compatibleAt hz
  refine ⟨hc, ?_, ?_⟩

  · intro y f hf
    exact (homMap F s t).naturality_of_injectiveDiff _ ((activeMap g T hf).app s t)
      ((targetActive p hf).app s t)
      (AcyclicAt.injectiveDiffAt h.weight_gt_one (acyclicAt_letter p _ _ h.weight_gt_one) (p.supported _ _ _))
      (hd.active hf) hc (k y _ _ ((liftActive g T hf s t).preservesDegree hz)) hz
  · intro a b l r c
    let q := (targetSplit p c).app s t
    exact (homMap F s t).naturality_of_injectiveDiff _ ((cut g T c).app s t) q
      (AcyclicAt.injectiveDiffAt h.weight_gt_one ((acyclicAt_letter p s t h.weight_gt_one).of_quasiIso q ((p.segal c).1 s t))
        (Truncation.SupportCone.evenDiagonalCone.tensor (p.supported _) (p.supported _) (splitLabels c s) (splitLabels c t)))
      (hd.split c) hc (h.compatible_split c (k a) (k b) hz) hz

end InductionStep

def CompatibleEverywhere (T : RepresentationTheory.Graded.DilationCharacter (J))
    (F : ComparisonFamily p g) :
    Prop :=
  ∀ x (s t : Label x) (z : matrixComplex g x s t), CompatibleAt T F z

namespace CompatibleEverywhere
variable (w : CompatibleEverywhere T F)

def realizeApp (w : CompatibleEverywhere T F) (x : J) :
    (coefficientDiagram g T).obj x ⟶ p.relabeled.obj x where
  obj := id
  map s t := ⟨(homMap F s t).map, (homMap F s t).graded, fun z => (w x s t z).mem_chainLocus⟩
  map_comp := (F x).mul _ _ _
  map_unit := (F x).one

lemma realizeApp_scalarMap (h : ExtensionLaws T F) (x : J) :
    (scalarMap g T).app x ≫ w.realizeApp x = p.scalarInclusion.app x :=
  DGCat.hom_ext (fun _ => rfl) (fun s t => CochainMap.eq_of_apply_eq fun z => h.scalar x s t z)

def realize (w : CompatibleEverywhere T F) (h : ExtensionLaws T F) :
    coefficientDiagram g T ⟶ p.relabeled where
  app := w.realizeApp
  natural hf :=
    DGCat.hom_ext (fun _ => rfl) (fun s t => CochainMap.eq_of_apply_eq fun z =>
      (w _ s t z).active hf)
  unit {x} hx := by
    have : IsIso ((scalarMap g T).app x) := IsIso.of_isIso_fac_right ((scalarMap g T).unit hx)
    apply (cancel_epi ((scalarMap g T).app x)).mp
    rw [← Category.assoc, w.realizeApp_scalarMap h, p.scalarInclusion.unit, (scalarMap g T).unit]
  split c := by
    refine DGCat.hom_ext (fun _ => rfl) (fun s t => CochainMap.eq_of_apply_eq fun z => ?_)
    exact Eq.symm ((w _ s t z).split c)

lemma realize_scalarMap (h : ExtensionLaws T F) :
    scalarMap g T ≫ w.realize h = p.scalarInclusion :=
  SplitDiagram.Hom.ext (funext (w.realizeApp_scalarMap h))

end CompatibleEverywhere

end Warmth

def SpannedByCompatibleEntries (F : ComparisonFamily p g) : Prop :=
  ∀ n : ℕ, 1 < n →
    ∀ W : Submodule ℂ ((slotDilation g P.one).Form False),
    (∀ (s t : Label P.one) (z : matrixComplex g P.one s t),
      z ∈ (matrixComplex g P.one s t).G (bidegree 1 n) →
      z ∈ (homMap F s t).chainLocus → ∀ i j, entry z i j ∈ W) →
    (∀ a b : ℕ, 0 < a → 0 < b → a + b = n →
      ∀ x ∈ weightSpace g.dilationGroup a, ∀ y ∈ weightSpace g.dilationGroup b,
        (evalSlot P g).forms False (g.dilationGroup.tau False (x * y)) ∈ W) →
    Component (slotDilation g P.one) False 1 n ≤ W

/-! ## Pullback -/

section

variable (g) (T : RepresentationTheory.Graded.DilationCharacter (J))

lemma embed_scalarMatrix (u : (Pal).scalarHom s t) :
    (embed g x s t).map (scalarMatrix g s t u) = scalarMatrix equivariantCoordinates_free s t u :=
  matrixComplex_ext fun i j => by
    change entry (embed g x s t (scalarMatrix g s t u)) i j = _
    rw [entry_embed, entry_scalarMatrix, entry_scalarMatrix, map_smul, map_one]

lemma embed_mul (z : matrixComplex g x t u) (w : matrixComplex g x s t) :
    (embed g x s u).map (((matrixCategory g x).compPair s t u).e z w) =
      ((matrixCategory equivariantCoordinates_free x).compPair s t u).e
        ((embed g x t u).map z) ((embed g x s t).map w) :=
  ((includeDiagram g (.none (J))).app x).map_comp ..

lemma embed_activeMap (hf : Active f) (z : matrixComplex g x s t) :
    (embed g y _ _).map (((activeMap g T hf).app s t).map z) =
      ((activeMap equivariantCoordinates_free T hf).app s t).map ((embed g x s t).map z) :=
  congrArg (fun a => RepresentationTheory.Graded.chainMap a z)
    (DGCat.on_congr ((includeDiagram g T).natural hf) (a := s) (b := t) rfl rfl rfl rfl)

lemma embed_cut (c : Cuts l r) (z : matrixComplex g x s t) :
    TensorProduct.map (embed g a _ _).map (embed g b _ _).map
        (((cut g T c).app s t).map z) =
      ((cut equivariantCoordinates_free T c).app s t).map ((embed g x s t).map z) :=
  congrArg (fun h => RepresentationTheory.Graded.chainMap h z)
    (DGCat.on_congr ((includeDiagram g T).split c).symm (a := s) (b := t) rfl rfl rfl rfl)

variable (F : ComparisonFamily p equivariantCoordinates_free)

abbrev restrictGradedMap (s t : Label x) :
    GradedMap (matrixComplex g x s t) ((targetCategory p x).homComplex s t) where
  map := (homMap F s t).map ∘ₗ (embed g x s t).map
  graded := (homMap F s t).graded.comp (RepresentationTheory.Graded.chainCompatible_map (embed g x s t)).grade

def descend : ComparisonFamily p g := fun x => {
  app := restrictGradedMap g F

  mul s t u z w := by
    change (homMap F s u).map ((embed g x s u).map _) = _
    rw [embed_mul]
    exact (F x).mul ..
  one s :=
    (congrArg (homMap F s s).map (((includeDiagram g (.none (J))).app x).map_unit s)).trans
      ((F x).one s) }

lemma homMap_descend (z : matrixComplex g x s t) :
    (homMap (descend g F) s t).map z = (homMap F s t).map ((embed g x s t).map z) :=
  rfl

lemma chainLocus_descend (z : matrixComplex g x s t) :
    z ∈ (homMap (descend g F) s t).chainLocus ↔
      (embed g x s t).map z ∈ (homMap F s t).chainLocus := by
  rw [GradedMap.mem_chainLocus, GradedMap.mem_chainLocus, homMap_descend, homMap_descend,
      (embed g x s t).comm]

lemma exactImage_descend (z : matrixComplex g x s t) :
    (homMap (descend g F) s t).ExactImage z ↔
      (homMap F s t).ExactImage ((embed g x s t).map z) := by
  rw [GradedMap.ExactImage, GradedMap.ExactImage, homMap_descend, (embed g x s t).comm]

lemma tensorHomMap_descend (c : Cuts l r)
    (v : ((matrixCategory g a).tensor (matrixCategory g b)).homComplex (splitLabels c s)
        (splitLabels c t)) :
    (tensorHomMap (descend g F) c s t).map v =
      (tensorHomMap F c s t).map
        (TensorProduct.map (embed g a _ _).map (embed g b _ _).map v) := by
  exact DFunLike.congr_fun (TensorProduct.map_comp
    (homMap F ((Pal).tag l s) ((Pal).tag l t)).map
    (homMap F ((Pal).tag r s) ((Pal).tag r t)).map
    (embed g a _ _).map (embed g b _ _).map) v

lemma compatibleAt_descend (z : matrixComplex g x s t)
    (hz : CompatibleAt T F ((embed g x s t).map z)) :
    CompatibleAt T (descend g F) z := by
  refine ⟨(chainLocus_descend ..).mpr hz.mem_chainLocus, ?_, ?_⟩
  · intro y f hf
    change (homMap (descend g F) ((Pal).tag f s) ((Pal).tag f t)).map _ = _
    rw [homMap_descend, embed_activeMap]
    exact hz.active hf
  · intro a b l r c
    change (tensorHomMap (descend g F) c s t).map (((cut g T c).app s t).map z) = _
    rw [tensorHomMap_descend, embed_cut]
    exact hz.split c

lemma descend_extensionLaws (h : ExtensionLaws T F) : ExtensionLaws T (descend g F) where
  scalar x s t u := by rw [homMap_descend,embed_scalarMatrix,h.scalar]
  base hz hd := compatibleAt_descend _ _ _ _ (h.base ((embed g _ _ _).preservesDegree hz) hd)
  chain_of_exactImage hn hz r :=
    (chainLocus_descend ..).mpr (h.chain_of_exactImage hn ((embed g _ _ _).preservesDegree hz)
      ((exactImage_descend ..).mp r))

def obstructionTest : EntryTest P :=
  fun s t z => z ∈ (homMap F s t).chainLocus

lemma spannedByCompatibleEntries (w : GeneratedByTest (obstructionTest F) O) :
    SpannedByCompatibleEntries (descend g F) :=
  fun _ hn _ pass prod =>
    generatorSpace_le (obstructionTest F) g w hn _
      (fun s t z hz h => pass s t z hz ((chainLocus_descend ..).mpr h)) prod

end

/-! ## Singleton span and closure -/

variable {T : RepresentationTheory.Graded.DilationCharacter (J)} {n : ℕ} {F : ComparisonFamily p g}

def compatibleLetters (F : ComparisonFamily p g) (n : ℕ) (s t : Label x) :
    Submodule ℂ (matrixComplex g x s t) :=
  (matrixComplex g x s t).G (bidegree 1 n) ⊓ (homMap F s t).chainLocus

namespace InductionStep
variable (h : InductionStep T F n)
include h

lemma compatibleLetters_active (hf : Active f) {z} (hz : z ∈ compatibleLetters F n s t) :
    liftActive g T hf s t z ∈ compatibleLetters F n ((Pal).tag f s) ((Pal).tag f t) :=
  ⟨(liftActive g T hf s t).preservesDegree hz.1, h.compatible_image hf hz.1 hz.2⟩

lemma compatibleLetters_span (ht : T.val P.m = 1) (source : SpannedByCompatibleEntries F)
    (sp : RepresentationTheory.Graded.MatrixKernel.SpansCoordinates ((Pal).matrixModules P.two))
    (W : Submodule ℂ ((slotDilation g P.one).Form False))
    (test : ∀ s t : Label P.one, ∀ z ∈ compatibleLetters F n s t,
      ∀ i j, entry z i j ∈ W) :
    Component (slotDilation g P.one) False 1 n ≤ W := by
  refine source n h.weight_gt_one W (fun s t z hz hc => test s t z ⟨hz, hc⟩)
    (product_span g T P ht sp W n ?_)
  intro s t z hz e
  exact test _ _ _ (h.compatibleLetters_active P.stack
    ⟨hz,h.compatible_of_split P.cut hz (by rw [e]; exact Submodule.zero_mem _)⟩)

lemma compatibleLetters_tensorScalar (c : Cuts l r) {z}
    (hz : z ∈ compatibleLetters F n ((Pal).tag l s) ((Pal).tag l t))
    (v : (Pal).scalarHom ((Pal).tag r s) ((Pal).tag r t)) :
    tensorScalar g T c s t z v ∈ compatibleLetters F n s t := by
  have g' := grade_tensorScalar g T c s t z v hz.1
  refine ⟨g', h.compatible_of_split c g' ?_⟩
  rw [splitMap_tensorScalar]
  exact GradedMap.tensor_mem_chainLocus
    (homMap F ((Pal).tag l s) ((Pal).tag l t))
    (homMap F ((Pal).tag r s) ((Pal).tag r t))
    hz.2 (chainLocus_scalar h.toExtensionLaws _ _ v)

lemma compatibleLetters_stack (ht : T.val P.m = 1) (s t : Label P.two) {z}
    (hz : z ∈ compatibleLetters F n ((Pal).tag P.p s) ((Pal).tag P.p t))
    (v : (Pal).scalarHom ((Pal).tag P.q s) ((Pal).tag P.q t))
    (w : matrixComplex g P.one ((Pal).tag P.m s) ((Pal).tag P.m t))
    (hw : ∀ i j,
      entry w ((Pal).col P.m i) ((Pal).col P.m j) =
        v.val ((Pal).col P.q i) ((Pal).col P.q j) •
          entry z ((Pal).col P.p i) ((Pal).col P.p j)) :
    w ∈ compatibleLetters F n ((Pal).tag P.m s) ((Pal).tag P.m t) := by
  rw [← stack_tensorScalar g T P ht s t z v w hw]
  exact h.compatibleLetters_active P.stack (h.compatibleLetters_tensorScalar P.cut hz v)

/-! ## Stability under scalar composition -/

lemma compatibleLetters_left {z} (hz : z ∈ compatibleLetters F n s t) (v : (Pal).scalarHom t u) :
    ((matrixCategory g x).compPair s t u).e (scalarMatrix g t u v) z ∈ compatibleLetters F n s u :=
  ⟨zero_add (bidegree 1 n) ▸ ((matrixCategory g x).compPair s t u).deg
      (scalarMatrix_grade g v) hz.1,
    (F x).chainLocus_mul (chainLocus_scalar h.toExtensionLaws _ _ v) hz.2⟩

lemma compatibleLetters_right {z} (hz : z ∈ compatibleLetters F n t u) (v : (Pal).scalarHom s t) :
    ((matrixCategory g x).compPair s t u).e z (scalarMatrix g s t v) ∈ compatibleLetters F n s u :=
  ⟨add_zero (bidegree 1 n) ▸ ((matrixCategory g x).compPair s t u).deg hz.1
      (scalarMatrix_grade g v),
    (F x).chainLocus_mul hz.2 (chainLocus_scalar h.toExtensionLaws _ _ v)⟩

end InductionStep
end JetRealization.Resolution

end

end OAI.Geometry.ExoticSphere
