module

public import OAI.NumberTheory.Langlands.AG.Net
public import OAI.NumberTheory.Langlands.AG.Groupoid
public import Mathlib.Algebra.Module.FinitePresentation
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-! # Equivariant coherent Grothendieck group

Defined from module diagrams over the net (flat points), so flat pullback
is immediate. Used as an intermediary to compare weak-perfect K with ordinary
G, and to construct caps and dévissage isomorphisms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}


namespace EG

structure Ok (G : GD X) (s : Set X.Pt) (M : MD G.net) : Prop where
  wet : M.Wet
  fp : ∀ ⦃A⦄ (x : G.net.pt A), Module.FinitePresentation A (M.obj x)
  supp : M.NetSupp s

end EG

abbrev EG (G : GD X) (s : Set X.Pt) := Groth (EG.Ok G s)

namespace EG

/-- Coherence hypotheses for comparison with WK. -/
structure Coh (G : GD X) : Prop where
  can : G.CanNet
  wide (s : _) : Wide (Ok G s)
  fpH {P : CD G.net} (p : ∀ ⦃A⦄ (x : G.net.pt A), Module.FinitePresentation A (P.obj x).M)
    (i : ℤ) (w : (P.H i).Wet) : ∀ ⦃A⦄ (x : G.net.pt A), Module.FinitePresentation A ((P.H i).obj x)

section Inverse
variable {L : Mesh k} {M N : MD L} {u : M ⟶ N}

abbrev isoAt (h : MD.Bij u) {A} (x : L.pt A) := LinearEquiv.ofBijective _ (h x)

def inverse (h : MD.Bij u) : N ⟶ M where
  app x := (isoAt h x).symm
  nat := by
    intro _ _ _ x y a v
    apply (isoAt h y).injective
    exact (u.nat a _).symm.trans
      ((congrArg _ ((isoAt h x).apply_symm_apply v)).trans
      ((isoAt h y).apply_symm_apply _).symm)

lemma bij_inverse (h : MD.Bij u) : MD.Bij (inverse h) :=
  fun _ x => (isoAt h x).symm.bijective

end Inverse

variable {M N : MD G.net}

lemma Ok.of_bij {u : M ⟶ N} (m : Ok G s M) (h : MD.Bij u) : Ok G s N where
  wet := by
    intro _ _ φ x y a hf
    apply (IsBC.bijective_iff.mpr (h x)).of_comp (ρ := ring φ)
    have e : (N.map a).comp (u.app x) = (u.app y).comp (M.map a) :=
      LinearMap.ext (u.nat a)
    rw [e]
    exact (IsBC.bijective_iff.mpr (h y)).comp (m.wet a hf)
  fp _ x := letI := m.fp x; Module.FinitePresentation.of_equiv (isoAt h x)
  supp := by
    intro _ _ x hx
    have := m.supp x hx
    exact (h x).2.subsingleton

lemma replete : Replete (Ok G s) where
  vanish := by
    intro M h
    have sub {A} (x : G.net.pt A) : Subsingleton (M.obj x) :=
      ⟨fun u v => (h x u).trans (h x v).symm⟩
    refine ⟨?_, fun _ x => letI := sub x; inferInstance, fun _ _ x _ => sub x⟩
    intro A B _ x y a _ _ _ _ f
    refine ⟨0, fun u => ?_, fun g _ => LinearMap.ext fun v => ?_⟩
    · rw [h x u, map_zero, map_zero, map_zero]
    · rw [h y v, map_zero, map_zero]
  bij h := ⟨fun m => m.of_bij h, fun n => n.of_bij (bij_inverse h)⟩

variable {H : GD Y} {f : Y ⟶ X} {t : Set Y.Pt}

variable (a : H.Map G f) (hf : Flat f)

lemma flat_app {A} {x : Y A} (hx : Flat (ofPoint x)) (hf : Flat f) : Flat (ofPoint (f.app x)) :=
  ofPoint_comp x f ▸ hx.comp hf

def netMap (a : H.Map G f) (hf : Flat f) : H.net.Map G.net where
  app x := ⟨f.app x.val, flat_app x.property hf⟩
  arr := a.steps.arr
  comp := a.steps.arr_comp

lemma Ok.pull (m : Ok G s M) (h : ptMap f ⁻¹' s ⊆ t) :
    Ok H t (M.pull (netMap a hf)) where
  wet := fun _ _ _ _ _ b => m.wet ((netMap a hf).arr b)
  fp _ _ := m.fp _
  supp := by
    intro _ _ x hx
    apply m.supp ((netMap a hf).app x)
    exact fun e => hx (h (by rw [Set.mem_preimage,ptMap_point]; exact e))

def pull (a : H.Map G f) (hf : Flat f) (h : ptMap f ⁻¹' s ⊆ t) : EG G s →ₗ[ℚ] EG H t :=
  Groth.pull _ replete (fun _ m => m.pull a hf h)

lemma pull_cl (h : ptMap f ⁻¹' s ⊆ t) (m : Ok G s M) :
    pull a hf h (Groth.cl _ M) = Groth.cl _ (M.pull (netMap a hf)) :=
  Groth.pull_cl _ _ _ m

lemma pull_refl (hi : Flat (𝟙 X)) (h : ptMap (𝟙 X) ⁻¹' s ⊆ s) (x : EG G s) :
    pull G.refl hi h x = x := by
  induction x using Groth.induction with
  | cl M m => exact pull_cl _ _ _ m
  | _ => simp only [map_zero, map_add, map_smul, *]

lemma triangle {P Q R : WPerf X G.steps} (t : WPerf.Triangle P Q R) :
    CD.Triangle P.net Q.net R.net :=
  (WPerf.triangle_iff_cd.mp t).pull _

variable [MeshAPI k]

lemma wetH {L : Mesh k} {P : CD L} (p : P.Wet) (i) : (P.H i).Wet :=
  fun _ _ _ _ _ b e => MeshFlatAPI.h_bc e (p b e) i

lemma Coh.good_of {P : CD G.net} (c : Coh G) (w : P.Wet)
    (p : ∀ ⦃A⦄ (x : G.net.pt A), Module.FinitePresentation A (P.obj x).M)
    (hs : ∀ i, (P.H i).NetSupp s) :
    CD.Good (Ok G s) P :=
  ⟨MeshAPI.bounded c.can (wetH w), fun i => ⟨wetH w i, c.fpH p _ (wetH w i), hs i⟩⟩

variable {P : WPerf X G.steps}

omit [MeshAPI k] in
lemma perfFP (P : WPerf X G.steps) {A} (x : G.net.pt A) :
    Module.FinitePresentation A (P.net.obj x).M :=
  let ⟨_,_⟩ := P.perf_net x
  Module.finitePresentation_of_projective _ _

lemma Coh.good (c : Coh G) (hp : P.Supp s) : CD.Good (Ok G s) P.net :=
  c.good_of (fun _ _ _ _ _ b _ => P.cart_net b)
    (fun _ x => perfFP P x)
    ((MeshAPI.support c.can P s).mp hp)

lemma supp_of_good (n : G.CanNet) (p : CD.Good (Ok G s) P.net) : P.Supp s :=
  (MeshAPI.support n P s).mpr (fun i => (p.2 i).supp)

/-- Euler class of a weak-perfect complex. -/
def euler (c : Coh G) : WK s G.steps →ₗ[ℚ] EG G s :=
  WK.lift (fun P _ => Groth.euler _ P.net)
    (fun _ _ _ p q r t => (Groth.additive_euler (c.wide _)).triangle
      (c.good p) (c.good q) (c.good r) (triangle t))

lemma euler_of (c : Coh G) (hp : P.Supp s) :
    euler c (WK.of P hp) = Groth.euler _ P.net :=
  WK.lift_of ..

lemma pull_euler (c : Coh G) (d : Coh H) (h : ptMap f ⁻¹' s ⊆ t) (x : WK s G.steps) :
    pull a hf h (euler c x) = euler d (WK.pullG a h x) := by
  induction x using WK.inductionOn with
  | of P p =>
    rw [euler_of, WK.pullG_of, euler_of]
    exact Groth.pull_euler _ _ _ (c.good p)
  | _ => simp only [map_zero, map_add, map_smul, *]

end EG
end OAI.NumberTheory.Langlands.AG
