module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map
public import Mathlib.Algebra.Homology.QuasiIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Prism homotopy and ambient cochains

Pullback by two equivariant maps of (ambient) sets is chain homotopic,
via the prism operator; recover ordinary cohomology by taking tuples in
the acting group itself.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

namespace Simplex

variable {X Y A : Type} [AddCommGroup A] (u v : X → Y) {n : ℕ}

/-- Insert both images at a switching vertex (with alternating sign);
recursive description. -/
def prism : {n : ℕ} → ((Fin (n+1) → Y) → A) → (Fin n → X) → A
  | 0, _, _ => 0
  | _+1, f, x => f (Fin.cons (u (x 0)) (v ∘ x)) -
      prism (fun y => f (Fin.cons (u (x 0)) y)) (Fin.tail x)

lemma prism_add (f g : (Fin (n+1) → Y) → A) (x) :
    prism u v (f+g) x = prism u v f x + prism u v g x := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    simp only [prism]
    let fy := fun y => f (Fin.cons (u (x 0)) y)
    let gy := fun y => g (Fin.cons (u (x 0)) y)
    change fy _ + gy _ - prism u v (fy + gy) _ = (fy _ - prism u v fy _) + (gy _ - prism u v gy _)
    rw [ih]
    abel

lemma prism_sub (f g : (Fin (n+1) → Y) → A) (x) :
    prism u v (f-g) x = prism u v f x - prism u v g x := by
  rw [eq_sub_iff_add_eq, ← prism_add, sub_add_cancel]

lemma comp_cons (a : X) (x : Fin n → X) :
    u ∘ (Fin.cons a x : Fin (n+1) → X) = Fin.cons (u a) (u ∘ x) := by
  ext i; cases i using Fin.cases <;> simp

lemma prism_cons (f : (Fin (n+2) → Y) → A) (a : X) (x : Fin n → X) :
    prism u v f (Fin.cons a x) =
      f (Fin.cons (u a) (Fin.cons (v a) (v ∘ x))) -
        prism u v (fun y => f (Fin.cons (u a) y)) x := by
  rw [prism, Fin.cons_zero, Fin.tail_cons, comp_cons]

lemma prism_δ (f : (Fin (n+1) → Y) → A) (x) :
    prism u v (δ f) x + δ (prism u v f) x = f (v ∘ x) - f (u ∘ x) := by
  induction n with
  | zero =>
    rw [← Fin.cons_self_tail x, prism_cons, δ_base, δ_cons, δ_base, comp_cons, comp_cons]
    simp [prism, Subsingleton.elim (_ : Fin 0 → Y) Fin.elim0]
  | succ n ih =>
    obtain ⟨a,x,rfl⟩ : ∃ a, ∃ y, x = Fin.cons a y := ⟨_,_,(Fin.cons_self_tail x).symm⟩
    rw [prism_cons, δ_cons, δ_cons, δ_cons, comp_cons, comp_cons]
    let g := fun y => f (Fin.cons (u a) y)
    let h := fun y => g (Fin.cons (v a) y)
    have e₁ : (fun y => δ f (Fin.cons (u a) y)) = f - δ g := funext (δ_cons _ _)
    have e₂ : (fun z => prism u v f (Fin.cons a z)) =
        (fun z => h (v ∘ z)) - prism u v g := funext (prism_cons _ _ _ _)
    rw [e₁, e₂, prism_sub, δ_sub, Pi.sub_apply, δ_pull,
      (eq_sub_iff_add_eq.mpr (ih g x))]
    unfold h g
    abel

lemma prism_natural {X' Y' B : Type} [AddCommGroup B] (u' v' : X' → Y')
    (p : X → X') (q : Y → Y') (hu : ∀ x, u' (p x) = q (u x)) (hv : ∀ x, v' (p x) = q (v x))
    (b : A →+ B)
    (f : (Fin (n+1) → Y) → A) (g : (Fin (n+1) → Y') → B)
    (h : ∀ y, g (q ∘ y) = b (f y)) (x) :
    prism u' v' g (p ∘ x) = b (prism u v f x) := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    rw [prism, prism, map_sub, Function.comp_apply, hu,
      show v' ∘ p ∘ x = q ∘ v ∘ x from funext fun i => hv _, ← comp_cons, h]
    congr 1
    refine ih _ _ ?_ (Fin.tail x)
    intro y
    rw [← comp_cons, h]

lemma continuous_prism {P : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [IsTopologicalAddGroup A] (hu : Continuous u) (hv : Continuous v)
    {f : P → (Fin (n+1) → Y) → A} (hf : Continuous (fun py : P × _ => f py.1 py.2))
    {x : P → Fin n → X} (hx : Continuous x) :
    Continuous (fun p => prism u v (f p) (x p)) := by
  induction n with
  | zero => simp [prism]; exact continuous_const
  | succ n ih =>
    have hb : Continuous (fun py : P × (Fin (n+1) → Y) =>
        f py.1 (Fin.cons (u (x py.1 0)) py.2)) := by
      have hc : Continuous (fun py : P × (Fin (n+1) → Y) =>
          (Fin.cons (u (x py.1 0)) py.2 : Fin (n+2) → Y)) := by
        refine continuous_pi fun i => ?_
        cases i using Fin.cases <;> simp <;> fun_prop
      exact hf.comp (continuous_fst.prodMk hc)
    simp only [prism]
    exact (hb.comp (continuous_id.prodMk (continuous_pi fun _ =>
      hv.comp ((continuous_apply _).comp hx)))).sub
      (ih hb (continuous_pi fun i => (continuous_apply i.succ).comp hx))

end Simplex

namespace Nonneg
open Limits HomologicalComplex

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {A B : CochainComplex C ℤ} {f g : A ⟶ B}
  (h : ∀ n : ℕ, A.X ↑(n+1) ⟶ B.X n)

def homotopyHom (i : ℤ) : (j : ℤ) → A.X i ⟶ B.X j
  | .negSucc _ => 0
  | .ofNat n => if e : i = ↑(n+1) then eqToHom (congrArg A.X e) ≫ h n else 0

lemma homotopyHom_pos (n : ℕ) : homotopyHom h ↑(n+1) n = h n := by
  change homotopyHom h _ (.ofNat n) = _
  rw [homotopyHom, _root_.dite_eq_left rfl, eqToHom_refl, Category.id_comp]

def mkHomotopy (hA : ∀ {i : ℤ}, i < 0 → IsZero (A.X i))
    (zero : A.d 0 1 ≫ h 0 = f.f 0 - g.f 0)
    (succ : ∀ n : ℕ, A.d ↑(n+1) ↑(n+2) ≫ h (n+1) + h n ≫ B.d n ↑(n+1) =
      f.f ↑(n+1) - g.f ↑(n+1)) :
    Homotopy f g where
  hom := homotopyHom h
  zero i j ne := by
    cases j with
    | negSucc _ => rfl
    | ofNat n =>
      rw [homotopyHom, _root_.dite_eq_right (fun e => ne e.symm)]
  comm i := by
    cases i with
    | negSucc n => exact (hA (by omega)).eq_of_src ..
    | ofNat n =>
      erw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (.ofNat n) ↑(n+1) from rfl),
          homotopyHom_pos h n]
      symm
      apply eq_sub_iff_add_eq.mp
      cases n with
      | zero =>
        erw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (.negSucc 0) (.ofNat 0) from rfl),
          homotopyHom, zero_comp, add_zero]
        exact zero
      | succ n =>
        erw [prevD_eq _ (show (ComplexShape.up ℤ).Rel n (.ofNat (n+1)) from rfl),
          homotopyHom_pos h n]
        exact succ n

end Nonneg

namespace CRep
open Simplex

variable {R X Y G H : Type} [CommRing R]
    [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

section Prism

variable {M : CRep R G} {N : CRep R H} {ι : G →ₜ* Y} {j : H →ₜ* X}
    (φ : H →ₜ* G) (b : M.res φ ⟶ N)
    (u v : C(X,Y))
    (hu : ∀ x h, u (x * j h) = u x * ι (φ h))
    (hv : ∀ x h, v (x * j h) = v x * ι (φ h))

include hu hv in
def ambPrism (n : ℕ) : M.Amb ι (n+1) →ₗ[R] N.Amb j n where
  toFun f := ⟨⟨fun x => b (prism u v f.1 x), b.cont.comp
    (continuous_prism u v u.continuous v.continuous
      (f.1.continuous.comp continuous_snd) continuous_id')⟩, by
    intro x h
    change b (prism u v f.1 ((· * j h) ∘ x)) = N.ρ h⁻¹ (b (prism u v f.1 x))
    rw [← b.comm]
    congr 1
    exact prism_natural u v u v _ (· * ι (φ h)) (fun x => hu x h) (fun x => hv x h)
      ((M.res φ).ρ h⁻¹).toAddMonoidHom f.1 f.1 (fun y => by
        change f.1 (fun i => y i * ι (φ h)) = M.ρ (φ h⁻¹) _
        rw [f.equivariance, map_inv φ]) x⟩
  map_add' f g := by
    ext x
    exact (congrArg b (prism_add u v f.1 g.1 x)).trans (b.hom.map_add ..)
  map_smul' r f := by
    ext x
    have h := prism_natural u v u v id id (fun _ => rfl) (fun _ => rfl)
      ((r • LinearMap.id (R := R)).toAddMonoidHom) f.1 (r • f).1 (fun _ => rfl) x
    exact (congrArg b h).trans (b.hom.map_smul ..)

def prismHomotopy : Homotopy (ambientMap φ b v hv) (ambientMap φ b u hu) :=
  Nonneg.mkHomotopy (fun n => ModuleCat.ofHom (ambPrism φ b u v hu hv n)) Nonneg.isZero_neg
    (by
      erw [ambient_d 0]
      ext f x
      change b (prism u v (δ f.1) x) = b (f.1 (v ∘ x)) - b (f.1 (u ∘ x))
      rw [← map_sub, ← prism_δ, δ_base, prism, add_zero])
    (by
      intro n
      rw [ambient_d, ambient_d]
      ext f x
      change b (prism u v (δ f.1) x) + δ (fun y => b (prism u v f.1 y)) x =
        b (f.1 (v ∘ x)) - b (f.1 (u ∘ x))
      rw [δ_map, ← map_add, prism_δ, map_sub])

end Prism

variable (M : CRep R G)

section Pull

variable {ι : G →ₜ* Y} {j : G →ₜ* X}
    (u : C(X,Y)) (hu : ∀ x g, u (x * j g) = u x * ι g)
    (v : C(Y,X)) (hv : ∀ y g, v (y * ι g) = v y * j g)

abbrev ambientPull : M.ambient ι ⟶ M.ambient j :=
  ambientMap (ContinuousMonoidHom.id G) (𝟙 M) u hu

def ambientPullComp :
    Homotopy (ambientPull M u hu ≫ ambientPull M v hv) (𝟙 _) := by
  let p := prismHomotopy (ι := ι) (j := ι) (ContinuousMonoidHom.id G) (𝟙 M)
    (.id _) (u.comp v) (fun _ _ => rfl) (by
      intro y g; rw [ContinuousMap.comp_apply, hv, hu]; rfl)
  refine (Homotopy.ofEq ?_).trans (p.trans (Homotopy.ofEq ?_)) <;>
    exact Nonneg.hom_ext Nonneg.isZero_neg (fun _ => rfl)

def ambientPullEquiv : HomotopyEquiv (M.ambient ι) (M.ambient j) :=
  ⟨_, _, ambientPullComp M u hu v hv, ambientPullComp M v hv u hu⟩

include hv in
lemma ambientPull_quasiIso : QuasiIso (ambientPull M u hu) := by
  change QuasiIso (ambientPullEquiv M u hu v hv).hom
  infer_instance

end Pull

lemma ambientRes_quasiIso_of_slice [IsTopologicalGroup G] [IsTopologicalGroup X]
    (ι : G →ₜ* X) (s : C(X,G)) (hs : ∀ x g, s (x * ι g) = s x * g) :
    QuasiIso (M.ambientRes ι) := by
  let f := ambientPull (j := ContinuousMonoidHom.id G) M ⟨ι,ι.continuous⟩ ι.map_mul
  have : QuasiIso f := ambientPull_quasiIso _ _ _ s hs
  change QuasiIso (f ≫ M.homogeneousIso.inv)
  infer_instance

/-- Restriction along the acting group computes the same cohomology.
We obtain a continuous equivariant retraction in this setting, so there is
no need to pass through a filtered colimit on finite levels here. -/
lemma ambientRes_quasiIso [IsTopologicalGroup G] [IsTopologicalGroup X]
    [CompactSpace G] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [SecondCountableTopology X] (ι : G →ₜ* X) (hi : Function.Injective ι) :
    QuasiIso (M.ambientRes ι) := by
  obtain ⟨s,_,hs⟩ := exists_slice ι hi
  exact ambientRes_quasiIso_of_slice M ι s hs

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
