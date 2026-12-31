module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.HR
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Transporting Hodge–Riemann
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

open Function

variable {K L : Type} [Field K] [Field L]

/-- Transport along an isomorphism on SP respecting c₁. The varieties and
even fields may change on the two sides (think geometric base extension). -/
theorem HR.transfer {T : HTheory K ℂ} {U : HTheory L ℂ} (h : U.HR)
    (V : Over (spec K) → Over (spec L))
    (v : ∀ X, Pic X.left → Pic (V X).left)
    (sp : ∀ {X}, SP X → SP (V X))
    (geom : ∀ {X} {d : ℕ}, SP X → ConnectedSpace X.left.Pt → dim X.left = d →
      ConnectedSpace (V X).left.Pt ∧ dim (V X).left = d)
    (hyper : ∀ {X l}, IsHyperplane X l → IsHyperplane (V X) (v X l))
    (a : ∀ {X}, SP X → (T.H X).Hom (U.H (V X)))
    (iso : ∀ {X} (s : SP X) i, Bijective (a s i))
    (pic : ∀ {X} (s : SP X) l, a s _ (T.c X l) = U.c (V X) (v X l))
    (natural : ∀ {X Y} (s : SP X) (t : SP Y) (f : X ⟶ Y),
      ∃ g : V X ⟶ V Y, ∀ i x, a s _ (T.pull f i x) = U.pull g _ (a t i x)) :
    T.HR := by
  obtain ⟨J⟩ := h
  let op {X} (s : SP X) (i : ℕ) : T.H X i →ₗ⋆[ℂ] T.H X i :=
    (LinearEquiv.ofBijective _ (iso s i)).symm.toLinearMap.comp
      ((J.op (sp s) i).comp (a s i))

  have op_eq {X} (s : SP X) i x : a s i (op s i x) = J.op (sp s) i (a s i x) :=
    (LinearEquiv.ofBijective _ (iso s i)).apply_symm_apply _
  refine ⟨⟨op,?_,?_,?_,?_,?_⟩⟩
  · intro X Y s t f i x
    obtain ⟨g,e⟩ := natural s t f
    apply (iso s i).1
    rw [op_eq,e,e,op_eq,J.natural (sp s) (sp t)]
  · intro X s
    exact (iso s _).1 (by simp [op_eq,J.one])
  · intro X s i j k e x y
    exact (iso s _).1 (by simp [op_eq,J.cup])
  · intro X s l
    exact (iso s _).1 (by simp [op_eq,pic,J.c])
  · intro X s hc d hd l hl k hk hle x hp hx
    obtain ⟨hcv,hdv⟩ := geom s hc hd
    have hpv : Primitive (U.H (V X)) d (U.c (V X) (v X l)) (a s _ x) := by
      unfold Primitive at hp ⊢
      simpa [GAlg.Hom.map_pow,pic] using congrArg (a s _) hp
    obtain ⟨z,hz,e⟩ := J.positive (sp s) hcv hdv (hyper hl) hk hle _ hpv
      (by rwa [Ne, ← map_zero (a s k), (iso s k).1.eq_iff])
    exact ⟨z,hz,(iso s _).1 (by simpa [op_eq,GAlg.Hom.map_pow,pic])⟩


variable {T U : HTheory K ℂ}

theorem HR.of_iso (h : U.HR)
    (a : ∀ {X}, SP X → (T.H X).Hom (U.H X))
    (iso : ∀ {X} (s : SP X) i, Bijective (a s i))
    (pic : ∀ {X} (s : SP X) l, a s _ (T.c X l) = U.c X l)
    (natural : ∀ {X Y} (s : SP X) (t : SP Y) (f : X ⟶ Y) i x,
      a s _ (T.pull f i x) = U.pull f _ (a t i x)) :
    T.HR :=
  h.transfer id (fun _ => id) (fun s => s) (fun _ hc hd => ⟨hc,hd⟩)
    (fun h => h) a iso pic (fun s t f => ⟨f,natural s t f⟩)

def degreeHom (A : GAlg ℂ) (r : ℂ) : A.Hom A where
  f i := (r^i) • LinearMap.id
  map_one := by simp
  map_cup {i j k} e x y := by
    subst k
    simp [pow_add,mul_smul]
    exact smul_comm ..

lemma degreeHom_apply (A : GAlg ℂ) (r : ℂ) (i x) :
    degreeHom A r i x = (r^i) • x :=
  rfl

lemma degreeHom_bijective (A : GAlg ℂ) {r : ℂ} (hr : r ≠ 0) (i : ℕ) :
    Bijective (degreeHom A r i) :=
  ⟨smul_right_injective _ (pow_ne_zero i hr),
    fun _ => ⟨_, smul_inv_smul₀ (pow_ne_zero i hr) _⟩⟩


theorem HR.of_scaled (h : U.HR)
    (a : ∀ {X}, SP X → (T.H X).Hom (U.H X))
    (iso : ∀ {X} (s : SP X) i, Bijective (a s i))
    {c : ℂ} (hc : c ≠ 0)
    (pic : ∀ {X} (s : SP X) l, U.c X l = c • a s _ (T.c X l))
    (natural : ∀ {X Y} (s : SP X) (t : SP Y) (f : X ⟶ Y) i x,
      a s _ (T.pull f i x) = U.pull f _ (a t i x)) :
    T.HR := by
  obtain ⟨r,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by decide)
  have hr : r ≠ 0 := by rintro rfl; simp at hc
  refine h.of_iso (fun s => (degreeHom _ r).comp (a s))
    (fun s i => (degreeHom_bijective _ hr _).comp (iso s i))
    (fun s l => (pic s l).symm) ?_
  intro X Y s t f i x
  change r^i • a s i _ = U.pull f _ (r^i • a t i _)
  rw [natural s t,map_smul]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
