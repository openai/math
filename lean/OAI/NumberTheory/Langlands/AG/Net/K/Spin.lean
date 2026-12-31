module

public import OAI.NumberTheory.Langlands.AG.Net.K.Coil
import OAI.NumberTheory.Langlands.AG.Net.K.Tri
import OAI.NumberTheory.Langlands.AG.BComplex.TensorExact
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Coils exist

Every perfect complex over the limit admits a coil. Cone-generation reduces
this to single-term complexes; to lift projectives split off an idempotent
from a standard finite free single.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex Filter

namespace Net.K
variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {A B D : CommAlgCat.{0} k}

lemma cart_retract {F : Fluid k} {x a : F.obj A} {y b : F.obj B}
    {f : F.hom x y} (c : Cart f)
    {i : F.hom a x} {p : F.hom x a} {j : F.hom b y} {q : F.hom y b}
    (bi : ⌊i⌋ₐ = 𝟙 _) (bp : ⌊p⌋ₐ = 𝟙 _) (bj : ⌊j⌋ₐ = 𝟙 _) (bq : ⌊q⌋ₐ = 𝟙 _)
    (r : i ≫ₐ p = F.id a) (s : j ≫ₐ q = F.id b)
    (e : (p ≫ₐ i) ≫ₐ f = f ≫ₐ q ≫ₐ j) :
    Cart (i ≫ₐ f ≫ₐ q) := by
  constructor
  · intro _ _ ψ g h
    obtain ⟨u, hu, l⟩ := c.lift ψ (p ≫ₐ g) (by rw [base_comp, ← h]; simp [bi,bp,bq])
    exact ⟨j ≫ₐ u, by simp [bj, hu], by
      rw [Fluid.assoc, ← Fluid.assoc _ (f ≫ₐ q), Fluid.assoc _ f q, ← e,
        Fluid.assoc, l]; simp [← Fluid.assoc, r]⟩
  · intro _ _ g h t m
    have E : p ≫ₐ i ≫ₐ f ≫ₐ q = f ≫ₐ q := by
      rw [← Fluid.assoc, ← Fluid.assoc, e]; simp [s]
    have h' : q ≫ₐ g = q ≫ₐ h := by
      apply c.ext (by simp [t])
      rw [← Fluid.assoc, ← Fluid.assoc, ← E, Fluid.assoc, m, Fluid.assoc _ p]
    rw [← Fluid.id_comp _ g, ← s, Fluid.assoc, h', ← Fluid.assoc, s, Fluid.id_comp]

namespace Spins
variable {c : Canal k ι}

lemma single_split {d : ℤ} {M : ModuleCat.{0} A} (h : (single M d).IsPerf)
    {x : ArrK (single M d) (single M d)}
    (b : ⌊x⌋ₐ = 𝟙 _) (e : x ≫ₐ x = x) :
    ∃ (P : BComplex A) (i : ArrK P (single M d)) (p : ArrK (single M d) P),
      P.IsPerf ∧ ⌊i⌋ₐ = 𝟙 _ ∧ ⌊p⌋ₐ = 𝟙 _ ∧
      i ≫ₐ p = (complexes k).id _ ∧ p ≫ₐ i = x := by
  obtain ⟨f, rfl⟩ := exists_vhit x b
  rw [vhit_comp, vhit_eq] at e
  obtain ⟨_, -, t⟩ := e
  let W := ModuleCat.of A f.m.range
  let p : M →ₗ[A] W := f.m.rangeRestrict
  let i := f.m.range.subtype
  have pi : p ∘ₗ i = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, m, rfl⟩
    refine Subtype.ext (sub_eq_zero.mp ?_)
    have v := t m
    simp [single] at v
    exact v
  refine ⟨single W d, vhit (singleMap i d), vhit (singleMap p d),
    h.retract i p pi, rfl, rfl, ?_, ?_⟩
  · rw [vhit_comp]
    exact congrArg vhit (Map.ext pi)
  · rw [vhit_comp]
    exact congrArg vhit (Map.ext rfl)

section Standard
variable (n : ℕ) (d : ℤ)

abbrev term (A : CommAlgCat.{0} k) (n : ℕ) (d : ℤ) :=
  single (ModuleCat.of A (Fin n → A)) d

lemma perf : (term A n d).IsPerf := FiniteProjective.of_instances A (Fin n → A)

def arrow (φ : A ⟶ B) : ArrK (term A n d) (term B n d) :=
  hit φ (singleMap (piMapSL fun _ => (ring φ).toSemilinearMap) d)

lemma cart (φ : A ⟶ B) : Cart (arrow n d φ) :=
  bc_cart (IsBC.piMap (fun _ => IsBC.ringHom _))

lemma comp {φ : A ⟶ B} {ψ : B ⟶ D} {ω} (e : φ ≫ ψ = ω) :
    arrow n d φ ≫ₐ arrow n d ψ = arrow n d ω := by
  subst ω
  unfold arrow
  rw [hit_comp]
  rfl

def fixed (c : Canal k ι) (n : ℕ) (d : ℤ) : Coil c (term c.top n d) where
  perfect := perf ..
  obj i := term (c.R i) n d
  leg _ := arrow n d _
  map _ := arrow n d _
  base_leg _ := rfl
  base_map _ := rfl
  ok _ := True
  ev := Eventually.of_forall fun _ => trivial
  mono _ _ := trivial
  perf _ := perf ..
  leg_cart _ := cart ..
  map_cart _ _ := cart ..
  comm _ a := comp n d (c.comm a)
  trans _ a b := comp n d (c.trans a b)

end Standard

variable [Nonempty ι] [IsDirectedOrder ι]

set_option backward.isDefEq.respectTransparency.types false in
lemma term_coil (d : ℤ) {M : ModuleCat.{0} c.top} (h : FiniteProjective c.top M) :
    Nonempty (Coil c (single M d)) := by
  obtain ⟨n, i, p, hp⟩ := h.exists_split_fin
  let u : ArrK (single M d) (term c.top n d) := vhit (singleMap i d)
  let v : ArrK (term c.top n d) (single M d) := vhit (singleMap p d)
  have uv : u ≫ₐ v = (complexes k).id _ := (vhit_comp ..).trans (congrArg vhit (Map.ext hp))
  let F := fixed c n d
  obtain ⟨x, e⟩ := F.lift F c.self (x := v ≫ₐ u) rfl
  have t : x.top ≫ₐ x.top = x.top := by
    rw [e, Fluid.assoc, ← Fluid.assoc _ u, uv, Fluid.id_comp]
  obtain ⟨j, hj, ew, hj'⟩ := (F.ev.and (x.ev.and
    ((x.trans x).detect x (fun _ => rfl) t))).exists
  obtain ⟨P, a, b, hP, ha, hb, ab, ba⟩ := single_split (F.perf hj) (x.base j) hj'
  obtain ⟨z, -⟩ := Coil.seed hP h (x := a ≫ₐ F.leg j ≫ₐ v)
    (by rw [base_comp, ha, base_comp]; rfl)
    (cart_retract (F.leg_cart hj) ha hb rfl rfl ab uv
      (by erw [ba, ew.1, e]))
  exact ⟨z⟩

end Spins

set_option backward.isDefEq.respectTransparency.types false in
public lemma Canal.spin [Nonempty ι] [IsDirectedOrder ι]
    (c : Canal k ι) {P : BComplex c.top} (hp : P.IsPerf) : Nonempty (Coil c P) := by
  refine generate (fun X => Nonempty (Coil c X)) ?_ ?_ P
    (fun n => Spins.term_coil _ (term_perf hp n))
  · rintro A B f h ⟨a⟩
    obtain ⟨i, hi⟩ := a.ev.exists
    have hb := a.perfect.equiv (LinearEquiv.ofBijective _ h)
    obtain ⟨b, -⟩ := Coil.seed (a.perf hi) hb
      (x := a.leg i ≫ₐ vhit f) (by rw [base_comp, a.base_leg]; rfl)
      ((a.leg_cart hi).comp ((vhit_cart _).mpr (isEqv_of_bijective h)))
    exact ⟨b⟩
  · rintro A B f ⟨a⟩ ⟨b⟩
    obtain ⟨x, e⟩ := a.lift b c.self (x := vhit f) rfl
    obtain ⟨i, ha, hb, w, -⟩ := (a.ev.and (b.ev.and x.ev)).exists
    obtain ⟨g, h⟩ := exists_vhit _ (x.base i)
    rw [e, h] at w
    obtain ⟨z, bz, cz, -⟩ := carry_cone (a.perf ha) (b.perf hb)
      a.perfect b.perfect (a.base_leg i) (b.base_leg i) (a.leg_cart ha) (b.leg_cart hb) w
    obtain ⟨q, -⟩ := Coil.seed ((b.perf hb).prod (a.perf ha)) (b.perfect.prod a.perfect) bz cz
    exact ⟨q⟩

end Net.K
end OAI.NumberTheory.Langlands.AG
