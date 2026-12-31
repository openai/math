module

public import OAI.NumberTheory.Langlands.AG.Bind
import OAI.NumberTheory.Langlands.AG.SpaceResidue

/-!
# Toolkit for descent in WK
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Fluid.Cover BComplex Space

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {X Y Z : Space k} {G : GD X} {H : GD Y}

namespace Net.K
variable {P : BComplex A} {Q : BComplex B}

lemma into_zero (h : Q.IsZero) {a b : ArrK P Q} (e : ⌊a⌋ₐ = ⌊b⌋ₐ) : a = b := by
  obtain ⟨φ, g, rfl⟩ := hit_repr b
  obtain ⟨f, rfl⟩ := exists_hit a (φ := φ) e
  exact (hit_eq φ).mpr ((Rel.pre h f).trans ((rel_ext fun _ => rfl).trans (Rel.pre h g).symm))

lemma from_zero (h : P.IsZero) {a b : ArrK P Q} (e : ⌊a⌋ₐ = ⌊b⌋ₐ) : a = b := by
  obtain ⟨φ, g, rfl⟩ := hit_repr b
  obtain ⟨f, rfl⟩ := exists_hit a (φ := φ) e
  exact (hit_eq φ).mpr ((Rel.post h f).trans
    ((rel_ext fun _ => (map_zero f.m).trans (map_zero g.m).symm).trans (Rel.post h g).symm))

set_option backward.isDefEq.respectTransparency.types false in
lemma cart_zero {a : ArrK P Q} (c : Cart a) (h : P.IsZero) : Q.IsZero :=
  vhit_eq.mp (c.ext rfl (from_zero h (by simp [vhit])))

lemma cart_zero_field (p : P.IsPerf) (ha : IsField A) (hb : IsField B)
    {a : ArrK P Q} (c : Cart a) (h : Q.IsZero) : P.IsZero := by
  let := ha.toField
  let := hb.toField
  have ff : FF ⌊a⌋ₐ := by
    let := (ring ⌊a⌋ₐ).toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat A B))
  let t : FlatCover A :=
    { I := Unit
      B _ := B
      f _ := ⌊a⌋ₐ
      flat _ := ff
      cover _ := ⟨(), ⊥, Subsingleton.elim ..⟩ }
  refine (send_eq_iff (𝟙 A)).mp (eq_cover t (fun _ => post_bc p a rfl rfl ff c) fun _ =>
    launch_injective (into_zero h rfl))

end Net.K
open Net.K

namespace WPerf
variable {P Q R P' Q' R' : WPerf X G.steps} {s : Set X.Pt}

lemma net_symm (i : P.Iso Q) : Q.Iso P :=
  like_iff.mp (like_iff.mpr i).symm

lemma net_trans (i : P.Iso Q) (j : Q.Iso R) : P.Iso R :=
  like_iff.mp ((like_iff.mpr i).trans (like_iff.mpr j))

lemma net_refl (P : WPerf X G.steps) : P.Iso P :=
  like_iff.mp (Like.refl _)

lemma net_triangle (t : P.Triangle Q R) (i : P.Iso P') (j : Q.Iso Q') (l : R.Iso R') :
    P'.Triangle Q' R' :=
  round_iff.mp ((round_iff.mpr t).move P.whole Q.whole P'.whole Q'.whole
    (like_iff.mpr i) (like_iff.mpr j) (like_iff.mpr l))

lemma net_supp (i : P.Iso Q) (h : P.Supp s) : Q.Supp s := by
  obtain ⟨_, c⟩ := like_iff.mpr i
  exact fun _ k x p n => cart_zero (c.cart x) (h k x p n)

lemma net_pull {f : Y ⟶ X} (a : H.Map G f) (h : P.Iso Q) :
    (P.pullF a.steps).Iso (Q.pullF a.steps) := by
  obtain ⟨i, e⟩ := h
  exact ⟨i.pullF a.steps, fun _ => e _⟩

lemma supp_fpqc {f : Y ⟶ X} (hf : FpqcSurj f)
    (test : ∀ ⦃A : CommAlgCat.{0} k⦄ (_ : IsField A) (y : Y A) (q : PrimeSpectrum A),
      ptMap f (point y q) ∉ s → (P.obj (f.app y)).IsZero) :
    P.Supp s := by
  intro A ha x p n
  obtain ⟨c, h⟩ := hf x
  obtain ⟨i, q, rfl⟩ := c.cover p
  let φ := c.f i ≫ toResidue q
  obtain ⟨y, e⟩ := h i (toResidue q)
  have hb : IsField (residueAlg q) := Field.toIsField _
  refine cart_zero_field (P.perf x) ha hb (P.whole.cart (G.jump φ e.symm))
    (test hb y ⊥ ?_)
  rw [ptMap_point, e, point_map, primeMap_comp, primeMap_toResidue]
  exact n

end WPerf
end OAI.NumberTheory.Langlands.AG
