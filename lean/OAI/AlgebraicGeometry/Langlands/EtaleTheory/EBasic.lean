module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.EProduct
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Elementary
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Focus
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Basic laws and support -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- An element of the rational kernel is a multiple of an element of the integral kernel. -/
lemma Tower.Hom.clear_kernel {A B : Tower ℓ} (f : A.Hom B) {x : A.Q} (h : f.Q x = 0) :
    ∃ (a : ℚ_[ℓ]), ∃ y, x = a • A.of y ∧ f.lim y = 0 := by
  obtain ⟨n,y,e⟩ := Tower.clear x
  have z : B.of (f.lim y) = 0 := by rw [← Q_of,← e,map_nsmul,h,smul_zero]
  obtain ⟨m,hm⟩ := (of_eq_zero _).mp z
  refine ⟨(((ℓ^(m+n) : ℕ) : ℚ_[ℓ]))⁻¹, (ℓ^m : ℕ) • y, ?_, by rwa [map_nsmul]⟩
  rw [map_nsmul, ← e, ← mul_smul, ← pow_add,
    ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], inv_smul_smul₀]
  exact_mod_cast pow_ne_zero _ (NeZero.ne ℓ)

lemma Mu.Wheel.inv {X : Spc} (w : Mu.Wheel X ℓ) : InvertibleOn X ℓ :=
  (w.b 0).inv.of_dvd (dvd_pow_self _ (by decide))

namespace RAdic

variable {K : Type} [Field K] [Concrete]

lemma proper_pull (w : Mu.Wheel (spec K) ℓ) {X Y : Over (spec K)}
    (hx : Proper X.hom) (hy : Proper Y.hom) (f : X ⟶ Y) (x) :
    pull etale ℓ f.left 2 (chern w Y x) = chern w X (Pic.pull f.left x) := by
  have := hx.finiteType.noetherian
  have := hy.finiteType.noetherian
  exact pull_chern w f x

lemma basic [ProperAdic] [ProperConstructible] [ProperBC] [IsAlgClosed K]
    (w : Mu.Wheel (spec K) ℓ) : (theory (chern w)).Basic where
  point := point ℓ _ originK_split
  connected _ _ := connected ℓ
  disjoint {_} _ {_ _ f} _ _ h :=
    pieces ℓ (fun i => (f i).left) h.openImm (fun _ _ => h.disjoint) h.cover
  kunneth hx hy _ sq := product w.inv hx.proper hy.proper sq
  pull_c hx hy := proper_pull w hx.proper hy.proper

omit [Concrete] in
lemma cup_zero [IntegralBC] {X Z U : Spc} [IsScheme X]
    {i : Z ⟶ X} {j : U ⟶ X} (hi : ClosedImm i) (hj : OpenImm j)
    (cover : ∀ x, x ∈ Set.range (ptMap i) ∨ x ∈ Set.range (ptMap j))
    {r s t} (e : r+s=t)
    {x : alg etale ℓ X r} {y : alg etale ℓ X s}
    (hx : pull etale ℓ i r x = 0) (hy : pull etale ℓ j s y = 0) :
    (alg etale ℓ X).cup e x y = 0 := by
  obtain ⟨_,x,rfl,h⟩ := (intPull etale ℓ i r).clear_kernel hx
  obtain ⟨_,y,rfl,g⟩ := (intPull etale ℓ j s).clear_kernel hy
  have z : (intCup etale ℓ X e).lim x y = 0 := Tower.lim.ext' fun n =>
    (Sh.residueMul etale X (ℓ^(n+1))).cup_zero hi hj cover e
      (congrArg (fun a => a.val n) h) (congrArg (fun a => a.val n) g)
  rw [cup,map_smul,map_smul,LinearMap.smul_apply,Tower.Pair.Q_of,z,map_zero,smul_zero,smul_zero]

lemma support [IntegralBC] (w : Mu.Wheel (spec K) ℓ) {X Z : Over (spec K)}
    (hx : Proper X.hom) {i : Z ⟶ X} {s : QIdeal.Stamp X.left}
    (hi : s.ideal.Defines i.left) :
    (theory (chern w)).Kills i s := by
  have := hx.finiteType.noetherian
  let j := (X.left.onSet s.ideal.good).ι
  have hj : OpenImm j := openImm_onSet s.ideal.isOpen_good
  have r : Set.range (ptMap j) = _ := range_ptMap_onSet _
  intro _ _ e x h
  refine cup_zero hi.closedImm hj (fun y => ?_) e h ?_
  · rw [hi.pt_range,r]
    exact em _
  have := hj.locNoetherian
  change pull etale ℓ j 2 ((w.pull X.hom).c s.L.cls) = 0
  rw [Mu.Wheel.c_pull,s.pull_cls_eq_zero _ r.le,map_zero]

end RAdic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
