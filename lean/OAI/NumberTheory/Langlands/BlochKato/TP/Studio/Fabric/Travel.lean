module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Netpins

/-!
# Comparing jet cuts by perch sections
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC Horizontal

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D)

variable {F} {a m b : D}

/-- Test a jet by a perch section. -/
def Sight (x : (F.slot {a} 0).cycles 0) (m : D) (v : F.W b) : Prop :=
  ∀ e : F.To {a} 0 {m} b, e.map.cycles 0 x = F.castZ _ _ v

variable (F)

lemma barb_global (p : F.Pos) (ha : 0 ≤ a)
    {x : (F.slot {a} 0).cycles 0} (hx : barb F a x = 0) :
    ∃ f, x = F.castZ _ _ f := by
  rw [barb_def _ ha] at hx
  obtain ⟨y,hy⟩ := ((pinShort F ha).exact_H_δ _ _ _ _).mp hx
  obtain ⟨z,rfl⟩ := ((F.rf ∅ 0).quasi_of_bijective (F.rf_empty_bij _) 0).2 y
  obtain ⟨z,rfl⟩ := (p.w _).bij.2 z
  obtain ⟨f,rfl⟩ := (F.Wcycles _).surjective z
  rw [Hom.H_mkH,Hom.H_mkH] at hy
  exact ⟨f,(p.slot _ _).inj hy.symm⟩

omit [IsOrderedAddMonoid D] in
private lemma show_inj (hm : 0 ≤ m) (vz : F.W (b-m) = ⊥) :
    Injective (F.castZ {m} b) := by
  rw [injective_iff_map_eq_zero]
  intro v e
  apply Subtype.ext
  change v.val ∈ (⊥ : Submodule R F.A)
  rw [← vz]
  have den := (F.rf_zero _ _ _).mp (congrArg Subtype.val e)
  rw [F.den_singleton hm] at den
  exact ⟨den,v.2.2⟩

variable {F} {x : (F.slot {a} 0).cycles 0} {v : F.W b}

/-- The critical perch total is global whenever the jet boundary
dies on projection to that cut. -/
lemma Sight.lift (h : F.Sight x m v) (p : F.Pos) (hm : 0 ≤ m)
    (ha : m ≤ a) (hb : 0 ≤ b) (vz : F.W (b-m) = ⊥)
    (dies : (F.up ∅ (neg_le_neg ha)).H 1 (barb F a x) = 0) :
    ∃ w : F.W 0, w.val = v.val := by
  rw [← barb_natural _ hm ha] at dies
  obtain ⟨w,e⟩ := F.barb_global p hm dies
  have r : F.castZ {m} b ⟨w,F.W_mono hb w.2⟩ = F.castZ _ _ v := by
    change (F.to_up {m} hb).map.cycles 0 (F.castZ _ _ w) = _
    rw [← e]
    exact (Subtype.ext ((pin_descent F hm ha).map_trans (F.to_up _ hb) _)).trans
      (h ((pin_descent F hm ha).trans (F.to_up _ hb)))
  exact ⟨w,congrArg Subtype.val (F.show_inj hm vz r)⟩

variable {a' m' b' : D} {x' : (F.slot {a'} 0).cycles 0} {v' : F.W b'}

/-- Sight after lowering the perch, given compatible perch sections. -/
lemma Sight.lower (h : F.Sight x' m' v') (hm : 0 ≤ m)
    (mm : m ≤ m') (ma : m' ≤ a') (hb : 0 ≤ b) (bb : b ≤ b')
    (mon : F.Monic {m} b')
    (gap : v'.val - v.val ∈ F.W (b'-m)) (e : F.To {a'} 0 {a} 0) :
    F.Sight (e.map.cycles 0 x') m v := by
  intro t
  have d₁ := (pin_descent F (hm.trans mm) ma).trans (F.to_up _ (hb.trans bb))
  have d₂ : F.To {m'} b' {m} b' := ⟨le_rfl, by
    rw [F.den_singleton hm, F.den_singleton (hm.trans mm)]
    exact F.mono (sub_le_sub_left mm _)⟩
  apply Subtype.ext
  apply mon.inj_of bb (le_add_of_nonneg_left hb)
  change (F.to_up _ bb).map.f (t.map.f (e.map.f x'.val)) =
    (F.castZ _ _ ⟨v, F.W_mono bb v.2⟩).val
  rw [t.map_trans,e.map_trans, ← d₁.map_trans d₂]
  have j : d₁.map.f x'.val = _ := congrArg Subtype.val (h d₁)
  rw [j]
  apply congrArg Subtype.val (a₁ := F.castZ {m} b' v')
  rw [← sub_eq_zero, ← map_sub]
  apply Subtype.ext
  apply (F.rf_zero ..).mpr
  rw [F.den_singleton hm]
  exact gap.1

omit [IsOrderedAddMonoid D] in
lemma Sight.sum {ι : Type} [Fintype ι] {x : ι → (F.slot {a} 0).cycles 0} {v : ι → F.W b}
    (h : ∀ i, F.Sight (x i) m (v i)) :
    F.Sight (∑ i, x i) m (∑ i, v i) := by
  intro e
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h i e

namespace Netpins

variable {ι : Type} [Fintype ι] {m b : ι → D}
variable (n : F.Netpins a m b)

def weave : (∀ i, F.W (b i)) →ₗ[R] (F.slot {a} 0).cycles 0 :=
  n.cycles.symm.toLinearMap.comp (LinearMap.pi fun i =>
    (F.castZ {m i} (b i)).comp (LinearMap.proj i))

lemma weave_sight (v) (i) : F.Sight (n.weave v) (m i) (v i) :=
  fun _ => n.test_collect _ i

include n

lemma ext_sight {x y : (F.slot {a} 0).cycles 0} {v : ∀ i, F.W (b i)}
    (h : ∀ i, F.Sight x (m i) (v i))
    (k : ∀ i, F.Sight y (m i) (v i)) : x = y :=
  Subtype.ext (n.sep fun i => congrArg Subtype.val ((h i (n.test i)).trans (k i (n.test i)).symm))

end Netpins
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
