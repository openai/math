module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Stack
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Rolling coordinates into a Layout
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

open Preadditive bipro

section

variable {L R T : Ac.{0}} {A : L} {B : R}
    (W : Rack B) (P : BiAF L R T) {K : Type} [Fintype K] {C : K → L}

abbrev Rack.layout : Layout B where
  Λ := W.J
  D := bipro W.D
  r := lift W.via
  e j := proj W.D j ≫ₐ incl W.D j

lemma Rack.layout_valid {d : ℕ} (h : Fintype.card W.J ≤ 2 ^ d) :
    W.layout.Valid d :=
  ⟨h, fun _ => by simp [layout], fun i j h => by simp [layout, incl_proj_ne_seq W.D h]⟩

def reading (l : ∀ i, W.J → Mor A (C i)) : Mor (P A B) (P (bipro C) W.layout.D) :=
  ∑ j, P.map (lift (fun i => l i j)) (W.layout.r ≫ₐ W.layout.e j)

lemma reading_proj (l : ∀ i, W.J → Mor A (C i)) (i : K) (j : W.J) :
    reading W P l ≫ₐ P.map (proj C i) (proj W.D j) =
      P.map (l i j) (W.via j) := by
  classical
  simp only [reading, Rack.layout, Mor.sum_seq, lift_proj_seq, ← P.map_seq, lift_proj,
    Mor.seq_assoc]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro j' _ h
    rw [incl_proj_ne _ h, Mor.seq_zero]
    exact zeroFirst P.flip _

lemma roll_legs : ∑ i, ∑ j, P.map (proj C i) (proj W.D j) ≫ₐ
    P.map (incl C i) (incl W.D j) = aid _ := by
  have hw : ∑ j, P.map (aid (bipro C)) (proj W.D j ≫ₐ incl W.D j) = aid _ :=
    show ∑ j, (P.left (bipro C)).map _ = _ from by
      rw [← AF.map_sum, total, AF.map_aid]
      rfl
  have hc : ∑ i, P.map (proj C i ≫ₐ incl C i) (aid (bipro W.D)) = aid _ :=
    show ∑ i, (P.right (bipro W.D)).map _ = _ from by
      rw [← AF.map_sum, total, AF.map_aid]
      rfl
  have step := congrArg₂ Mor.seq hc hw
  rw [Mor.sum_seq] at step
  simpa only [Mor.seq_sum, ← P.map_seq, Mor.seq_aid, Mor.aid_seq] using step

end

variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}


lemma zero_of_zero_coords (W : Rack F.B) {K : Type} [Fintype K] {C : K → P.Left}
    {Z : Y.Act} (b : Z ⟶ (P.op (bipro C) W.layout.D).1)
    (z : ∀ i j, (Y.P I).rk f (b ≫ (P.op.map (proj C i) (proj W.D j)).unheart) ≤ 0) :
    (Y.P I).rk f b ≤ 0 := by
  have legs : ∑ i, ∑ j, (P.op.map (proj C i) (proj W.D j)).unheart ≫
      (P.op.map (incl C i) (incl W.D j)).unheart = 𝟙 _ :=
    congrArg Mor.unheart (roll_legs W P.op)
  rw [← Category.comp_id b, ← legs, comp_sum]
  refine (rank_sum_le ..).trans (Finset.sum_nonpos fun i _ => ?_)
  rw [comp_sum]
  refine (rank_sum_le ..).trans (Finset.sum_nonpos fun j _ => ?_)
  rw [← Category.assoc]
  exact ((Y.P I).rk_comp_le_left ..).trans (z i j)


/-- Pack to layout, producing exactly the rank witness requested in Sees. -/
lemma Hears.roll {V : X.Act} {p : Cooled G X V} {W : Rack F.B} {σ : h.Index}
    {tests : (E.S ⟶ E.S) → Prop} {η c : ℝ}
    (hp : Hears F W p σ tests η c) (he : 0 ≤ η)
    (ι : Type) [Fintype ι] (m : ι → (E.S ⟶ E.S)) (hm : ∀ i, tests (m i)) :
    ∃ (C : P.Left) (l : ι → W.layout.Λ → Mor (F.A σ ⟨_,p⟩) C), P.rank C ≤ c ∧
      ∀ (Z : Y.Act) (g : ι → (Z ⟶ (P.op (F.A σ ⟨_,p⟩) F.B).1)),
        |(Y.P I).rk f (∑ k, g k ≫ clause F p σ (m k)) -
        (Y.P I).rk f (∑ k, g k ≫ (∑ j,
          P.op.map (l k j) (W.layout.r ≫ₐ W.layout.e j)).unheart)| ≤ η := by
  obtain ⟨K,k,C,l,c,h⟩ := hp
  refine ⟨bipro C, fun k j => lift (fun i => l (m k) i j), ?_, ?_⟩
  · rw [Length.apply_bipro]
    exact c
  intro Z g
  let a := ∑ k, g k ≫ clause F p σ (m k)
  let b := ∑ k, g k ≫ (reading W P.op (l (m k))).unheart
  change |(Y.P I).rk f a - (Y.P I).rk f b| ≤ _

  have ee {Z'} (v : Z' ⟶ Z) (i : K) (j : W.J) :
      (v ≫ b) ≫ (P.op.map (proj C i) (proj W.D j)).unheart =
        ∑ k, (v ≫ g k) ≫ (P.op.map (l (m k) i j) (W.via j)).unheart := by
    unfold b
    rw [comp_sum, sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Category.assoc]
    have t := reading_proj W P.op (l (m k)) i j
    rw [← Mor.unheart_seq, t]
  have ee' {Z'} (v : Z' ⟶ Z) :
      v ≫ a = ∑ k, (v ≫ g k) ≫ clause F p σ (m k) := by
    unfold a
    simp only [comp_sum, Category.assoc]
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    refine priceGap _ _ b a η fun _ v hv => ?_
    rw [ee']
    exact (h ι m hm _ (fun k => v ≫ g k)).2 fun i j => (ee v i j).symm.trans (by rw [hv, zero_comp])
  · rw [sub_le_iff_le_add']
    refine priceGap _ _ a b η fun _ v hv => le_trans (zero_of_zero_coords W _ fun i j => ?_) he
    rw [ee]
    exact (h ι m hm _ (fun k => v ≫ g k)).1 ((ee' v).symm.trans hv) i j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
