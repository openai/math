module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Lens.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.AuroraDisk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Outside

/-!
# Disk charts off finitely many places
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open PowerSeries Filter Real
open scoped Classical

namespace Lens

variable {P : Pencil} {e : P.Lens} {v : AbsPlace}

/-- Integral at two pairs of points, and nearby. -/
private def Close (v : AbsPlace) (a b : Qbar) : Prop :=
  v.abs a ≤ 1 ∧ v.abs b ≤ 1 ∧ v.abs (a-b) < 1

private def Shines (v : AbsPlace) (f : e.R) : Prop :=
  ∀ x y z, e.Normal x v → e.Normal y v → e.Normal z v →
    P.chord v x y < 1 → P.chord v x z < 1 →
    Close v (e.value x x f) (e.value y z f)

private lemma close_add (hv : ¬ v.IsArch) {a b c d}
    (h : Close v a b) (k : Close v c d) : Close v (a+c) (b+d) :=
  ⟨(NA.add hv ..).trans (max_le h.1 k.1),
   (NA.add hv ..).trans (max_le h.2.1 k.2.1),
   by rw [add_sub_add_comm]
      exact (NA.add hv ..).trans_lt (max_lt h.2.2 k.2.2)⟩

private lemma close_mul (hv : ¬ v.IsArch) {a b c d}
    (h : Close v a b) (k : Close v c d) : Close v (a*c) (b*d) :=
  ⟨by rw [map_mul]; exact (mul_le_of_le_one_left (v.abs.nonneg _) h.1).trans k.1,
   by rw [map_mul]; exact (mul_le_of_le_one_left (v.abs.nonneg _) h.2.1).trans k.2.1,
   (NA.mul_sub hv h.1 k.2.1 (le_max_left ..) (le_max_right ..)).trans_lt
     (max_lt h.2.2 k.2.2)⟩

private lemma shines (full : P.IsFull) (f : e.R) :
    ∀ᶠ v in outside, Shines v f := by
  have key {v : AbsPlace} (hv : ¬ v.IsArch) {x y} (hx : e.Normal x v) (hy : e.Normal y v)
      (h : P.chord v x y < 1) (i) : Close v (e.c x i) (e.c y i) := by
    rw [hx.c_eq, hy.c_eq]
    exact ⟨P.abs_coord v hv .., P.abs_coord v hv .., (full.lip_coord hv ..).trans_lt h⟩
  induction f using e.R_induction with
  | right i =>
    filter_upwards [outside.nonarch] with v hv x y z hx hy hz _ h
    exact key hv hx hz h i
  | left i =>
    filter_upwards [outside.nonarch] with v hv x y z hx hy hz h _
    rw [value_left, value_left]; exact key hv hx hy h i
  | scalar a =>
    filter_upwards [outside.abs_le a] with v hv x y z hx hy hz h _
    rw [AlgHom.commutes, AlgHom.commutes]
    exact ⟨hv,hv,by simp⟩
  | add f k hf hk =>
    filter_upwards [outside.nonarch,hf,hk] with v hv hf hk x y z hx hy hz h1 h2
    rw [map_add, map_add]
    exact close_add hv (hf _ _ _ hx hy hz h1 h2) (hk _ _ _ hx hy hz h1 h2)
  | mul f k hf hk =>
    filter_upwards [outside.nonarch,hf,hk] with v hv hf hk x y z hx hy hz h1 h2
    rw [map_mul, map_mul]
    exact close_mul hv (hf _ _ _ hx hy hz h1 h2) (hk _ _ _ hx hy hz h1 h2)

private lemma chord_le {x y} (full : P.IsFull) (hv : ¬ v.IsArch) (r : ℝ)
    (h : ∀ i, v.abs (P.coord v x i - P.coord v y i) ≤ r) :
    P.chord v x y ≤ r := by
  obtain ⟨a,b,he⟩ := (full.chord_formula hv x y).2
  rw [← he, wedge, mul_comm (P.coord v x b)]
  exact NA.mul_sub hv (P.abs_coord v hv ..) (P.abs_coord v hv ..)
    (h _) (by rw [NA.flip]; exact h _)


private lemma reflects {g : e.Guide} {x i}
    (full : P.IsFull) (hv : ¬ v.IsArch)
    (hx : e.Normal x v) (hi : g.Picked x i v)
    (hB : Shines v (g.B i)) (hS : ∀ j, Shines v (g.S i j))
    {y z} (hy : e.Normal y v) (hz : e.Normal z v)
    (h1 : P.chord v x y < 1) (h2 : P.chord v x z < 1) :
    e.value y z (g.B i) ≠ 0 ∧
    v.abs (e.c z i - e.c y i) = P.chord v z y := by
  have hb := hB x y z hx hy hz h1 h2
  have low : 1 ≤ v.abs (g.b x i) := by
    have h := hi.2
    rwa [Pole.H_inl, _root_.ite_eq_right hv, mul_zero, exp_zero, map_inv₀,
      inv_le_one₀ (v.abs.pos hi.1)] at h
  have eq := NA.eq hv (hb.2.2.trans_le low)
  replace eq := eq.trans (hb.1.antisymm low)
  refine ⟨fun h ↦ zero_ne_one (by rwa [h,map_zero] at eq), le_antisymm ?_ ?_⟩
  · rw [hz.c_eq, hy.c_eq]; exact full.lip_coord hv ..
  refine chord_le full hv _ (fun j ↦ ?_)
  have e1 := congrArg (v.abs ∘ e.value y z) (g.relation i j)
  simp only [Function.comp_apply,map_mul,value_delta,eq,one_mul] at e1
  rw [← hz.c_eq, ← hy.c_eq, e1]
  exact mul_le_of_le_one_right (v.abs.nonneg _) (hS j x y z hx hy hz h1 h2).2.1


private lemma charter (full : P.IsFull) (hv : ¬ v.IsArch)
    (g : e.Guide) (a : e.View) (hx : e.Normal a.x v)
    (near : ∀ y, P.chord v a.x y < 1 →
      ∃ hy : P.uVal y e.edge ≠ 0, e.Normal ⟨y,hy⟩ v)
    (hi : g.Picked a.x a.i v)
    (hB : Shines v (g.B a.i)) (hS : ∀ j, Shines v (g.S a.i j))
    (whole : ∀ k s, P.At k s → P.WholeAt v s → ∀ j, v.abs (coeff j (a.series k s)) ≤ 1) :
    Nonempty (P.Disk v a.x) := by

  let T := e.diff a.x a.i
  have val {z} (hz : e.Normal z v) :
      P.nVal v P.very z T = e.c z a.i - e.c a.x a.i := by
    dsimp only [T, diff]
    rw [map_sub, map_smul, ← hz.constant P.very (e.edge^P.very), raw_pow, map_one,
      smul_eq_mul, mul_one, hz.c_eq]
    rfl
  refine ⟨{
    E := e.edge
    T := T
    at_E := e.at_edge
    at_T := (P.at_star _).sub ((e.at_pow _).smul _)
    whole_E := P.whole_uMon v _
    whole_T := by
      unfold T diff
      rw [hx.c_eq]
      exact (P.whole_uMon v _).sub hv
        (((P.whole_uMon v _).pow hv _).smul (P.abs_coord v hv ..))
    expansion := a.series
    mul := a.series_mul
    one := by simp [View.series_eq,raw_eq]
    expansion_E := a.series_edge
    expansion_T := by simp [T, a.series_diff]
    constant := fun k s ↦ by rw [View.series_eq,View.constant_turn,hx.constant]
    order := a.order
    integral := fun h hw ↦ whole _ _ h hw
    cost := ?_
    val_E := fun y hy ↦ by
      obtain ⟨hy0,h⟩ := near y hy
      exact (e.normal_iff ⟨y, hy0⟩ v).mp h
    isometry := fun {y z} hy hz ↦ ?_
    simple := fun {y} hy ↦ ?_
  }⟩
  · obtain ⟨p,hp,F,h⟩ := g.coarse a hi.1
    refine ⟨F,p.pin,p.isPin_pin,?_,fun n j m w ↦ ?_⟩
    · exact Pole.pin_nonneg hp
    · rw [Pole.pin_inl, add_comm (n:ℝ) j]
      exact h n j m w
  · obtain ⟨_,hY⟩ := near y hy
    obtain ⟨_,hZ⟩ := near z hz
    rw [val hY,val hZ, sub_sub_sub_cancel_right]
    exact (reflects full hv hx hi hB hS hZ hY hz hy).2
  · obtain ⟨hy0,hY⟩ := near y hy
    have h := (reflects full hv hx hi hB hS hY hY hy hy).1
    rw [val hY, sub_smul]
    unfold T diff
    rw [sub_sub_sub_cancel_right]
    exact e.order_diff _ (g.regular full (x := ⟨y,hy0⟩) (i := a.i) h)

end Lens

open Lens in
lemma lit {P : Pencil} (full : P.IsFull) :
    ∀ᶠ v in outside, ∀ x, Nonempty (P.Disk v x) := by
  let g (e : P.Lens) := (e.guide full).some
  obtain ⟨q,_,hq⟩ := sharp g
  have bs : ∀ᶠ v in outside, ∀ e i, Shines v ((g e).B i) ∧
      ∀ j, Shines v ((g e).S i j) :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦
      (shines full _).and (eventually_all.mpr (fun _ ↦ shines full _))
  filter_upwards [outside.nonarch, outside.pole q, bs] with v hv hzero hb x
  obtain ⟨e, hnear⟩ := normal_near full hv x
  obtain ⟨hx, hn⟩ := hnear x (by simp)
  obtain ⟨i,hi⟩ := (g e).pick ⟨x,hx⟩ v
  let a : e.View := ⟨⟨x,hx⟩,i,(g e).regular full hi.1⟩
  refine charter full hv (g e) a hn hnear hi (hb e i).1 (hb e i).2 ?_
  obtain ⟨F, hF, hm⟩ := (hq.and (Level.eventually_mem_all (e.c a.x))).exists
  intro k s hs hw j
  apply (hs.linear_le (coeff j ∘ₗ a.series k) v zero_le_one ?_).trans
  · rw [one_mul]; exact hw.l1_le hv
  · intro m
    simpa [hzero, Pole.H_inl, hv] using (hF _ le_rfl e a v hm hn hi 1 ⟨zero_lt_one,le_rfl⟩ k j m).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
