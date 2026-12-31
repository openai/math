module

public import OAI.Geometry.PlaneColoring.Atlas.SkeletonStable
public import OAI.Geometry.PlaneColoring.CarrierSampling
public import OAI.Geometry.PlaneColoring.Post.Star.CarrierStar

/-!
# The cyclic shifts and opposition at centers

An edge out of a center has a preferred triangular system: take the
oriented dart reading that edge in the forward direction. Rotation goes to
its third tile. Opposition is characterized by the near relation among
neighbors of the center. We first define these transformations combinatorially
and then verify them on indexed radial fans.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring

namespace Atlas
variable (A : Atlas)

/-- Any dart at a stable center authentically bounds a triangle. -/
structure OnFan (c v u : A.Tile) (f : A.Sys) : Prop where
  edge : A.Edge c v
  last : A.Edge c u
  rim : A.Edge v u
  inc (w) : A.Inc f w ↔ w = c ∨ w = v ∨ w = u
  wt : A.wt f c v = 1 ∧ A.wt f c u = -1

theorem onFan (j) (i) (h : A.CenterS (A.corner j i)) :
    A.OnFan (A.corner j i) (A.corner j (i+1)) (A.corner j (i+2)) (A.sys j) := by
  have single k (e : A.sys k = A.sys j) : k = j := (A.center_single h.1 e.symm).symm
  have lnk k : A.Link (A.corner j k) (A.corner j (k+1)) :=
    A.through_link (A.center_through h.1 _)
  have cyc : i+2+1 = i := (by decide : ∀ i : Fin 3, i+2+1 = i) i
  have cv : A.Edge (A.corner j i) (A.corner j (i+1)) := ⟨lnk _,h.2⟩
  have cu : A.Edge (A.corner j i) (A.corner j (i+2)) :=
    ⟨by simpa only [cyc] using A.link_symm (lnk (i+2)), h.2⟩
  refine ⟨cv,cu,⟨?_,(A.edge_symm cv).2⟩,?_,?_⟩
  · rw [show i+2 = i+1+1 from (add_assoc i 1 1).symm]
    exact lnk _
  · intro w
    constructor
    · rintro ⟨⟨k,e,r,rfl⟩,_⟩
      rw [single _ e]
      rcases (by decide : ∀ r i : Fin 3, r=i ∨ r=i+1 ∨ r=i+2) r i with h|h|h <;> simp [h]
    · rintro (rfl|rfl|rfl)
      · exact ⟨A.occurs_corner _ _,h.2⟩
      · exact ⟨A.occurs_corner _ _,(A.edge_symm cv).2⟩
      · exact ⟨A.occurs_corner _ _,(A.edge_symm cu).2⟩
  · have last := A.net_single j single (i+2)
    rw [cyc] at last
    simp only [wt, ite_eq_left h.2, A.net_single j single i, true_and]
    rw [A.net_anti,last]

theorem edge_at {c v f} (h : A.CenterS c) (hc : A.Inc f c) (hv : A.Inc f v) (hne : c ≠ v) :
    A.Edge c v := by
  obtain ⟨⟨j,rfl,i,rfl⟩,_⟩ := hc
  have fan := A.onFan j i h
  rcases (fan.inc _).mp hv with rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact fan.edge
  · exact fan.last

/-- A directed radial edge. -/
def Ray (c v : A.Tile) : Prop := A.CenterS c ∧ A.Edge c v

def arrow {c v} (h : A.Ray c v) : A.D := h.2.1.choose

theorem arrow_src {c v} (h : A.Ray c v) : A.src (A.arrow h) = c := h.2.1.choose_spec.2.1

theorem arrow_tgt {c v} (h : A.Ray c v) : A.tgt (A.arrow h) = v := h.2.1.choose_spec.2.2

def turn (c v : A.Tile) : A.Tile := by classical
  exact if h : A.Ray c v then A.corner (A.arrow h).1 ((A.arrow h).2+2) else v

def face (df : A.Sys) (c v : A.Tile) : A.Sys := by classical
  exact if h : A.Ray c v then A.sys (A.arrow h).1 else df

theorem turn_fixed {c v} (h : ¬ A.Ray c v) : A.turn c v = v := by simp [turn,h]

private theorem arrow_fan {c v} (h : A.Ray c v) :
    A.OnFan c v (A.turn c v) (A.sys (A.arrow h).1) := by
  have src : A.corner _ _ = c := A.arrow_src h
  have tgt : A.corner _ _ = v := A.arrow_tgt h
  have fan := A.onFan (A.arrow h).1 (A.arrow h).2 (by rw [src]; exact h.1)
  rw [turn, dite_eq_left h]
  rwa [src,tgt] at fan

theorem face_fan (df) {c v} (h : A.Ray c v) :
    A.OnFan c v (A.turn c v) (A.face df c v) := by
  rw [face, dite_eq_left h]
  exact A.arrow_fan h

theorem turn_neighbor {c v} (h : A.Ray c v) : A.Edge v (A.turn c v) :=
  (A.arrow_fan h).rim

theorem turn_adj {c v} : A.Edge c (A.turn c v) ↔ A.Edge c v := by
  by_cases h : A.Ray c v
  · exact iff_of_true (A.arrow_fan h).last h.2
  · rw [A.turn_fixed h]

def FarTip (c v w : A.Tile) : Prop :=
  A.Ray c v ∧ A.Edge c w ∧ A.label v = A.label w ∧ ¬ A.Near v w

def opp (c v : A.Tile) : A.Tile := by classical
  exact if h : ∃ w, A.FarTip c v w then h.choose else v

theorem opp_fixed {c v} (h : ¬ A.Ray c v) : A.opp c v = v := by
  unfold opp
  split
  next hf => exact (h hf.choose_spec.1).elim
  · rfl

theorem opp_adj {c v} : A.Edge c (A.opp c v) ↔ A.Edge c v := by
  unfold opp
  split
  next hf => exact iff_of_true hf.choose_spec.2.1 hf.choose_spec.1.2
  · rfl

theorem opp_color (c v) : A.label (A.opp c v) = A.label v := by
  unfold opp
  split
  next hf => exact hf.choose_spec.2.2.1.symm
  · rfl

theorem compare_tip {c v w x f}
    (h : A.Ray c v) (l : A.Edge v w) {y} (hx : A.Inc f x) (hy : A.Inc f y)
    (e : A.label w = A.label y) (near : A.Near v x) : A.Near w y := by
  by_contra no
  exact A.center_link h.1.1 h.2.1 (A.compare l.1 hx.1 hy.1
    (A.stable_active hx.2) (A.stable_active hy.2) (A.near_label near) e near no).1

end Atlas

variable {P : Post} {C : Carrier P} {A : Atlas}

namespace Radials
variable {t : P.Token} (R : Radials A t)

theorem ray (s : A.Stable R.hub) (i) : A.Ray R.hub (R.tip i) :=
  ⟨⟨R.center,s⟩,R.link.mpr ⟨_,rfl⟩,s⟩

theorem index {v} (h : A.Edge R.hub v) : ∃ i, R.tip i = v := R.link.mp h.1

theorem turn_tip (s : A.Stable R.hub) (i) :
    A.turn R.hub (R.tip i) = R.tip (i+1) := by
  rw [Atlas.turn, dite_eq_left (R.ray s i)]
  exact R.third (A.arrow_src _) (A.arrow_tgt _)

theorem rim (s : A.Stable R.hub) (i) : A.Edge (R.tip i) (R.tip (i+1)) := by
  rw [← R.turn_tip s]
  exact A.turn_neighbor (R.ray s _)

theorem someFace {f} (hf : A.Inc f R.hub) :
    ∃ i, A.OnFan R.hub (R.tip i) (R.tip (i+1)) f ∧ ∀ df, f = A.face df R.hub (R.tip i) := by
  obtain ⟨⟨j,rfl,k,e⟩,s⟩ := hf
  have fan := A.onFan j k (by rw [e]; exact ⟨R.center,s⟩)
  rw [e] at fan
  obtain ⟨i,hi⟩ := R.index fan.edge
  have tgt : A.tgt (j,k) = R.tip i := hi.symm
  have last := R.third (d := (j,k)) e tgt
  rw [← hi,last] at fan
  refine ⟨i,fan,fun df => ?_⟩
  have eq : A.arrow (R.ray s i) = (j,k) :=
    (R.oriented i).unique ⟨A.arrow_src _,A.arrow_tgt _⟩ ⟨e,tgt⟩
  rw [Atlas.face,dite_eq_left (R.ray s i),eq]

theorem turn_eq (s : A.Stable R.hub) (i j) :
    A.turn R.hub (R.tip i) = A.turn R.hub (R.tip j) ↔ R.tip i = R.tip j := by
  simp only [R.turn_tip s, R.tip_eq, R.star.spoke_eq]
  exact ⟨Int.ModEq.add_right_cancel .rfl,Int.ModEq.add_right _⟩

theorem turn_iterate (s : A.Stable R.hub) (i) (n : ℕ) :
    (A.turn R.hub)^[n] (R.tip i) = R.tip (i+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,R.turn_tip s,Nat.cast_succ,add_assoc]

theorem turn_trans (s : A.Stable R.hub) (i j) :
    ∃ n : ℕ, (A.turn R.hub)^[n] (R.tip i) = R.tip j := by
  have hm : 2*(R.star.n : ℤ) ≠ 0 := by have := R.star.le_n; omega
  refine ⟨((j-i)%(2*R.star.n)).toNat,?_⟩
  rw [R.turn_iterate s, R.tip_eq, R.star.spoke_eq,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm)]
  exact ((Int.mod_modEq _ _).add_left i).trans (by rw [show i+(j-i)=j by omega])

abbrev shade (i : ℤ) := A.label (R.tip i)

theorem shade_eq {i j} : R.shade i = R.shade j ↔ i ≡ j [ZMOD R.star.period] := by
  simp [shade, R.label_tip, R.star.color_eq]

theorem shade_two (i) : R.shade i ≠ R.shade (i+2) := by
  simpa only [shade,R.label_tip] using Ne.symm (R.star.spoke_color_add_two_ne i)

theorem opp_tip (s : A.Stable R.hub) (i) :
    A.opp R.hub (R.tip i) = R.tip (i+R.star.n) := by
  have eq : A.label (R.tip i) = A.label (R.tip (i+R.star.n)) := by
    simp [R.label_tip,R.star.spoke_color_add_n]
  have far : ∃ w, A.FarTip R.hub (R.tip i) w :=
    ⟨_,R.ray s _,(R.ray s _).2,eq,(R.oppose eq).mpr rfl⟩
  rw [Atlas.opp,dite_eq_left far]
  obtain ⟨_,l,e,no⟩ := far.choose_spec
  obtain ⟨j,hj⟩ := R.index l
  rw [← hj] at e no ⊢
  exact ((R.oppose e).mp no).symm

end Radials

namespace Sampling
variable (m : Sampling C A)
include m

theorem radial {c} (h : A.CenterS c) : ∃ t : P.Token, ∃ R : Radials A t, R.hub = c := by
  obtain ⟨t,ht,e⟩ := m.centers _ h.1
  exact ⟨t,_,e⟩

theorem turn_bij (c) : Function.Bijective (A.turn c) := by
  constructor
  · intro v w eq
    have iff : A.Ray c v ↔ A.Ray c w :=
      and_congr_right' (A.turn_adj.symm.trans (by rw [eq]; exact A.turn_adj))
    by_cases hv : A.Ray c v
    · obtain ⟨_,R,rfl⟩ := m.radial hv.1
      obtain ⟨i,rfl⟩ := R.index hv.2
      obtain ⟨j,rfl⟩ := R.index (iff.mp hv).2
      exact (R.turn_eq hv.1.2 i j).mp eq
    · rwa [A.turn_fixed hv,A.turn_fixed (iff.not.mp hv)] at eq
  · intro v
    by_cases hv : A.Ray c v
    · obtain ⟨_,R,rfl⟩ := m.radial hv.1
      obtain ⟨i,rfl⟩ := R.index hv.2
      exact ⟨R.tip (i-1),by rw [R.turn_tip hv.1.2,sub_add_cancel]⟩
    · exact ⟨_,A.turn_fixed hv⟩

theorem turn_trans {c v w} (hc : A.CenterS c) (hv : A.Edge c v) (hw : A.Edge c w) :
    ∃ n : ℕ, (A.turn c)^[n] v = w := by
  obtain ⟨_,R,rfl⟩ := m.radial hc
  obtain ⟨i,rfl⟩ := R.index hv
  obtain ⟨j,rfl⟩ := R.index hw
  exact R.turn_trans hc.2 i j

theorem turn_color {c v w} (hc : A.CenterS c) (hv : A.Edge c v) (hw : A.Edge c w) :
    A.label (A.turn c v) = A.label (A.turn c w) ↔ A.label v = A.label w := by
  obtain ⟨_,R,rfl⟩ := m.radial hc
  obtain ⟨i,rfl⟩ := R.index hv
  obtain ⟨j,rfl⟩ := R.index hw
  rw [R.turn_tip hc.2,R.turn_tip hc.2,R.shade_eq,R.shade_eq]
  exact ⟨Int.ModEq.add_right_cancel .rfl,Int.ModEq.add_right _⟩

theorem turn_two {c v} (hc : A.CenterS c) (hv : A.Edge c v) :
    A.label v ≠ A.label (A.turn c (A.turn c v)) := by
  obtain ⟨_,R,rfl⟩ := m.radial hc
  obtain ⟨i,rfl⟩ := R.index hv
  rw [R.turn_tip hc.2,R.turn_tip hc.2,add_assoc]
  exact R.shade_two i

theorem oppose {c v w} (hc : A.CenterS c) (hv : A.Edge c v) (hw : A.Edge c w)
    (e : A.label v = A.label w) : ¬ A.Near v w ↔ A.opp c v = w := by
  obtain ⟨_,R,rfl⟩ := m.radial hc
  obtain ⟨i,rfl⟩ := R.index hv
  obtain ⟨j,rfl⟩ := R.index hw
  rw [R.opp_tip hc.2]
  exact R.oppose e

theorem opp_ne {c v} (hc : A.CenterS c) (hv : A.Edge c v) : A.opp c v ≠ v :=
  fun e => (m.oppose hc hv hv rfl).mpr e (A.near_refl _)

theorem opp_invol (c) : Function.Involutive (A.opp c) := by
  intro v
  by_cases h : A.Ray c v
  · obtain ⟨_,R,rfl⟩ := m.radial h.1
    obtain ⟨i,rfl⟩ := R.index h.2
    rw [R.opp_tip h.1.2,R.opp_tip h.1.2,add_assoc,← two_mul,R.tip_eq]
    exact R.star.spoke_add_two_n _
  · rw [A.opp_fixed h,A.opp_fixed h]

theorem opp_turn (c v) : A.opp c (A.turn c v) = A.turn c (A.opp c v) := by
  by_cases h : A.Ray c v
  · obtain ⟨_,R,rfl⟩ := m.radial h.1
    obtain ⟨i,rfl⟩ := R.index h.2
    rw [R.turn_tip h.1.2,R.opp_tip h.1.2,R.opp_tip h.1.2,R.turn_tip h.1.2,add_right_comm]
  · rw [A.opp_fixed h,A.turn_fixed h,A.opp_fixed h]

theorem is_fan (df) {c f} (hc : A.CenterS c) (hf : A.Inc f c) :
    ∃ v, A.Edge c v ∧ f = A.face df c v := by
  obtain ⟨_,R,rfl⟩ := m.radial hc
  obtain ⟨i,fan,e⟩ := R.someFace hf
  exact ⟨_,fan.edge,e df⟩

theorem adjusted {v w f x y} (l : A.Edge v w) (hx : A.Inc f x) (hy : A.Inc f y)
    (ev : A.label v = A.label x) (ew : A.label w = A.label y)
    (h : A.Near v x ∧ ¬ (A.CenterS v ∧ A.opp v w = y)) :
    A.Near w y ∧ ¬ (A.CenterS w ∧ A.opp w v = x) := by
  constructor
  · by_contra no
    obtain ⟨c,rfl⟩ := A.compare l.1 hx.1 hy.1 (A.stable_active hx.2) (A.stable_active hy.2)
      ev ew h.1 no
    have vy := A.edge_at ⟨c,l.2⟩ hx hy (by rintro rfl; exact A.link_label l.1 ew.symm)
    exact h.2 ⟨⟨c,l.2⟩,(m.oppose ⟨c,l.2⟩ l vy ew).mp no⟩
  · rintro ⟨c,rfl⟩
    have l' := A.edge_symm l
    exact (m.oppose c l' (A.opp_adj.mpr l') ev).mpr rfl h.1

end Sampling
end OAI.Geometry.PlaneColoring
