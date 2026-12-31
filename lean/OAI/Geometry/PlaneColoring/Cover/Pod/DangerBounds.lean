module

public import OAI.Geometry.PlaneColoring.Cover.Pod.NarrowColors
import OAI.Geometry.PlaneColoring.Cover.KeptCorners
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Pockets and danger bounds at double roots
-/

public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}
variable {I : Palette} {z : ℂ}

namespace Pod

private theorem Bounds.cross (hy : Bounds P Q x y) (hz : Bounds Q P x z) :
    1 < dist x y + dist x z :=
  hz.ge.trans_lt (by gcongr; exact hy.gt)

private theorem Bounds.no_seg [H.Shapes] (tw : P.Twin Q) (hx : Q.root.x = x)
    (hy : Bounds P Q x y) (hz : Bounds P Q x z) : x ∉ segment ℝ y z := by
  subst x
  intro h
  exact not_le_of_gt tw.symm.base_far
    ((convex_closedBall _ _).segment_subset hy.disk hz.disk h)

private def Estimate (P Q : H.Pod) (x y : ℂ) : Prop :=
  dist x y < rStar → Bounds P Q x y ∨ Bounds Q P x y

private theorem Estimate.lower [H.Shapes] (tw : P.Twin Q) (hy : Estimate P Q x y) :
    1 < rStar + dist x y := by
  rcases lt_or_ge (dist x y) rStar with hd|hd
  · rcases hy hd with h|h
    · exact h.ge.trans_lt (by gcongr; exact tw.L_short)
    · exact h.ge.trans_lt (by gcongr; exact tw.symm.L_short)
  · linarith [rStar_gt]

private theorem Estimate.opposite [H.Shapes] (tw : P.Twin Q) (hx : P.root.x = x)
    (hy : Estimate P Q x y) (hz : Estimate P Q x z) (h : x ∈ segment ℝ y z) :
    1 < dist x y + dist x z := by
  rcases le_or_gt rStar (dist x y) with h'|h'
  · exact (hz.lower tw).trans_le (by gcongr)
  rcases le_or_gt rStar (dist x z) with h''|h''
  · rw [add_comm]
    exact (hy.lower tw).trans_le (by gcongr)
  rcases hy h' with a|a <;> rcases hz h'' with b|b
  · exact (Bounds.no_seg tw (tw.symm.root.trans hx) a b h).elim
  · exact a.cross b
  · exact a.cross b
  · exact (Bounds.no_seg tw.symm hx a b h).elim

private theorem triple_beacon [H.Shapes] [H.Knots] (hn : H.Wheel → False)
    (est : Special s t) (esu : Special s u) (etu : Special t u)
    (hs : s.Heavy) (ht : t.Heavy) (hu : u.Heavy)
    (ps : s.Pos x) (pt : t.Pos x) (pu : u.Pos x) :
    Beacon {s.color,t.color,u.color} x {s,t,u} := by
  have clique : ({s,t,u} : Set _).Pairwise Special := by
    simp only [Set.Pairwise, mem_insert_iff, mem_singleton_iff]
    rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) h
    all_goals first | exact (h rfl).elim | assumption | exact Special.symm (by assumption)
  refine ⟨?_,?_,?_,?_,?_,fun _ _ _ ⟨W,_⟩ => (hn W).elim⟩
  · simp
  · simp [est.firm, etu.firm, esu.symm.firm]
  · simp [hs, ht, hu]
  · refine fun v hv => ⟨x, ?_, by simp⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  · intro v hv a ha hne
    have : a ∈ color '' ({s,t,u} : Set _) := by simpa [eq_comm] using ha
    obtain ⟨_,hw,rfl⟩ := this
    exact ⟨_,hw,rfl,clique hv hw (ne_of_apply_ne color hne)⟩

variable [H.Good] [H.HasParity] [H.Knots] [H.Shapes]
variable {i : Bool}

private theorem Twin.beacon (tw : P.Twin Q) (hn : H.Wheel → False) (i : Bool) :
    Beacon {P.fill,P.center,P.wide i} P.root.x {P.E,Q.E,P.bar i} := by
  have hp := all_kept hn P
  have hq := all_kept hn Q
  have hwi : P.wide i ∈ H.wide Q.root.x := tw.root ▸ P.sg_W i
  obtain ⟨j,he⟩ := Q.sg_wide_cases hwi
  have e : P.bar i = Q.bar j := (P.bar_root i).unique (by rw [tw.root, he]; exact Q.bar_root j)
  rw [tw.center, ← P.bar_color, ← P.E_color, ← Q.E_color]
  exact triple_beacon hn (.virtual ⟨P,Q,hp,tw,rfl,rfl⟩)
    (P.E_bar_special hp i) (e ▸ Q.E_bar_special hq j)
    (P.E_heavy hp) (Q.E_heavy hq) (P.bar_protected hp i).heavy
    (E_root hp tw.type_I) (tw.root ▸ E_root hq tw.symm.type_I)
    (P.bar_root_occ hp i).pos

private theorem Twin.estimate (tw : P.Twin Q) (hn : H.Wheel → False)
    (hy : H.post.Dangerous {P.fill,P.center,P.wide i} y) :
    Estimate P Q P.root.x y := by
  obtain ⟨p,hp,hpos⟩ := dangerous hy
  have hb := tw.beacon hn i
  have hi : ({P.fill,P.center,P.wide i} : Palette) ⊆ H.M P.root.x :=
    Finset.insert_subset P.R_at.mem (pair_sub (P.boss_vertex P.root_mem).mem (P.bar_root i).mem)
  have hk := all_kept hn P
  intro hd
  rcases Finset.mem_insert.mp hp.1 with hc|hc
  · exact .inl (tw.bounds rfl hn hi hp (hb.far hp (by simp)) hc hpos hd)
  rcases (pair_mem rfl).mp hc with hc|hc
  · exact .inr (tw.symm.bounds tw.root.symm hn hi hp (hb.far hp (by simp))
      (hc.trans tw.center) hpos hd)
  · exact (not_lt_of_ge ((P.bar_protected hk i).long (hb.far hp (by simp))
      (vertex_ground hk P.root_mem) (hc ▸ P.bar_root i) hpos) hd).elim

private def Safe (H : Cover) [H.Good] [H.HasParity] [H.Knots] [H.Shapes]
    (I : Palette) (x : ℂ) : Prop :=
  ¬H.post.Dangerous I x ∧
    ∀ u : ℂ, ‖u‖ = 1 → ∀ a b : ℝ, 0 < a → 0 < b →
      H.post.Dangerous I (x + a • u) → H.post.Dangerous I (x + b • (-u)) → 1 < a+b

private theorem dist_ray (x u : ℂ) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) :
    dist x (x + a • u) = a := by
  rw [dist_comm, dist_self_add_left, norm_smul, hu, Real.norm_of_nonneg ha.le, mul_one]

private theorem Twin.safe (tw : P.Twin Q) (hn : H.Wheel → False) (i : Bool) :
    Safe H {P.fill,P.center,P.wide i} P.root.x := by
  constructor
  · intro hx
    have h := (tw.estimate hn hx).lower tw
    rw [dist_self, add_zero] at h
    exact lt_asymm h rStar_lt
  · intro u hu a b ha hb hy hz
    rw [← dist_ray P.root.x u hu ha, ← dist_ray P.root.x (-u) ((norm_neg u).trans hu) hb]
    refine Estimate.opposite tw rfl (tw.estimate hn hy) (tw.estimate hn hz) ?_
    rw [mem_segment_iff_sameRay, add_sub_cancel_left, sub_add_cancel_left, ← smul_neg]
    exact sameRay_smul_smul_of_mul_nonneg (mul_nonneg ha.le hb.le)

theorem pocket_case [H.Recurrent] (hn : H.Wheel → False) (hd : H.Double x) :
    H.post.DoubleCase := by
  refine ⟨fun _ ⟨W,_⟩ => hn W, select_triple (Safe H) ?_⟩
  intro r
  obtain ⟨y,hy,hr⟩ := Recurrent.double hd r
  obtain ⟨P,rfl⟩ := Shapes.root_exists hy
  obtain ⟨_,tw⟩ := P.twin_exists hy
  exact ⟨_, Palette.card_triple P.sg_CF.symm (P.sg_FW false) (P.sg_CW false),
    _, hr, tw.safe hn false⟩

end Pod
end OAI.Geometry.PlaneColoring.Cover
