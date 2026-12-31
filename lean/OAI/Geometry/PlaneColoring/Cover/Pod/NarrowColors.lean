module

public import OAI.Geometry.PlaneColoring.Cover.Token.ProtectedPockets
import Mathlib.Topology.Separation.Profinite

/-!
# Short dangerous positions of the narrow colors at a double root

For twins P, Q, we analyze positions of color P.fill. A short position
can only be an occurrence of Q.partner.E, giving two constraints on its
location: near Q.partner.root, far from P.foot.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}
variable {I : Palette} {D : H.Pod}

namespace Pod

abbrev L (P : H.Pod) := dist P.root.x P.foot

theorem all_kept (hn : H.Wheel → False) (P : H.Pod) : P.Kept :=
  fun ⟨_,_,W,_⟩ => hn W

private theorem detect_near (hf : P.E.nu s = false) (hn : P.R.nu s = true) :
    P.Detect s := by
  rw [Detect, hf, hn]; decide

private theorem partner_far (ht : P.typeI = true) (hy : y ∈ P.partner.K) :
    1 ≤ dist P.root.x y := by
  have h := P.partner.side_constraint P.partner.base_mem hy
  rw [P.partner.inside_base, P.partner_typeI, ht, P.partner_base] at h
  rwa [dist_comm]

variable [H.Shapes]

theorem E_root (hp : P.Kept) (ht : P.typeI = true) : P.E.Pos P.root.x :=
  low_typeI ht ▸ (show P.low.Pos _ from fill_pos hp (P.sg_vertex P.root_mem))

namespace Twin
variable (tw : P.Twin Q)
include tw

theorem type_I : P.typeI = true := P.double_typeI tw.double

theorem L_short : P.L < rStar := (Shapes.pod_foot P tw.type_I).2.2.1

theorem base_far : 1 < dist P.root.x P.partner.root.x := by
  rw [P.partner_root]
  exact (P.roots_typeI tw.type_I).1

theorem at_foot : P.foot ∈ P.base.trace :=
  P.base.arc.body_subset _ (Shapes.pod_foot P tw.type_I).2.2.2.1

variable [H.Knots] [H.Good] [H.HasParity]
variable {p : H.post.Token}

/-- If a risky token witnesses the exchange it must be this particular token.
Indeed, witnessing persists; if not this token, by Exchange there are no edges
within the palette. So a small clopen neighborhood yields a pocket. -/
theorem unique_risk (hi : I ⊆ H.M P.root.x) (hp : Risk I p)
    (hf : P.E.nu p.val = false) (hn : P.R.nu p.val = true) :
    p.val = Q.partner.E := by
  by_contra he
  have h : ∀ᶠ s in 𝓝 p.val, P.R.nu s = true ∧ P.Detect s ∧ s ≠ Q.partner.E := by
    filter_upwards [P.R_firm.lc.eventually_eq p.val, P.E_firm.lc.eventually_eq p.val,
      eventually_ne_nhds he] with s hr hf' hs
    exact ⟨hr.trans hn, detect_near (hf'.trans hf) (hr.trans hn), hs⟩
  have ht : Tendsto (fun q : H.post.Token => q.val) (𝓝 p) (𝓝 p.val) :=
    continuous_subtype_val.tendsto _
  obtain ⟨A,hA,hpA,hsub⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp (ht.eventually h)
  refine hp.2 A (pocket_mk P.root.x A ?_ hA ?_ ?_) hpA
  · intro q hq
    rw [(hsub hq).2.1.color, ← (detect_near hf hn).color]
    exact hp.1
  · intro q y hq hy
    obtain ⟨z,hz⟩ := q.val.nonempty
    exact (dist_triangle y z _).trans ((add_le_add
      (hy.reach_locus hy.posted (nu_diag _) hz)
      (near_le (nu_near_symm (hsub hq).1) hz P.R_at.loc)).trans (by norm_num))
  · intro q r e hq hr
    obtain ⟨_,hd,hne⟩ := hsub hq
    obtain ⟨T,hT,h⟩ := hd.step e (hi hr)
    exact (hne (hT.unique tw ▸ h)).elim

/-- Suppose s is a fill option of D and far from the tester. If some
option of D is near the erased root token, identify D. -/
private theorem identify (hs : s.Posted) (hf : P.E.nu s = false) (hc : D.Choice s)
    (ht : D.Choice t) (hn : P.R.nu t = true) : Q.partner = D := by
  by_cases h : P.R.nu s = true
  · -- s detects P.
    have hd := detect_near hf h
    rcases hc with rfl|rfl
    · exact (D.R_protected hs P hd).elim
    · rw [tw.unique (hd.detects_E hs)]
      rfl
  · -- The erased token detects D.
    have hd : D.Detect Q.boss := hc.detect ht (clash_symm (by rwa [tw.symm.boss, hn]))
    rw [hd.boss]
    rfl

private theorem short_occ (hn : H.Wheel → False)
    (hf : P.E.nu s = false) (hc : s.color = P.fill)
    (hp : s.Pos y) (hd : dist P.root.x y < rStar) : s.Occ y := by
  rcases hp with ho|⟨S,hk,rfl,hy⟩
  · exact ho
  cases S with
  | wheel W => exact (hn W).elim
  | pod D =>
    have ha := P.R_at
    change D.low.color = _ at hc
    rw [← hc, D.low_choice.color] at ha
    obtain ⟨_,ht,h⟩ := short_fill (vertex_ground (all_kept hn P) P.root_mem) ha hk hy hd
    obtain rfl := tw.identify (D.low_posted hk) hf D.low_choice ht h
    rw [tw.root] at hd
    exact (not_lt_of_ge (partner_far tw.symm.type_I hy) (hd.trans rStar_lt)).elim

end Twin

structure Bounds (P Q : H.Pod) (x y : ℂ) : Prop where
  disk : dist y Q.partner.root.x ≤ 1
  gt : Q.L < dist x y
  ge : 1 ≤ P.L + dist x y

variable [H.Knots] [H.Good] [H.HasParity]
variable {p : H.post.Token}

theorem Twin.bounds (tw : P.Twin Q) (hx : P.root.x = x) (hn : H.Wheel → False)
    (hi : I ⊆ H.M x) (hp : Risk I p)
    (hf : P.E.nu p.val = false) (hc : p.val.color = P.fill)
    (hy : p.val.Pos y) (hd : dist x y < rStar) : Bounds P Q x y := by
  subst x
  have ho := tw.short_occ hn hf hc hy hd
  have he := tw.unique_risk hi hp hf (P.R_at.near ⟨ho.loc,hc⟩ (hd.trans rStar_lt))
  have hr := E_root (all_kept hn Q.partner) (Q.partner_typeI.trans tw.symm.type_I)
  have h := hy.reach hr (by rw [he, nu_diag])
  refine ⟨h, ?_, ?_⟩
  · -- y is not the closest point (no exterior occurrence at the foot).
    rw [tw.root]
    apply Shapes.pod_nearest Q tw.symm.type_I h
    rintro rfl
    exact ho.ext.ne _ (all_kept hn Q) (Q.side_K Q.base_mem tw.symm.at_foot)
      (hc.trans tw.fill)
  · calc
      1 ≤ dist P.foot y := far_ge hf (P.E_color.trans hc.symm)
        (P.E_arc.left tw.at_foot).loc ho.loc
      _ ≤ _ := dist_triangle_left _ _ _

end Pod
end OAI.Geometry.PlaneColoring.Cover
