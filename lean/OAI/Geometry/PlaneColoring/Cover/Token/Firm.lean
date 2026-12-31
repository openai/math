module

public import OAI.Geometry.PlaneColoring.Cover.OriginalTokens
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Firm tokens

The comparison row against all firm tokens simultaneously is locally constant.
This and their local finiteness use the firm crown as a bounded witness.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

namespace Token

variable {H : Cover} {s t : H.Token} {x y : ℂ} {a : Color}

def Firm (s : H.Token) : Prop :=
  ∃ x ∈ s.locus, H.Crown x

theorem At.firm (hx : s.At x a) (hc : H.Crown x) : s.Firm :=
  ⟨x, hx.loc, hc⟩

theorem At.component (hx : s.At x a) (hy : y ∈ connectedComponentIn (H a) x) :
    s.At y a :=
  hx.extend isPreconnected_connectedComponentIn
    (fun _ h => H.mem_M.mpr (connectedComponentIn_subset _ _ h))
    (mem_connectedComponentIn hx.region) hy

theorem At.sign_near (hx : s.At x a) (hy : t.At y a) (h : H.Near x y a) :
    s.nu t = true := by
  obtain ⟨z,hz,hd⟩ := h.2
  exact (hx.component hz).near hy hd

theorem At.sign_far (hx : s.At x a) (hy : t.At y a) (h : H.Far x y a) :
    s.nu t = false := by
  obtain ⟨z,hz,hd⟩ := h.2
  exact (hx.component hz).far hy hd

variable [H.Good] [H.HasParity]

theorem Firm.strict (hf : s.Firm) (hc : s.color = a) (hy : a ∈ H.M y) :
    ∃ x, s.At x a ∧ dist x y ≠ 1 := by
  obtain ⟨x,hx,hcr⟩ := hf
  have ha : s.At x a := ⟨hx,hc⟩
  by_cases hd : dist x y = 1
  · rcases hcr.signed ⟨hd,ha.mem,hy⟩ with ⟨_,z,hz,hz'⟩|⟨_,z,hz,hz'⟩
    · exact ⟨z,ha.component hz,hz'.ne⟩
    · exact ⟨z,ha.component hz,hz'.ne'⟩
  · exact ⟨x,ha,hd⟩

theorem Firm.persist (hf : s.Firm) (hy : t.At y a) :
    ∀ᶠ z in 𝓝 y, ∀ u : H.Token, u.At z a → s.nu u = s.nu t := by
  by_cases hc : s.color = a
  · obtain ⟨x,hx,hd⟩ := hf.strict hc hy.mem
    have c := (continuous_const (y := x)).dist continuous_id'
    rcases hd.lt_or_gt with h | h
    · filter_upwards [(c.tendsto y).eventually (gt_mem_nhds h)] with z hz u hu
      exact (hx.near hu hz).trans (hx.near hy h).symm
    · filter_upwards [(c.tendsto y).eventually (lt_mem_nhds h)] with z hz u hu
      exact (hx.far hu hz).trans (hx.far hy h).symm
  · have h {v : H.Token} (e : v.color = a) : s.nu v = false :=
      Bool.eq_false_iff.mpr fun hn => hc ((nu_color hn).trans e)
    exact Eventually.of_forall fun _ _ hu => (h hu.col).trans (h hy.col).symm

theorem Firm.lc (hf : s.Firm) : IsLocallyConstant s.nu :=
  lc_of_eventually _ fun _ _ _ => hf.persist

theorem finite_firm {K : Set H.Token} (h : IsCompact K) : {s ∈ K | s.Firm}.Finite := by
  refine ((Crown.finite H (compact_under h)).image2 H.tok (finite_univ)).subset ?_
  rintro s ⟨hs,x,hx,hc⟩
  exact ⟨x,⟨hc,s,hs,hx⟩,s.color,mem_univ _,(at_loc hx).tok_eq⟩

theorem lc_row :
    IsLocallyConstant fun t : H.Token => fun s : {s : H.Token // Firm s} => t.nu s := by
  refine lc_of_eventually _ fun t y a hy => ?_
  let K : Set H.Token := {s | ∃ x ∈ Metric.closedBall y (1+1), x ∈ s.locus}
  have hf := finite_firm (K := K) (compact_over (isCompact_closedBall ..))
  have he : ∀ᶠ z in 𝓝 y, ∀ s ∈ {s ∈ K | s.Firm}, ∀ u : H.Token,
      u.At z a → s.nu u = s.nu t :=
    hf.eventually_all.mpr fun _ hs => hs.2.persist hy
  filter_upwards [he, Metric.closedBall_mem_nhds y zero_lt_one] with z hz hd u hu
  funext ⟨s,hs⟩
  change u.nu s = t.nu s
  rw [nu_symm u, nu_symm t]
  by_cases hk : s ∈ K
  · exact hz s ⟨hk,hs⟩ u hu
  · have far {w : ℂ} {v : H.Token} (h : dist w y ≤ 1) (hw : w ∈ v.locus) : s.nu v = false := by
      obtain ⟨x,hx⟩ := s.nonempty
      refine Bool.eq_false_iff.mpr fun hn => hk ⟨x,?_,hx⟩
      exact (dist_triangle x w y).trans (add_le_add (near_le hn hx hw) h)
    exact (far hd hu.loc).trans (far (by simp) hy.loc).symm

end Token
end OAI.Geometry.PlaneColoring.Cover
