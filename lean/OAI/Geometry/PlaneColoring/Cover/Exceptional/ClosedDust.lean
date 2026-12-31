module

public import OAI.Geometry.PlaneColoring.Cover.Joint.VerticalSeparation
import OAI.Geometry.PlaneColoring.Cover.Token.ConflictRule
import OAI.GeometricTopology.Continuum.BoundaryBumping

/-!
# The exceptional ends are closed dust

Work with all partnerships pointing in a fixed cap (finitely many suffice).
Off the four-fold dust, alignment gives a unique such partner if any.
Partners of a preconnected set then also form a preconnected set.
-/

open OAI.GeometricTopology.Continuum

public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Joint
namespace Exceptional

variable (H : Cover) (p : Palette) (n : ℂ)

private def R (x y : ℂ) :=
  H.Exceptional p x y ∧ 1/2 ≤ ht n y - ht n x

private def hit (T : Set ℂ) : Set ℂ :=
  {x | ∃ y, R H p n x y ∧ y ∈ T}

private def partners (X : Set ℂ) : Set ℂ :=
  {y | ∃ x ∈ X, R H p n x y}

variable [H.Good] [H.HasParity] [H.Knots]

private theorem closed_hit {T} (hc : IsClosed T) : IsClosed (hit H p n T) :=
  closed_exists_unit_pair _
    (((H.isClosed_exceptional p).inter (isClosed_le continuous_const
      (((continuous_ht n).comp continuous_snd).sub ((continuous_ht n).comp continuous_fst)))).inter
      (hc.preimage continuous_snd)) (fun _ _ h => h.1.1.unit)

private def high (H : Cover) : Set ℂ := {x | 4 ≤ (H.M x).card}

omit [H.Good] [H.HasParity] [H.Knots] in
private theorem low {H : Cover} {x} (hx : x ∉ high H) : (H.M x).card ≤ 3 :=
  Nat.le_of_lt_succ (lt_of_not_ge hx)

variable {H p n} {x y z : ℂ} {X : Set ℂ}

private theorem uniq (hx : x ∉ high H) (h : R H p n x y) (h' : R H p n x z) : y = z := by
  refine (h.1.alignment h'.1.toJoint (low hx) h.1.noRight).resolve_right fun e => ?_
  have a := h.2
  rw [← ht_sub,e,show x+x-z-x = x-z by abel,ht_sub] at a
  linarith only [a,h'.2]

private theorem lift (sub : X ⊆ hit H p n univ \ high H)
    (hc : IsPreconnected X) (nt : X.Nontrivial) :
    IsPreconnected (partners H p n X) ∧ (partners H p n X).Nontrivial := by
  constructor
  · rw [isPreconnected_closed_iff]
    rintro T U hT hU s ⟨y,⟨x,hx,h⟩,hy⟩ ⟨z,⟨v,hv,g⟩,hz⟩
    have inc : X ⊆ hit H p n T ∪ hit H p n U := by
      intro w hw
      obtain ⟨u,i,-⟩ := (sub hw).1
      exact (s ⟨_,hw,i⟩).imp (fun ht => ⟨_,i,ht⟩) (fun hu => ⟨_,i,hu⟩)
    obtain ⟨w,hw,⟨t,i,ht⟩,u,j,hu⟩ := isPreconnected_closed_iff.mp hc _ _
      (closed_hit H p n hT) (closed_hit H p n hU) inc ⟨x,hx,y,h,hy⟩ ⟨v,hv,z,g,hz⟩
    exact ⟨u, ⟨_,hw,j⟩, uniq (sub hw).2 i j ▸ ht, hu⟩
  · by_contra hn
    replace hn := not_nontrivial_iff.mp hn
    obtain ⟨x,hx⟩ := nt.nonempty
    obtain ⟨y,h,-⟩ := (sub hx).1
    have all (w) (hw : w ∈ X) : H.Joint p w y := by
      obtain ⟨u,i,-⟩ := (sub hw).1
      exact hn ⟨_,hw,i⟩ ⟨_,hx,h⟩ ▸ i.1.toJoint
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp h.1.pair
    exact Token.not_live_arc ne hc nt (fun w hw => (all w hw).unit)
      (fun w hw => (all w hw).left.subset) h.1.right

private theorem dust_cap (hn : ‖n‖ = 1) : Dust (hit H p n univ) := by
  have ch : IsClosed (high H) := H.isClosed_card_M _
  refine dust_glue ch (H.fourfold_dust.mono inter_subset_right) ?_
  apply dust_glue (closed_hit H p n ch)
  · -- All partners high. Impossible as they range through a continuum.
    by_contra nd
    obtain ⟨X,s,-,hc,nt⟩ := not_dust.mp nd
    obtain ⟨hc',nt'⟩ := lift (s.trans inter_subset_left) hc nt
    refine nt'.not_subsingleton (H.fourfold_dust.isTotallyDisconnected_closed ch _ ?_ hc')
    rintro y ⟨x,hx,h⟩
    obtain ⟨z,i,hz⟩ := (s hx).2
    exact uniq (s hx).1.2 i h ▸ hz
  · -- All partners low. Localize to a thin horizontal strip.
    apply dust_of_local
    intro x _
    let r := ht n x + 1/4
    refine ⟨ht n ⁻¹' Ioo (r-1/2) r,
      (continuous_ht n).continuousAt (Ioo_mem_nhds (by unfold r; linarith) (by unfold r; linarith)), ?_⟩
    by_contra nd
    obtain ⟨X,s,-,hc,nt⟩ := not_dust.mp nd
    obtain ⟨hc',nt'⟩ := lift ((s.trans inter_subset_left).trans sdiff_subset) hc nt
    have A : HasExceptionalPartners H p X (partners H p n X) := by
      refine ⟨hc,nt, fun _ hx => low (s hx).1.1.2, ?_⟩
      intro z hz
      obtain ⟨y,h,-⟩ := (s hz).1.1.1
      exact ⟨y,⟨_,hz,h⟩,h.1⟩
    have B : HasExceptionalPartners H p (partners H p n X) X := by
      refine ⟨hc',nt',?_,?_⟩
      · rintro y ⟨z,hz,h⟩
        exact low fun hy => (s hz).1.2 ⟨_,h,hy⟩
      · rintro y ⟨z,hz,h⟩
        exact ⟨_,hz,h.1.symm⟩
    apply A.impossible B hn (r := r) (fun _ hz => (s hz).2.2)
    rintro y ⟨z,hz,h⟩
    linarith only [show r-1/2 < ht n z from (s hz).2.1,h.2]

variable (H p)

theorem dust : Dust {x | ∃ y, H.Exceptional p x y} := by
  let S := Metric.sphere (0 : ℂ) 1
  have cover : S ⊆ ⋃ n : S, {v | 1/2 < ht n v} := by
    intro v hv
    have d : v ≠ 0 := dist_pos.mp (by rw [Metric.mem_sphere.mp hv]; exact one_pos)
    apply mem_iUnion.mpr
    refine ⟨⟨v,hv⟩, show 1/2 < (v/v).re by rw [div_self d]; norm_num⟩
  obtain ⟨t,s⟩ := (isCompact_sphere ..).elim_finite_subcover _
    (fun _ => isOpen_lt continuous_const (continuous_ht _)) cover
  let f (i : t) := hit H p i.val univ
  have hd (i : t) : Dust (univ ∩ f i) := by
    refine (dust_cap ?_).mono inter_subset_right
    simp
  refine (dust_inter_iUnion hd (fun i => closed_hit H p _ isClosed_univ)).mono ?_
  rintro x ⟨y,j⟩
  have hv : y-x ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, ← dist_eq_norm]
    exact j.symm.unit
  obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp (s hv)
  change 1/2 < ht n (y-x) at h
  rw [ht_sub] at h
  exact ⟨trivial, mem_iUnion.mpr ⟨⟨_,hn⟩,y,⟨j,h.le⟩,trivial⟩⟩

end Exceptional
end OAI.Geometry.PlaneColoring.Cover
