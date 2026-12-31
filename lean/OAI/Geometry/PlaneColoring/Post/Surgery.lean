module

public import OAI.Geometry.PlaneColoring.PostSurgeryPalettes
public import OAI.Topology.CompactBounds

/-! Elementary consequences of the post-surgery interface. -/

@[expose] public section
noncomputable section
open OAI.Topology
namespace OAI.Geometry.PlaneColoring.Post

open Filter Function Set _root_.Topology

variable (P : Post)

theorem mem_exPal {x : ℂ} {i : Color} :
    i ∈ P.exPal x ↔ ∃ t, P.Occ t x ∧ P.color t = i := by
  classical simp [exPal]

theorem exPal_subset (x : ℂ) : P.exPal x ⊆ P.raw x := by
  intro i hi
  obtain ⟨_, ht, rfl⟩ := P.mem_exPal.mp hi
  exact P.occ_raw ht

theorem bounds_pos : HasCompactBounds (fun x t => P.Pos t x) :=
  HasCompactBounds.of_compact fun _ hK => P.compact_over hK

/-- Project a closed relation over a token variable, when a position is known. -/
theorem isClosed_exists {X : Type*} [TopologicalSpace X] {f : X → ℂ} {R : X → P.Token → Prop}
    (hf : Continuous f) (hc : IsClosed {p : X × P.Token | R p.1 p.2})
    (hr : ∀ ⦃x t⦄, R x t → P.Pos t (f x)) :
    IsClosed {x | ∃ t, R x t} :=
  ((P.bounds_pos.comp hf).mono hr).isClosed_exists hc

theorem IsPocket.isCompact {P : Post} {I : Finset Color} {A : Set P.Token}
    (h : P.IsPocket I A) : IsCompact A := by
  rcases A.eq_empty_or_nonempty with rfl|⟨t, ht⟩
  · exact isCompact_empty
  obtain ⟨x, hx⟩ := P.exists_pos t
  refine (P.compact_over (isCompact_closedBall x 10)).of_isClosed_subset h.clopen.isClosed ?_
  intro u hu
  obtain ⟨y, hy⟩ := P.exists_pos u
  exact ⟨y, Metric.mem_closedBall.mpr (h.diam hu ht hy hx), hy⟩

theorem isClosed_dangerous (I : Finset Color) : IsClosed {x | P.Dangerous I x} := by
  have hu : IsClosed {t | ∀ A, P.IsPocket I A → t ∉ A} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun A => ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun h => h.clopen.isOpen.isClosed_compl
  have hc : IsClosed {t | P.color t ∈ I} :=
    (isClosed_discrete {i | i ∈ I}).preimage P.lc_color.continuous
  refine P.isClosed_exists (R := fun x t =>
    P.color t ∈ I ∧ P.Pos t x ∧ ∀ A, P.IsPocket I A → t ∉ A) continuous_id ?_ (fun _ _ h => h.2.1)
  exact (hc.preimage continuous_snd).inter
    ((P.isClosed_pos.preimage continuous_swap).inter (hu.preimage continuous_snd))

theorem witness_congr {u v : P.Token} (h : ∀ f, P.Firm f → P.nu u f = P.nu v f) :
    P.Witness u = P.Witness v := by
  funext J
  unfold Witness
  apply propext
  refine exists_congr fun s => exists_congr fun t => and_congr_right fun ha => ?_
  rw [h s (P.aa_firm ha), h t (P.aa_firm (P.aa_symm ha))]

theorem lc_witness : IsLocallyConstant P.Witness := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
  exact (P.lc_firm_row.eventually_eq u).mono fun _ h =>
    P.witness_congr fun f hf => congrFun h ⟨f,hf⟩

variable {s t u v : P.Token} {J : Finset Color}

theorem Witness.card {P : Post} {u : P.Token} (h : P.Witness u J) : J.card = 3 := by
  obtain ⟨_, _, ha, _⟩ := h
  exact P.aa_card ha

theorem Witness.edge {P : Post} {u v : P.Token} (h : P.Witness u J)
    (he : P.Edge u v) : P.color v ∉ J := by
  obtain ⟨_, _, ha, hn⟩ := h
  exact fun h' => hn (P.aa_rule ha he h')

theorem Witness.notMem {P : Post} {u : P.Token} (h : P.Witness u J) :
    P.color u ∉ J := by
  obtain ⟨s,t,ha,hn⟩ := h
  cases h : P.nu u s
  · have h' : P.nu u t = true := by cases e : P.nu u t; exact (hn (h.trans e.symm)).elim; rfl
    rw [P.nu_color h']
    exact P.aa_notMem (P.aa_symm ha)
  · rw [P.nu_color h]
    exact P.aa_notMem ha

theorem aa_not_light (ha : P.AA u v J) : ¬P.Light u := by
  rintro ⟨_,_,_,ha',hn⟩
  exact hn (P.aa_rule_self ha' ha)

theorem aa_noncenter (ha : P.AA u v J) : ¬P.Center u :=
  fun hc => P.spoke_color hc (P.aa_edge ha) (P.aa_color ha)

theorem spoke_not_light (hc : P.Center s) (he : P.Edge s t) : ¬P.Light t := by
  rintro ⟨_,_,_,ha,hn⟩
  exact hn (P.spoke_protected hc he ha)

theorem center_nu (hc : P.Center s) (hne : t ≠ s) : P.nu s t = false := by
  cases he : P.nu s t
  · rfl
  · exact (hne (P.center_near hc he)).elim

theorem center_not_light (hc : P.Center s) : ¬P.Light s := by
  rintro ⟨_,u,v,ha,hn⟩
  have h : u ≠ s := fun he => P.aa_noncenter ha (he.symm ▸ hc)
  have h' : v ≠ s := fun he => P.aa_noncenter (P.aa_symm ha) (he.symm ▸ hc)
  exact hn ((P.center_nu hc h).trans (P.center_nu hc h').symm)

namespace Comparison

variable {P} {δ : ℝ} (B : P.Comparison δ)

theorem firm_right (h : P.Firm t) : B.b s t = P.nu s t := by
  rw [B.symm, B.firm h, P.nu_symm]

theorem center_near (hc : P.Center s) : B.b s t = true ↔ t = s := by
  refine ⟨?_, by rintro rfl; exact B.diag _⟩
  rw [B.firm (P.center_firm hc)]
  exact P.center_near hc

theorem spoke_rule (hc : P.Center s) (he : P.Edge s t) (he' : P.Edge u v)
    (h : P.color s = P.color u) (h' : P.color t = P.color v)
    (hconflict : B.b s u ≠ B.b t v) : u = s := by
  rw [B.firm (P.center_firm hc), B.firm (P.spoke_firm hc he)] at hconflict
  exact P.spoke_rule hc he he' h h' hconflict

theorem witness (ha : P.AA s t J) (hne : B.b u s ≠ B.b u t) : P.Witness u J := by
  rw [B.firm_right (P.aa_firm ha), B.firm_right (P.aa_firm (P.aa_symm ha))] at hne
  exact ⟨_,_,ha,hne⟩

theorem edge_same (hl : ¬P.Light u) (he : P.Edge s t) (hc : P.color s = P.color t) :
    B.b u s = B.b u t := by
  obtain ⟨_,ha⟩ := P.edge_aa he hc
  exact of_not_not fun hn => hl ⟨_, B.witness ha hn⟩

theorem witness_congr (h : B.b u = B.b v) : P.Witness u = P.Witness v := by
  refine P.witness_congr fun f hf => ?_
  rw [← B.firm_right hf, ← B.firm_right hf, h]

theorem light_congr (h : B.b u = B.b v) : P.Light u ↔ P.Light v := by
  unfold Light
  rw [B.witness_congr h]

theorem lc_uncurry : IsLocallyConstant (uncurry B.b) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
  filter_upwards [
    (continuous_fst.tendsto p).eventually (B.lc.eventually_eq p.1),
    (continuous_snd.tendsto p).eventually (B.lc.eventually_eq p.2)] with q h k
  change B.b q.1 q.2 = _
  rw [h, B.symm, k, B.symm]
  rfl

end Comparison
end OAI.Geometry.PlaneColoring.Post
