module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.Analysis.AsymptoticField.Glue

/-!
# Joining fields and packets across time

The patches should overlap in a genuine time strip; on the overlap the fields
must already agree. Allows changing tile caps. No estimate on the width is needed.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Filter Set Topology
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

/-- Geometry of two time patches. -/
structure TimeJoin (a b c : Tile X) (s t : Set 𝓡) : Prop where
  left : IsOpen s
  right : IsOpen t
  ni : NearlyInternalOn (Frame.t (X := X)) univ
  split : ∃ lo hi : 𝓡, lo < hi ∧
    (∀ x ∈ c.dom, Frame.t x < hi → x ∈ a.dom ∧ Frame.t x ∈ s) ∧
    (∀ x ∈ c.dom, lo < Frame.t x → x ∈ b.dom ∧ Frame.t x ∈ t)

namespace TimeJoin

variable {a b c : Tile X} {s t : Set 𝓡} (j : TimeJoin a b c s t)

/-- Extra estimates needed if changing the tile cap. -/
def Admits (c : Tile X) (s : Set 𝓡) (f : TrigonometricField a) : Prop :=
  ∃ A, ∀ x ∈ c.dom, x ∈ a.dom → Frame.t x ∈ s → JetBound c.cap f x A

variable {f : TrigonometricField a} {g : TrigonometricField b} {p : TrigonometricField c}

theorem Admits.of_subset (h : c.cap ⊆ a.cap) : Admits c s f :=
  ⟨‖f‖, fun _ _ hx _ => (f.jet hx).mono_set h⟩

/-- The relation between two fields and their proposed join. -/
abbrev Match (_j : TimeJoin a b c s t) (f : TrigonometricField a)
    (g : TrigonometricField b) (p : TrigonometricField c) : Prop :=
  TrigonometricField.Sync s f p ∧ TrigonometricField.Sync t g p

include j

theorem cover {x : X} (hx : x ∈ c.dom) :
    x ∈ a.dom ∧ Frame.t x ∈ s ∨ x ∈ b.dom ∧ Frame.t x ∈ t := by
  obtain ⟨lo, hi, lt, h, k⟩ := j.split
  exact (lt_or_ge _ hi).imp (h x hx) (fun ge => k x hx (lt.trans_le ge))

private theorem can_join (hs : TrigonometricField.Sync (s ∩ t) f g)
    (hf : Admits c s f) (hg : Admits c t g) :
    ∃ p, j.Match f g p := by
  classical
  let u := a.dom ∩ Frame.t ⁻¹' s
  let v := b.dom ∩ Frame.t ⁻¹' t
  have ou : IsOpen u := a.isOpen.inter (j.left.preimage Frame.t.continuous)
  have ov : IsOpen v := b.isOpen.inter (j.right.preimage Frame.t.continuous)
  let h := u.piecewise f g
  have hu : EqOn h f u := fun _ hx => ite_eq_left hx
  have hv : EqOn h g v := by
    intro x hx
    by_cases hx' : x ∈ u
    · exact (hu hx').trans (hs _ hx'.1 hx.1 ⟨hx'.2, hx.2⟩)
    · exact ite_eq_right hx'
  have fits : c.Fits h := by
    constructor
    · obtain ⟨_, _, lt, h₁, h₂⟩ := j.split
      refine regularOn_split c.isOpen.uniqueDiffOn (j.ni.mono (subset_univ _))
        Frame.t.continuous.continuousOn lt ?_ ?_
      · exact ((f.reg.mono inter_subset_left).congr hu).mono fun _ hx => h₁ _ hx.1 hx.2
      · exact ((g.reg.mono inter_subset_left).congr hv).mono fun _ hx => h₂ _ hx.1 hx.2
    · obtain ⟨A, hA⟩ := hf
      obtain ⟨B, hB⟩ := hg
      refine ⟨max A B, fun x hx => ?_⟩
      rcases j.cover hx with h | h
      · exact ((hA x hx h.1 h.2).congr
          (hu.eventuallyEq_of_mem (ou.mem_nhds h))).mono (le_max_left ..)
      · exact ((hB x hx h.1 h.2).congr
          (hv.eventuallyEq_of_mem (ov.mem_nhds h))).mono (le_max_right ..)
  exact ⟨TrigonometricField.of h fits,
    fun x ha hc ht => ((TrigonometricField.of_apply h fits hc).trans (hu ⟨ha, ht⟩)).symm,
    fun x hb hc ht => ((TrigonometricField.of_apply h fits hc).trans (hv ⟨hb, ht⟩)).symm⟩

open Classical in
/-- Combine fields (correct under the seam and cap hypotheses). -/
def field (f : TrigonometricField a) (g : TrigonometricField b) : TrigonometricField c :=
  if h : ∃ p, j.Match f g p then h.choose else 0

theorem match_field (hs : TrigonometricField.Sync (s ∩ t) f g)
    (hf : Admits c s f) (hg : Admits c t g) :
    j.Match f g (j.field f g) := by
  have h := j.can_join hs hf hg
  rw [field, dite_eq_left h]
  exact h.choose_spec

theorem point (h : j.Match f g p) {x} (hx : x ∈ c.dom) (P : 𝓒 → Prop)
    (hf : x ∈ a.dom → P (f x)) (hg : x ∈ b.dom → P (g x)) : P (p x) := by
  rcases j.cover hx with ha | hb
  · exact h.1 x ha.1 hx ha.2 ▸ hf ha.1
  · exact h.2 x hb.1 hx hb.2 ▸ hg hb.1

/-- Transfer a jet estimate. Allows comparing with a reference field. -/
theorem jet (h : j.Match f g p) {x U m} (hx : x ∈ c.dom) (F : X → 𝓒 → 𝓒)
    (hf : x ∈ a.dom → JetBound U (fun y => F y (f y)) x m)
    (hg : x ∈ b.dom → JetBound U (fun y => F y (g y)) x m) :
    JetBound U (fun y => F y (p y)) x m := by
  rcases j.cover hx with ha | hb
  · exact (hf ha.1).congr ((h.1.eventuallyEq j.left ha.1 hx ha.2).mono
      fun y e => congrArg (F y) e.symm)
  · exact (hg hb.1).congr ((h.2.eventuallyEq j.right hb.1 hx hb.2).mono
      fun y e => congrArg (F y) e.symm)

theorem norm_le (h : j.Match f g p) {m : ℝ} (hf : ‖f‖ ≤ m) (hg : ‖g‖ ≤ m) : ‖p‖ ≤ m := by
  refine TrigonometricField.norm_le fun x hx => ?_
  exact j.point h hx (fun z => ‖z‖ ≤ m)
    (fun _ => (f.norm_apply_le x).trans hf) (fun _ => (g.norm_apply_le x).trans hg)

theorem disc {f g p} (hf : Disc f) (hg : Disc g)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → j.Match (f z) (g z) (p z)) : Disc p := by
  refine TrigonometricField.disc_iff.mpr fun x hx => ?_
  rcases j.cover hx with ha | hb
  · exact (TrigonometricField.disc_iff.mp hf x ha.1).congr fun z hz => (h z hz).1 x ha.1 hx ha.2
  · exact (TrigonometricField.disc_iff.mp hg x hb.1).congr fun z hz => (h z hz).2 x hb.1 hx hb.2

theorem eq {f' : TrigonometricField a} {g' : TrigonometricField b} {p' : TrigonometricField c}
    (hf : f = f') (hg : g = g') (h : j.Match f g p) (h' : j.Match f' g' p') : p = p' := by
  refine TrigonometricField.ext fun x hx => ?_
  rcases j.cover hx with ha | hb
  · rw [← h.1 x ha.1 hx ha.2, ← h'.1 x ha.1 hx ha.2, hf]
  · rw [← h.2 x hb.1 hx hb.2, ← h'.2 x hb.1 hx hb.2, hg]

theorem zero_at (h : j.Match f g p) {x} (hx : x ∈ c.dom)
    (hf : x ∈ a.dom → f x = 0) (hg : x ∈ b.dom → g x = 0) : p x = 0 := by
  exact j.point h hx (· = 0) hf hg

theorem periodic (h : j.Match f g p) {v : X} (hv : Frame.t v = 0)
    (hf : f.Periodic v) (hg : g.Periodic v) : p.Periodic v := by
  intro x hx hy
  have he : Frame.t (x + v) = Frame.t x := by rw [map_add, hv, add_zero]
  obtain ⟨lo, hi, lt, L, R⟩ := j.split
  rcases lt_or_ge (Frame.t x) hi with e | ge
  · have a := L _ hx e
    have b := L _ hy (he.trans_lt e)
    rw [← h.1 _ a.1 hx a.2, ← h.1 _ b.1 hy b.2, hf a.1 b.1]
  · have e := lt.trans_le ge
    have a := R _ hx e
    have b := R _ hy (e.trans_eq he.symm)
    rw [← h.2 _ a.1 hx a.2, ← h.2 _ b.1 hy b.2, hg a.1 b.1]

/-- Combine packets field-wise. -/
def packet (f : Packet a) (g : Packet b) : Packet c where
  toFun i := j.field (f i) (g i)
  tendsto := by
    apply squeeze_zero_norm (a := fun i => max ‖f i‖ ‖g i‖)
    · intro i
      unfold field
      split
      next h => exact j.norm_le h.choose_spec (le_max_left ..) (le_max_right ..)
      next => simp
    · simpa using f.tendsto.norm.max g.tendsto.norm

variable {F : Packet a} {G : Packet b} {P : Packet c}

abbrev MatchPkt (_j : TimeJoin a b c s t) (F : Packet a) (G : Packet b) (P : Packet c) : Prop :=
  Packet.Sync s F P ∧ Packet.Sync t G P

theorem match_packet (hs : Packet.Sync (s ∩ t) F G)
    (hf : ∀ i, Admits c s (F i)) (hg : ∀ i, Admits c t (G i)) :
    j.MatchPkt F G (j.packet F G) := by
  have h i := j.match_field (hs i) (hf i) (hg i)
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem norm_le_pkt (h : j.MatchPkt F G P) {m : ℝ} (hf : ‖F‖ ≤ m) (hg : ‖G‖ ≤ m) : ‖P‖ ≤ m :=
  Pack.norm_le_iff.mpr fun i => j.norm_le ⟨h.1 i, h.2 i⟩
    (Pack.norm_le_iff.mp hf _) (Pack.norm_le_iff.mp hg _)

theorem disc_pkt {F G P} (hf : Disc F) (hg : Disc G)
    (h : ∀ z : 𝓡, ‖z‖ < 1 → j.MatchPkt (F z) (G z) (P z)) : Disc P :=
  Pack.disc_iff.mpr fun i => j.disc (Pack.disc_iff.mp hf i) (Pack.disc_iff.mp hg i)
    (fun z hz => ⟨(h z hz).1 i, (h z hz).2 i⟩)

theorem eq_pkt {F' : Packet a} {G' : Packet b} {P' : Packet c}
    (hf : F = F') (hg : G = G') (h : j.MatchPkt F G P) (h' : j.MatchPkt F' G' P') : P = P' := by
  subst F' G'
  exact Pack.ext fun i => j.eq rfl rfl ⟨h.1 i, h.2 i⟩ ⟨h'.1 i, h'.2 i⟩

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem prod_of_subset {r u v : Tile Y} (hr : v.dom ⊆ r.dom) (hu : v.dom ⊆ u.dom) :
    TimeJoin (a.prod r) (b.prod u) (c.prod v) s t where
  left := j.left
  right := j.right
  ni := j.ni.comp NearlyInternalOn.id.fst (mapsTo_univ _ _)
  split := by
    obtain ⟨lo, hi, lt, m, n⟩ := j.split
    refine ⟨lo, hi, lt, fun x hx he => ?_, fun x hx he => ?_⟩
    · exact ⟨⟨(m x.1 hx.1 he).1, hr hx.2⟩, (m x.1 hx.1 he).2⟩
    · exact ⟨⟨(n x.1 hx.1 he).1, hu hx.2⟩, (n x.1 hx.1 he).2⟩

theorem prod (v : Tile Y) : TimeJoin (a.prod v) (b.prod v) (c.prod v) s t :=
  j.prod_of_subset Subset.rfl Subset.rfl

end TimeJoin

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
