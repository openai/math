module

public import OAI.Geometry.PlaneColoring.Cover.Token.Firm
public import OAI.Geometry.PlaneColoring.Cover.TieSignatures
import OAI.Geometry.PlaneColoring.ShortArc.Antipodes
import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Pre-edges and the conflict rule

Edges (`Gate`) have an ordering and color indices. We give specialized structures
for the jump edge at a crown, and arc edge (carried at every point of its arc).

* Two live edges, one at a crown, cannot conflict.
* A jump and any edge can conflict only with the latter on a centered arc.
* An arc edge conflicts exactly with the jump at its center.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

namespace Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}

/-- A pre-edge. -/
structure Gate (x : ℂ) (a b : Color) (s t : H.Token) : Prop where
  left : s.At x a
  right : t.At x b
  ne : a ≠ b
  legal : H.Legal x {a,b}

/-- A jump pre-edge. -/
structure Jump (x : ℂ) (a b : Color) (s t : H.Token) : Prop where
  left : s.At x a
  right : t.At x b
  crown : H.Crown x
  pair : H.narrow x = {a,b}

/-- An arc pre-edge. -/
structure Arc (k : H.Knot) (a b : Color) (s t : H.Token) : Prop where
  left : ∀ ⦃x⦄, x ∈ k.trace → s.At x a
  right : ∀ ⦃x⦄, x ∈ k.trace → t.At x b
  pair : H.narrow k.x = {a,b}

theorem Gate.symm (h : Gate x a b s t) : Gate x b a t s :=
  ⟨h.right, h.left, h.ne.symm, Finset.pair_comm a b ▸ h.legal⟩

theorem Jump.symm (h : Jump x a b s t) : Jump x b a t s :=
  ⟨h.right, h.left, h.crown, h.pair.trans (Finset.pair_comm ..)⟩

theorem Arc.symm (h : Arc k a b s t) : Arc k b a t s :=
  ⟨h.right, h.left, h.pair.trans (Finset.pair_comm ..)⟩

theorem clash_symm (h : s.nu u ≠ t.nu v) : u.nu s ≠ v.nu t := by
  rwa [nu_symm u, nu_symm v]

section Pair

variable {c d : Color} {p q : Palette}

theorem pair_left (h : p = {a,b}) : a ∈ p := h ▸ Finset.mem_insert_self _ _
theorem pair_right (h : p = {a,b}) : b ∈ p := pair_left (h.trans (Finset.pair_comm ..))
theorem pair_mem (h : p = {a,b}) : c ∈ p ↔ c = a ∨ c = b := by simp [h]

theorem pair_sub (ha : a ∈ p) (hb : b ∈ p) : {a,b} ⊆ p :=
  Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)

variable [H.Knots]

theorem narrow_legal (hc : H.Crown x) : H.Legal x (H.narrow x) := by
  obtain ⟨d,hd⟩ : (H.wide x).Nonempty := Finset.card_pos.mp (by rw [hc.wide_card]; decide)
  exact Legal.restrict (hc.legal_insert hd) (Finset.subset_insert ..)

theorem mix_ne (hc : H.Crown x) (ha : a ∈ H.narrow x) (hb : b ∈ H.wide x) :
    a ≠ b :=
  fun e => Finset.disjoint_left.mp hc.narrow_disjoint ha (e.symm ▸ hb)

theorem mix_live (hc : H.Crown x) (ha : a ∈ H.narrow x) (hb : b ∈ H.wide x) :
    H.Live x {a,b} :=
  (hc.edge_iff_mixed.mpr (.inl ⟨ha,hb⟩)).live

theorem legal_narrow_left (hc : H.Crown x) (ha : a ∈ H.narrow x) (hb : b ∈ H.M x) :
    H.Legal x {a,b} := by
  rcases hc.mem_iff_pairs.mp hb with hn | hw
  · exact Legal.restrict (narrow_legal hc) (pair_sub ha hn)
  · exact .inl (mix_live hc ha hw)

theorem legal_of_wide (hc : H.Crown x) (h : H.Legal x {a,b}) (hne : a ≠ b)
    (ha : a ∈ H.wide x) : b ∈ H.narrow x := by
  refine (hc.mem_iff_pairs.mp (h.subset (pair_right rfl))).resolve_right fun hb => ?_
  have e := Finset.eq_of_subset_of_card_le (pair_sub ha hb)
    (by rw [hc.wide_card, Finset.card_pair hne])
  exact (hc.legal_iff.mp h).2 (le_of_eq e.symm)

theorem At.gate (hx : s.At x a) (hy : t.At x b)
    (hc : H.Crown x) (ha : a ∈ H.narrow x) (hne : a ≠ b) : Gate x a b s t :=
  ⟨hx,hy,hne,legal_narrow_left hc ha hy.mem⟩

theorem Jump.ne (j : Jump x a b s t) : a ≠ b := Palette.ne_of_eq_pair j.crown.narrow_card j.pair

theorem Jump.gate (j : Jump x a b s t) : Gate x a b s t :=
  ⟨j.left, j.right, j.ne, j.pair ▸ narrow_legal j.crown⟩

theorem Jump.not_live (j : Jump x a b s t) : ¬H.Live x {a,b} :=
  j.pair ▸ j.crown.narrow_blocker.not_live

theorem Gate.split (g : Gate x a b s t) : H.Live x {a,b} ∨ Jump x a b s t := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have hc := (g.legal.resolve_left hn).1
  have hb : H.Blocker x {a,b} := of_not_not fun h =>
    hn ((H.live_pair_iff g.left.mem g.right.mem).mpr h)
  rcases hc.blocker_iff_pair.mp hb with e|e
  · exact ⟨g.left,g.right,hc,e.symm⟩
  · exact ((hc.legal_iff.mp g.legal).2 (le_of_eq e.symm)).elim

end Pair

theorem At.trace (hx : s.At x a) (hn : a ∈ H.narrow k.x) (hk : x ∈ k.trace)
    (hy : y ∈ k.trace) : s.At y a :=
  hx.extend (k.arc.isConnected_trace _).isPreconnected (fun _ hz => k.covers hz hn) hk hy

theorem At.arc (hx : s.At x a) (hy : t.At x b) (hk : x ∈ k.trace)
    (e : H.narrow k.x = {a,b}) : Arc k a b s t :=
  ⟨fun _ => hx.trace (pair_left e) hk, fun _ => hy.trace (pair_right e) hk, e⟩

/-! ## A jump against an arc or gate -/

theorem Arc.clash [H.Knots] (h : Arc k a b s t) (hu : u.At k.x a)
    (hv : v.At k.x b) : u.nu s ≠ v.nu t := by
  obtain ⟨_,_,_,_,ht⟩ := k.table false
  obtain ⟨y,hy⟩ := k.trace_infinite.nonempty
  rcases Palette.pair_eq (h.pair.symm.trans ht.narrow) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [hu.sign_near (h.left hy) (ht.near y hy), hv.sign_far (h.right hy) (ht.far y hy)]
    decide
  · rw [hv.sign_near (h.right hy) (ht.near y hy), hu.sign_far (h.left hy) (ht.far y hy)]
    decide

theorem trace_center (h : ∀ z ∈ k.trace, dist z y = 1) : k.x = y := by
  by_contra hn
  exact k.trace_infinite ((sphere_inter_finite hn 1 1).subset fun z hz =>
    ⟨(dist_comm z k.x).trans (k.arc.dist_mem hz), h z hz⟩)

theorem Arc.center_of_clash (h : Arc k a b s t) (hu : u.At y a) (hv : v.At y b)
    (hc : s.nu u ≠ t.nu v) : k.x = y := by
  exact trace_center fun _ hz => clash_dist (h.left hz) (h.right hz) hu hv hc

variable [H.Knots]

theorem Arc.ne (h : Arc k a b s t) : a ≠ b :=
  Palette.ne_of_eq_pair k.crown.narrow_card h.pair

theorem Arc.live (h : Arc k a b s t) (hx : x ∈ k.trace) : H.Live x {a,b} :=
  (H.edge_of_presubset h.ne (k.arc.isCompact_trace _)
    (k.arc.isConnected_trace _).isPreconnected k.trace_infinite.nontrivial
    (fun _ hz => ⟨(h.left hz).region, (h.right hz).region⟩) hx).live

theorem Arc.gate (h : Arc k a b s t) (hx : x ∈ k.trace) : Gate x a b s t :=
  ⟨h.left hx, h.right hx, h.ne, .inl (h.live hx)⟩

omit [H.Knots] in
theorem Arc.compare (h : Arc k a b s t) (i : Arc l a b u v) : s.nu u = t.nu v := by
  by_contra hn
  exact l.trace_infinite ((finite_singleton k.x).subset fun _ hz =>
    (h.center_of_clash (i.left hz) (i.right hz) hn).symm)

theorem Jump.clash (j : Jump x a b s t) (g : Gate y a b u v)
    (hc : s.nu u ≠ t.nu v) :
    ∃ k : H.Knot, k.x = x ∧ y ∈ k.trace ∧ Arc k a b u v := by
  obtain ⟨k,rfl,hy⟩ := j.crown.arc_rule (clash_dist j.left j.right g.left g.right hc)
    (j.pair.symm ▸ g.legal)
  exact ⟨k,rfl,hy,g.left.arc g.right hy j.pair⟩

theorem Jump.compare (i : Jump x a b s t) (j : Jump y a b u v) : s.nu u = t.nu v := by
  by_contra hn
  obtain ⟨_,_,hy,h⟩ := i.clash j.gate hn
  exact j.not_live (h.live hy)

/-! ## Live edges -/

omit [H.Knots] in
theorem letter_arc (H : Cover) {K : Set ℂ} (hc : IsPreconnected K) (hn : K.Nontrivial)
    (hs : K ⊆ Metric.sphere y 1) : ∃ z ∈ K, H.Letter y (H.M z) := by
  obtain ⟨t,ht⟩ := ray_relInterior hc hn hs
  obtain ⟨_,hr,hk⟩ := ((H.frequently_regular y t).and_eventually ht).exists
  exact ⟨_,hk,hr.letter⟩

variable [H.Good] [H.HasParity]

omit [H.Knots] in
theorem not_live_arc (hne : a ≠ b) {K : Set ℂ} (hc : IsPreconnected K)
    (hn : K.Nontrivial) (hs : K ⊆ Metric.sphere y 1) (hm : ∀ z ∈ K, {a,b} ⊆ H.M z) :
    ¬H.Live y {a,b} := by
  obtain ⟨z,hz,hl⟩ := letter_arc H hc hn hs
  have h2 : 2 ≤ (H.M z).card :=
    (Finset.card_pair hne).symm.trans_le (Finset.card_le_card (hm z hz))
  have hb : H.Blocker y (H.M z) := ⟨hl,h2⟩
  rw [Finset.eq_of_subset_of_card_le (hm z hz) (by rw [hb.card, Finset.card_pair hne])]
  exact hb.not_live

theorem seam_of_live (hx : H.Crown x) (hne : a ≠ b) (hl : H.Live x {a,b}) :
    ∃ K, H.Seam x a b K := by
  apply hx.seam
  by_contra h
  have hb := (hx.isD.blocker_iff hne (hl.subset (pair_left rfl))
    (hl.subset (pair_right rfl))).mpr h
  exact hb.not_live hl

theorem live_compare (hx : H.Crown x) (hne : a ≠ b)
    (hs : s.At x a) (ht : t.At x b) (hu : u.At y a) (hv : v.At y b)
    (hl : H.Live x {a,b}) (hl' : H.Live y {a,b}) :
    s.nu u = t.nu v := by
  by_contra hc
  obtain ⟨K,h⟩ := seam_of_live hx hne hl
  have ha (z) (hz : z ∈ K) := H.mem_M.mpr (h.subset hz).1
  have hb (z) (hz : z ∈ K) := H.mem_M.mpr (h.subset hz).2
  refine not_live_arc hne h.preconnected h.nontrivial ?_
    (fun z hz => pair_sub (ha z hz) (hb z hz)) hl'
  intro z hz
  exact clash_dist (hs.extend h.preconnected ha h.mem hz) (ht.extend h.preconnected hb h.mem hz)
    hu hv hc

theorem Gate.jump_of_clash (g : Gate x a b s t) (g' : Gate y a b u v) (hx : H.Crown x)
    (hl : H.Live x {a,b}) (hc : s.nu u ≠ t.nu v) : Jump y a b u v :=
  g'.split.resolve_left fun hl' =>
    hc (live_compare hx g.ne g.left g.right g'.left g'.right hl hl')

end Token
end OAI.Geometry.PlaneColoring.Cover
