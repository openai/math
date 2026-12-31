module

public import OAI.Geometry.PlaneColoring.LocalPalettes
public import OAI.Topology.CompactBounds
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
import OAI.GeometricTopology.Continuum.ComponentQuotient
import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Original tokens

The token space is the component space of the colored cover. `s.locus` is the set of
original occurrences; `s.At x a` means the `a` color at `x` gives token `s`.

As an internal convenience we define the strict-near bit on *all* pairs (always false
across colors and false if the distance is identically one).
-/

open OAI.Topology OAI.GeometricTopology.Continuum

public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover)

/-- Color components, as a topological space. -/
def Token :=
  ConnectedComponents {p : ℂ × Color // p.1 ∈ H p.2}
deriving TopologicalSpace, TotallyDisconnectedSpace

namespace Token

private def atoms : Set (ℂ × Color) := {p | p.1 ∈ H p.2}

private theorem closed_atoms : IsClosed (atoms H) := by
  refine isClosed_iff_frequently.mpr fun p hp => ?_
  have he : ∀ᶠ q : ℂ × Color in 𝓝 p, q.2 = p.2 :=
    (continuous_snd.tendsto p).eventually ((isOpen_discrete {p.2}).eventually_mem rfl)
  obtain ⟨q, (hq : q.1 ∈ H q.2), hqe, hs⟩ :=
    (hp.and_eventually (he.and ((continuous_fst.tendsto p).eventually
      (H.eventually_M_subset p.1)))).exists
  exact H.mem_M.mp (hs (hqe ▸ H.mem_M.mpr hq))

variable {H}

private def loc (p : atoms H) : ℂ := p.val.1
private def mark (p : atoms H) : Color := p.val.2
private def out : atoms H → H.Token := ConnectedComponents.mk
private theorem proper_loc : IsProperMap (loc (H := H)) :=
  isProperMap_fst_of_compactSpace.comp (closed_atoms H).isClosedEmbedding_subtypeVal.isProperMap
private theorem cont_mark : Continuous (mark (H := H)) :=
  continuous_subtype_val.snd

/-- The token's color. -/
def color : H.Token → Color := cont_mark.connectedComponentsLift

/-- Original occurrences. -/
def locus (s : H.Token) : Set ℂ :=
  loc '' (out ⁻¹' {s})

/-- This token originally occurs here, with this color. -/
structure At (s : H.Token) (x : ℂ) (a : Color) : Prop where
  loc : x ∈ s.locus
  col : s.color = a

theorem lc_color : IsLocallyConstant (color (H := H)) :=
  (IsLocallyConstant.iff_continuous _).mpr cont_mark.connectedComponentsLift_continuous

private theorem quotient_out : IsQuotientMap (out (H := H)) :=
  ConnectedComponents.isQuotientMap_coe

instance : Nonempty H.Token := by
  obtain ⟨a, ha⟩ := H.cover 0
  exact ⟨out ⟨(0,a), ha⟩⟩

theorem subset (s : H.Token) : s.locus ⊆ H s.color := by
  rintro x ⟨p, (rfl : out p = s), rfl⟩
  exact p.property

theorem nonempty (s : H.Token) : s.locus.Nonempty := by
  obtain ⟨p,hp⟩ := quotient_out.surjective s
  exact ⟨_, p, hp, rfl⟩

private theorem fiber (p : atoms H) : out ⁻¹' {out p} = connectedComponent p :=
  connectedComponents_preimage_singleton

theorem conn (s : H.Token) : IsPreconnected s.locus := by
  obtain ⟨p,rfl⟩ := quotient_out.surjective s
  rw [locus, fiber]
  exact isPreconnected_connectedComponent.image loc proper_loc.continuous.continuousOn

variable {s t : H.Token} {x y : ℂ} {a : Color}

theorem diam (hx : x ∈ s.locus) (hy : y ∈ s.locus) : dist x y ≤ 1 :=
  H.dist_le_one s.conn s.subset hx hy

private theorem good_topology :
    IsProperMap (out (H := H)) ∧ LocallyCompactSpace H.Token ∧ T2Space H.Token ∧
    SecondCountableTopology H.Token := by
  have := (closed_atoms H).locallyCompactSpace
  refine components_topology (X := atoms H) fun p => ?_
  refine (proper_loc.isCompact_preimage (isCompact_closedBall (loc p) 1)).of_isClosed_subset
    isClosed_connectedComponent ?_
  rw [← fiber]
  intro q hq
  exact diam (s := out p) ⟨q,hq,rfl⟩ ⟨p,rfl,rfl⟩

instance : LocallyCompactSpace H.Token := good_topology.2.1
instance : T2Space H.Token := good_topology.2.2.1
instance : SecondCountableTopology H.Token := good_topology.2.2.2

theorem isClosed_locus : IsClosed {p : H.Token × ℂ | p.2 ∈ p.1.locus} := by
  have hp := isProperMap_of_comp_of_t2
    (quotient_out.continuous.prodMk proper_loc.continuous) continuous_fst
    (good_topology (H := H)).1
  convert hp.isClosed_range using 1
  ext ⟨s,x⟩
  exact exists_congr fun _ => Prod.mk.injEq .. |>.symm.to_iff

theorem compact_over {K : Set ℂ} (h : IsCompact K) :
    IsCompact {s : H.Token | ∃ x ∈ K, x ∈ s.locus} := by
  convert ((proper_loc (H := H)).isCompact_preimage h).image quotient_out.continuous using 1
  ext s
  exact ⟨by rintro ⟨_,hx,p,hp,rfl⟩; exact ⟨p,hx,hp⟩,
    by rintro ⟨p,hp,e⟩; exact ⟨_,hp,p,e,rfl⟩⟩

theorem compact_under {K : Set H.Token} (h : IsCompact K) :
    IsCompact {x | ∃ s ∈ K, x ∈ s.locus} := by
  convert (good_topology.1.isCompact_preimage h).image proper_loc.continuous using 1
  ext x
  exact ⟨by rintro ⟨s,hs,p,(rfl : out p = s),rfl⟩; exact ⟨p,hs,rfl⟩,
    by rintro ⟨p,hp,rfl⟩; exact ⟨_,hp,p,rfl,rfl⟩⟩

theorem compact (s : H.Token) : IsCompact s.locus :=
  (good_topology.1.isCompact_preimage isCompact_singleton).image proper_loc.continuous

theorem bounds : HasCompactBounds fun (s : H.Token) x => x ∈ s.locus :=
  HasCompactBounds.of_compact fun _ => compact_under

theorem at_loc (hx : x ∈ s.locus) : s.At x s.color :=
  ⟨hx,rfl⟩

theorem At.region (h : s.At x a) : x ∈ H a :=
  h.col ▸ s.subset h.loc

theorem At.mem (h : s.At x a) : a ∈ H.M x :=
  H.mem_M.mpr h.region

end Token

open Token

/-- The token originally occurring here for this color; junk if not present. -/
def tok (x : ℂ) (a : Color) : H.Token := by
  classical exact if h : x ∈ H a then out ⟨(x,a),h⟩ else Classical.ofNonempty

theorem at_tok {x : ℂ} {a : Color} (h : a ∈ H.M x) : (H.tok x a).At x a := by
  rw [tok, dite_eq_left (H.mem_M.mp h)]
  exact ⟨⟨_,rfl,rfl⟩,rfl⟩

theorem continuousOn_tok (a : Color) : ContinuousOn (fun x => H.tok x a) (H a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f (x : H a) : atoms H := ⟨(x.val, a), x.property⟩
  have hf : Continuous f :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  convert quotient_out.continuous.comp hf using 1
  funext x
  exact dite_eq_left x.property

namespace Token

variable {H} {s t : H.Token} {x y : ℂ} {a : Color}

theorem At.tok_eq (h : s.At x a) : H.tok x a = s := by
  rw [tok, dite_eq_left h.region]
  obtain ⟨p, (rfl : out p = s), rfl⟩ := h.loc
  obtain rfl := h.col
  rfl

theorem At.unique (h : s.At x a) (h' : t.At x a) : s = t :=
  h.tok_eq.symm.trans h'.tok_eq

theorem At.extend (h : s.At x a) {K : Set ℂ} (hc : IsPreconnected K)
    (hm : ∀ z ∈ K, a ∈ H.M z) (hx : x ∈ K) (hy : y ∈ K) : s.At y a := by
  have hi := hc.image _ ((H.continuousOn_tok a).mono fun z hz => H.mem_M.mp (hm z hz))
  have e : H.tok x a = H.tok y a := hi.subsingleton (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [← h.tok_eq, e]
  exact H.at_tok (hm y hy)

/-- Prove local constancy by considering physical locations with fixed color. -/
theorem lc_of_eventually {Y : Type*} (f : H.Token → Y)
    (h : ∀ ⦃s x a⦄, At s x a → ∀ᶠ y in 𝓝 x, ∀ t, At t y a → f t = f s) :
    IsLocallyConstant f := by
  suffices h' : IsLocallyConstant (f ∘ out) from
    fun K => quotient_out.isOpen_preimage.mp (h' K)
  have ho (p : atoms H) : At (out p) (loc p) (mark p) := ⟨⟨p,rfl,rfl⟩,rfl⟩
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
  filter_upwards [(proper_loc.continuous.tendsto p).eventually (h (ho p)),
      ((IsLocallyConstant.iff_continuous _).mpr cont_mark).eventually_eq p] with q hq e
  exact hq (out q) (e ▸ ho q)

/-! ## The strict-near bit -/

def nu (s t : H.Token) : Bool := by
  classical
  exact decide (s.color = t.color ∧ ∃ x ∈ s.locus, ∃ y ∈ t.locus, dist x y < 1)

theorem nu_near : s.nu t = true ↔ s.color = t.color ∧
    ∃ x ∈ s.locus, ∃ y ∈ t.locus, dist x y < 1 := by simp [nu]

theorem nu_color (h : s.nu t = true) : s.color = t.color :=
  (nu_near.mp h).1

theorem nu_diag (s : H.Token) : s.nu s = true := by
  obtain ⟨x, hx⟩ := s.nonempty
  exact nu_near.mpr ⟨rfl,x,hx,x,hx,by simp⟩

theorem nu_near_symm (h : s.nu t = true) : t.nu s = true := by
  obtain ⟨hc,x,hx,y,hy,hd⟩ := nu_near.mp h
  exact nu_near.mpr ⟨hc.symm,y,hy,x,hx,(dist_comm x y) ▸ hd⟩

theorem nu_symm (s t : H.Token) : s.nu t = t.nu s :=
  Bool.eq_iff_iff.mpr ⟨nu_near_symm, nu_near_symm⟩

theorem near_le (h : s.nu t = true) (hx : x ∈ s.locus) (hy : y ∈ t.locus) : dist x y ≤ 1 := by
  obtain ⟨hc,p,hp,q,hq,hd⟩ := nu_near.mp h
  rcases H.dist_dichotomy s.conn s.subset t.conn (hc.symm ▸ t.subset) with h' | h'
  · exact h' x hx y hy
  · exact (hd.not_ge (h' p hp q hq)).elim

theorem far_ge (h : s.nu t = false) (hc : s.color = t.color)
    (hx : x ∈ s.locus) (hy : y ∈ t.locus) : 1 ≤ dist x y :=
  le_of_not_gt fun hd => Bool.false_ne_true (h.symm.trans (nu_near.mpr ⟨hc,x,hx,y,hy,hd⟩))

theorem At.near (hx : s.At x a) (hy : t.At y a) (hd : dist x y < 1) : s.nu t = true :=
  nu_near.mpr ⟨hx.col.trans hy.col.symm, x,hx.loc,y,hy.loc,hd⟩

theorem At.far (hx : s.At x a) (hy : t.At y a) (hd : 1 < dist x y) : s.nu t = false :=
  Bool.eq_false_iff.mpr fun h => hd.not_ge (near_le h hx.loc hy.loc)

theorem clash_dist {u v : H.Token} {b : Color} (hs : s.At x a) (ht : t.At x b)
    (hu : u.At y a) (hv : v.At y b) (h : s.nu u ≠ t.nu v) : dist x y = 1 := by
  apply le_antisymm
  · exact le_of_not_gt fun hd => h ((hs.far hu hd).trans (ht.far hv hd).symm)
  · exact le_of_not_gt fun hd => h ((hs.near hu hd).trans (ht.near hv hd).symm)

end Token

end OAI.Geometry.PlaneColoring.Cover
