module

public import OAI.Geometry.PlaneColoring.Carrier
public import OAI.Geometry.PlaneColoring.Post.Surgery

/-! Elementary consequences of the carrier interface. -/

@[expose] public section
noncomputable section
open OAI.Topology
namespace OAI.Geometry.PlaneColoring.Carrier

open Set Filter _root_.Topology
variable {P : Post} (C : Carrier P)
lemma pal_bounds : HasCompactBounds fun x t => t ∈ C.pal x :=
  (P.bounds_pos.comp C.proper.continuous).mono C.position

lemma pal_compact_over {K : Set ℂ} (hK : IsCompact K) :
    IsCompact {t | ∃ x ∈ K, t ∈ C.pal x} := by
  let T := {p : ℂ × P.Token | p.1 ∈ K ∧ p.2 ∈ C.pal p.1}
  have hT : IsCompact T := by
    refine (hK.prod (P.compact_over (hK.image C.proper.continuous))).of_isClosed_subset
      ((hK.isClosed.preimage continuous_fst).inter C.closed) ?_
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hx,_,mem_image_of_mem _ hx,C.position ht⟩
  simpa [T, image, Prod.exists] using hT.image continuous_snd

lemma isClosed_hit {A : Set P.Token} (hA : IsClosed A) :
    IsClosed {x | ∃ t ∈ C.pal x, t ∈ A} :=
  HasCompactBounds.isClosed_exists (C.pal_bounds.mono fun _ _ h => h.1)
    (C.closed.inter (hA.preimage continuous_snd))

lemma pal_usc {x : ℂ} {U : Set P.Token} (hU : IsOpen U) (hx : C.pal x ⊆ U) :
    ∀ᶠ y in 𝓝 x, C.pal y ⊆ U := by
  simpa [subset_def] using (C.isClosed_hit hU.isClosed_compl).isOpen_compl.eventually_mem
    (x := x) (by rintro ⟨_, h, hn⟩; exact hn (hx h))

lemma pal_finite (x : ℂ) : (C.pal x).Finite :=
  finite_of_encard_le_coe (k := 3) (by simpa using C.card x)

/-- Any locally constant attribute of present tokens locally takes only values
already occurring at the basepoint. -/
lemma pal_usc_attribute {α : Type*} {f : P.Token → α} (h : IsLocallyConstant f) (x : ℂ) :
    ∀ᶠ y in 𝓝 x, f '' C.pal y ⊆ f '' C.pal x :=
  (C.pal_usc (h _) (subset_preimage_image _ _)).mono fun _ => image_subset_iff.mpr

/-- Sites occupied by a post token. -/
def sites (t : P.Token) : Set ℂ := {x | t ∈ C.pal x}

lemma isClosed_sites (t : P.Token) : IsClosed (C.sites t) :=
  C.closed.preimage (continuous_id.prodMk (continuous_const (y := t)))

lemma isCompact_sites (t : P.Token) : IsCompact (C.sites t) := by
  obtain ⟨x,hx⟩ := P.exists_pos t
  refine (C.proper.isCompact_preimage (isCompact_closedBall x 1)).of_isClosed_subset
    (C.isClosed_sites t) ?_
  exact fun y hy => Metric.mem_closedBall.mpr (P.pos_diam (C.position hy) hx)

lemma locallyFinite_center :
    LocallyFinite (fun c : {c // P.Center c} => C.sites c.val) := by
  intro x
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  refine ⟨K,hx,((P.finite_firm_over (hK.image C.proper.continuous)).preimage
    Subtype.val_injective.injOn).subset ?_⟩
  rintro c ⟨y,hy,hyK⟩
  exact ⟨P.center_firm c.2,_,mem_image_of_mem _ hyK, C.position hy⟩

lemma pairwiseDisjoint_center :
    Pairwise (fun c d : {c // P.Center c} => Disjoint (C.sites c.val) (C.sites d.val)) := by
  intro c d h
  apply disjoint_left.mpr
  intro x hc hd
  exact P.spoke_noncenter c.2 (C.edge hc hd (Subtype.val_injective.ne h)) d.2

/-- Light locus. -/
def light : Set ℂ := {x | ∃ t ∈ C.pal x, P.Light t}

lemma disjoint_light {c} (hc : P.Center c) : Disjoint (C.sites c) C.light := by
  apply disjoint_left.mpr
  intro x hx
  rintro ⟨t, ht, hl⟩
  rcases eq_or_ne c t with rfl|h
  · exact P.center_not_light hc hl
  · exact P.spoke_not_light hc (C.edge hx ht h) hl

end OAI.Geometry.PlaneColoring.Carrier
