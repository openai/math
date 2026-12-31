module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Middle
public import OAI.Geometry.PlaneColoring.Cover.BlockerProperties
public import OAI.GeometricTopology.Continuum.BoundaryBumping

/-!
# Dust conflict rule

Trace a palette edge on the final carrier either to an ordinary exterior
site or to a special edge. Even for ordinary sites we use the plain-site
locus as a closed envelope, to control limits near exceptional joints
(which cannot be corners). Lifting an exceptional end with prescribed
pair yields uniqueness of site; the lift loci are therefore dust.
Here all that is needed of the construction is summarized by `Traces`.
-/

open OAI.GeometricTopology.Continuum

@[expose] public section
open Set
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} {P : Post}

structure Traces (G : H.Surgery P) (f : ℂ → ℂ) (pal : ℂ → Set P.Token) where
  proper : IsProperMap f
  closed : IsClosed {p : ℂ × P.Token | p.2 ∈ pal p.1}
  pos ⦃x t⦄ : t ∈ pal x → P.Pos t (f x)

  ordinary : Set ℂ
  envelope : Set ℂ
  sub : ordinary ⊆ envelope
  closed_env : IsClosed envelope
  base ⦃x⦄ : x ∈ ordinary → PlainSite H P (f x) (pal x)
  fresh ⦃x⦄ : x ∈ ordinary → ∀ᶠ y in nhds x, InjOn P.color (pal y)
  special ⦃x⦄ : x ∉ ordinary → ∀ ⦃s t⦄, s ∈ pal x → t ∈ pal x → s ≠ t → G.Special s t
  not_crown ⦃x⦄ : x ∈ envelope → ¬H.Crown (f x) → x ∈ ordinary
  unique ⦃x y a b z⦄ : x ∈ ordinary → y ∈ ordinary → f x = f y →
    G.Exceptional a b (f x) z → P.HasColors (pal x) {a,b} →
    P.HasColors (pal y) {a,b} → x = y

lemma hasColors_pair {A : Set P.Token} {s t} (hs : s ∈ A) (ht : t ∈ A) :
    P.HasColors A {P.color s,P.color t} := by
  intro i hi
  rw [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨_,hs,rfl⟩
  · exact ⟨_,ht,rfl⟩

lemma PlainSite.liveEdge {x A} (h : PlainSite H P x A) {s t}
    (hs : s ∈ A) (ht : t ∈ A) (hne : s ≠ t) :
    H.LiveEdge P x s t where
  left := h.has_occ hs
  right := h.has_occ ht
  ne := fun he => hne (P.occ_unique (h.has_occ hs) (h.has_occ ht) he)
  live := h.live (hasColors_pair hs ht)

namespace Traces

variable {G : H.Surgery P} {f : ℂ → ℂ} {pal : ℂ → Set P.Token}
  (T : Traces G f pal) {x y : ℂ} {a b : Color} {s t u v : P.Token}

def locus (a b : Color) : Set ℂ :=
  T.envelope ∩ {x | P.HasColors (pal x) {a,b}}

def lifted (a b : Color) : Set ℂ :=
  T.locus a b ∩ {x | ∃ y, G.Exceptional a b (f x) y}

def dust : Set ℂ :=
  ⋃ i : Color × Color, T.lifted i.1 i.2

lemma closed_locus (a b) : IsClosed (T.locus a b) := by
  apply T.closed_env.inter
  unfold Post.HasColors
  rw [ofPred_forall]
  refine isClosed_iInter fun i => ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun _ => ?_
  exact P.isClosed_exists T.proper.continuous
    (T.closed.inter (isClosed_eq (P.lc_color.continuous.comp continuous_snd) continuous_const))
    (fun _ _ h => T.pos h.1)

lemma closed_lifted (a b) : IsClosed (T.lifted a b) :=
  (T.closed_locus a b).inter ((G.closed a b).preimage T.proper.continuous)

lemma closed_dust : IsClosed T.dust :=
  isClosed_iUnion_of_finite fun _ => T.closed_lifted _ _

lemma lifted_ord (hx : x ∈ T.lifted a b) : x ∈ T.ordinary :=
  T.not_crown hx.1.1 (G.exceptional_nonCrown hx.2.choose_spec)

lemma fresh_dust (hx : x ∈ T.dust) : ∀ᶠ y in nhds x, InjOn P.color (pal y) :=
  let ⟨_,h⟩ := mem_iUnion.mp hx
  T.fresh (T.lifted_ord h)

lemma dust_lifted (a b) : Dust (T.lifted a b) := by
  intro K hs hc hp
  have h := G.dust a b (image_subset_iff.mpr (fun _ hx => (hs hx).2))
    (hc.image T.proper.continuous) (hp.image _ T.proper.continuous.continuousOn)
  intro x hx y hy
  exact T.unique (T.lifted_ord (hs hx)) (T.lifted_ord (hs hy))
    (h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
    (hs hx).2.choose_spec (hs hx).1.2 (hs hy).1.2

lemma dust_ok : Dust T.dust := by
  rw [← univ_inter T.dust]
  exact dust_inter_iUnion (fun _ => (T.dust_lifted _ _).mono inter_subset_right)
    (fun _ => T.closed_lifted _ _)

include T in
lemma edge (hs : s ∈ pal x) (ht : t ∈ pal x) (hne : s ≠ t) : P.Edge s t := by
  by_cases hx : x ∈ T.ordinary
  · exact G.live_edge ((T.base hx).liveEdge hs ht hne)
  · exact G.special_edge (T.special hx hs ht hne)

/-- Closed forbidden locus for synchronization: on first end, an exterior
lift outside the permitted patches; or a common live triple. -/
def forbidden (U : Set ℂ) (a b : Color) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ f '' (T.locus a b \ U)} ∪
    {p | ∃ q : Palette, q.card = 3 ∧ H.Live p.1 q ∧ H.Live p.2 q}

variable {U : Set ℂ}

lemma closed_forbidden (h : IsOpen U) (a b) : IsClosed (T.forbidden U a b) := by
  refine ((T.proper.isClosedMap _ ((T.closed_locus a b).sdiff h)).preimage continuous_fst).union ?_
  rw [ofPred_exists]
  exact isClosed_iUnion_of_finite (fun q => isClosed_const.inter
    (((H.isClosed_live q).preimage continuous_fst).inter
      ((H.isClosed_live q).preimage continuous_snd)))

lemma good_forbidden (h : T.dust ⊆ U) (he : G.Exceptional a b x y) :
    (x,y) ∉ T.forbidden U a b := by
  rintro (⟨z,⟨hz,hn⟩,(rfl : f z = x)⟩ | ⟨q,hq,hx,hy⟩)
  · exact hn (h (mem_iUnion.mpr ⟨(a,b),hz,y,he⟩))
  · exact G.exceptional_tri he hq hx hy

lemma shares_back (h : P.Shares u v s t) : P.Shares s t u v := by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact Or.inl ⟨h,rfl⟩
  · exact Or.inr ⟨h,rfl⟩

lemma clash_back {δ} {B : P.Comparison δ} (h : Clash B s t u v) :
    Clash B u v s t where
  diff := by rw [← h.eq_left,← h.eq_right]; exact h.diff
  eq_left := h.eq_left.symm
  eq_right := h.eq_right.symm
  conflict := by rw [B.symm u s,B.symm v t]; exact h.conflict

lemma compare {δ : ℝ} (hδ : 0 < δ) (hU : IsOpen U) (h : T.dust ⊆ U) :
    ∃ B : P.Comparison δ, P.Controls B pal U := by
  obtain ⟨B,hspec,hsync⟩ := G.sync (T.forbidden U) δ hδ (T.closed_forbidden hU)
    (fun _ _ _ _ => T.good_forbidden h)
  refine ⟨B,?_,?_⟩
  · intro x s t u v hs ht hne he ha hb hc
    have hcl : Clash B s t u v := ⟨hne,ha,hb,hc⟩
    have hst := mt (congrArg P.color) hne
    rcases G.edge_split he with he'|⟨y,he'⟩
    · exact Or.inr (shares_back (hspec he' (T.edge hs ht hst) (clash_back hcl)))
    by_cases hx : x ∈ T.ordinary
    · left
      by_contra hn
      exact hsync ((T.base hx).liveEdge hs ht hst) he' hcl
        (Or.inl ⟨x,⟨⟨T.sub hx,hasColors_pair hs ht⟩,hn⟩,rfl⟩)
    · exact Or.inr (hspec (T.special hx hs ht hst) he hcl)
  · intro I hI x y hxI hyI s t u v hs ht hne hu hv ha hb hc
    have hcl : Clash B s t u v := ⟨hne,ha,hb,hc⟩
    have hst := mt (congrArg P.color) hne
    have huv := mt (congrArg P.color) (clash_back hcl).diff
    by_cases hx : x ∈ T.ordinary
    · by_cases hy : y ∈ T.ordinary
      · exact (hsync ((T.base hx).liveEdge hs ht hst)
          ((T.base hy).liveEdge hu hv huv) hcl
          (Or.inr ⟨I,hI,(T.base hx).live hxI,(T.base hy).live hyI⟩)).elim
      · exact shares_back (hspec (T.special hy hu hv huv) (T.edge hs ht hst) (clash_back hcl))
    · exact hspec (T.special hx hs ht hst) (T.edge hu hv huv) hcl

end Traces
end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
