module

public import OAI.Geometry.PlaneColoring.Fan.CellRealization
public import OAI.Geometry.PlaneColoring.Fan.TwistExclusion

/-! # Arc law

We take free colors to be exactly those seen along a bank: approach
on the open rail, then at each rail point approach from the given
side. This can be more restrictive than using the whole cell. -/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

variable {H : Cover} {x y : ℂ} {φ θ : ℝ} {t u : Bool} {p : Palette} {a : Color}

/-- Approach the rail, then its endpoint. -/
def bank (x : ℂ) (φ : ℝ) (t u : Bool) :=
  (𝓝[>] (0:ℝ)).bind fun ε => side (walk x φ t ε) x u

def Free (H : Cover) (x : ℂ) (φ : ℝ) (t u : Bool) (a : Color) :=
  Seen H (bank x φ t u) a

lemma free_iff :
    Free H x φ t u a ↔ ∃ᶠ ε in 𝓝[>] 0, Seen H (side (walk x φ t ε) x u) a :=
  frequently_bind

lemma bank_le_resplit (h : Arrives x φ t y θ) (u) :
    bank x φ t u ≤ Cut.half y θ (!t) true := by
  intro s hs
  obtain ⟨U,hU,sub,ho,-⟩ := Cut.nice_half _ _ _ _ _ hs
  have he : ∀ᶠ ε in 𝓝[>] 0, walk x φ t ε ∈ U := h.tends_resplit hU
  change ∀ᶠ ε in 𝓝[>] 0, s ∈ side (walk x φ t ε) x u
  exact he.mono fun _ hz => nhdsWithin_le_nhds (mem_of_superset (ho.mem_nhds hz) sub)

lemma bank_le_half (h : Arrives x φ t y θ) (u) :
    bank x φ t u ≤ Cut.half y θ t u := by
  refine le_inf ((bank_le_resplit h u).trans (Cut.half_le ..)) (le_principal_iff.mpr ?_)
  apply eventually_bind.mpr
  exact .of_forall fun _ => (sign_side ..).mono fun _ hz => show Sign _ _ _ by rwa [← h.2]

lemma bank_le_thin (h : Arrives x φ t y θ) :
    bank x φ t true ≤ Cut.thin y θ := by
  rw [Cut.thin_eq y θ t]
  exact le_inf (bank_le_resplit h _) ((bank_le_half h _).trans inf_le_right)

lemma Rail.Y.free (h : Rail.Y H x φ t a) :
    Free H x φ t false a ∨ Free H x φ t true a := by
  rw [free_iff,free_iff,← frequently_or_distrib]
  exact h.freq.mono fun _ hm => side_seen (H.mem_M.mpr hm) _

lemma Cluster.hit (h : Cluster H x φ t p) (u) :
    ∃ a ∈ p, Free H x φ t u a := by
  have hf : ∃ᶠ ε in 𝓝[>] 0, ∃ a ∈ p, Seen H (side (walk x φ t ε) x u) a := by
    apply h.mono
    intro ε hr
    have hd := dist_walk x φ t ε
    have := side_neBot hd u
    have hs : ∃ a, Seen H (side (walk x φ t ε) x u) a :=
      frequently_exists.mp (Eventually.of_forall H.cover).frequently
    obtain ⟨a,ha⟩ := hs
    exact ⟨a,hr.eq ▸ ha.mem (side_le hd _),ha⟩
  obtain ⟨a,ha⟩ := frequently_exists.mp hf
  exact ⟨a,ha.exists.choose_spec.1,free_iff.mpr (ha.mono fun _ h => h.2)⟩

namespace Frame
open FiniteModel Schema

variable {l : Lot} (f : Frame H l) {d : D}

private lemma fuzzy_project (hd : d.ok l) (x : ℂ) {P : ℝ → Prop}
    (hf : f.InFuzzy (d.flip u) t P) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ θ, P θ ∧ Project u θ (walk x (f.angle d) t ε - x) := by
  obtain ⟨b,hb,hf,θ,hθ,h⟩ := hf
  filter_upwards [f.eventual_inner_neg (hd.flip u) hb hf hθ] with ε neg
  refine ⟨θ,h,?_⟩
  rw [walk,add_sub_cancel_left]
  cases u
  · exact neg
  · rw [show d.flip true = d.opp from rfl,
      ray_shift_neg (f.ray_angle_opp hd),inner_neg_right,neg_neg_iff_pos] at neg
    exact neg

lemma free_obstruction (hd : d.ok l) (h : Free H x (f.angle d) t u a) :
    ¬ f.InFuzzy (d.flip u) t (H.ThroughTangent x a) := by
  intro hf
  obtain ⟨_,hs,θ,ht,hp⟩ := ((free_iff.mp h).and_eventually (f.fuzzy_project hd x hf)).exists
  exact through_excludes ((dist_comm ..).trans (dist_walk ..)) ht hp hs

lemma free_again (hd : d.ok l) (h : Cluster H x (f.angle d) t p)
    (hf : f.InFuzzy (d.flip u) t (H.Tangent x a)) :
    ∃ b ∈ p, b ≠ a ∧ Free H x (f.angle d) t u b := by
  have : ∃ᶠ ε in 𝓝[>] 0, ∃ b ∈ p, b ≠ a ∧ Seen H (side (walk x (f.angle d) t ε) x u) b := by
    apply (h.and_eventually (f.fuzzy_project hd x hf)).mono
    rintro ε ⟨hr,θ,ht,hp⟩
    have he := dist_walk x (f.angle d) t ε
    obtain ⟨b,ne,hb⟩ := tangent_other ((dist_comm ..).trans he) ht hp
    exact ⟨b,hr.eq ▸ hb.mem (side_le he _),ne,hb⟩
  obtain ⟨b,hb⟩ := frequently_exists.mp this
  obtain ⟨_,bp,ne,-⟩ := hb.exists
  exact ⟨b,bp,ne,free_iff.mpr (hb.mono fun _ h => h.2.2)⟩

end Frame

/-- If a palette hits every cluster, it hits every palette on a rail tail. -/
lemma rail_covered (h : ∀ q, Cluster H x φ t q → ¬ Disjoint p q) :
    ∀ᶠ ε in 𝓝[>] 0, ¬ Disjoint p (H.M (walk x φ t ε)) := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr (eventual_cluster H x φ t)] with ε hε he
  rw [isOpen_Ioi.nhdsWithin_eq hε] at he
  have freq := mem_closure_iff_frequently.mp
    ((H.dense_regular x).preimage (isOpenMap_shift φ t) ε)
  obtain ⟨δ,hr,hc,sub⟩ := (freq.and_eventually (he.and
    (((continuous_walk x φ t).tendsto ε).eventually (H.eventually_M_subset _)))).exists
  exact fun dis => h _ (hc _ (Cover.Regular.reading hr)) (dis.mono_right sub)

/-- We use actual 4-fold multiplicity on the rail to witness the
four-color alternative. This implies four colors in the union of banks,
and we need only the consequence for any patch containing both. -/
def Four (H : Cover) (x : ℂ) (φ : ℝ) (t : Bool) :=
  ∃ᶠ ε in 𝓝[>] 0, 4 ≤ (H.M (walk x φ t ε)).card

private lemma both_freq {b : Color}
    (h : ∀ q, Cluster H x φ t q → ¬ Disjoint ({a,b} : Palette) q)
    (ha : Rail.Y H x φ t a) (hb : Rail.Y H x φ t b) :
    ∃ᶠ ε in 𝓝[>] 0, ({a,b} : Palette) ⊆ H.M (walk x φ t ε) := by
  intro hn
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((rail_covered h).and hn)
  have he : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  let K := walk x φ t '' Ioo 0 δ
  have cov : K ⊆ H a ∪ H b := by
    rintro _ ⟨ε,hε,rfl⟩
    obtain ⟨c,hc,hm⟩ := Finset.not_disjoint_iff.mp (hs hε).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact .inl (H.mem_M.mp hm)
    · exact .inr (H.mem_M.mp hm)
  obtain ⟨_,ua,hu⟩ := (ha.freq.and_eventually he).exists
  obtain ⟨_,vb,hv⟩ := (hb.freq.and_eventually he).exists
  have hc : IsPreconnected K := isPreconnected_Ioo.image _ (continuous_walk ..).continuousOn
  obtain ⟨_,⟨ε,hε,rfl⟩,za,zb⟩ := isPreconnected_closed_iff.mp hc _ _ (H.closed a)
    (H.closed b) cov ⟨_,⟨_,hu,rfl⟩,ua⟩ ⟨_,⟨_,hv,rfl⟩,vb⟩
  exact (hs hε).2 (Finset.insert_subset (H.mem_M.mpr za)
    (Finset.singleton_subset_iff.mpr (H.mem_M.mpr zb)))

lemma four_of [H.Good]
    (h : ∀ q, Cluster H x φ t q → ¬ Disjoint p q)
    (pc : p.card = 2)
    (hp : H.Letter (x + ray φ) p)
    (hy : ∀ a ∈ p, Rail.Y H x φ t a) : Four H x φ t := by
  have he : ∀ᶠ ε in 𝓝[>] 0, ¬ H.Live (walk x φ t ε) p :=
    (tendsto_walk ..).eventually ((H.isClosed_live p).isOpen_compl.eventually_mem hp.not_live)
  obtain ⟨a,b,-,rfl⟩ := Finset.card_eq_two.mp pc
  apply ((both_freq h (hy a (by simp)) (hy b (by simp))).and_eventually he).mono
  rintro ε ⟨sub,no⟩
  by_contra! lt
  exact no ((H.live_card_le_three (by omega)).mono sub)

lemma Four.bound (h : Four H x φ t) {l}
    (hl : Tendsto (walk x φ t) (𝓝[>] 0) l) (hp : ∀ a, Seen H l a → a ∈ p) :
    4 ≤ p.card := by
  obtain ⟨_,hw,hs⟩ := (Frequently.and_eventually h (hl.eventually (eventually_seen H l))).exists
  exact hw.trans (Finset.card_le_card (fun _ ha => hp _ (hs _ ha)))

lemma Rail.Core.through (h : Rail.Core H x φ t a) : H.Through (x+ray φ) a := by
  obtain ⟨ε,hm,ne⟩ := (h.component.and (ray_shift_eventually_ne φ t (ray φ))).exists
  have hx : x+ray φ ∈ H a := connectedComponentIn_nonempty_iff.mp ⟨_,hm⟩
  exact Cover.through_iff.mpr
    ⟨_,hm,_,mem_connectedComponentIn hx,fun e => ne (add_left_cancel e)⟩

lemma Rail.E.end_edge (h : Rail.E H x φ t p) : PairHas p (H.Edge (x+ray φ)) := by
  obtain ⟨a,b,ne,rfl,e⟩ := Rail.E_iff.mp h
  exact ⟨_,_,ne,rfl,e.end_edge ne⟩

end OAI.Geometry.PlaneColoring.Fan
