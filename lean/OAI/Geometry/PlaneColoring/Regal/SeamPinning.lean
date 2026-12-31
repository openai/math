module

public import OAI.Geometry.PlaneColoring.Regal.SectorTangents
public import OAI.Geometry.PlaneColoring.PipesToken
public import OAI.Geometry.PlaneColoring.Fan.RailClusters
public import OAI.Geometry.PlaneColoring.OneSidedCircleTangents

public section

namespace OAI.Geometry.PlaneColoring.Regal

open OAI.Tactic
open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

/-!
## Signed contacts at crowns
-/

section

variable {H : Cover} {x : ℂ} {a b : Color} {θ φ : ℝ} {s : Pipes.Score H} {u : Bool}

/-- Sign (negative or positive i.e. near or far) of contact along a ray. -/
@[expose] def Signed (H : Cover) (x : ℂ) (θ : ℝ) (u : Bool) (a : Color) : Prop :=
  if u then H.Crown x ∧ H.Far x (x + ray θ) a else H.Crown x ∧ H.Near x (x + ray θ) a

lemma Signed.crown (h : Signed H x θ u a) : H.Crown x := by
  cases u <;> exact h.1

lemma Signed.contact (h : Signed H x θ u a) : H.Contact x (x + ray θ) a := by
  cases u <;> exact h.2.1

lemma Signed.dot (h : Signed H x θ u a)
    (fwd : ray φ = if u then -ray θ else ray θ)
    {z : ℝ} (hz : H.ThroughHull x a z) :
    0 ≤ ⟪ray z, ray φ⟫_ℝ := by
  cases u
  · rw [fwd,ite_eq_right Bool.false_ne_true]
    simpa only [add_sub_cancel_left] using h.2.dot hz
  · rw [fwd,ite_eq_left rfl,inner_neg_right,neg_nonneg]
    simpa only [add_sub_cancel_left] using h.2.dot hz

section endpoint

variable {l r : ℝ} (lr : l < r) (short : r < l + 3)
include lr short

lemma start_perp (zl : ⟪ray l, ray φ⟫_ℝ = 0) (pr : 0 ≤ ⟪ray r, ray φ⟫_ℝ) :
    ray l = -ray (φ + 3/2) :=
  (Cover.orthogonal_pair zl).resolve_left fun e => (after_neg e lr short).not_ge pr

lemma end_perp (pl : 0 ≤ ⟪ray l, ray φ⟫_ℝ) (zr : ⟪ray r, ray φ⟫_ℝ = 0) :
    ray r = ray (φ + 3/2) := by
  refine (Cover.orthogonal_pair zr).resolve_right fun e => ?_
  have e' : ray (r - 3) = ray (φ + 3/2) := by rw [ray_sub_three,e,neg_neg]
  exact (after_neg e' (a := l) (by linarith) (by linarith)).not_ge pl

lemma endpoint_lit (pl : 0 ≤ ⟪ray l, ray φ⟫_ℝ) (pr : 0 ≤ ⟪ray r, ray φ⟫_ℝ) :
    Lit l φ false ∧ Lit r φ true := by
  constructor
  · rcases pl.eq_or_lt with z|p
    · filter_upwards [shift_perp_neg φ] with ε h
      rwa [start_perp lr short z.symm pr,inner_neg_left,neg_pos]
    · exact .of_pos p
  · rcases pr.eq_or_lt with z|p
    · filter_upwards [shift_perp_pos φ] with ε h
      rwa [end_perp lr short pl z.symm]
    · exact .of_pos p

end endpoint

lemma Signed.shine (h : Signed H x θ u a)
    (fwd : ray φ = if u then -ray θ else ray θ) (k : Bool) :
    Shine s x φ k k a := by
  have hx := h.crown
  let S := s.sectors x hx
  obtain ⟨i,rfl⟩ := S.mem_iff.mp h.contact.2.1
  have lit := endpoint_lit (sector_lt S i) (S.short i)
    (h.dot fwd (start_hull S i)) (h.dot fwd (end_hull S i))
  refine ⟨hx,i,rfl,?_⟩
  cases k
  · exact lit.1
  · exact lit.2

variable {l : Lot} (f : Frame H l) {d : D}
open Fan.Schema (back)
lemma ray_flip (hd : d.ok l) (u : Bool) :
    ray (f.angle (d.flip u)) = if u then -ray (f.angle d) else ray (f.angle d) := by
  cases u
  · rfl
  · exact f.ray_angle_opp hd

lemma Signed.outer (hd : d.ok l) (h : Signed H x (f.angle d) u a) :
    ¬ f.InInner (d.flip u).even (H.ThroughTangent x a) := by
  rw [f.inInner_iff (hd.flip _) (fun _ _ e t => t.congr e)]
  rintro ⟨z,n,t⟩
  exact n.not_ge (h.dot (ray_flip f hd u) t.hull)

lemma Signed.inner [H.Good] [H.HasParity] (hd : d.ok l) (h : Signed H x (f.angle d) u a) :
    f.InInner (back d u).even (H.ThroughTangent x a) := by
  have opp : ray (f.angle (back d u)) = -ray (f.angle (d.flip u)) := by
    rw [back,ray_flip f hd,ray_flip f hd]; cases u <;> simp
  rw [f.inInner_iff (show (back d u).ok l from hd.flip _) (fun _ _ e t => t.congr e)]
  by_contra! n
  have zero {z} (t : H.ThroughTangent x a z) : ⟪ray z, ray (f.angle (d.flip u))⟫_ℝ = 0 := by
    refine le_antisymm (not_lt.mp fun p => n z ?_ t) (h.dot (ray_flip f hd u) t.hull)
    rwa [opp,inner_neg_right,neg_neg_iff_pos]
  obtain ⟨v,w,t,t',ne,ne'⟩ := h.crown.solid h.contact.2.1
  exact (Cover.parallel_of_orth (norm_ray _) (zero t) (zero t')).elim ne ne'

end

/-!
## Pinning a rail to a crown seam
-/

section

variable {H : Cover} {x y : ℂ} {a b : Color} {q : Palette}
variable {θ φ : ℝ} {u : Bool}

lemma walk_beam (y : ℂ) (φ : ℝ) (u : Bool) :
    Tendsto (walk y φ u) (𝓝[>] (0:ℝ))
      (beam (y + ray φ) (if u then φ + 3/2 else φ - 3/2)) := by
  cases u
  · refine (circle_beam_lt y φ).comp (tendsto_nhdsWithin_iff.mpr ⟨shift_tendsto φ false,?_⟩)
    filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
    simpa [shift]
  · refine (circle_beam_gt y φ).comp (tendsto_nhdsWithin_iff.mpr ⟨shift_tendsto φ true,?_⟩)
    filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
    simpa [shift]

lemma pay_read (hc : q.card = 2) :
    H.Pay x θ q ↔ Cluster H x θ false q ∨ Cluster H x θ true q := by
  rw [Cover.pay_iff,and_iff_right hc]
  exact ⟨cluster_or,fun h => h.elim Cluster.freq Cluster.freq⟩

private lemma pin_angle (opp : ray φ = -ray θ) (S : H.Sectors x) (n : ℤ)
    (h : Signed H x θ u (S.color n)) (orth : ⟪ray (S.angle (n+1)), ray θ⟫_ℝ = 0) :
    ray (S.angle (n+1)) = ray (if u then φ + 3/2 else φ - 3/2) := by
  cases u
  · rw [end_perp (sector_lt S n) (S.short n) (h.dot rfl (start_hull S n)) orth,
        ite_eq_right Bool.false_ne_true, show φ - 3/2 = (φ - 3) + 3/2 by ring]
    rw [ray_add (φ-3), ray_sub_three, opp, neg_neg, ← ray_add]
  · exact end_perp (sector_lt S n) (S.short n) (h.dot opp (start_hull S n))
      (by rw [opp,inner_neg_right,orth,neg_zero])

variable [H.Good] [H.HasParity] {s : Pipes.Score H}

lemma pin_force (e : s.next x a b) (opp : ray φ = -ray θ)
    (ha : Signed H x θ u a) (hb : Signed H x θ (!u) b)
    (c : Cluster H (x + ray θ) φ u q) : a ∈ q ∧ b ∈ q := by
  obtain ⟨hx,n,rfl,rfl⟩ := e
  let S := s.sectors x hx
  obtain ⟨orth,h⟩ := S.pin (y := x + ray θ) n (by
    cases u
    · exact .inl ⟨ha.2,hb.2⟩
    · exact .inr ⟨hb.2,ha.2⟩)
  rw [add_sub_cancel_left] at orth
  have beam_lim := walk_beam (x + ray θ) φ u
  rw [show (x + ray θ) + ray φ = x by rw [opp]; abel] at beam_lim
  rw [beam_congr_ray (pin_angle opp S n ha orth)] at h
  obtain ⟨ε,r,k⟩ := (c.and_eventually (beam_lim.eventually h)).exists
  rw [← r.eq]; exact k (dist_add_ray' ..)

lemma cluster_pay (c : Cluster H x θ u q) (ha : a ∈ q) (hb : b ∈ q) (ne : a ≠ b) :
    H.Pay x θ {a,b} := by
  have sub : ({a,b} : Palette) ⊆ q :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have card : ({a,b} : Palette).card = 2 := Finset.card_pair ne
  have block : H.Blocker x q := ⟨c.freq.exists, card.ge.trans (Finset.card_le_card sub)⟩
  obtain rfl := Finset.eq_of_subset_of_card_le sub (block.card.le.trans card.ge)
  exact Cover.pay_iff.mpr ⟨card,c.freq⟩

lemma pin_signed_pay (e : s.next x a b) (opp : ray φ = -ray θ)
    (ha : Signed H x θ u a) (hb : Signed H x θ (!u) b) :
    H.Pay (x + ray θ) φ {a,b} := by
  have c : Cluster H (x + ray θ) φ u _ := s.sync_one (x + ray θ) φ u
  obtain ⟨a',b'⟩ := pin_force e opp ha hb c
  exact cluster_pay c a' b' e.edge.ne

lemma pin_pay (s : Pipes.Score H) (hx : H.Crown x) (e : H.Edge x a b)
    (opp : ray φ = -ray θ) (ha : H.Near x (x + ray θ) a) (hb : H.Far x (x + ray θ) b) :
    H.Pay (x + ray θ) φ {a,b} := by
  rcases s.orient hx e with k|k
  · exact pin_signed_pay (u := false) k opp ⟨hx,ha⟩ ⟨hx,hb⟩
  · rw [Finset.pair_comm]
    exact pin_signed_pay (u := true) k opp ⟨hx,hb⟩ ⟨hx,ha⟩

end

end OAI.Geometry.PlaneColoring.Regal
