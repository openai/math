module

public import OAI.Geometry.PlaneColoring.Regal.Semantics
import OAI.Geometry.PlaneColoring.Regal.SeamPinning
import OAI.Geometry.PlaneColoring.Fan.NeighborRealization
import OAI.Geometry.PlaneColoring.Regal.TransverseRails
import OAI.Geometry.PlaneColoring.Regal.Plan.DirectedJumps

/-!
# Realizing the Regal rules

A plan assigns points and directions to slots. Reading the score at these
locations gives the symbols in `Plan.symbols`. The near and far contacts
along a link first determine its signs and blocker pairs. These force the
wave rules and complete the proof of `Plan.rules`.
-/

namespace OAI.Geometry.PlaneColoring.Regal.Plan

open OAI.Tactic
open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

/-!
## Link rules
-/

section

open MeshFacts

variable {p : Plan} (i : p.Slot) {v : V} {d : D}

lemma opp_ray (hd : d.ok p.lot) : ray (p.angle i d.opp) = -ray (p.angle i d) := by
  rw [← ray_add_three,ray_eq_ray_iff_coe,AddCircle.coe_add]
  exact angle_opp i hd

lemma point_add (h : Step p.lot v d) :
    p.point i (v.step d) = p.point i v + ray (p.angle i d) :=
  point_step i h

lemma point_back (h : Step p.lot v d) :
    p.point i (v.step d) + ray (p.angle i d.opp) = p.point i v := by
  rw [point_add i h,opp_ray i h.2]; abel

variable {H : Cover} [H.Good] [H.HasParity] (p : Plan) (s : Pipes.Score H)

private lemma coin_signs {x : ℂ} {θ : ℝ} {a b : Color} (u : Bool)
    (hc : H.Crown x) (h : H.Pay x θ {a,b}) :
    Signed H x θ u a ∨ Signed H x θ u b := by
  rcases (hc.pay_iff.mp h).2 with ⟨n,f⟩|⟨f,n⟩ <;> cases u
  · exact .inl ⟨hc,n⟩
  · exact .inr ⟨hc,f⟩
  · exact .inr ⟨hc,n⟩
  · exact .inl ⟨hc,f⟩

private lemma links_signed (i : p.stage.Slot) v d u a :
    (p.links s).signed i v d u a = Signed H (p.point i v) (p.angle i d) u (color a) := rfl

lemma links_rules : LinksRules (p.links s) := by
  constructor
  case prev => exact p.light_rules s
  all_goals
    dsimp only [Stage.Rigid, Stage.All, links_signed]
    dsimp only [links, light, shade, nodes, obs, Model.sig, Model.view, Model.rail,
      fan_point, fan_frame, frame_angle]
  case rigid_coin => intro v d q hv hd i j; rw [point_eq i j hv,angle_eq i j hd]
  case sign_seat => exact fun _ _ _ _ _ h => ⟨h.crown,h.contact.2.1⟩
  case sign_unique => exact fun _ _ _ _ h k => h.2.not_far k.2
  case sign_shared =>
    intro v d u a step i h
    rw [point_add i step]
    exact h.contact.2.2
  case sign_some =>
    rintro v d a step i ⟨hc,ha⟩ h
    rw [point_add i step] at h
    exact (hc.signed ⟨dist_add_ray ..,ha,h⟩).imp (And.intro hc) (And.intro hc)
  case sign_agree =>
    intro v d a step i h k
    rw [point_back i step,point_add i step] at k
    exact h.2.not_far_symm k.2
  case sign_shine =>
    exact fun _ _ _ _ _ hd i h => h.shine (ray_flip (p.frame s i) hd _) _
  case sign_outer => exact fun _ _ _ _ hd i h => h.outer (p.frame s i) hd
  case sign_inner => exact fun _ _ _ _ hd i h => h.inner (p.frame s i) hd
  case near_opp =>
    intro v d a b hd i e h k
    apply e.crown.near_opposite e.edge h.2 k.2
    rw [add_sub_cancel_left,add_sub_cancel_left,opp_ray i hd,neg_neg]
  case pin_left =>
    intro v d u a b step i e ha hb q c
    rw [point_add i step] at c
    exact (pin_force e (opp_ray i step.2) ha hb c).1
  case pin_right =>
    intro v d u a b step i e ha hb q c
    rw [point_add i step] at c
    exact (pin_force e (opp_ray i step.2) ha hb c).2
  case pin_pay =>
    rintro v d a b ⟨step,pair⟩ i e ha hb
    rw [point_add i step,pair.pair_eq]
    exact pin_pay s ha.1 (e.getEdge pair.pair_eq) (opp_ray i step.2) ha.2 hb.2
  case pay_read => exact fun _ _ _ hc _ => pay_read (palette_two.mpr hc)
  case pay_g => exact fun _ _ _ _ h => h.blocker.1
  case pay_e =>
    intro v d q step i h
    obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp h.1
    rw [point_add i step]
    rw [e] at h
    exact ⟨a,b,ne,e,h.edge⟩
  case coin_def => exact fun _ _ _ _ => not_and_or
  case coin_signs =>
    rintro v d u a b pair i ⟨hc,h⟩
    rw [pair.pair_eq] at h
    exact coin_signs u hc h
  case coin_iff_back =>
    rintro v d a b ⟨step,pair⟩ i e ha hb
    rw [point_step i step] at e
    rw [pair.pair_eq]
    exact ⟨ha.1,Cover.pay_of_edge_near_far (e.getEdge pair.pair_eq) ha.2 hb.2⟩
  case coin_unique =>
    rintro v d e q ⟨step,he,ne⟩ i ⟨hc,h⟩ k
    have estep : Step p.lot v e := ⟨step.1,he⟩
    have eq := Cover.pay_exclusive hc
      (by exact (point_back i step).trans (point_back i estep).symm) h k
    rw [point_add i step,point_add i estep] at eq
    exact ne ((p.frame s i).ray_angle_inj step.2 he (add_left_cancel eq))

end

/-!
## Transverse rules
-/

section

variable {H : Cover}

/-- Any two Neighbor models agreeing on B agree on miss (use only
forward implication). -/
private lemma miss_mono {s : Stage} {x y : Neighbor s}
    (hx : NeighborRules x) (hy : NeighborRules y) (e : x.B = y.B)
    i v d t (q : Mask) :
    x.miss i v d t q → y.miss i v d t q := by
  induction h : 64 - q.toNat using Nat.strong_induction_on generalizing q with
  | h n ih =>
    have i₁ := hx.miss_def v d t q i
    have i₂ := hy.miss_def v d t q i
    dsimp only at i₁ i₂
    rw [i₁,i₂,e]
    rintro (k|⟨a,ha,k⟩)
    · exact .inl k
    refine .inr ⟨a,ha,ih _ ?_ (q ||| single a) rfl k⟩
    rw [← h]
    exact (by decide +kernel :
      ∀ q : Mask, ∀ a : C, a < 6 → ¬ q.has a →
        64 - (q ||| single a).toNat < 64 - q.toNat) q a ha.2.1 ha.2.2

variable (p : Plan) (s : Pipes.Score H) (i : p.Slot) {v : V} {d e : D}

include s in
private lemma cross_ok (hd : Step p.lot v d) (he : e.ok p.lot) (ne : e ≠ d)
    (ne' : e ≠ d.opp) :
    Cross (p.point i v) (p.point i (v.step d)) (p.point i (v.step e)) (p.angle i e.opp) := by
  have se : Step p.lot v e := ⟨hd.1,he⟩
  refine ⟨point_back i se,?_⟩
  rw [point_add i hd,point_add i se,opp_ray i he,two_smul]
  refine ⟨dist_add_ray ..,fun h => ne ?_,fun h => ne' ?_⟩
  · exact (p.frame s i).ray_angle_inj he hd.2 (add_left_cancel h.symm)
  · apply (p.frame s i).ray_angle_inj he hd.2.opp
    rw [frame_angle,frame_angle,opp_ray i hd.2]
    linear_combination (norm := abel) h

variable [H.Good] [H.HasParity]

private lemma hit {q : Mask} (n : ¬ (p.force s).dodge i v d q)
    (t : Bool) (r : Palette) (h : Cluster H (p.point i v) (p.angle i d) t r) :
    ¬ Disjoint (palette q) r := by
  let m := p.fan s
  intro disj
  have k := miss_mono m.neighbor_rules m.rules.prev.prev.prev rfl i v d t q ⟨r,h,disj⟩
  cases t
  · exact n (.inl k)
  · exact n (.inr k)

private lemma transverse_pair (hd : Step p.lot v d) (he : e.ok p.lot) (ne : e ≠ d)
    (ne' : e ≠ d.opp) {q : Mask}
    (hy : (p.force s).E i (v.step d) q)
    (n : ¬ (p.force s).dodge i (v.step e) e.opp q) :
    H.Blocker (p.point i v) (palette q) ∧ (H.Crown (p.point i v) →
      H.Pay (p.point i v) (p.angle i d) (palette q)) :=
  (p.cross_ok s i hd he ne ne').force hy (p.hit s i n) (point_add i hd).symm

lemma force_rules : ForceRules (p.force s) where
  prev := p.links_rules s
  rigid_dodge v d q hv hd i j :=
    have k (t) := (p.fan s).rules.prev.prev.prev.rigid_miss v d t q ⟨hv,hd⟩ i j
    or_congr (k false) (k true)
  dodge_def _ _ _ _ := Iff.rfl
  transverse _ _ _ _ g i e n :=
    (p.transverse_pair s i g.1 g.2.1 g.2.2.1 g.2.2.2.1 e n).1.1
  transverse_coin _ _ _ _ g i e n c :=
    ⟨c,(p.transverse_pair s i g.1 g.2.1 g.2.2.1 g.2.2.2.1 e n).2 c⟩
  transverse_color _ _ _ _ g i h :=
    (p.cross_ok s i g.1 g.2.1 g.2.2.1 g.2.2.2).no_single h
  no_interface v d a b c g i h ha hb ne hy hc := by
    obtain ⟨step,pair,c6,ca,cb⟩ := g
    refine third_contact (Nat.le_of_not_gt h) ((p.fan s).step_dist i step)
      ha hb pair.ne (fun e => ne ⟨_,_,pair.ne,pair.pair_eq,e⟩) hy hc
      (VPair.ne ⟨c6,pair.1,ca⟩) (VPair.ne ⟨c6,pair.2.1,cb⟩)

end

/-!
## Wave rules
-/

section

open MeshFacts

lemma exactly_mem (r : Mask) (q : Palette) :
    Exactly r (fun a => color a ∈ q) ↔ q = palette r := by
  refine ⟨fun h => h.eq.symm,?_⟩
  rintro rfl
  refine ⟨contains_mem.mpr (fun _ => id),?_⟩
  rintro ⟨a,n,h⟩
  rw [Mask.has_iff,palette_not,Finset.mem_compl] at n
  exact n.2 h

variable {H : Cover} [H.Good] [H.HasParity] (p : Plan) (s : Pipes.Score H)
variable {v : V} {d : D} {a : C} {k : Spot} {u : Bool}

private lemma color_val {i : p.Slot} {t : Bool} :
    (p.symbols s).colorVal i v d t a u ↔
      (color a ∈ s.letter (p.point i v) (p.angle i d) t ↔ u = true) := by
  rw [← obs_A]
  cases u
  · rw [Bool.false_eq_true,iff_false]; rfl
  · rw [iff_true_intro rfl,iff_true]; rfl

private lemma rail_val {i : p.Slot}
    (h : (p.symbols s).railVal i v d k a u) :
    ∃ q, Cluster H (p.point i v) (p.angle i (atDir p.lot d k)) (atSide k) q ∧
      (color a ∈ q ↔ u = true) := by
  cases u
  · change ¬ ∀ q, Cluster H (p.point i v) (p.angle i (atDir p.lot d k)) (atSide k) q →
      color a ∈ q at h
    simpa using h
  · obtain ⟨q,c,h⟩ := h
    exact ⟨q,c,iff_of_true h rfl⟩

public theorem rules : Rules (p.symbols s) where
  prev := p.force_rules s
  rigid_wave _ _ _ _ _ _ := Iff.rfl
  rigid_exactA v d t q hv hd i j := by
    dsimp only [symbols]
    rw [point_eq i j hv,angle_eq i j hd]
  exactA_def v d t q i := by
    change _ ↔ ¬ Exactly q ((p.obs s).A i v d t)
    have e : (p.obs s).A i v d t =
        fun a => color a ∈ s.letter (p.point i v) (p.angle i d) t :=
      funext fun _ => propext (p.obs_A s ..)
    rw [e,exactly_mem]
    rfl
  rail_change v d k j a u sweep kj i h h' := by
    obtain ⟨hv,m⟩ : v.fixed p.lot ∧ p.Moves d := sweep
    obtain ⟨q,c,hq⟩ := p.rail_val s h
    obtain ⟨q',c',hq'⟩ := p.rail_val s h'
    obtain ⟨z,hz,L,R⟩ := spot_jump s i (fun r => color a ∈ r ↔ u = true)
      m kj c c' hq (by rw [hq']; cases u <;> simp)
    obtain ⟨i',eq,-⟩ := m.sweep_to i s hz
    refine ⟨i',?_⟩
    rw [point_eq i' i hv,eq]
    exact ⟨L, by cases u <;> simpa using R⟩
  want_change v d a u _ := by
    by_cases h : (p.symbols s).wave p.home v d a u
    · obtain ⟨i,L,R⟩ := h
      exact ⟨i,fun _ => ⟨(p.color_val s).mpr L,(p.color_val s).mpr (by simpa)⟩⟩
    · exact ⟨p.home,fun k => (h k).elim⟩
  want_letter v q hm hv := by
    by_cases h : H.Letter (p.point p.home v) (palette q)
    · obtain ⟨d,m,z,hz,k⟩ := locate_letter s p.home hm h
      obtain ⟨i,eq,start⟩ := m.sweep_to p.home s hz
      refine ⟨i,fun _ => ⟨d,⟨hv,m⟩,?_⟩⟩
      dsimp only [Symbols.entrance,symbols]
      rw [point_eq i p.home hv,eq]
      rw [← start] at k
      exact k
    · exact ⟨p.home,fun k => (h k).elim⟩

end

end OAI.Geometry.PlaneColoring.Regal.Plan
