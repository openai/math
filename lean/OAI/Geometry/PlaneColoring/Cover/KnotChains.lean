module

public import OAI.Geometry.PlaneColoring.Cover.KnotSlotAlignment
public import OAI.Geometry.PlaneColoring.Cover.Knot.Neighbors

/-!
# Chains

Pin data yields the start/end rule. The tangent of the neighboring
arc has to agree with the sector constraint at our contact edge;
this pins down the side at which the return tie occurs.
-/

public section
noncomputable section
open Filter _root_.Topology Set

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} (k l : H.Knot) {x y : ℂ} {a d : Color}

namespace Knot

theorem hull_tangent (ha : a ∈ k.P) (b : Bool) :
    H.Hull (k.tip b) a (k.arc.tangent b) := by
  apply Tangent.hull
  have h (t) (ht : t ∈ Ioo k.arc.start k.arc.stop) : k.x + ray t ∈ H a :=
    H.mem_M.mp (k.covers ⟨_, Ioo_subset_Icc_self ht, rfl⟩ ha)
  cases b
  · apply (circle_beam_gt k.x k.arc.start).frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT k.arc.lt] using h
  · apply (circle_beam_lt k.x k.arc.stop).frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsLT k.arc.lt] using h

theorem ray_tangent (b : Bool) :
    ray (k.arc.tangent b) = (k.tip b - k.x) * ray (Sectors.turn b) := by
  unfold ShortArc.tangent Sectors.turn tip ShortArc.tip
  rw [ray_add,add_sub_cancel_left]

end Knot

variable [H.Good] [H.HasParity] [H.SignatureRules] [H.TieRules] [H.ArcRules]

omit [H.Good] [H.HasParity] [H.SignatureRules] [H.ArcRules] in
theorem CTie.opposite_other (h : H.CTie x y) (hb : H.Blocker y {a,d})
    (ha : a ∈ H.M x) (hd : d ∈ H.M x) :
    H.Near x y a ↔ ¬ H.Near x y d := by
  rw [h.near_symm,h.near_symm]
  exact h.symm.opposite hb ha hd

theorem Seat.pin_at (c : H.Seat x) (hx : k.x = x)
    (hm : c.slot.Models k.arc) (b : Bool) : c.Pin (k.tip b) b := by
  subst x
  apply c.pin_of_tip (k.ntie_tip b)
  rw [← hm.ends,Knot.tip,ShortArc.tip,add_sub_cancel_left]

namespace Knot

theorem seated : ∃ c : H.Seat k.x, c.slot.Models k.arc :=
  k.exists_model k.ntie_tip

private theorem sign_rule {b g} (he : l.x = k.tip b) (he' : k.x = l.tip g) :
    H.NPos k.x l.x ↔ b ≠ g := by
  obtain ⟨c,hm⟩ := k.seated
  have pin := c.pin_at k rfl hm b
  rw [← he] at pin
  have ne {a : Color} {t : ℝ} (hl : a ∈ l.P) (ht : H.Hull k.x a t) :
      ray t ≠ -((k.x - l.x) * ray (Sectors.turn g)) := by
    have hu := he'.symm ▸ l.hull_tangent hl g
    have ha : a ∈ H.M k.x := he'.symm ▸ l.covers (l.arc.tip_mem ..) hl
    have hs := (k.crown.pointed ha).short ht hu
    rwa [l.ray_tangent, ← he'] at hs

  constructor
  · rintro hp rfl
    obtain ⟨hs,t,ht,e⟩ := pin.positive hp
    exact ne (by simp [P,hs]) ht (by rw [e, ← neg_mul, neg_sub])
  · intro h
    by_contra hn
    have eq : g = !b := by cases b <;> cases g <;> simp_all only [ne_eq,not_true_eq_false] <;> rfl
    obtain ⟨hs,t,ht,e⟩ := pin.negative hn
    exact ne (by simp [P,hs]) ht (by
      rw [e, eq,Sectors.turn_not, mul_neg,neg_neg,neg_sub])

private theorem all_positive (hd : H.Double k.x) (b : Bool) : k.pos b := by
  obtain ⟨c,hm⟩ := k.seated
  obtain ⟨l,he,ne⟩ := k.exists_other hd
  have nt := k.ntie_tip b
  have hmem := k.arc.tip_mem k.x b
  have hzm : k.x + (k.x - k.tip b) ∈ l.trace := by
    unfold trace
    rw [he,l.arc_eq_antipode he ne]
    exact k.arc.antipode_mem hmem
  let z := k.x + (k.x - k.tip b)
  have hz : z - k.x = -(k.tip b - k.x) := by unfold z; abel
  have hznt := l.arc.dist_mem hzm
  rw [he] at hznt
  have subz : H.narrow k.x ⊆ H.M z := by rw [← he]; exact l.covers hzm
  have hf := (c.side nt.dist_eq nt.left_sub (hm.trace.mp hmem)).2
  have hzslot : z - k.x ∈ c.flip.slot.ran := by
    rw [c.opposite.ran, hz, neg_neg]; exact hm.trace.mp hmem
  have hn : H.Near k.x z c.B := (c.flip.side hznt subz hzslot).1
  by_contra hp
  have eq := ((c.pin_at k rfl hm b).negative hp).1
  have hj : c.J (!b) ∈ H.wide k.x := by rw [c.wide]; cases b <;> simp
  have edge := k.crown.split.edge c.Bmem hj
  have opp := nt.toCTie.opposite_other (eq ▸ nt.rightC.narrow_blocker) edge.left edge.right
  have hnear := not_not.mp (mt opp.mpr (fun h => h.not_far hf))
  exact k.crown.near_opposite edge hn hnear hz

private theorem mkTable (b : Bool) : ∃ a v w d, k.Table b a v w d := by
  obtain ⟨c,hm⟩ := k.seated
  have pin := c.pin_at k rfl hm
  refine ⟨c.J (!b),c.A,c.J b,c.B,c.narrow,?_,?_,?_,
    fun h => ((pin _).positive h).1, fun h => ((pin _).negative h).1,
    fun h => ((pin _).positive h).1,
    fun h => by simpa only [Bool.not_not] using ((pin _).negative h).1,?_⟩
  · rw [R,c.wide]
    cases b
    · rfl
    · exact Finset.pair_comm ..
  · intro y hy
    exact (c.side (k.arc.dist_mem hy) (k.covers hy) (hm.trace.mp hy)).1
  · intro y hy
    exact (c.side (k.arc.dist_mem hy) (k.covers hy) (hm.trace.mp hy)).2
  · intro l he ne
    have hm' : c.flip.slot.Models l.arc :=
      (l.arc_eq_antipode he ne).symm ▸ c.opposite.models hm
    have hb (b : Bool) : H.narrow (l.tip b) = {c.B,c.J (!b)} := by
      have hp := l.all_positive (l.double_of_ne he ne) b
      rw [pos,he] at hp
      rw [((c.flip.pin_at l he hm' b).positive hp).1,c.flip_A,c.flip_J]
    exact ⟨hb _,by simpa using hb (!b)⟩

private theorem sector_tangent (b : Bool) {y : ℂ} (hy : y = k.tip b)
    (S : H.Sectors y) (i : ℤ) (eq : k.P = {S.color i, S.color (i+1)}) :
    ray (S.angle (i+1)) = ray (k.arc.tangent b) := by
  have nt : H.NTie k.x y := hy.symm ▸ k.ntie_tip b
  have hc : S.color i ∈ k.P := by rw [eq]; simp
  have hd : S.color (i+1) ∈ k.P := by rw [eq]; simp
  have c : H.Contact y k.x (S.color i) :=
    ⟨nt.symm.dist_eq,S.mem _,k.crown.narrow_subset hc⟩
  have d : H.Contact y k.x (S.color (i+1)) :=
    ⟨nt.symm.dist_eq,S.mem _,k.crown.narrow_subset hd⟩
  have opp := nt.symm.toCTie.opposite_other (eq ▸ k.crown.narrow_blocker) c.2.1 d.2.1
  have low : ray (S.front i).lo = y-k.x ∨ ray (S.front i).lo = -(y-k.x) := by
    rw [neg_sub]
    rcases S.crown.signed c with h|h
    · have h' := (S.crown.signed d).resolve_left (opp.mp h)
      exact .inr (S.front_touch (S.front_near h) (S.front_far h')).1
    · have h' := not_not.mp (mt opp.mpr (fun hn => hn.not_far h))
      have := (S.front_touch (S.front_far h) (by rw [neg_neg]; exact S.front_near h')).1
      exact .inl (this.trans (neg_sub ..))

  rw [show S.angle (i+1) = (S.front i).lo + Sectors.turn false by
    simp [Sectors.front,Sectors.turn]]
  have ne := (S.crown.pointed (S.mem _)).short (S.front_tangent i false)
    (show H.Hull y (S.color i) (k.arc.tangent b) from
      by simpa only [← hy] using k.hull_tangent hc b)
  change ray ((S.front i).lo + _) ≠ _ at ne
  rw [ray_add,k.ray_tangent,← hy] at ne ⊢
  cases b
  · rcases low with e|e
    · rw [e]
    · exact (ne (by rw [e,neg_mul])).elim
  · have hu : ray (Sectors.turn true) = -ray (Sectors.turn false) :=
      Sectors.turn_not false
    rcases low with e|e
    · exact (ne (by rw [e,hu,mul_neg,neg_neg])).elim
    · rw [e,hu,mul_neg,neg_mul]

end Knot

theorem mkChainRules : ChainRules H where
  pos_iff k l := Knot.sign_rule k l
  pos_of_double n hd := by
    obtain ⟨k,b,rfl,rfl⟩ := n.exists_tip
    exact k.all_positive hd b
  table k := Knot.mkTable k
  tip_tangent k := Knot.sector_tangent k

end OAI.Geometry.PlaneColoring.Cover
