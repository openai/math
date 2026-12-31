module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Skip
public import OAI.Geometry.PlaneColoring.Cover.Ribbon.CapClose

/-!
# Stripe obstruction

This plays the role of the Hairpin Lemma in the Ribbon Theorem.
We don't need its full strength; the additional hypotheses
(when there is a double) allow us to bypass the projection and pinwheel
steps in the original proof.

Take five successive knots u,p,x,q,v. Compare on S(u) the two caps,
for x and v; the symmetric difference is a stripe missing both
colors of P(q) by straddle on the skip from x to v. Away from the narrow
arcs the stripe is thus monochromatic: `Stripe` ensures that only one
singleton reading remains. Even at a double, we'll rule out any stripe
on the backside arc by a tie argument. This lets us apply `Cap.close`
around the crossing x-p opposite to the selected arc's side.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology
open scoped RealInnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon

variable {H : Cover} {u p x q v : H.Knot}

def Stripe (u p q v : H.Knot) : Prop :=
  (q.P ∩ u.R).Nonempty ∧ (q.P ∩ u.J).Nonempty ∧
    (H.Double u.x → ¬H.Double v.x ∧
      (∃ c, c ∈ q.P ∧ c ∈ u.R ∧ c ∈ v.M) ∧
      (∃ d, d ∈ u.P ∧ d ∉ p.P ∧ d ∈ v.M))

namespace Stripe

theorem miss (k : Skip x q v) {z : ℂ} (hs : Split x.x v.x z)
    {c : Color} (hc : c ∈ q.P) : c ∉ H.M z := by
  rw [H.mem_M]
  have rule := H.straddle (x := z) (q.arc.isConnected_trace _).isPreconnected (Knot.trace_subset_color hc)
  rcases hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact rule ⟨_,k.left.mem,h₁⟩ ⟨_,k.right.mem,h₂⟩
  · exact rule ⟨_,k.right.mem,h₂⟩ ⟨_,k.left.mem,h₁⟩

variable [H.Knots]

/-- A monochromatic witness on the stripe off of narrow arcs. -/
theorem mono (s : Stripe u p q v) (k : Skip x q v) :
    ∃ c, ∀ t, Split x.x v.x (u.x + ray t) →
      (¬∃ r : H.Knot, r.x = u.x ∧ u.x + ray t ∈ r.trace) →
      u.x + ray t ∈ H c := by
  obtain ⟨a,ha⟩ := s.2.1
  obtain ⟨hq,hj⟩ := Finset.mem_inter.mp ha
  have one : (u.J.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem hj]; simp [Knot.J,u.crown.outside_card]
  obtain ⟨c,he⟩ := Finset.card_eq_one.mp one
  refine ⟨c, fun t hs hn => ?_⟩
  rw [← u.crown.read_narrow_iff, not_frequently] at hn
  have sub : ∀ᶠ z in 𝓝 t, H.M (u.x + ray z) ⊆ H.M (u.x + ray t) :=
    (continuous_const.add continuous_ray).continuousAt.eventually (H.eventually_M_subset _)
  obtain ⟨z,hz,no,ss⟩ := ((H.frequently_regular u.x t).and_eventually (hn.and sub)).exists
  apply H.mem_M.mp
  apply ss
  rcases hz.letter.singleton_or_blocker with ⟨b,hb,e⟩ | h
  · have mb : b ∈ H.M (u.x + ray z) := by simp [e]
    have ne : b ≠ a := by
      rintro rfl
      exact miss k hs hq (ss mb)
    have : b ∈ u.J.erase a := Finset.mem_erase.mpr ⟨ne, mem_outside.mpr hb⟩
    rw [he, Finset.mem_singleton] at this
    rwa [← this]
  · rcases u.crown.blocker_iff_pair.mp h with e | e
    · exact (no (by rw [← e]; exact hz.reading)).elim
    · obtain ⟨b,hb⟩ := s.1
      obtain ⟨hbq,hbr⟩ := Finset.mem_inter.mp hb
      exact (miss k hs hbq (ss (by rwa [e]))).elim

/-- Ties at a single crown use its unique arc. -/
theorem in_trace (k : H.Knot) {y : ℂ} (hn : H.NTie k.x y) (hs : ¬H.Double k.x) :
    y ∈ k.trace := by
  obtain ⟨l,i,hx,rfl⟩ := hn.exists_tip
  obtain rfl : k = l := Classical.byContradiction fun h => hs (k.double_of_ne hx.symm h)
  exact k.arc.tip_mem _ _

theorem backside (h : u.Adj p) {r : H.Knot} (hx : r.x = u.x) (hne : u ≠ r)
    {c d : Color} (hc : c ∈ u.R) (hd : d ∈ u.P) (hn : d ∉ p.P) :
    ∃ i, H.narrow (r.tip i) = {d,c} := by
  have dbl := u.double_of_ne hx.symm hne
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨a,b,e,f,t⟩ := u.table i
  have pos : u.pos i := by rw [Knot.pos, ← hi]; exact h.ntie.pos_of_double dbl
  rw [Knot.P, hi, t.pos pos] at hn
  rw [t.narrow, Finset.mem_insert, Finset.mem_singleton] at hd
  obtain rfl := hd.resolve_left (fun eq => hn (by simp [eq]))
  obtain ⟨hl,hr⟩ := t.backside r hx hne.symm
  rw [t.wide, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact ⟨_,hl⟩
  · exact ⟨_,hr⟩

variable (s : Stripe u p q v) (f : Skip u p x) (g : Skip p x q) (k : Skip x q v)

include f g in
/-- If double, the front arc endpoints lie inside the caps
for x and q (or, without q-cap defined, the respective disks). -/
theorem tips_close (hd : H.Double u.x) (i : Bool) :
    dist (u.tip i) x.x ≤ 1 ∧ dist (u.tip i) q.x ≤ 1 := by
  rw [← u.nbr_x]
  by_cases h : u.nbr i = p
  · rw [h]; exact ⟨f.right.dist_eq.le,g.lt.le⟩
  · have e : Skip (u.nbr i) u p := ⟨u.adj_nbr _, f.left.symm, h⟩
    exact ⟨((e.triple_comparison f).1 (e.right.ntie.pos_of_double hd)).le,
      e.four f g⟩

include s f g k

theorem no_back {r : H.Knot} (hx : r.x = u.x) (hne : u ≠ r)
    {z : ℂ} (hz : Split x.x v.x z) (hm : z ∈ r.trace) : False := by
  have dbl := u.double_of_ne hx.symm hne
  have anti := r.arc_eq_antipode hx hne.symm
  have far {y} (hy : y ∈ r.trace) : 1 < dist y x.x := by
    obtain ⟨C,-⟩ := f.cap
    apply C.antipode_outside u.arc (fun i => (tips_close f g dbl i).1)
    rwa [← anti, ← hx]
  have close : dist v.x z < 1 := by
    rw [dist_comm]
    rcases hz with hz | hz
    · exact (lt_asymm hz.1 (far hm)).elim
    · exact hz.2
  -- Choose a backside endpoint by its narrow colors.
  obtain ⟨single, ⟨c,cq,cu,cv⟩, ⟨d,du,dp,dv⟩⟩ := s.2.2 dbl
  obtain ⟨i,he⟩ := backside f.left.symm hx hne cu du dp
  have ht : r.tip i ∈ r.trace := r.arc.tip_mem _ _
  -- Color c, using q's arc to rule out <; color d, using r's arc to rule out >.
  have lower : 1 ≤ dist (r.tip i) v.x := by
    by_contra! hl
    exact miss k (.inr ⟨far ht, hl⟩) cq ((r.tips i).narrow_subset (by simp [he]))
  have upper : dist (r.tip i) v.x ≤ 1 := by
    rw [dist_comm]
    by_contra! hu
    have dr : d ∈ r.P := by rwa [Knot.P,hx]
    exact H.straddle (r.arc.isConnected_trace _).isPreconnected (Knot.trace_subset_color dr)
      ⟨_,hm,close⟩ ⟨_,ht,hu⟩ (H.mem_M.mp dv)
  have tie : H.CTie (r.tip i) v.x := ⟨r.tips i,v.crown,upper.antisymm lower⟩
  have sub : H.narrow (r.tip i) ⊆ v.M := by
    rw [he]
    exact Finset.insert_subset dv (Finset.singleton_subset_iff.mpr cv)
  rcases tie.narrow_cases sub with n | shaft
  · have nearq := v.arc.dist_lt (in_trace v n.symm single) k.right.symm.mem
    have nearq' := (tips_close f g dbl i).2
    have d : dist (r.tip i) (u.tip i) = 2 := by
      rw [Knot.tip,anti,hx,Knot.tip,ShortArc.antipode_tip]
      rw [dist_eq_norm, show ∀ a b : ℂ, a + (a - b) - b = 2 * (a-b) by intros; ring,
        norm_mul, ← dist_eq_norm, u.arc.dist_tip]
      norm_num
    linarith [dist_triangle (r.tip i) q.x (u.tip i), dist_comm q.x (u.tip i)]
  · have lt := shaft.far_one (r.ntie_tip i).symm
    rw [hx] at lt
    exact lt.not_ge (f.four g k)

theorem close (D : Cap u.x v.x) :
    ∃ i, x.x = p.tip (!i) ∧ dist (x.x - p.x) (D.dir i) ≤ 1 := by
  obtain ⟨C,i,w,he,hx,hp⟩ := f.cap
  obtain ⟨c,hc⟩ := s.mono k
  refine ⟨i,he,?_⟩
  rw [← hx]
  apply C.close D i H c w
  intro t split far
  apply hc _ split
  rintro ⟨r,hr,h⟩
  by_cases ne : u ≠ r
  · exact s.no_back f g k hr ne split h
  obtain rfl := not_not.mp ne
  have lt := u.arc.dist_lt h f.left.symm.mem
  rw [hp, ← dist_add_left u.x, add_sub_cancel] at far
  exact lt_asymm far lt

theorem incompatible (s' : Stripe v q p u) (hne : u.x ≠ v.x)
    (hairpin : ¬ (H.NPos p.x x.x ↔ H.NPos x.x q.x)) : False := by
  obtain ⟨D⟩ := Cap.exists_of_dist hne (f.four g k)
  obtain ⟨i,hi,di⟩ := s.close f g k D
  obtain ⟨j,hj,dj⟩ := s'.close k.symm g.symm f.symm D.flip
  obtain ⟨b,hp,hq⟩ := g.tips
  rw [p.pos_iff x hi hp, x.pos_iff q hq hj] at hairpin
  obtain rfl : i = j := by
    revert hairpin
    cases i <;> cases j <;> cases b <;> decide
  rw [Cap.dir_flip] at dj
  have norm : ‖D.dir i‖ = 1 := norm_ray _
  have hi' := pow_le_pow_left₀ dist_nonneg di 2
  have hj' := pow_le_pow_left₀ dist_nonneg dj 2
  rw [dist_eq_norm, norm_sub_sq_real, norm, ← dist_eq_norm, g.left.dist_eq] at hi'
  rw [dist_eq_norm, norm_sub_sq_real, norm_neg, norm, ← dist_eq_norm, g.right.dist_eq,
    inner_neg_right] at hj'
  have h := real_inner_le_norm ((x.x - p.x) - (x.x - q.x)) (D.dir i)
  rw [inner_sub_left, show (x.x - p.x) - (x.x - q.x) = q.x - p.x by abel, norm,
    ← dist_eq_norm] at h
  linarith [g.symm.lt]

end Stripe

end OAI.Geometry.PlaneColoring.Cover.Ribbon
