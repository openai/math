module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Unpack

/-!
# Reflected columns

A reflected column gives a choice of wide section tags agreeing with
the paper on the nose modulo the cold tails of the **unrestored**
vertices. This sharper choice gives a frayed boundary. The restored
wide sections split by day. And if they split for the cold test too,
the column must vanish.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

section
variable {R V : Type} [Ring R] [Fintype V] {P Q : Ob R}

lemma pile_map (m : V → Submodule R P) (n : V → Submodule R Q)
    (d : P →ₗ[R] Q) (h : ∀ i, ∀ y ∈ m i, d y ∈ n i)
    {x} (hx : x ∈ pile m) : d x ∈ pile n := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨fun i => d (z i),fun i => h i _ (hz i), (map_sum ..).symm⟩

private lemma pure_pile {W : Wharf P V} (w : W.Runs) (e : ∀ x : W.G, x = 0)
    (m : V → Submodule R P) (h : ∀ i, m i ≤ W.room i)
    (v : V) (x) (s : x ∈ W.room v) (hx : x ∈ pile m) : x ∈ m v := by
  classical
  obtain ⟨z,hz,hs⟩ := hx
  let d := fun i => z i - if i = v then x else 0
  have hd (i) : d i ∈ W.room i := by
    refine sub_mem (h i (hz i)) ?_
    split
    · subst i; exact s
    · exact zero_mem _
  choose y hy using hd

  have eq : ∑ i, W.ins i (y i) = 0 := by
    simp [hy,d,Finset.sum_sub_distrib,hs]
  obtain ⟨a,ha⟩ := w.exact y eq
  have : d v = 0 := by rw [←hy, ←ha, e a, map_zero, map_zero]
  have : z v = x := by simpa [d,sub_eq_zero] using this
  rw [← this]
  exact hz v

end

namespace Beam
variable {R : Type} [Ring R] {N M O : Node K R} {d e f} {u : Tuner} {y}

lemma across_comp_L (p : ℕ) (a : Beam N d M e) (b : Beam M e O f)
    (t : N.Turn u y O.x) (s : M.Turn u y O.x)
    (z) :
    ((b.tail u O.x).comp (s.tail e)).L p ((a.tail u y).L p z) =
      ((b.comp a).tail u O.x).L p ((t.tail d).L p z) := by
  rw [←LinearMap.comp_apply, ←Tower.Hom.comp_L,
    t_assoc, a.tail_turn t s, ← t_assoc, tail_comp, Tower.Hom.comp_L]
  rfl

end Beam

open scoped NNReal
namespace Bench
variable {Q : Bench A p I} {ok : Holes → Holes → Prop} {g : Q.Cool ok}
    {P : Q.Principal} {k : ℝ}

lemma exposeX (Q : Bench A p I) (v : Q.Places) (e) (z) :
    (show ((Q.y e).Tail Q.cold v.u e.x).L p from
      Q.sendX v e (Q.restored v e.x z)) ∈ Q.exposed v e := by
  have eq := congrArg (Q.entry v e) (Beam.squareL p v.u e.x (Q.growX_left e Q.cold).symm z)
  refine Submodule.mem_sup_left ⟨((Q.left e Q.cold).tail v.u e.x).L p z,
    Eq.trans ?_ eq.symm⟩
  exact (Beam.twoL p v.u e.x (a := Q.growX e Q.cold)
    (b := Q.enter e Q.cold) rfl _).symm


lemma Cool.exposeY (g : Q.Cool ok) (v : Q.Places) (e) (z) :
    (show ((Q.y e).Tail Q.cold v.u e.x).L p from
      g.sendY v e (Q.restored v e.y z)) ∈ Q.exposed v e := by
  have eq := congrArg (((Q.travel e Q.cold Q.cold).across (g.toRig.turn e .c v.u)).L p)
    (Beam.squareL p v.u e.y (Q.growY_right e Q.cold).symm z)
  refine Submodule.mem_sup_right ⟨((g.toRig.turn e .a v.u).tail Q.cold).L p
    (((Q.right e Q.cold).tail v.u e.y).L p z), Eq.trans ?_ eq.symm⟩
  exact (Beam.across_comp_L p (Q.growY e Q.cold) (Q.travel e Q.cold Q.cold)
    (g.toRig.turn e .a v.u) (g.toRig.turn e .c v.u) _).symm


abbrev Principal.front (P : Q.Principal) (e) (v) :=
  (Q.exposed v e).map (P.iy v e)

abbrev Principal.canvas (P : Q.Principal) x := pile (P.vm x Q.cold).room
abbrev Principal.cloth (P : Q.Principal) x := pile (P.vx x Q.cold).room


variable {w : VPlace} {h h' : ℝ≥0}
namespace Principal.Complete
variable (c : P.Complete g k)
include c

set_option backward.isDefEq.respectTransparency.types false in
lemma leafY (e) (v) (x) :
    P.iy v e (g.sendY v e x) = P.see _ (.vertex e.y) (P.ix v e.y x) := by
  rw [Cool.sendY,LinearMap.comp_apply]
  exact c.leaf e Q.cold_here Q.cold_here g.access.cold v x

lemma diff_front (x : P.VP) (hx : ∀ i, x i ∈ P.canvas i) (e) :
    P.diff x e ∈ pile (P.front e) := by
  refine sub_mem ?_ ?_
  · refine pile_map _ _ (P.see _ (.vertex e.y)) ?_ (hx e.y)
    rintro v _ ⟨z,rfl⟩
    exact ⟨g.sendY v e _, g.exposeY v e z,
      (c.leafY e v (Q.restored v e.y z)).trans
        (congrArg _ (c.restore _ Q.cold_here v z))⟩
  · refine pile_map _ _ (P.see _ (.vertex e.x)) ?_ (hx e.x)
    rintro v _ ⟨z,rfl⟩
    exact ⟨Q.sendX v e _, Q.exposeX v e z,
      (c.root e v (Q.restored v e.x z)).trans (congrArg _ (c.restore _ Q.cold_here v z))⟩

lemma fray_front (d : Q.Dummy w) (a : ok (Q.hot h) (Q.hot h'))
    (e z) (hz : (P.y e (Q.wide w h')).tag g.night z ∈ pile (P.front e)) :
    ∃ y t, ((Q.y e).up Q.wide_le_hot).Γ.L p y +
        ((Q.y e).up Q.wide_le_stake).Γ.L p t = z ∧
      ((Q.y e).load (Q.hot h') (tuner p) e.x).L p y ∈ Q.opened g.near e h h' := by
  have b := c.box (Site.long e) .b' d h'
  refine (b.peel z (P.front e) (fun v => Q.opened v e h h') ?_ ?_ hz).imp
    (fun _ => Exists.imp (fun _ h => ⟨h.1,h.2 _ g.night_near.symm⟩))
  · intro v hv
    rw [← g.opened e a hv]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,hx,rfl⟩, c.up (Site.long e) .b' Q.cold_here
      (Q.hot_here g.infinity) Q.hot_le_cold v x⟩
  · rw [b.infiniteRoom]
    rintro _ ⟨x,_,rfl⟩; exact ⟨_,rfl⟩


lemma glare (d : Q.Dummy w) (a : Q.Hot w h)
    (x : ↥Q.J) (y : P.ob (.vertex x)) :
    ∃ z, (P.vm x (Q.wide w h)).tag g.night z - y ∈ P.canvas x :=
  (c.box (Site.vertex x) .a d h).reach
    (c.rich (Site.vertex x) .a (Q.hot_here g.infinity) (a.hot.vm x))
    (c.rich (Site.vertex x) .a (Q.stake_here d.mem) (a.stake.vm x)) y

lemma splits (d : Q.Dummy w) (x : ↥Q.J) (z) :
    (P.vm x (Q.wide w h)).tag g.night z ∈ P.cloth x ↔
    ∃ y z', ((Q.vx x).up Q.wide_le_hot).Γ.L p y +
      ((Q.vx x).up Q.wide_le_stake).Γ.L p z' =
        (Q.restore x (Q.wide w h)).Γ.L p z := by
  rw [← c.tagRestore x (Q.wide_here g.infinity d.mem)]
  exact (c.box (Site.vertex x) .c d h).splits _

lemma shine_through {T : Ob A.E.R} (r : Report g T)
    (x) (y) (s : y ∈ (P.vx x Q.day).room g.night)
    (hy : y ∈ P.cloth x) : y ∈ pile (P.log r x) := by
  have t := Site.vertex (Q := Q) x
  have hd := Q.day_here g.infinity
  obtain ⟨z,rfl⟩ := pure_pile (c.runs t .c hd)
    ((t.handle g.toRig .c).ΓLzero (g.day.vx x))
    _ (fun v => (c.widen t .c Q.cold_here hd Q.day_le_cold v).le_room)
    _ _ s hy
  refine single_pile _ g.night ⟨z,?_,rfl⟩
  rw [r.there g.night_near]
  trivial

end Principal.Complete

namespace Console

variable {E : Ob A.E.R} (C : Console g E)

abbrev Matte (z : C.P.VP) := ∀ i, z i ∈ C.P.cloth i

lemma matte (z) (hz : z ∈ C.cable.read) : C.Matte z :=
  fun i => pile_mono (C.P.log_le C.info i) ((C.read z).mp hz i)

abbrev Frame (e : E) (z : C.P.VP) :=
  ∀ i, (z - C.base e) i ∈ C.P.canvas i

variable {C} {reflection strict}
  (f : C.Tuned k reflection strict)

namespace Tuned

include f

lemma frame (d : Q.Dummy w) (a : Q.Hot w h)
    (e : E) : ∃ z, C.Frame e (C.a w h z) := by
  choose z hz using fun i => f.floor.glare d a i (C.base e i)
  exact ⟨z,hz⟩

lemma framed_read {e z} (hz : C.Frame e z) : z - C.base e ∈ C.cable.read :=
  (C.read _).mpr (fun i => f.floor.vm_le f.works i (hz i))

variable {e} (re : reflection e)
include re

lemma base_eq : C.base e = C.pitch.paper e := by
  simp [base, (f.right.day e re).1]

lemma cocycle : C.P.diff (C.base e) = 0 := by
  rw [f.base_eq re, ←map_zero C.pitch.flash]
  exact (f.right.exam _ _).mpr ⟨e,(f.right.day e re).1,rfl⟩

lemma framed_front {z} (hz : C.Frame e z) (i) :
    C.P.diff z i ∈ pile (C.P.front i) := by
  have h := f.floor.diff_front _ hz i
  rwa [map_sub,f.cocycle re,sub_zero] at h

lemma fade {z} (hr : z - C.base e ∈ C.cable.read) (s : C.Matte z) : e = 0 := by
  refine f.right.joint e (f.right.day e re).1 ?_
  rw [← f.base_eq re]
  refine f.settled.rigid _ ?_ (f.cocycle re)
  have sb : C.Matte (C.base e) := by
    rw [← sub_sub_cancel z (C.base e)]
    intro i
    exact sub_mem (s i) (C.matte _ hr i)
  exact (C.read _).mpr (fun i =>
    f.floor.shine_through C.info i _ (f.daylight re i) (sb i))

end Tuned
end Console
end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
