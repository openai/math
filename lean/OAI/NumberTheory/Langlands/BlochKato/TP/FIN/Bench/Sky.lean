module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Principal

/-!
Actual current on the finite fans.
Interface here is local: at each place choose two antenna submodules,
unobservable vertex and edge tails respectively.
We assume the latter has a *crossing* property: unobserved
intervals at level B can be lifted back to level C with no fog loss.
This is exactly what allows the triangle third-side move.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open Board

namespace Bench

variable (Q : Bench A p I) (v : Q.Places)

abbrev berth (N : Node K A.E.R) (d) := (N.root d v.u).L p
abbrev bank (N) := Q.berth v N Q.cold

structure Antenna where
  vertex (x) : Submodule A.E.R (Q.bank v (Q.vx x))
  edge (e) : Submodule A.E.R (Q.bank v (Q.y e))

abbrev entry (e : Edge Q.J) :
    Q.bank v (Q.xx e) →ₗ[A.E.R] Q.bank v (Q.y e) :=
  ((Q.enter e Q.cold).tail v.u e.x).L p

abbrev line (N : Node K A.E.R) :=
  altimeter (N.deep p Q.cold v.u) Q.D

def Antenna.Crosses {Q : Bench A p I} {v} (a : Q.Antenna v) : Prop :=
  ∀ e n, ∀ y ∈ a.edge e, y ∈ Q.line v (Q.y e) n →
    ∃ x ∈ Q.line v (Q.xx e) n, Q.entry v e x = y

lemma line_zero (N) : Q.line v N 0 = ⊤ := by
  simp [line,altimeter,Node.deep,Node.fog_zero]

variable {Q}


namespace Principal

variable (P : Q.Principal)

abbrev ix (v : Q.Places) (x : ↥Q.J) :=
  P.ins (.vertex x) x Q.b.C ∅ Q.cold v

abbrev iy (v : Q.Places) (e : Edge Q.J) :=
  P.ins (e.long Q.b) e.x Q.b.B (Q.b.rim K e) Q.cold v

@[instance_reducible]
def sky (a : ∀ v, Q.Antenna v) :
    Current A.E.R Q.Places Q.J Q.b where
  ob := P.ob
  see := P.see
  deep := P.cloud
  read v x := ((a v).vertex x).map (P.ix v x)
  obs v e := ((a v).edge e).map (P.iy v e)

end Principal

namespace Cool

variable {ok} (g : Q.Cool ok)

include g

lemma view_le (e : Edge Q.J) (p) : e.view Q.b p ≤ e.long Q.b :=
  e.fan_mono (g.ready.pane_le g.card e p)

lemma hand_tc (t : Triangle Q.J) : (Q.tc t).Handle p (t.tree Q.b).face :=
  g.toRig.handle (.tree t) (by simp [Triangle.tree]) .c rfl

lemma hand_tb (t : Triangle Q.J) : (Q.tb t).Handle p (t.tree Q.b).face :=
  g.toRig.root (.tree t) .b' rfl

lemma third (t : Triangle Q.J) : (Q.xx t.j).Crop ((t.tree Q.b).cut K) := by
  have h := g.converts (.tree t) (.long t.j) (t.le_j g.ready g.card)
    (t.j.long Q.b).rooted .c
  rw [(Site.long t.j).cut] at h
  exact h


lemma gain_third (t : Triangle Q.J) (v : Q.Places) (n) :
    ∀ z ∈ Q.line v (Q.tc t) n,
      ((Q.veer t Q.cold Q.cold).across (g.toRig.turn_tri t v.u)).L p z
        ∈ Q.line v (Q.tb t) (n+2) := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  exact (g.access.toMileage.gains (g.hand_tc t) (g.hand_tb t) v.mem
    _ _ (fun d d' h => ⟨_, g.fits_tri t h g.access.cold⟩)).jump
      g.pos.le (by linarith) n _ le_rfl

end Cool

namespace Principal.Complete

variable {ok} {g : Q.Cool ok} {h} {P : Q.Principal}
  (c : P.Complete g h)
include c

lemma split (v : Q.Places) (e : Edge Q.J) (n)
    (z) (hz : z ∈ P.cloud v (e.long Q.b) 0)
    (hs : ∀ d,
      P.see (e.view Q.b (.half d)) (e.long Q.b) z ∈
        P.cloud v (e.view Q.b (.half d)) (n+1)) :
    z ∈ P.cloud v (e.long Q.b) n := by
  let s := Site.long (Q := Q) e
  let t d := Site.view (Q := Q) e (.half d)
  let f d := s.crop (t d) (g.view_le ..) g.toRig .b'
  rw [P.cloud_zero s] at hz
  obtain ⟨w,rfl⟩ := hz
  rw [c.inside s]
  obtain ⟨k,hk,hk',cp⟩ := g.paid e

  have dline (d) := by
    have hh := hs d
    erw [←c.crop s (t d) (g.view_le ..) .b' Q.cold_here (f d),
      c.inside (t d)] at hh
    exact hh
  apply (f false).split (f true) (s.handle g.toRig .b')
    (by positivity) k hk _ (cp v.u _ (dnonneg ..)) (dline false) (dline true)
  push_cast
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (hk' _)

theorem field {a : ∀ v, Q.Antenna v} (ha : ∀ v, (a v).Crosses) :
    (P.sky a).Field h where
  card := g.card
  ready := g.ready
  narrow := c.narrow
  through := c.through
  subsurface v e := by
    rintro _ ⟨z,-,rfl⟩
    change _ ∈ P.cloud _ _ _
    rw [P.cloud_zero (Site.long e)]
    exact ⟨z,rfl⟩
  pane_anti v e p := P.cloud_reverse v _
  pane v e p n _ := c.cloud_desc (g.view_le e p) (Site.long e) (Site.view e p)
  split := c.split
  near t := {
    desc := fun _ _ _ => c.cloud_desc (t.le_i _) (Site.view t.i t.p) (Site.tree t)
    reflects := by
      intro v n thin z hz hsee
      apply c.fresh (S := (Q.b.pane t.k t.q).run K)
        (t.le_i _) (Site.view t.i t.p) (Site.tree t)
        (t.fresh_k _) (t.face_k _) _ _ hz hsee
      · rw [Win.run_mass]; exact g.ready.mass t.k thin
      · rw [t.insert_k K, Edge.fan_cut]
        unfold Board.part Edge.cut
        rw [side_root K (t.k.x) (t.k.y), ←t.root] }

  far t := {
    desc := fun _ _ _ => c.cloud_desc (t.le_k _) (Site.view t.k t.q) (Site.tree' t)
    reflects := by
      intro v n thin z hz hsee
      apply c.fresh (S := (Q.b.pane t.i t.p).run K)
        (t.le_k _) (Site.view t.k t.q) (Site.tree' t)
        (t.fresh_i _) (t.face_i _) _ _ hz hsee
      · rw [Win.run_mass]; exact g.ready.mass t.i thin
      · rw [t.insert_i K, Edge.fan_cut]
        unfold Board.part Edge.cut
        rw [side_root K (t.i.x) (t.i.y), t.root] }
  anti _ v := P.cloud_reverse v _
  gain v t n := by
    rintro _ ⟨y,hy,rfl⟩ hz
    obtain ⟨x,hx,rfl⟩ := ha v t.j n y hy ((c.inside (Site.long t.j) _).mp hz)
    change P.see _ _ (P.ins _ _ _ _ _ _ (_)) ∈ P.cloud _ _ _
    unfold entry
    erw [c.enter t.j Q.cold_here, ←c.veer t v (g.third t), c.inside (Site.tree t)]
    exact g.gain_third t v n _ (((g.third t).beam Q.cold).fog hx)
  indep t := c.independent (.tree t)

end Principal.Complete
end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
