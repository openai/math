module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bandstand

/-!
# Radio at a mode

Use actual patch tails. Conditions for the plain ("away") engine are
purely geometric: raising the level of the patch changes nothing locally.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open Board Function Gauge

namespace Bench

variable (Q : Bench A p I) (v : Q.Places)

abbrev tail (N : Node K A.E.R) (z : Module.End A.E.R (Q.bank v N)) : Tail A.E.R p where
  space := Q.bank v N
  g := Q.staffGauge v N
  deep := Q.line v N
  z := z

structure Voice where
  x (i) : Module.End A.E.R (Q.bank v (Q.vx i))
  y (e) : Module.End A.E.R (Q.bank v (Q.y e))
  c (e) : Module.End A.E.R (Q.bank v (Q.tipB e))

def loud : Q.Antenna v := ⟨fun _ => ⊤,fun _ => ⊤⟩
def mute : Q.Voice v := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩

/-- Off p. Restore also for the PP boundary test below. -/
structure ClearAir : Prop where
  restore (x m) : Bijective (((Q.restore x Q.cold).tail v.u x).f m)
  entry (e d m) : Bijective (((Q.enter e d).tail v.u e.x).f m)
  tip (e : Edge Q.J) (d m) : Bijective
    (((Q.jump e.x Q.b.C Q.b.B (Q.b.part K e .mid) d).tail v.u e.x).f m)

variable {Q v} {ok : Holes → Holes → Prop}

structure Hosts (g : Q.Cool ok) (a : Q.Antenna v) : Prop where
  crosses : a.Crosses
  root (e : Edge Q.J) : ∀ z ∈ a.vertex e.x, Q.sendX v e z ∈ a.edge e
  leaf (e : Edge Q.J) : ∀ z ∈ a.vertex e.y, g.sendY v e z ∈ a.edge e

@[instance_reducible]
def station (P : Q.Principal) (g : Q.Cool ok)
    (a : ∀ v, Q.Antenna v) (V : Q.Voice v) :
    Radio (P.sky a) v p where
  X i := Q.tail v _ (V.x i)
  Y e := Q.tail v _ (V.y e)
  C e := Q.tail v _ (V.c e)
  r := Q.sendX v
  t := g.sendY v
  π := g.project v
  N := (a v).vertex
  O := (a v).edge
  ix := P.ix v
  iy := P.iy v

namespace Cool
variable (g : Q.Cool ok)
include g

lemma tail_well {N : Node K A.E.R} {T} (h : N.Handle p T) (z) :
    (Q.tail v N z).Well :=
  ⟨h.fog_depth Q.cold v.u h.axis g.pos, Q.line_zero ..⟩

/-- Through a fitting family of bijective jumps, fog at the root
slot lifts with no loss (all widths). -/
lemma lift_fog {x L T} {r s}
    (hn : (Q.socket x r L).Handle p T) (hm : (Q.socket x s L).Handle p T)
    (surj : ∀ d, Surjective (((Q.jump x r s L d).tail v.u x).L p))
    (n) {z} (hz : z ∈ Q.line v (Q.socket x s L) n) :
    ∃ w ∈ Q.line v (Q.socket x r L) n,
      ((Q.jump x r s L Q.cold).tail v.u x).L p w = z := by
  have nd : 0 ≤ (n:ℝ)*Q.D := mul_nonneg (Nat.cast_nonneg _) g.pos.le
  let i := Q.cold_le_climb nd
  unfold line altimeter at *
  rw [hm.deep_eq Q.toRoute v.mem nd] at hz
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨a,rfl⟩ := surj _ y
  rw [hn.deep_eq Q.toRoute v.mem nd]
  exact ⟨_, ⟨a,rfl⟩, (Beam.squareL p v.u x
    ((Q.fits_jump x r s L _ _) i i) a).symm⟩

end Cool

namespace ClearAir

variable (h : Q.ClearAir v)
include h

lemma loud_hosts (g : Q.Cool ok) : Hosts g (Q.loud v) where
  root _ _ _ := trivial
  leaf _ _ _ := trivial
  crosses e n _ _ hz :=
    g.lift_fog (g.toRig.held.xx e) (g.toRig.held.y e)
      (fun _ => (Tower.Hom.L_bijective _ _ (h.entry e _)).2) n hz

lemma tip_bij (e) : Bijective (Q.tip v e) :=
  Tower.Hom.L_bijective _ _ (h.tip e _)

lemma tip_iso (g : Q.Cool ok) (e) :
    (Q.staffGauge v _).IsoBall (Q.staffGauge v _) (Q.tip v e) := by
  have hb {N : Node K A.E.R} {T} (z : N.Handle p T) :=
    (z.tail_flat Q.cold v.u z.axis).budget
  exact Tower.Hom.iso_L _ (hb (g.hand_tipC e)) (hb (g.hand_tipB e))
    (fun m => (h.tip e _ m).1)

end ClearAir

open scoped Tower in
private lemma gainTwo {R : Type} [Ring R] {X Y Z : Tower R}
    (p : ℕ) (g : Y ⟶t Z) (f : X ⟶t Y) :
    (X.gauge p).Gain (Z.gauge p) 0 ((g.L p).comp (f.L p)) := by
  rw [←Tower.Hom.comp_L]; exact Tower.Hom.gain_L _ _

namespace Principal.Complete

variable {g : Q.Cool ok} {h} {P : Q.Principal}
  (c : P.Complete g h)
include c

set_option backward.isDefEq.respectTransparency.types false in
lemma root (e) (v) (x) :
    P.iy v e (Q.sendX v e x) = P.see _ (.vertex e.x) (P.ix v e.x x) := by
  have f := Node.crop_subset (N := Q.vx e.x) (Set.empty_subset (Q.b.rim K e))
  rw [sendX,LinearMap.comp_apply]
  exact (c.enter e Q.cold_here _ _).trans
    (c.crop (Site.vertex e.x) (Site.long e) (e.fan_x _) .c Q.cold_here f v x)

variable {a : ∀ v, Q.Antenna v}
set_option backward.isDefEq.respectTransparency.types false in
theorem wired (host : Hosts g (a v)) (V : Q.Voice v) :
    (station P g a V).Wired where
  read _ := rfl
  obs _ := rfl
  r_ok e := host.root e
  t_ok e := host.leaf e
  inj e := c.mono (Site.long e) .b' v
  root e := c.root e v
  leaf e x := by
    change P.iy v e (g.sendY v e x) = _
    rw [Cool.sendY,LinearMap.comp_apply]
    exact c.leaf e Q.cold_here Q.cold_here g.access.cold v x

  restrict e := by
    constructor
    · exact gainTwo p ((Q.enter e Q.cold).tail v.u e.x) ((Q.leftX e Q.cold).tail v.u e.x)
    · intro n x hx
      change Q.sendX v e x ∈ Q.line v _ n
      rw [sendX,LinearMap.comp_apply]
      exact (Q.enter e Q.cold).fog ((Q.leftX e Q.cold).fog hx)
  move e := by
    constructor
    · exact gainTwo p ((Q.travel e Q.cold Q.cold).across (g.toRig.turn e .c v.u))
        ((Q.rightX e Q.cold).tail v.u e.y)
    · intro n; exact g.jump_sendY v e n n (by omega)
  cut e :=
    ⟨Tower.Hom.gain_L _ _, fun _ _ hx => ((g.atB e).beam Q.cold).fog hx⟩
  deep e _ y := (c.inside (Site.long e) y).mp
  center e n y hy := by
    let s := Site.view (Q := Q) e .mid
    change P.see _ _ (P.iy v e y) ∈ P.cloud _ _ _
    have d := c.crop (Site.long e) s (g.view_le e _) .b' Q.cold_here (g.atB e) v y
    unfold Principal.iy
    rw [←d,c.inside s]; exact hy

omit c in
lemma leg_eq (e) (V : Q.Voice v) :
    (station P g a V).leg e = Q.tip v e ∘ₗ Q.beta v e := by
  apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply]
  exact g.leg v e x

theorem plain (air : Q.ClearAir v) (loud : a v = Q.loud v) :
    (station P g a (Q.mute v)).Plain where
  toWired := c.wired (loud.symm ▸ air.loud_hosts g) _
  x i := g.tail_well (g.toRig.held.vx i) _
  y e := g.tail_well (g.toRig.held.y e) _
  c e := g.tail_well (g.hand_tipB e) _
  full i := by change (a v).vertex i = ⊤; rw [loud]; rfl
  surj e := by
    rw [leg_eq]
    intro y
    obtain ⟨x,hx⟩ := (air.tip_bij e).2 y
    obtain ⟨z,hz⟩ := (g.beta_bij v e).2 x
    refine ⟨z,?_⟩
    rw [LinearMap.comp_apply,hz,hx]
  iso e := by
    rw [leg_eq]
    intro z
    rw [LinearMap.comp_apply]
    exact (air.tip_iso g e _).trans (g.beta_gauge v e z)

  reflects e n z hz := by
    rw [leg_eq,LinearMap.comp_apply] at hz
    apply (g.beta_line v e n z).mp
    obtain ⟨w,hw,eq⟩ := g.lift_fog (g.hand_tipC e) (g.hand_tipB e)
      (fun _ => (Tower.Hom.L_bijective _ _ (air.tip e _)).2) n hz
    rw [← (air.tip_bij e).1 eq]; exact hw
  progress e n := g.jump_sendY v e n (n+1) (by omega)

end Principal.Complete
end Bench
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
