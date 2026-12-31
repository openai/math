module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.LabTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Sending
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ArcherQuiver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.OAverageRotate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Sounding for axial movement

ADS dann, esp. global transfer to EOS. Record the movement between
loads even in joint updates—one of the mixed comparisons uses H
agreement from the rig at fixed raw input, then the optical link
law. At the same time we relate acquisitions to slide fees along
a quay, to be used to go to harbor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine

namespace Sounding

/-! ## Mixed agreement -/

open Rotate
variable [Zoom] {i : Type} [Finite i]

theorem phaseMean_eq : PhaseMean (i := i) Eq := by
  intro L f g _ h
  rw [map_integralZ]
  exact integralZ_congr fun _ _ => h rfl

theorem ident_link (b : Beacon i) (U Ω : Avg.Port) :
    DeviceLink .ident U 1 Eq Ω Ω (b.guard Ω) (b.guard Ω) b.device b.device where
  χ := by simp
  M := by simp
  J := by
    intro f f' _ _ h θ θ' e z hz
    subst θ'
    simp
    have eq : (fun t => f' (t,z)) = (fun t => f (t,z)) :=
      funext fun t => by simpa using h (θ := t) rfl hz
    change synthZ (fun k => b.R k z * fourierCoeffZ _ k) θ = _
    rw [eq]
    rfl

omit [Finite i] in
theorem start_ident {U} {H H' : OP i}
    (h : WaveMatch .ident U 1 Eq 2 H H') (q) :
    InSync 1 Set.univ (WaveMatch .ident U 1 Eq 2)
      (Furnace.start q H) (Furnace.start q H') := by
  have m : PhaseMatch .ident U 1 2 q q := fun _ _ => by simp
  intro d _
  rw [perm_one]
  unfold Furnace.start
  dsimp
  split
  · exact m.inert
  split
  · exact AdditiveMatch.sub h m.inert
  exact AdditiveMatch.zero

/-- Fixed soft and wave inputs; two loads. -/
theorem mixed [LinkTheory] {r : Rig i} {t A P} {l l' g y}
    (u : (r.hearth A P).Hot (r.furnace t) l g (r.finish l g y))
    (v : (r.hearth A P).Hot (r.furnace t) l' g (r.finish l' g y))
    {U} (h : PhaseDomain .ident U 1 r.oracle.Ω r.oracle.Ω)
    {a} (H : ∀ θ z, z ∈ U →
      (r.finish l g y).H a (θ,z) = (r.finish l' g y).H a (θ,z)) :
    ∀ z ∈ U, (r.finish l g y).J a z = (r.finish l' g y).J a z := by
  have m : WaveMatch .ident U 1 Eq 2 ((r.finish l g y).H a) ((r.finish l' g y).H a) :=
    fun θ _ e z hz => by simp [← e, H θ z hz]
  have k := (LinkTheory.sync (D := Set.univ) phaseMean_eq (u.session a) (v.session a)
    ⟨⟨trivial, fun _ _ => trivial⟩, .rfl, fun _ _ => trivial⟩ h
    (ident_link r.beacon U _) (start_ident m _)).2
  have p : PhaseMatch .ident U 1 2 ((r.finish l g y).J a) ((r.finish l' g y).J a) :=
    k.eval (d := r.cap) (fun _ _ => trivial)
  exact fun _ hz => by simpa using (p hz).symm

end Sounding

open Place Engine.Kiln

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket]

/-- Bare and second output agree at earlier optical positions. -/
def Echo (b : Book) (o : Office b) (e : Age) : Prop :=
  ∀ ⦃Y⦄, Legal o e Y → ∀ a z, z ∈ o.oracle.Ω → z.1 ∈ earlier b →
    (out o .second Y).J a z = (out o .bare Y).J a z

theorem Plant.echo [Axis.Theory] [AfterTheory] [Rotate.LinkTheory]
    {i : G.Issue} {z : Slip} {o : Office (volume i)} (v : Plant i z o)
    {e} (g : Forge o e .wall) :
    Echo (volume i) o e := by
  intro Y hy a p hp he
  let U := o.oracle.Ω ∩ Prod.fst ⁻¹' earlier (volume i)
  have d : Rotate.PhaseDomain .ident U 1 o.oracle.Ω o.oracle.Ω := by
    refine ⟨one_ne_zero, fun q hq => ?_, Set.inter_subset_left,
      fun q hq => by simpa using hq.1⟩
    refine NearZ.inter ⟨_,g.sound.valid.wide q hq.1⟩ ?_
    obtain ⟨r,h⟩ := v.shelter.earlier_upper.wide.near hq.2
    exact ⟨r, fun _ w => h (High.fst w)⟩
  exact Sounding.mixed (g.hot hy _) (g.hot hy _) d
    (fun θ q hq => (v.absent g hy).2 a θ q hq.1 hq.2) p ⟨hp,he⟩

/-! ## Reading from a yard -/

variable {b : Book} {o : Office b} {e : Age} {z : Slip}

omit [Socket] in
theorem Fees.ranging (f : Fees o z) :
    Ark.cut b.yr ≤ o.oracle.w ∧ 10^10 * o.oracle.w ≤ far b ∧
    b.pay (Rung.steps b.page) 8 ≤ gift b - o.oracle.w := by
  rw [f.width]
  refine ⟨by eprice [b.yr.pos], by eprice [b.yr.pos], ?_⟩
  have g : b.d * c 13.55 ≤ b.bill (Rung.steps b.page) :=
    le_trans (by eprice [b.yr.pos]) (mul_le_mul_of_nonneg_left
      (Rung.seed_le _ _) (f_pos b).le)
  unfold gift Book.pay
  linarith only [g, show 0 ≤ b.d * c 13.55 by eprice [b.yr.pos]]

namespace Yard

variable (h : Yard o z) (r : Running b e)
variable (q : QuiverLaw o)
variable {Y Z : Page b}
include h r q

variable [Axis.Theory]

theorem tuned (hy : Legal o e Y) (l) : Tuned b (out o l Y).J := by
  let g := (h.wall r).forge
  rw [as_finish .wall]
  exact q.tune (g.lit l).warm (g.done hy l)

variable {p : K4}

theorem axis_lip (hy : Legal o e Y) (hz : Legal o e Z)
    {l l' d} (c : (out o l Y).Close o.oracle.Ω d (out o l' Z))
    (hp : Walk b p) (a) :
    Price (d - o.oracle.w) (axis o l Y a p - axis o l' Z a p) :=
  (q.lip (h.tuned r q hy l) (h.tuned r q hz l') hp (fun u hu _ => c.J a u hu)).mono
    (sub_le_sub_left h.fees.ranging.1 d)

variable [AfterTheory]

theorem axis_toggle (hy : Legal o e Y) (hp : Walk b p) (a) :
    Price (backlog b) (axis o .full Y a p - axis o .second Y a p) :=
  (h.axis_lip r q hy hy (h.toggle r hy).symm hp a).mono
    (by linarith only [h.pos, h.fees.backlog_le])

variable [RawTheory] [GraftTheory] [BoilerTheory] [Cal.ZoomTheory]

omit q in
theorem sonar
    (t : Thermal o (e.showing o.toJar) .warm .wall)
    (s : Echo b o e) : Sonar o e where
  fletch l _ hy := t.fletch ((h.wall r).forge.hot hy l).J
  real l _ hy wh := t.quiver.real ((h.finish r r hy hy l).real wh.1 wh.2).J
  pan l _ hy m := t.quiver.pan ((h.finish r r hy hy l).moves m.1 m.2).J
  arc l _ hy ay _ hp a := t.quiver.arc hp (((h.wall r).forge.arc_out hy ay l).J a)
  lip l _ _ _ hy hz pr _ hp a :=
    (h.axis_lip r t.quiver hy hz ((h.wall r).forge.close hy hz pr l) hp a).mono
      (by linarith only [h.pos,h.fees.ranging.2.1])
  exact _ _ _ _ _ r' hy hz br d _ hp he a :=
    t.quiver.congr hp fun u hu x => (h.beyond r r' hy hz br d a).J u hu (x ▸ he)
  toggle hy _ := h.axis_toggle r t.quiver hy
  shadow {Y} hy p hp he a := by
    have eq : axis o .bare (shadow o Y) a p = axis o .second Y a p :=
      t.quiver.congr hp fun u hu x =>
        let hu' : u.1 ∈ earlier b := x ▸ he
        ((h.shadow_region r hy a).J u hu hu').trans (s hy a u hu hu').symm
    rw [eq]
    exact h.axis_toggle r t.quiver hy hp a
  gift hy hp a := (h.axis_lip r t.quiver
    ((h.wall r).stroke hy (h.zero r)).legal hy (h.gift_pair r hy .bare .second).2 hp a).mono
      h.fees.ranging.2.2

end Yard

theorem Yard.quiet_axis (h : Yard o z) (r : Running b e)
    (q : QuiverLaw o)
    {e' : Age} {Y Z} (r' : Running b e') (hy : Legal o e Y) (hz : Legal o e' Z)
    (d : Within (jamb o.a) (Y-Z)) {p} (hp : Quay b p)
    (he : b.ann.pocketChart p ∉ jamb o.a) (a) :
    axis o .full Y a p = axis o .full Z a p := by
  have hL := h.shelter.level hp
  have pos : 0 < p 2 := hL ▸ (zone_bounds hp.zone).1
  have le : 0 < 2*b.dial.Hdiam := hp.zone.2.1.pos (zone_bounds hp.zone).1
  have dH : Fuzzy |p 2| (10*b.dial.Hdiam) := by
    rw [abs_of_pos pos, ← hL]
    exact hp.zone.2.1.trans_right (by linarith only [le])
  exact q.congr_setting (q.setting_band hp.band dH) fun u hu x =>
    (h.beyond r r' hy hz jamb_border d a).J u hu (x ▸ he)

/-! ## Fiscal consequences -/

open Campaign T.Glide
variable {i : G.Issue} {bat : Bat i} {o : Office (volume i)} {s k}

theorem Sonar.slip [IntegrationTheory] (n : Sonar o e) {Y} (hy : Legal o e Y)
    (m : OnBeat (volume i) Y) :
    BeamSlip o Y := by
  intro p hp θ
  have g := ((n.fletch .full hy).flight (n.pan _ hy m)).shear hp 0 θ
  -- At rest zero.
  change _ = axis _ _ _ (Sky.rest 0) _ - axis _ _ _ (Sky.rest 0) _ at g
  rw [Sky.rest_zero] at g
  apply neg_injective
  rw [neg_sub, neg_sub]; exact g

theorem Boarded.point (h : Boarded bat z o s k) {p} (hp : Walk (volume i) p)
    (hf : (volume i).ann.pocketChart p ∈ fund o.a) (a c) :
    Price (peak z) (axis o .full (plate o k) (a + Pi.single 1 c) p -
      axis o .full (plate o k) a p) := by
  have t := h.yard.shelter
  have w : Quay (volume i) p :=
    ⟨t.pocket (hp.2.mono (small_cost _)), t.fund_zone hf⟩
  refine h.axial w (Fuzzy.of_le (le_of_not_ge fun g => ?_)) a c
  exact (t.fund_mark hf).not_W 3e-6 (by norm_num)
    (by rw [real_scientific,t.level w]; exact Fuzzy.of_le g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
