module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Reunion
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Passage
import OAI.NumberTheory.Langlands.RichNoNeg
public import OAI.NumberTheory.Langlands.Taper
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget

/-!
# Mileage

The motion of the packet labels pays for every flight: it quotes
all across the closed tube.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

variable [Teller.DepositLaw]

lemma Ready.rich (u : d.Ready p) : ∃ b, (d.tester p).Rich b := by
  obtain ⟨_,s⟩ := u.stock
  exact ⟨_,s.rich⟩

lemma Ready.still [RoofLaw] (u : d.Ready p) : Still (d.tester p) :=
  u.rich.choose_spec.noNeg

variable [Test.OperatorLaw] [Test.TariffLaw] [Probe.PricingAPI] [Test.RFLaw] [MintLaw]
    {w} {F : Enh (d.paid p) (d.paid q)}

lemma Wing.fare (h : Wing w F) (u : d.Twin p q) (a : d.feasible p) (b : d.feasible q)
    {z} (hz : z ∈ d.Q.dir.cone.ctube) (X) :
    (d.home q b).P.fare z (F.ob X) =
      (d.home p a).P.fare (z + -rc (qr (d.stepLabel w))) X := by
  obtain ⟨f,rfl,g⟩ := h
  have psg : Test.Passage f (.shift (-rc (qr (d.stepLabel w)))) := by
    refine ⟨⟨?_, fun hx => hx⟩, ?_⟩
    · change 0 + -rc _ ∈ d.Q.dir.cone.ctube
      simp [mem_ctube,nn_zero]
    · intro x hx
      obtain ⟨y,r,l,i⟩ := g x
      refine ⟨y,r.trans hx,?_,i⟩
      change -rc (qr (labels x)) + _ = -rc (qr (labels y))
      simp [l]
      exact add_comm _ _
  exact psg.fare (i := b) (j := a) u.rhs.rich.choose_spec u.lhs.rich.choose_spec
    d.heart.master.metal.complete hz X

lemma Wing.pace (h : Wing w F) (u : d.Twin p q) (a : d.feasible p) (b : d.feasible q) :
    Pace d.Q.dir.old (d.home p a) (d.home q b) (qr (d.F.pack w)) (DMap.mk F) := by
  intro z hz
  rw [Route.real,d.Q.dir_old_vec,d.Q.hor_qr]
  have j : z + rc (qr (d.stepLabel w)) ∈ d.Q.dir.cone.ctube := by
    simpa [mem_ctube] using hz
  refine ⟨one_pos,fun X => ((d.home q b).P.fare_iso _ (DMap.objMk F X)).trans ?_⟩
  simpa [stepLabel,d.Q.label_zero] using h.fare u a b j X

lemma Flight.fare (h : Flight 0 F) (u : d.Twin p q) (a : d.feasible p) (b : d.feasible q)
    {z} (hz : z ∈ d.Q.dir.cone.ctube) (X) :
    (d.home q b).P.fare z (F.ob X) = (d.home p a).P.fare z X := by
  simpa [stepLabel] using h.wing.fare u a b hz X

theorem Festival.mileage {K : Type} (t : d.Festival p q K) (w) :
    t.Mileage w :=
  fun h => ⟨_, h.wing.pace t.twin t.a t.b⟩

variable [Teller.AngleLaw] [PackLaw] [Test.PushLaw] [ReliefAPI]
    [Forge.DialLaw] [RoofLaw] [DayLaw] [SealLaw]
    [Shuttle.TicketLaw] [CoinLaw] [CastLaw] [Sweep.FadeAPI] [Probe.FundingAPI]
    [Forge.WheelLaw]

/-- Fundamentally a suitable balance on the script suffices to go free. -/
theorem Festival.freedom {K : Type} {t : d.Festival p q K}
    (s : ∃ u, 0 < u ∧ t.Square u) (shine : Shine) : t.goal :=
  Festival.festival s (fun _ => t.mileage _) t.twin.lhs.still t.twin.rhs.still shine

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# A margin waives errors

Suppose the taper of an object and the mass of its image
enter a margin, at finitely many real translates of the central
price. Transfer through booked (deferred) venues.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Lab Topology _root_.Filter

variable {ι : Type} {L : Lab ι} (H : ι → ℝ)

def peak (u : ℝ) := (noon u : ℂ) • rc H

variable {H}

lemma im_peak : ∀ᶠ u in atTop, im (peak H u) = u • H :=
  (eventually_ge_atTop 1).mono fun _ e => by rw [peak, im_dir, noon,swell_height e]

lemma roomy (p : L.Pos H) {r : ℝ} (h : 0 < r) (x) :
    ∀ᶠ u in atTop, L.Fits x (r • im (peak H u)) := by
  obtain ⟨b,_,f⟩ := p.exists_fits x
  filter_upwards [im_peak (H := H), eventually_ge_atTop (b/r)] with u e g
  rw [e,smul_smul]
  exact f.mono (p.nn.le_smul ((div_le_iff₀' h).mp g))

variable {U : Venue L} [Price.InitialAPI]

omit [Price.InitialAPI] in
lemma peaks (p : L.Pos H) (u x) : peak H u + rc x ∈ L.tube := by
  have g : peak H u ∈ L.tube := wet_ray p _
  simpa [mem_tube] using g

private lemma flush (p : L.Pos H) (v : U.Staffed) (x) :
    ∀ᶠ u in atTop, ∀ X,
      (∀ φ, (U.P.price (peak H u)).Icc (φ-0.070) (φ+0.070) X →
        (U.P.fare (peak H u + rc x) X).taper φ = 0) ∧
      (U.P.fare (peak H u + rc x) X).m ≤
        Real.exp 0.005 * (U.P.price (peak H u)).mass X := by
  obtain ⟨b,h⟩ := v.bound
  have r : 0 < 0.005/(4*(b:ℝ)+1) := by positivity
  filter_upwards [roomy p r x] with u f X
  have c : (U.P.price (peak H u)).Close (U.P.price (peak H u + rc x)) 0.005 :=
    ((h.ride_real (wet_ray p _) r f).2).mono (by field_simp; linarith)
  rw [h.fare_eq (peaks p _ _)]
  refine ⟨fun φ t => Price.taper_zero _ ?_, c.mass _⟩
  rw [show φ - 0.075 = φ - 0.070 - 0.005 by ring, show φ + 0.075 = φ + 0.070 + 0.005 by ring]
  exact ⟨c.disp.sends.ge t.1,c.disp.low t.2⟩

variable {κ : Type} {M : Lab κ} {V W : Venue M} {p : Route ι κ}

def Waiver (p : Route ι κ) (H : ι → ℝ) (V W : Venue M)
    (f : V.C.Obj → ℂ) (g : V.C.Obj → W.C.Obj) :=
  ∃ (J : Type) (_ : Finite J) (x : J → ι → ℝ) (K : ℝ),
    ∀ᶠ u in atTop, ∀ X φ δ, 0 < δ →
      (∀ j, (V.P.fare (p (peak H u + rc (x j))) X).taper φ < δ ∧
             (W.P.fare (p (peak H u + rc (x j))) (g X)).m < δ) →
      ‖f X‖ ≤ K * δ

variable [BookLaw]

private abbrev stand (L : Lab ι) (p : Route ι κ) (V : Venue M) :=
  (V.deferCat L p).bup

omit [Price.InitialAPI] in
private lemma fare (s : V.License L p) (X : (stand L p V).pre.Obj)
    {z} (hz : z ∈ L.ctube) :
    Tendsto (fun i => V.P.fare (p z) (X.1 i)) UFrame.omega.f
      (𝓝 ((V.defer L p).P.fare z ((stand L p V).ob X))) :=
  (s.stock.inPrint.fare hz X).congr (fun _ => one_smul ..)

private lemma taper (s : V.License L p) (X : (stand L p V).pre.Obj)
    {z} (hz : z ∈ L.ctube) (φ) :
    Tendsto (fun i => (V.P.fare (p z) (X.1 i)).taper φ) UFrame.omega.f
      (𝓝 (((V.defer L p).P.fare z ((stand L p V).ob X)).taper φ)) :=
  (s.stock.inPrint.taper hz X φ).congr (fun _ => congrArg (Fare.taper · φ) (one_smul ..))

private theorem waived {f} {g : Enh V.C W.C} (h : Waiver p H V W f g.ob)
    (hp : L.Pos H) (v : V.License L p) (w : W.License L p)
    (r : V.Through (p L.base) f)
    {G : Enh (V.defer L p).C (W.defer L p).C}
    (t : Carries (stand L p V) (stand L p W) (fun _ => g) G) :
    ∃ K : ℝ, ∀ᶠ u in atTop, ∀ φ X,
      ((V.defer L p).P.price (peak H u)).Icc (φ-0.070) (φ+0.070) X →
      ‖V.late L p f X‖ ≤ K * ((W.defer L p).P.price (peak H u)).mass (G.ob X) := by
  obtain ⟨J,i,x,K,c⟩ := h
  refine ⟨K * Real.exp 0.005, ?_⟩
  filter_upwards [c, eventually_all.mpr fun j => flush hp v.staffed (x j),
      eventually_all.mpr fun j => flush hp w.staffed (x j)] with u c l m φ X narrow
  obtain ⟨A,⟨e⟩⟩ := v.stock.inPrint.valid.exists_rep X
  obtain ⟨B,⟨a⟩,b⟩ := t A

  rw [← (v.late r).isCharge.iso e, mul_assoc]
  have g (x : ℝ) : Tendsto (fun y => K*y) (𝓝[>] x) (𝓝 (K*x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul K)
  refine ge_of_tendsto (g _) ?_
  filter_upwards [self_mem_nhdsWithin] with δ d
  have pos : 0 < δ := lt_of_le_of_lt
    (mul_nonneg (Real.exp_pos _).le (Price.mass_nonneg ..)) (Set.mem_Ioi.mp d)
  have ok := v.stock.inPrint
  refine le_of_tendsto ((r.defer.summable ok).tendsto ok.valid A).norm
    ((eventually_all.mpr ?_).mono fun i hi => c (A.1 i) φ δ pos hi)
  intro j
  have z := tube_subset_ctube _ (peaks hp u (x j))
  have s := taper v A z φ
  have y := Fare.continuous_m.continuousAt.tendsto.comp (fare w B z)
  rw [Chart.fare_iso _ _ e, (l j X).1 φ narrow] at s
  rw [Chart.fare_iso _ _ (a.trans (G.h.mapIso e))] at y
  filter_upwards [s.eventually (gt_mem_nhds pos),
    y.eventually (gt_mem_nhds ((m j _).2.trans_lt (Set.mem_Ioi.mp d)))] with i x y
  rw [← W.P.fare_iso _ (b i).some]
  exact ⟨x,y⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

namespace Festival

variable {K : Type} (t : d.Festival p q K)

abbrev here := d.home p t.a
abbrev there := d.home q t.b
abbrev register := (d.slipbook p t.a).till.register
abbrev wage := t.register.pay t.s

variable [Teller.AngleLaw] [DayLaw] [BookLaw]

omit [DayLaw] [BookLaw] in
private lemma paid :
    t.here.Through (d.Q.dir.old d.F.cone.base) t.wage := by
  obtain ⟨_,v⟩ := t.twin.lhs.valid t.a
  exact v.valid.register.through_old t.spark.2.1

variable [SealLaw]

private lemma overdue (X) : t.due X =
    t.here.late d.F.cone d.Q.dir.old t.wage (t.L.obj X) := by
  obtain ⟨_,v⟩ := t.twin.lhs.valid t.a
  rw [due, Day.issue, t.twin.lhs.passbook t.a,
    ← (v.tender t.s).via t.twin.lhs.scene v.license t.paid t.lhs.ticket]
  simp [DMap.collect]
  rfl

def Covers (F : Enh (d.paid p) (d.paid q)) :=
  Waiver d.Q.dir.old d.hd t.here t.there t.wage F.ob

variable {t} [Price.InitialAPI] {F : Enh (d.paid p) (d.paid q)}

theorem Covers.refund (h : t.Covers F) {G} (w : t.Ferry F G) : t.Refund G := by
  obtain ⟨K,g⟩ := waived h t.twin.lhs.hd (t.twin.lhs.license _)
    (t.twin.rhs.license _) t.paid w
  refine ⟨K,g.mono fun u k φ X x => ?_⟩
  rw [t.overdue]
  apply k φ
  have f := t.display_l (noon u)
  exact ⟨fun z e => f.high ((d.sky ..).high_mono x.1 (by linarith only [e])),
    f.low ((d.sky ..).low_mono x.2 (by linarith))⟩

end Festival
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
