module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Slit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.Marquee
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Test pencils
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

omit [Serre.Available]

variable {σ : Type} [Finite σ]

abbrev stroke (d : Day S x) := d.dep.orchard.dim

theorem Ready.pencil [Forge.DialLaw] (u : d.Ready p)
    (v : σ → d.Q.ι → ℚ) (h : ∀ i, d.Q.ledger.openAt (v i)) :
    Nonempty ((d.tester p).Pencil (fun _ => d.stroke) ⟨0,v⟩) := by
  have k := u.window.toPosted.credit u.window.ci u.window.guard
  choose f t using fun i => k _ _ (h i)
  let θ i := Teller.rate (I := I) (d.Q.ledger.width (v i)) (d.Q.ledger.yaw (v i))
  have g : Forge.Factory f (d.ed p) θ :=
    ⟨fun i => (t i).stocks, fun i => Teller.Funds.backs (w := (d.ed p).toWharf) d.Q d.dep.office (t i)⟩
  obtain ⟨_,w⟩ := g.wheel u.basic
  have e : (d.ed p).stencil 0 θ = ⟨0,v⟩ := by
    refine Stencil.ext d.Q.ledger.label_zero (funext fun i => ?_)
    change d.Q.ledger.label (1 • _) (1 • _) = _
    rw [one_smul,one_smul,Ledger.label_self]
  rw [← e,← show Forge.dims f = fun _ => d.stroke from funext fun i => (t i).steps]
  exact ⟨(Forge.DialLaw.calibrated w u.basic).pencil⟩

lemma Ready.live (u : d.Ready p) : d.Q.ledger.live d.boost 0 := by
  have k := u.window.toPosted.healthy
  refine k.live_hor (d.F.supports_extend _) u.nonneg ?_
  intro f
  obtain ⟨i⟩ := k.nonempty
  exact (u.1 i).ne' (by simpa [boost,Face.extend_apply] using congrFun f i)

lemma Ready.beam (u : d.Ready p) : d.Q.ledger.openAt d.beam :=
  u.window.toPosted.ledger.openAt_of_live u.live

/-- Read along the pure horizontal ray at scale z. -/
def stripe (d : Day S x) (z : ℚ) : Stencil Unit d.Q.ι :=
  ⟨0, fun _ => z • d.beam⟩

lemma Ready.stripe (u : d.Ready p) {z} (g : 1 ≤ z) (i) :
    d.Q.ledger.openAt ((d.stripe z).dir i) :=
  u.window.toPosted.ledger.openAt_smul (zero_lt_one.trans_le g) u.beam

open Probe Sweep

lemma Ready.ray [Forge.DialLaw] (u : d.Ready p) {z} (g : 1 ≤ z) :
    Nonempty ((d.tester p).Pencil (one d.stroke) (d.stripe z)) :=
  u.pencil _ (u.stripe g)

private lemma lab (z t) :
    (d.stripe z).label (pt t) = (z*t) • d.beam := by
  have e : pt t = t • Euler.axis () := by ext ⟨⟩; simp [pt,Euler.axis_eq_single]
  rw [Stencil.label,e,map_smul,Stencil.mat_axis]
  change 0 + t • z • d.beam = _
  rw [zero_add,smul_smul,mul_comm t]

private lemma beam_eq : d.beam = d.Q.hor d.H := by
  rw [beam,d.Q.label_zero,boost,d.F.pack_extend]

private lemma route {z : ℚ} (l : 1 ≤ z) (w : UpperHalfPlane) :
    (d.stripe z).route (here w) =
      d.Q.dir.old ((swell z w : ℂ) • rc d.hd) := by
  have e : here w = (w : ℂ) • Euler.axis () := by
    ext ⟨⟩; simp [here,Euler.axis_eq_single]
  rw [Stencil.route_apply,e,map_smul]
  change _ - rc (qr 0) = cx (rx d.Q.hor) (_ • rc (qr d.H))
  simp [stripe,beam_eq,swell_coe (by exact_mod_cast l : 1 ≤ (z : ℝ))]

  rw [←rc_axis,cx_rc,rx_axis,Stencil.mat_axis]
  funext i
  change (w : ℂ) * ((↑(z * d.Q.hor d.H i) : ℝ) : ℂ) =
    (_ * _) * ((↑(d.Q.hor d.H i) : ℝ) : ℂ)
  push_cast
  ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Packing a ray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

open Probe Sweep

variable [RoofLaw]
    {k : ℕ} {z : ℚ} (c : (d.tester p).Pencil (one k) (d.stripe z))

private abbrev test (t : ℚ) := c.f.obj (bundle _ (pt t))

private abbrev bulb := c.light d.core

private abbrev bulb' (a : d.feasible p) : Light (d.face p a).C d.paper (one k) :=
  Light.pack (d.stand p a) (fun _ => bulb c)

variable {a : d.feasible p}

open CategoryTheory.Functor

set_option backward.isDefEq.lazyProjDelta false

private lemma vert_test (t) :
    bulb c ≫ (vert d.core.C (corner (one k) (pt t))).arr =
      (vert d.core.C (K := (d.tester p).T.bar) (cell (test c t))).arr := by
  change (c.arm.pre d.core.C).arr ≫ _ = _
  rw [← Strict.arr_comp,show (vert ..).comp (c.arm.pre d.core.C) = _ from
    c.arm.barMap.vert_pull d.core.C _]
  exact congrArg (fun x => (vert d.core.C (K := (d.tester p).T.bar) x).arr) (c.arm_ob _)

private lemma wires
    (h : Light.Spin (d.stand p a) (fun _ => bulb c) (bulb' c a)) (t) :
    Wire.atWire (d.stand p a) d.casebook (cell (test c t))
      ((bulb' c a).h ⋙ tap k d.paper.C t) :=
  (BUP.ViaD.atV h (corner (one k) (pt t))).wires
    (eqToIso (congrArg DMap.h (vert_test c t)) ≪≫ Strict.hArr _)
    (DMap.hComp .. ≪≫ isoWhiskerLeft _ (Strict.hArr _))

variable [Teller.DepositLaw]

private lemma pays [PricingAPI] [Test.RFLaw] (u : d.Ready p) (a : d.feasible p)
    (g : 1 ≤ z) (w : UpperHalfPlane) :
    Light.Pays (d.home p a) (bulb c)
      (d.Q.dir.old ((swell z w : ℂ) • rc d.hd)) (here w) 1 := by
  obtain ⟨_,s⟩ := u.stock
  refine ⟨one_pos,fun m X => ?_⟩
  rw [one_smul,←route g]
  exact (Price.fare_iso _ ((c.light_h d.core).app X)).trans
    (c.staged.fare_of_dir s.rich ⟨_,m.complete⟩ (here_mem w)
      (fun i => u.window.toPosted.ledger.nn_of_openAt (u.stripe g i)) (h := a) X)

variable [PackLaw] [Test.RFLaw] [MintLaw] [Teller.AngleLaw]

include c

private lemma plug (u : d.Ready p) (a : d.feasible p) (g : 1 ≤ z) :
    Nonempty (Slit a k z) := by
  have h (w) : Light.Marquee (d.catalog p a) (fun _ => bulb c)
      ((swell z w : ℂ) • rc d.hd) (here w) 1 :=
    .one (fun _ => d.heart.master.metal)
      (tube_subset_ctube _ (wet_ray u.hd _)) (here_mem w)
      (.of_forall fun _ => pays c u a g w)
  have i := (u.license a).stock.inPrint
  refine ⟨⟨(bulb' c a).h, fun w => ?_, test c,
    fun t => ⟨(c.label _).trans (lab z t),c.rank _⟩,
    wires c ((h (center 0)).spin i)⟩⟩
  exact DMap.shows_one.mp (((h w).glows i (wet_ray u.hd _)).shows d.paper_good)

omit c in
theorem Ready.ear [Forge.DialLaw] (u : d.Ready p) (a : d.feasible p) :
    Ear a :=
  ⟨d.stroke,fun _ g => plug (u.ray g).some u a g⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

/-!
# Running alongside a live direction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x} {K : Type}

omit [Serre.Available]

theorem Ready.rails [Forge.DialLaw] (u : d.Ready p)
    (e : d.Q.E) {k : ℚ} (h : d.Q.ledger.live (k • d.boost) e.val) :
    Pump.Rails (d.tester p) d.stroke d.beam (d.unwind e) k := by
  have l : d.Q.ledger.label (k • d.boost) e.val = k • d.beam - d.unwind e := by
    rw [Day.beam,unwind,← Ledger.label_smul, ← Ledger.label_sub,sub_zero,smul_zero]
    simp
  let v (i : Bool) := if i then k • d.beam - d.unwind e else d.beam
  have hv i : d.Q.ledger.openAt (v i) := by
    cases i
    · exact u.beam
    · change d.Q.ledger.openAt (k • d.beam - d.unwind e)
      exact l ▸ u.window.toPosted.ledger.openAt_of_live h
  obtain ⟨p⟩ := u.pencil v hv
  refine Pump.rails_of_pencil (i := true) p ?_ zero_le_one (one_smul ..)
  intro x
  refine ⟨x • Euler.axis false,?_⟩
  rw [Stencil.label,map_smul,Stencil.mat_axis]
  exact zero_add _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end
