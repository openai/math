module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Studio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Crossing
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Glass.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank

/-! # Optics of the bare and paid dials on the primary ray -/

@[expose] public section

noncomputable section

/-! ## Stations: bare and paid instruments through a fixed heading -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver

variable {r : Roster} {S : Wall.Shape r} {ι : Type} {B : Machine ι} {x y : Pod S B}
  {w : Kiosk B} {H : Heart} {A : Mint H} {K : Type} {b : Bourse x y H K}

open Probe ArithmeticGeometry.Langlands.Slot

section Coordinates
variable {F : Type} {H : F → ℚ}

def point (H : F → ℚ) (z : ℂ) := z • rc (qr H)

lemma point_upper [Finite F] (h : (orthant _).Pos (qr H)) (z : ℍ) :
    point H z ∈ upper := by
  intro i
  simpa [point] using mul_pos z.im_pos (h i)

/-- A unary stencil following the primary heading. -/
def Due (H : F → ℚ) (s : Stencil Unit F) :=
  ∀ z, s.route (pt z) = point H z

lemma neg_inj : Function.Injective (fun v : F → ℚ => -rc (qr v)) := by
  intro u v e
  ext i
  simpa using congrFun e i

lemma Due.label {s : Stencil Unit F} (h : Due H s) (z : ℚ) :
    s.label (pt z) = z • H := by
  apply neg_inj
  change -rc (qr _) = _
  rw [← Stencil.route_label, show -rc (qr (pt z)) = pt (-(z : ℂ)) by ext; simp [pt], h]
  ext
  simp [point, Algebra.smul_def]

lemma label_id [Finite F] {s : Stencil F F} (h : ∀ z, s.route z = z) (u) :
    s.label u = u :=
  neg_inj ((s.route_label u).symm.trans (h _))

end Coordinates

abbrev venue (x : Pod S B) (V : Studio x.F) :=
  (V.stage (orthant _)).sec .direct

def bare (x : Pod S B) (V : Studio x.F) : Dial where
  C := (venue x V).C
  price z := (venue x V).P.price (point x.H z)

/-- Specialization of `Call` to two bare dials in direct mode,
pointer at the primary ray. Through all apertures. -/
structure Station (w : Kiosk B) (A : Mint H) (b : Bourse x y H K) where
  x0 : Studio x.F
  y0 : Studio y.F
  d : ℕ
  j : Enh (cpx w.Seed) (venue x x0).C
  q : Award x y
  C : ℚ
  sat : ℚ
  fx : x.test.Feasible A.metal.C
  fy : y.test.Feasible A.metal.C
  θx : (venue x x0).C ⟶ (q.left.face A.metal fx).C
  θy : (venue y y0).C ⟶ (q.right.face A.metal fy).C

namespace Station

variable (P : Station w A b)

abbrev X := bare x P.x0
abbrev Y := bare y P.y0

abbrev call : Call w A b :=
  ⟨P.X, P.Y, P.d, P.j, P.q, P.C, P.sat, P.fx, P.fy, P.θx, P.θy⟩

/-- A kite mounted on this station (bare dials, bare tests).
We don't insist that its drum is coming from the station mint, nor
that its probe degree equals the dials' `Spins` bound. -/
abbrev kite {M : Type}
    (rack : Cache.Rack M P.X.C P.Y.C P.x0.test P.y0.test)
    {D : DGCat.{0}} [Stable D] (p : Drum D)
    (tx : Tuner P.X P.x0.test D) (ty : Tuner P.Y P.y0.test D) :
    Kite M P.X P.Y :=
  { ι := x.F, κ := y.F, u := P.x0.test, v := P.y0.test
    rack := rack, C := D, drum := p, x := tx, y := ty }

end Station

/-! ## Primary coordinates on a glass -/

variable {V : Studio x.F} {d : x.F → ℕ}

/-- Probe line corresponding to primary width `z`. -/
abbrev mark (p : Glass x V d) (z : ℚ) : p.deck.Line :=
  bundle d (z • x.H)

abbrev bar (p : Glass x V d) (z : ℚ) : V.test.Packet :=
  p.bare.f.obj (mark p z)

variable {p : Glass x V d}

theorem deck_one (hp : p.Good) (z : ℚ) :
    p.deck.One (mark p z) z := by
  refine ⟨p.paid.rank _, (hp.width _).trans ?_⟩
  exact map_smul x.F.extend z x.H

def Overt (x : Pod S B) (V : Studio x.F) (i : V.test.Packet) (z : ℚ) :=
  V.test.rank i = 1 ∧ V.test.label i = z • x.H

theorem overt (hp : p.Good) (z : ℚ) : Overt x V (bar p z) z :=
  ⟨p.bare.rank _, (p.bare.label _).trans (label_id hp.sb _)⟩

theorem Overt.tuned {i z} (hi : Overt x V i z)
    {D : DGCat.{0}} {t : Tuner (bare x V) V.test D} (route : Due x.H t.σ) :
    t.Tuned i z :=
  ⟨hi.1, hi.2.trans (route.label z).symm⟩

section
variable [RoofLaw]

theorem at_bar (p : Glass x V d) (z : ℚ) :
    p.bare.arm.ob (p.deck.point (mark p z)) = V.test.gen.obj (bar p z) :=
  p.bare.arm_ob _

theorem Overt.iso {i z} (hi : Overt x V i z)
    (r : V.test.Ranked) (hp : p.Good) :
    Nonempty (V.test.gen.obj i ≅ p.bare.arm.ob (p.deck.point (mark p z))) := by
  rw [at_bar]
  exact r.iso (hi.2.trans (overt hp z).2.symm) (hi.1.trans (overt hp z).1.symm)

lemma lift_paid (p : Glass x V d) : p.deck.Lift p.paid.arm :=
  p.paid.lines_arm
end

abbrev drum (N : Metal) (m : N.Good) : Drum N.C := ⟨N.price, m.complete⟩

section Pivot

variable (x) (V) [RoofLaw] (σ : Stencil Unit x.F)
    (Y : Mint V.heart) {N : Metal} (F : Y.metal.C ⟶ N.C)

/-- Pivot tuner, made by post-display of a look (of a possibly different
mint from the one used by the original tuner). -/
abbrev pivot : Tuner (bare x V) V.test N.C :=
  ⟨σ, V.look Y (orthant _) .direct ≫ F.diag _⟩

lemma pivot_light {γ : Type} [Fintype γ] {d : γ → ℕ} {s : Stencil γ x.F}
    (p : V.test.Pencil d s) :
    (pivot x V σ Y F).glance ≫ (p.arm.pre N.C).arr =
      Light.post (N := N) (V.lamp (orthant _) .direct Y p) F := by
  unfold pivot Studio.lamp Light.post
  dsimp only
  erw [Category.assoc, ← pre_diag, ← Category.assoc]
  rfl

variable {x V σ Y F}

lemma pivot_tap (ranked : V.test.Ranked)
    {E : DGCat.{0}} {θ : (bare x V).C ⟶ E}
    {px : Glass x V d} (gp : px.Good) (due : Due x.H σ)
    {J : Light E N d}
    (ticket : θ ≫ J = Light.post (N := N) (V.lamp (orthant _) .direct Y px.bare) F)
    (m : N.Good) {k : ℕ} (p : V.test.Pencil (one k) σ)
    (z : ℚ) :
    ((pivot x V σ Y F).sonar (drum N m) p).hear z =
      θ ≫ J ≫ (vert _ (px.deck.point (mark px z))).arr :=
  tap_of_glance (g := px.bare.arm) (t := pivot x V σ Y F)
    ranked (eqToIso (at_bar px z).symm)
    ((overt gp z).tuned due)
    (ticket.trans (pivot_light x V σ Y F px.bare).symm) p (drum N m)

end Pivot

lemma pivot_true [CanvasLaw] [PricingAPI] [ComparisonAPI]
    {b} (v : V.Valid (orthant _) b) (pos : (orthant _).Pos (qr x.H))
    {Y : Mint V.heart} (y : Y.Good 1)
    {N : Metal} {F : Y.metal.C ⟶ N.C} (f : F.Shows Y.metal.price N.price 1)
    (m : N.Good)
    {σ} (due : Due x.H σ) {k : ℕ} (p : V.test.Pencil (one k) σ) :
    ((pivot x V σ Y F).sonar (drum N m) p).TruePrice := by
  intro z
  have sz : σ.route (here z) ∈ (orthant _).tube := by
    rw [here, due]
    exact point_upper pos z
  have t := (((v.shines .direct y p).post y.metal f) (here_mem z) sz).shows m
  rw [← pivot_light x V σ Y F, here, due, one_mul] at t
  have h := DMap.shows_one.mp t
  exact h

lemma shines_point [PricingAPI]
    {C : DGCat.{0}} [Stable C] {P : (x.F → ℂ) → Price C.triCat}
    {N : Metal} {J : Light C N d} (m : N.Good)
    (gp : p.Good) (pos : (orthant _).Pos (qr x.H))
    (h : Light.Shines J (orthant _) p.sb P 1)
    (z : ℍ) :
    J.Shows (P (point x.H z))
      (Probe.price d ⟨N.price, m.complete⟩ (point x.H z)) 1 := by
  have sz : p.sb.route (point x.H z) ∈ (orthant _).tube := by
    rw [gp.sb]
    exact point_upper pos z
  have s := (h (point_upper pos z) sz).shows m
  rw [gp.sb] at s
  exact s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
