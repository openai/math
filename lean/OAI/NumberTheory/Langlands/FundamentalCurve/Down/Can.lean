module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Factory
public import OAI.NumberTheory.Langlands.Meter.Proj
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CamBasic
import OAI.NumberTheory.Langlands.Meter.Categorical
import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Amber
import OAI.NumberTheory.Langlands.ED.Diagram.Proj

/-! Centered placements at a seat. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

namespace Track

variable {Y : Type} [MeasurableSpace Y] {B : Clear U R} {M : Meter (Sb B) Y}
    {Q Q' : T.B} {x : r.Spot Q B} {x' : r.Spot Q' B}
    {n : Spec.Label Q Y} {n' : Spec.Label Q' Y}

theorem Projects.send_proj (h : r.Projects M x n) (E) :
    (cam x).lens.send (cam x).lens (n.proj E) = (amber U R).map (M.proj E) := by
  have tight : (amber U R).toAF.Scales 1 := (amberTrace U R).scales
  have eq : (n.push (r.tight.rankHom _)).push x.rankHom =
      M.push (tight.rankHom _) := by
    refine Meter.ext fun A _ => ?_
    rw [Meter.cell_push,Meter.cell_push,Meter.cell_push]
    exact h A
  have : _ = _ := congrArg (fun m => m.proj E) eq
  rw [Meter.proj_push_iso, Meter.proj_push,Meter.proj_push] at this
  exact this

theorem Projects.iso (h : r.Projects M x n) (h' : r.Projects M x' n')
    (e : IsoA Q Q') (he : (cam x).send (cam x') e.hom = aid _) :
    n.iso e = n' := by
  refine Meter.ext fun A _ => ?_
  rw [Meter.iso,Meter.cell_push]
  change (T.gen.map e.hom).push (n.cell A) = n'.cell A
  apply (cam x').cut_injective r.tight
  rw [Lens.cut_push (cam x).lens _ r.tight.exact]
  change ((cam x).send (cam x') e.hom).push _ = _
  rw [he,Mor.aid_push]
  exact (h A).trans (h' A).symm

theorem send_iso {e : IsoA Q Q'} (he : x = r.trace.pre x' e) :
    (cam x).send (cam x') e.hom = aid _ := by
  rw [he]
  exact (r.trace.pre x' e).inv_hom

end Track
omit [TopologicalSpace H]
namespace Seats
open Track

variable [Division] {cost : I → ℝ} {B : Clear U R} {J : Type} [Fintype J]
    (S : Seats D cost J B) {A : Diagram J T.B}

theorem to_base (z : S.Spots r A) :
    (cam (z 0)).send (cam (S.base z)) (aid _) = (amber U R).map S.center.hom := by
  simp [Cam.send,Lens.send,base,cam]

theorem of_base (z : S.Spots r A) :
    (cam (S.base z)).send (cam (z 0)) (aid _) = (amber U R).map S.center.inv := by
  simp [Cam.send,Lens.send,base,cam]

end Seats
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Slides, echoes and raw relations given fixed Seats. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {J₀ : PrimePlaces R} {n : PrimeMotion J₀ H} {v : Place R}
    {r : Track l} {p : House l n.D v}

open Track FrameBridge
variable [Division] {s : Scalar T}
    {cost : I → ℝ} {B P : Clear U R} {Y : Type} [MeasurableSpace Y] {b : r.Visit P}
    {K : Meter (Sb (B ⊗ₒ P)) Y} {ζ : Option (I → TimeGroup H)}

namespace Seats
variable (S : Seats n.D cost Unit B)

/-- Ready for bridge lifts. -/
structure Slide (p : House l n.D v) (s : Scalar T) (b : r.Visit P)
    (K : Meter (Sb (B ⊗ₒ P)) Y) (ζ : Option (I → TimeGroup H)) where
  A : Spec.FramedList b.obj Unit Y
  z : S.Spots r A.A
  seated : S.Seated p ζ z
  proj : r.Projects K (r.trace.pair (S.base z) b.lens.i) A.m
  paints : A.full.Paints A.m
  horiz : s.Horizontal A.full

abbrev pane (P : Clear U R) := S.Y.post (tRight P)
def screen (K : Meter (Sb (B ⊗ₒ P)) Y) (E : Set Y) :
    Mor (S.pane P 0) (S.pane P 0) :=
  (S.center.hom ▷ₐ P) ≫ₐ K.proj E ≫ₐ (S.center.inv ▷ₐ P)

variable {S}
namespace Slide
variable (d : S.Slide p s b K ζ)

private abbrev view : EchoSeat (amber U R).toAF r.g (S.pane P) d.A.full :=
  fun W => ((cam (d.z W)).tensor b).lens

private theorem respects : d.view.Respects := by
  intro W V f
  change ((cam (d.z W)).tensor b).send ((cam (d.z V)).tensor b) (_ ⊗ₐ aid _) =
    (amber U R).map (_ ⊗ₐ aid _)
  rw [Cam.send_tensor,d.seated.arr,Cam.send_aid,amber_map_tensor,AF.map_aid]

theorem sends_proj [EchoAPI] (hs : s.Valid) {E} (hE : MeasurableSet E) (W) :
    let x := (cam (d.z W)).tensor b
    x.send x (d.A.full.proj d.A.m E W) =
      (amber U R).map (echo (S.pane P) (S.screen K E) W) := by
  refine EchoAPI.fixed hs (amber_exact U R) (amberTrace U R).scales.faithful_one r.tight d.horiz d.respects
    _ _ (d.A.full.nat_proj d.A.m E) ?_ W
  let y := cam (S.base d.z)
  let f : Mor (d.A.A 0 ⊗ₒ b.obj) (d.A.A 0 ⊗ₒ b.obj) := d.A.full.proj d.A.m E 0
  have hf : (y.tensor b).send (y.tensor b) f = (amber U R).map (K.proj E) := by
    unfold Cam.send f
    rw [d.paints.gen_proj hE]
    exact d.proj.send_proj _
  have eq : f = (aid _ ⊗ₐ aid _) ≫ₐ f ≫ₐ (aid _ ⊗ₐ aid _) := by simp
  let x := cam (d.z 0)
  change (x.tensor b).send (x.tensor b) f = _
  rw [eq,Cam.send_seq _ (y.tensor b),Cam.send_seq _ (y.tensor b),hf,
    Cam.send_tensor,Cam.send_tensor,S.to_base,S.of_base,Cam.send_aid]
  simp only [screen, AF.map_seq, amber_map_tensor, AF.map_aid]

end Slide

abbrev Slide.bridge (d : S.Slide p s b K ζ) (hz : Paced U ζ) (W) :=
  (S.seat W).showing p hz (d.seated.fit W)

variable (S)
abbrev src (W) (i) := ((S.seat W).a.y i).gen
abbrev tgt (P : Clear U R) (W) (i) :=
  (((S.seat W).a.y i).tensor ((res n.D).F.bundle (P.rep i))).gen

/-- Raw relations for all slides at once. -/
structure Can (s : Scalar T) (hb : r.Fit p (.idle n.D P) b) (K : Meter (Sb (B ⊗ₒ P)) Y) where
  edge {W V} (f : Division.Arrow W V) (i) : RelA (S.src W i) (S.src V i)
  cell (W) (_E : Set Y) (i) : RelA (S.tgt P W i) (S.tgt P W i)
  steps {ζ : _} (hz : Paced U ζ) (d : S.Slide p s b K ζ) {W V} (f : Division.Arrow W V) :
    (d.bridge hz W).Lifts (d.bridge hz V)
      (fun i => (shipping n.D v cost ζ i).g.relMap (edge f i)) (d.A.A.map f)
  showProj {ζ : _} (hz : Paced U ζ) (d : S.Slide p s b K ζ) (W) {E} (hE : MeasurableSet E) :
    let w := (d.bridge hz W).tensor hb.idle
    w.Lifts w (fun i => (rotateShip n.D v cost ζ i).rotate _ _ _ _ (cell W E i))
      (d.A.full.proj d.A.m E W)

variable {S}
theorem can [EchoAPI] (hs : s.Valid) (hv : r.Venue p) (hb : r.Fit p (.idle n.D P) b)
    (pin : S.Slide p s b K none) : Nonempty (S.Can s hb K) := by
  classical
  choose edge he using fun W V (f : Division.Arrow W V) =>
    hv.lift (S.seat W) (S.seat V) (S.Y.map f)
      ⟨_,_,pin.seated.fit W,pin.seated.fit V,_,pin.seated.arr f⟩
  let round (E : Set Y) := if MeasurableSet E then E else ∅
  have meas (E) : MeasurableSet (round E) := by
    unfold round
    split
    · assumption
    · exact .empty
  choose cell hc using fun W E => hv.spotlight (S.seat W) hb
    (echo (S.pane P) (S.screen K (round E)) W)
    ⟨_,pin.seated.fit W,_,pin.sends_proj hs (meas E) W⟩
  refine ⟨fun {W V} => edge W V,cell,?_,?_⟩
  · intro ζ hz d W V f
    exact he W V f hz (d.seated.fit W) (d.seated.fit V) _ (d.seated.arr f)
  · intro ζ hz d W E hE
    apply hc W E hz (d.seated.fit W)
    rw [show round E = E from ite_eq_left hE]
    exact d.sends_proj hs hE W

end Seats
open Seats
variable {J : Type} {S : J → Seats n.D cost Unit B} {hb : r.Fit p (.idle n.D P) b}
abbrev FilmCan (S : J → Seats n.D cost Unit B)
    (s : Scalar T) (hb : r.Fit p (.idle n.D P) b) (K : Meter (Sb (B ⊗ₒ P)) Y) :=
  ∀ j, (S j).Can s hb K
namespace FilmCan
variable (c : FilmCan S s hb K)

abbrev rod : Rod n P.rep J Y where
  shift := cost
  X j i :=
    { obj := fun W => ((S j).seat W).a.y i, rel := fun f => (c j).edge f i }
  y j := (c j).cell

variable {j k : J}
abbrev observe (n : PrimeMotion J₀ H) (v : Place R) (cost : I → ℝ)
    (ζ : Option (I → TimeGroup H)) : Observe I n where
  f := shipping n.D v cost ζ
  mover := rotateShip n.D v cost ζ

abbrev sight (hz : Paced U ζ) (d : (S j).Slide p s b K ζ) :
    Sight c.rod hb.idle (observe n v cost ζ) j where
  a := d.A
  landing := { bridge := d.bridge hz, lifts := (c j).steps hz d }
  lift W _ hE := (c j).showProj hz d W hE

abbrev pin (d : (S j).Slide p s b K none) :
    Sight c.rod hb.idle (c.rod.pin v) j := c.sight (ζ := none) trivial d
abbrev move {z} (hz : Paced U (some z)) (d : (S j).Slide p s b K (some z)) :
    Sight c.rod hb.idle (c.rod.move v z) j := c.sight hz d

theorem same (hv : r.Venue p)
    (d : (S j).Slide p s b K none) (d' : (S k).Slide p s b K none)
    (eq : ∃ e : IsoA (d.A.A 0) (d'.A.A 0), (S j).base d.z = r.trace.pre ((S k).base d'.z) e) :
    (c.pin d).Same (c.pin d') := by
  obtain ⟨e,he⟩ := eq
  let x := cam ((S j).base d.z)
  let y := cam ((S k).base d'.z)
  have map : x.send y e.hom = aid _ := send_iso he
  refine ⟨e,d.proj.iso d'.proj _ ?_,?_⟩
  · change (x.tensor b).send (y.tensor b) (e.hom ⊗ₐ aid _) = aid _
    rw [Cam.send_tensor,map,Cam.send_aid]
    simp
  let f := (S j).center.hom ≫ₐ (S k).center.inv
  have sends : (cam (d.z 0)).send (cam (d'.z 0)) e.hom = (amber U R).map f := by
    rw [show e.hom = aid _ ≫ₐ e.hom ≫ₐ aid _ by simp, Cam.send_seq _ x,
      Cam.send_seq _ y, map, Mor.aid_seq, to_base, of_base]
    exact (AF.map_seq ..).symm
  obtain ⟨u,hu⟩ := hv.lift ((S j).seat 0) ((S k).seat 0) f
    ⟨_,_,d.seated.fit 0,d'.seated.fit 0,_,sends⟩
  exact ⟨u, hu (ζ := none) trivial (d.seated.fit 0) (d'.seated.fit 0) _ sends⟩

end FilmCan
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
