module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CoinSky
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Preview
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-! Sampling a sky through a tester ray. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Flight Probe

open scoped Ac

variable {ι : Type} {U : Studio ι} {L : Lab ι} {c : Seal.Mode} {b : ℕ}
  {Y : Mint U.heart}

namespace Rays

variable {ρ : Tick → U.test.Packet}

section Geometry
open Lab

private theorem axis_form {k : Type*} [CommSemiring k] (x : Unit → k) :
    x = x () • Euler.axis () := by
  funext i
  cases i
  simp [Euler.axis]

theorem stencil (r : Rays U L ρ) :
    ∃ s : Stencil Unit ι, (∀ i, L.Pos (qr (s.dir i))) ∧
      ∀ x, U.test.label (ρ x) = s.label x := by
  obtain ⟨u,hu,lab⟩ := r.2
  let s : Stencil Unit ι := ⟨U.test.label (ρ 0),fun _ => u⟩
  refine ⟨s,fun _ => hu,fun x => (lab _).trans ?_⟩
  rw [Stencil.label]
  refine congrArg (s.origin + ·) ?_
  nth_rw 2 [axis_form x]
  rw [map_smul,Stencil.mat_axis]

theorem route_in {s : Stencil Unit ι} (h : ∀ i, L.Pos (qr (s.dir i)))
    {z : Unit → ℂ} (hz : z ∈ (orthant Unit).tube) : s.route z ∈ L.tube := by
  rw [mem_tube,Stencil.im_route,axis_form (im z), map_smul, rx_axis,Stencil.mat_axis]
  exact (h ()).smul (orthant_tube.mp hz _)

private theorem inside_pos (h : U.Valid L b) {x} (hx : L.Pos x) :
    U.test.cone.Pos x := by
  have : ic x ∈ L.tube := mem_tube.mpr (by rw [im_ic]; exact hx)
  simpa only [im_ic] using mem_tube.mp (h.inside this)
end Geometry

private theorem sample [CanvasLaw] {d : Unit → ℕ} {s : Lab.Stencil Unit ι}
    (v : U.Valid L b) (r : Rays U L ρ) (lab : ∀ x, U.test.label (ρ x) = s.label x)
    (P : U.test.Pencil d s) (x) :
    Nonempty (watch U Y (ρ x) ≅ (P.light Y.metal).h ⋙ eval ℚ d Y.metal.C x) := by
  let t := bundle d x
  obtain ⟨i⟩ := v.rich.iso
    ((lab x).trans (P.label x).symm) ((r.1 x).trans (P.rank x).symm)
  have a : watch U Y (ρ x) ≅ watch U Y (P.f.obj t) :=
    (underlying _ Y.metal.C).flip.mapIso i
  exact ⟨a ≪≫ Functor.isoWhiskerRight (P.light_iso Y.metal).symm
    ((CategoryTheory.evaluation ..).obj t)⟩

variable (U Y)

theorem watch_exact (ρ : Tick → U.test.Packet) (x) : DG.Exact (watch U Y (ρ x)) :=
  (U.test.atPacket _ _).exact

abbrev sky (ρ : Tick → U.test.Packet) :=
  CoinSky.sky (M := Y.metal) (watch_exact U Y ρ)

abbrev focus (L : Lab ι) (c) :
    ((U.stage L).sec c).C.triCat ⥤ (U.test.Rep Y.metal.C).triCat :=
  (U.look Y L c).h

variable {U Y}

theorem path [CanvasLaw] [SkyAPI]
    (v : U.Valid L b) (up : c.up) (r : Rays U L ρ) (y : Y.Good 1) :
    letI := y.metal.integral.iMeasured
    (sky U Y ρ).Path (focus U Y L c) := by
  obtain ⟨s,hs,lab⟩ := r.stencil
  obtain ⟨d,-,⟨P⟩⟩ := v.rich.pencil s (fun i => inside_pos v (hs i))
  refine CoinSky.path _ y.metal (P.light _).exact (sample v r lab P) ?_
  intro τ hτ
  let w : Unit → ℂ := fun _ => -1 + τ * Complex.I
  let z := s.route w
  have hw : w ∈ (Lab.orthant Unit).tube := by
    apply Lab.orthant_tube.mpr
    intro
    simp [w,hτ]
  have hz : z ∈ L.tube := route_in hs hw
  refine ⟨_,_,(v.ready.complete c hz).1 up,
    ((v.priced y).complete (v.inside hz)).directComplete,?_,?_⟩
  · exact DMap.shows_one.mp ((v.look c y).shows hz)
  · exact DMap.shows_one.mp ((P.shines Y.metal v.rich (h := (v.priced y).feasible) v.inside
      hw hz).shows y.metal)

open CoinSky

def dial [CanvasLaw] [SkyAPI] (v : U.Valid L b) (up : c.up)
    (r : Rays U L ρ) (y : Y.Good 1) (d : U.Sightline L c Y) :
    letI := y.metal.integral.iMeasured
    Dial U L c ρ (sky U Y ρ) (focus U Y L c) :=
  letI := y.metal.integral.iMeasured
  { path := path v up r y
    z := z Y
    scales := z_scales y
    iso := fun x a h => asA ((view Y.metal).mapIso (d.iso a (ρ x) h))
    natural := by
      intro a b e x h k
      have g := congrArg (view Y.metal).map (d.naturality e (ρ x) h k)
      rw [Functor.map_comp,Functor.map_comp] at g
      exact g
    lit := by
      intro a t l
      apply lit_of_in
      intro x hx
      have ok : Y.metal.ok (Y.up.obj (U.roll.obj t (ρ x))) := (Y.lift _).2
      exact ok.iso (d.iso _ _ (l x hx)) }

end Rays
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
