module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Polish
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Placed.Mint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Gilt
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Catch

/-! # Resetting a Cameo against a strung blank -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac


open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}

namespace Shell

variable [TowLaw] [RosetteLaw] {p : L.years.Buttons} {u : (L.pier m).Rate}


namespace Polish

variable (w : h.Polish p u) {v : h.h.seed} {a b : Aglet L.I}
include w

theorem emboss (d : h.UnitReady v) (c : h.Cameo) (z : c.OK) (l : h.Blank v c.a)
    (q : Sirocco) (P : K) :
    c.Bright u q P ↔ (carve l).Bright u q P := by
  have r := RosetteLaw.rosette w.listed g.Ω c.moon
  have e := r.reel c.l l (z.x.trans d.width.symm) (z.mass.trans d.mass.symm) g.Ω
  apply lacquer w w _ _ (idPass w.rate)
  exact Rod.slide (y := o.yard g) c.live c.live _ _ _ (Rod.Chord.self _ e)

theorem tumble (e : a.width = b.width) (l : h.Blank v a) (r : h.Blank v b)
    (q : Sirocco) (P : K) :
    (carve l).Bright u q P ↔ (carve r).Bright u q P := by
  have t := (RosetteLaw.rosette w.listed g.Ω (carve l).moon).roll l r w.shines e g.Ω
  have s : Spans (carve l).pilot (carve r).pilot (𝟭 _) (carve l).view (carve r).view := by
    intro a pa
    apply t a pa.inlet
    exact ⟨fun i => h.h.gapX i \ a i, .of_forall fun _ => sdiff_le,
      (w.listed.valid.layout.and pa).mono fun _ i => i.1.bankX.sdiff i.2.1,
      .of_forall fun _ => disjoint_sdiff_self_right⟩
  have base := Pass.refl (L.pier m).price u
  exact and_congr (gilt base s.target.some _ _) (s.storm (w.tow _) (w.tow _) base w.rate q P)

theorem reset (d : h.Strung v a) (l : h.Blank v a) (q : Sirocco) (P : K) :
    h.Wick u q P ↔ (carve l).Bright u q P := by
  refine ⟨?_, fun b => ⟨_, d.ok l, b⟩⟩
  rintro ⟨c, z, k⟩
  obtain ⟨s⟩ := w.toPlaced.carve ⟨d.unit, c.moon, z.y⟩
  exact (w.tumble (z.y.trans d.width.symm) s l q P).mp ((w.emboss d.unit c z s q P).mp k)

end Polish
end Shell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
