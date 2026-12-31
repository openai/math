module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Ports
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart.Anchorage

/-! # Cast the net -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open DG PIT Bench Filter Supply Lab Confluence

namespace Chart

variable {x : Plan s} (z : Chart x)

omit [Wires.ExtensionKit] [Serre.Available] in
private theorem whisk {C : Type*} [Category* C] {A B A' B' Z : C}
    (a : A ≅ A') (b : B ≅ B') (f : A ⟶ B) (g : A' ⟶ B')
    (e : f ≫ b.hom = a.hom ≫ g) (t : B ⟶ Z) :
    a.hom ≫ g ≫ b.inv ≫ t = f ≫ t := by
  rw [← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id_assoc]

theorem light (B : x.Cargo) (i) : z.clips.Light B.late i :=
  (B.here i).2

variable {z} {a : x.Flag}
  {l : z.Live a} {W : (PlanSea x).Rep z.book.pre.Obj}
  (d : ∀ i, Gleam l W i) (B : x.Cargo)

abbrev glow (i) : (W.obj B.late).1 i ≅ (l.row i).obj (B.here i) :=
  (d i).iso _ (z.light B i)

include d in
theorem high (c : Clearance l) :
    ∀ᶠ i in x.tide.rows.f, (z.dues i).High (-(1 / 8)) ((W.obj B.late).1 i) :=
  .of_forall fun i => (z.dues i).high_iso (c _ _) (glow d B i).symm

section

variable {Z : z.book.pre.Obj} (g : W.obj B.late ⟶ Z)
  (n : ∀ i, (z.dues i).Ioc (-(1 / 8)) (1 / 8) (Z.1 i))

abbrev lowerCast : Cast l B :=
  ⟨Z.1, n, fun i => (glow d B i).inv ≫ (z.book.eval i).h.map g⟩

theorem glow_pull (P : x.Cargo) (r : P.Line B) (hr : Thread.Supported x.late.portside r)
    (i) (h : P.Hold B r i) :
    (glow d P i).hom ≫ (lowerCast d B g n).pull P r i h =
      (z.book.eval i).h.map (W.map (i := P.late) ⟨r, hr⟩ ≫ g) := by
  have eq :
      (z.book.eval i).h.map (W.map (i := P.late) (j := B.late) ⟨r, hr⟩) ≫
          (glow d B i).hom =
        (glow d P i).hom ≫ (l.row i).map _ _ (P.piece B r i) h :=
    (d i).square P.late B.late r hr (z.light ..) (z.light ..) h
  rw [Functor.map_comp]
  exact whisk (glow d P i) (glow d B i) _ _ eq ((z.book.eval i).h.map g)

end

variable [BareLaw] [BookLaw] [Price.InitialAPI] [DayLaw] [SealLaw] [BUP.Law]

/-- A sample net exists for any narrow test, given a reserve area and
clearance at the port. `Net`: challenges cannot be protected at
samples with vanishing error. -/
theorem trawl
    {h : x.Helm} {f : z.Fees} {q : Budget} (vq : q.Valid)
    (L : z.Licensed h f a) (c : Clearance L.live)
    {r} (hr : Reserve x.late x.tide.late r)
    {Z : z.late.C.Obj} (t : L.live.late.obj B.late ⟶ Z)
    (hz : ∃ b < 1 / 8, z.late.price.Ioc (-(1 / 8)) b Z) :
    ∃ cast : Cast L.live B, Net q f t hr cast := by
  obtain ⟨b, hb, hz⟩ := hz
  obtain ⟨W, d, float⟩ := anchorage hr L
  let g i := (d i).some
  have := L.choir.ci
  obtain ⟨_, u, n, hush⟩ :=
    float.haul (a := -(1 / 8)) (b := b) (Y := Z) (k := B.late) (high g B c) hz hb t
  refine ⟨lowerCast g B u n, ?_⟩
  intro P v w hv hw conflict e small shield
  refine hush vq.left vq.right vq.res small (j := P.late) ⟨v, hv⟩ ⟨w, hw⟩ conflict ?_
  have i := hr.inlet.support hv
  have j := hr.inlet.support hw
  filter_upwards [shield, P.hold_ae B _ i, P.hold_ae B _ j] with k s hk lk
  have sh := (s hk lk).pre (glow g P k)
  erw [glow_pull g B u n P v i k hk, glow_pull g B u n P w j k lk] at sh
  exact sh

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
