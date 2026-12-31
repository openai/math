module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Stage
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Cut
public import OAI.NumberTheory.Langlands.CocycleBasic
import OAI.NumberTheory.Langlands.Meter.MulBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Triples

Two triple contexts and their array overlaps: the block cocycle triangle
and the comparison with one shared extra row.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open NumberTheory.Langlands

open Mosaic

open Probability.Langlands.GridSpectrum
open scoped Analysis.Langlands.RealOrth
open MeasureTheory Function Port
open scoped Ac
open Badge

variable {W : Ac.{0}} [Tensor W] {B : WireSys W} {X Y D : W} {p : Button B}

section

variable {Z : W}

private lemma slot (X Y Z : W) :
    (Port.refl X).tensor (.inl Y Z) = Port.mk Z (tAssoc ..) := by
  rw [Port.refl, ofIso, inl, tensor_mk]
  exact mk_eq_mk.mpr ⟨tLUnit Z, by unfold tInterchange; strings⟩

lemma act12 (z : B.pred (X ⊗ₒ Y)) (Z : W) :
    (B.rankCyl12 Z) z = B.ten.port ((Port.refl X).tensor (.inl Y Z)) z := by
  rw [slot, B.ten.port_mk]
  rfl

lemma act13 (z : B.pred (X ⊗ₒ Z)) (Y : W) :
    (B.rankCyl13 Y) z = B.ten.port ((Port.refl X).tensor (.inr Y Z)) z := by
  have e := tensor_trans_tensor (Port.refl X) (.inl Z Y) (.ofIso (.refl X)) (.ofIso (tBraid Z Y))
  rw [← ofIso_tensor, refl_trans, inl_ofIso] at e
  change _ = Port.tensor (Port.refl X) (.inr Y Z) at e
  rw [← e, B.ten.port_trans, B.ten.port_ofIso, ← act12 z Y]
  rfl

end

def three (D : W) : Sleeve (fun _ : Option Bool => D) (D ⊗ₒ D ⊗ₒ D) where
  p i := i.elim (.inl ..)
    ((pairOf (Apart.both D D)).post (.inr ..)).p
  apart := by
    rintro (_|i) (_|k) h
    · exact (h rfl).elim
    · exact (Apart.both ..).right ⟨_, rfl⟩
    · exact ((Apart.both ..).right ⟨_, rfl⟩).symm
    · exact ((pairOf (Apart.both D D)).post (.inr ..)).apart (fun e => h (congrArg _ e))

namespace Stage

variable (g : Stage p)

def threeSeat : Seating g (g.D ⊗ₒ g.D ⊗ₒ g.D) (Option Bool) Empty :=
  ⟨by simp [g.block.mass], three _, vacant .., fun _ i => i.elim⟩

def rowSeat : Seating g (p.R ⊗ₒ g.D ⊗ₒ g.D) Bool Unit :=
  ⟨by simp [p.massR, g.block.mass], (pairOf (Apart.both ..)).post (.inr ..),
    single (.inl ..), fun _ _ => ((Apart.both ..).right ⟨_, rfl⟩).symm⟩

variable [B.Complete]

lemma a12 :
    g.threeSeat.screen.Read (g.pair.cyl12 _) (Film.pair none (some false)) := by
  apply Seating.reads_pair _ _ _ (by simp) _ _ (fun x => act12 x _)
  · rw [inl_trans_tensor, refl_trans]; rfl
  · exact inr_trans_tensor ..

lemma a23 :
    g.threeSeat.screen.Read (g.pair.lcyl _) (Film.pair (some false) (some true)) :=
  Seating.reads_pair _ _ _ (by simp) (.inr ..) _ (fun _ => (B.ten.port_inr ..).symm) rfl rfl

lemma a13 :
    g.threeSeat.screen.Read (g.pair.cyl13 _) (Film.pair none (some true)) := by
  apply Seating.reads_pair _ _ _ (by simp) _ _ (fun x => act13 x _)
  · rw [inl_trans_tensor, refl_trans]; rfl
  · exact inr_trans_tensor ..

lemma b12 : g.rowSeat.screen.Read (g.solo.cyl12 _) (Film.solo false ()) := by
  apply Seating.reads_solo _ _ _ _ _ (fun x => act12 x _)
  · rw [inl_trans_tensor, refl_trans]; rfl
  · exact inr_trans_tensor ..

lemma b23 : g.rowSeat.screen.Read (g.pair.lcyl _) (Film.pair false true) :=
  Seating.reads_pair _ _ _ (by simp) (.inr ..) _ (fun _ => (B.ten.port_inr ..).symm) rfl rfl

lemma b13 : g.rowSeat.screen.Read (g.solo.cyl13 _) (Film.solo true ()) := by
  apply Seating.reads_solo _ _ _ _ _ (fun x => act13 x _)
  · rw [inl_trans_tensor, refl_trans]; rfl
  · exact inr_trans_tensor ..

variable (d : Turn g.story.μ)

private def test : Test :=
  ⟨⟨_, Encodable.encode_injective⟩, ⟨_, Encodable.encode_injective⟩⟩

/-- Frame transition on two blocks. -/
def link := g.pair.map _ d.measurable_O

lemma cocycle : B.IsCocycle g.D (g.link d) := by
  refine ⟨by simp [g.block.mass], ?_⟩
  have x := g.a12.map _ d.measurable_O
  have y := g.a23.map _ d.measurable_O
  have z := g.a13.map _ d.measurable_O
  unfold WireSys.Triangle link Meter.cyl12 Meter.lcyl Meter.cyl13
  rw [Meter.push_map, Meter.push_map, Meter.push_map]
  apply x.hasMul y z
  let i (u : Option Bool) := u.elim 0 (fun b => cond b 2 1)
  have hi : Injective i := by
    rintro (_|(_|_)) (_|(_|_)) <;> simp [i]
  have h := g.threeSeat.shoot test i Empty.elim hi (injective_of_subsingleton _)
  rw [← h.map_eq]
  refine (ae_map_iff h.measurable.aemeasurable ?_).mpr ?_
  · exact measurableSet_eq_fun (x.measurable.mul y.measurable) z.measurable
  simp only [Film.pair_shoot]
  exact d.cocycle test

lemma b_link : g.rowSeat.screen.Read ((g.link d).lcyl _)
    (fun z => d.O (z.pair false true)) := by
  rw [Meter.lcyl, link, Meter.push_map]
  exact g.b23.map _ _

end Stage
end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
