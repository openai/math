module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PressAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.VoiceProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film.FilmProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.ScanAgree

/-!
# From raw recovery to presses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology


open Patchwork Node


theorem hasPresses [VerticalSystem] [TestAPI]
    [ScanAPI]
    (sing : ∀ C : Ac.{0}, ∀ [Abel C] [TauDepth C], BFSingAPI C)
    (t : Scene.TariffWorks) (conv : LMS.ConvolutionAPI.{0})
    (avail : LabelCat.Available.{0,0,0}) :
    HasPresses := by
  constructor
  intro r _ _ _ B _ _ _ c hc O U
  obtain ⟨R,rlaw⟩ := avail B.R.Bs Floor
  have rv {p} (i : c.Sky p) := (c.harp i).valid R
  have rl {p} (i : c.Sky p) := (rv i).lawful t
  have rr {p} (i : c.Sky p) := (rl i).results
  let rk₀ {p} (i : c.Sky p) := r _ (rr i).good
  choose L law using fun n => avail B.R.Bs (Bank n)
  have valid (n) (p) (i : c.Sky p) := (c.harp i).valid (L n)
  have ok (n) (p) (i : c.Sky p) := (valid n p i).lawful t
  have res (n) (p) (i : c.Sky p) := (ok n p i).results
  let k (n) (p) (i : c.Sky p) :=
    Floor.pull R (ok n p i) (res n p i) (rl i) (rr i) (rk₀ i)
  have scan (n) (p) (i : c.Sky p) :=
    ScanAPI.scans (fun _ _ => Epoch.oven_tame _ _) _
      (valid n p i) (ok n p i) (res n p i) (k n p i)
  have heated (n) (p) (i : c.Sky p) (M : ℝ) :=
    (scan n p i).hearth _ (Drawer.reds_nonneg (le_max_right M 0))
  choose heat heat_spec using heated
  let d : Press B := ⟨c, O, U, L, k, heat⟩
  have g : d.Credits r := by
    refine ⟨⟨R, rl, rr, rk₀, ?_, ?_, by intros; rfl⟩,by intros; rfl⟩
    · intro p i
      exact ScanAPI.scans (fun _ _ => Epoch.oven_tame _ _) _ (rv i) (rl i) (rr i) _
    · intro p i
      have : BFSingAPI (B.prime p).Tors := sing _
      exact (c.harp i).voice _ _ (hc.harmonious i) (rr i)
  refine ⟨d, rfl, rfl, rfl, ⟨hc, (fun n => ok n _), (fun n => res n _), ?_,
    (fun n => heat_spec n _), ?_, ⟨g.choose⟩⟩,g⟩
  · intro m n p i
    have cv : (k n p i).S.Convolution := fun x => (k n p i).convolution x
    exact ⟨scan n p i, (conv _).mp cv, cv,
      fun s {_ _} hx hy => (scan n p i).agree (res n p i) ((L n).sensorRow s) hx hy⟩
  · intro n p i
    have : BFSingAPI (B.prime p).Tors := sing _
    exact (c.harp i).voice _ _ (hc.harmonious i) (res n p i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
