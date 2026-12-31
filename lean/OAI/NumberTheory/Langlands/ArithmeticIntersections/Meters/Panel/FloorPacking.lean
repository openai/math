module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FloorBox
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FilmPanel

/-!
# Panel coordinates and identification with columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

namespace Panel
open Filter Floor Epoch Measurements

variable {J : ℕ} (P : Panel J) (X : Lab finiteKit)

/-- Panel letter coordinates, in each drawer. -/
def plot :
    Shelf.Plot (P.label X) (fun s d => (P.coil d).index s → X) :=
  (P.belt.plot (P.axis.page X)).change fun _ _ =>
    (Equiv.piCongrRight (fun _ => P.axis.read X)).trans (Equiv.curry ..).symm

lemma see_plot (s) (w) (d i) :
    (P.plot X).see s w d i =
      P.axis.read X ((P.belt.plot (P.axis.page X)).see s w d i.1) i.2 := rfl

/-- Identify panel letters in each drawer with a prescribed column. -/
abbrev Layout (C : Drawer J → Spool) :=
  ∀ d, Recut (P.coil d).index (C d).index

variable {C : Drawer J → Spool} (h : P.Layout C)
variable {n : ℕ} (e : Fin n ≃ Drawer J)

def packing : Recut (P.label X).flat (rack (fun i => (C (e i)).roll X)).flat :=
  ⟨fun s => ∀ d, (h d).ok s, eventually_all.mpr (fun d => (h d).often), fun s ok =>
    ((P.plot X).see s).trans <|
      (Equiv.piCongrRight fun d => (Equiv.arrowCongr ((h d).eqv s (ok d)) (.refl X)).trans
        ((C d).tape X s).symm).trans <|
        (Equiv.piCongrLeft _ e).symm.trans (unroll _ s).symm⟩

def unpack : GA (lot (P.label X)) (rack (fun i => (C (e i)).roll X)) :=
  (P.packing X h e).gate _ _

lemma mark_unpack :
    ∀ᶠ s in haze.f, ∃ ok : ∀ d, (h d).ok s, ∀ w i j,
      (C (e i)).tape X s (unroll _ s ((P.unpack X h e).rep s w) i) ((h (e i)).eqv s (ok _) j) =
        (P.plot X).see s w (e i) j := by
  filter_upwards [(P.packing X h e).mark (S := lot (P.label X)) (T := rack _)]
    with s ⟨ok,k⟩
  refine ⟨ok, fun w i j => ?_⟩
  rw [unpack,k]
  simp [packing]

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}

/-- Repeat per column, aggregated on the panel. -/
def strip (x : Drawer J → r.Clip (fun _ => X)) : r.Clip (P.label X).flat :=
  Epoch.belt P.belt _ (fun d => P.axis.spin X (x d))

lemma strip_eq (x : Drawer J → r.Clip (fun _ => X)) (s) :
    P.strip X x s = ⨆ d, ⨆ i, (x d s).pull (fun w => (P.plot X).see s w d i) := by
  rw [strip,belt_eq]
  simp_rw [Wheel.pull_spin,see_plot]
  apply iSup_congr
  intro d
  symm
  exact iSup_prod

open Cuts in
lemma unpack_reel (x : Drawer J → r.Clip (fun _ => X)) :
    ∀ᶠ s in haze.f,
      (bundle _ (fun i => (C (e i)).reel X (x (e i))) s).pull ((P.unpack X h e).rep s) =
        P.strip X x s := by
  filter_upwards [P.mark_unpack X h e] with s ⟨ok,t⟩
  simp only [bundle, Epoch.pull, family, crowd, State.pull_iSup, ← State.pull_comp,
    Spool.pull_reel, Function.comp_def,strip_eq]
  rw [← e.iSup_comp]
  apply iSup_congr
  intro i
  rw [← ((h (e i)).eqv s (ok _)).iSup_comp]
  simp_rw [t]
  rfl

variable {A : Ac.{0}} [Tensor A] [Rows A]
variable {R : LabelCat A Floor} [R.Law]
variable {w : Stand R r} {k : w.film.price.Recovery}

/-- Unpacking a panel reading into columns. -/
theorem unpack_point (scan : w.Scans k) (x : Drawer J → r.Clip (fun _ => X))
    (ht : ∀ d, r.Tame (fun _ => 1) (x d)) :
    k.S.act (R.sensorMap (P.unpack X h e)) (w.mark k (lot (P.label X)) (P.strip X x)) =
      spoolUp k.S _ (fun i => (C (e i)).emit X w k (x (e i))) := by
  refine Eq.trans ?_ (bundle_mark scan _ (fun i => (C (e i)).reel X (x (e i)))
    (fun i => (C (e i)).tame_reel X (ht _)))
  exact scan.gate _ (Tame.belt P.belt _ (fun d => P.axis.tame X (ht d)))
    (bundle_tame _ _ (fun i => (C (e i)).tame_reel X (ht _)))
    (P.unpack_reel X h e x)

end Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
