module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Shuffle
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge.Extend

/-!
# Charts for supported batches
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {X : World P S} {A : System X}

variable {g : Mesh I P} {x : ℕ} {d : Plan P S I} {c : Plan P S (Expand g)}
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

namespace System.OK

variable (ok : A.OK)
include ok

/-- Row integers pass through a screen by repeating them on the cells. -/
theorem beam_integers (h : A.Screen x d c)
    {z z' : A.ambient I} {w w' : A.ambient (Expand g)}
    (hw : w ∈ A.w c) (hw' : w' ∈ A.w c)
    (b : A.Beam x z w) (b' : A.Beam x z' w') (r : RowsOf I ℤ)
    (hz : ∀ᶠ ω in X.T.env, ∀ i, X.T.rep z' ω i = r _ i • X.T.rep z ω i) :
    ∀ᶠ ω in X.T.env, ∀ j, X.T.rep w' ω j = r _ j.i • X.T.rep w ω j := by
  filter_upwards [mem_w.mp hw,mem_w.mp hw',b,b',hz,X.pull h.view.thin]
    with ω hw hw' b b' hz thin j
  refine sub_eq_zero.mp ((ok.stage _).thin_detect (thin j)
    (Submodule.sub_mem _ (hw' j) (zsmul_mem (hw j) _)) ?_)
  have hm := Submodule.sub_mem _ (b' j)
    (zsmul_mem (b j) (r (X.T.idx ω) j.i))
  rwa [hz, smul_sub, sub_sub_sub_cancel_right] at hm

def Charted (A : System X) (d : Plan P S I) : Prop :=
  ∃ c : Chart A d, ∀ (g : Gauge A), g.RectRule → ∀ z : A.w d,
    z.1 ∈ g.lift.val d ↔ (c.iso z).1 ∈ g.val c.e

theorem chart_step {y : ℕ} (h : A.Screen x d c) (hd : X.s.Good d)
    (hp : X.s.Exact x d g) (hl : Space.Local x y d c) (hc : Charted A c) :
    Charted A d := by
  obtain ⟨e,b⟩ := ok.iso_beam h hp
  obtain ⟨C,hc⟩ := hc
  have good := h.view.good ok.space hd hp.cheap hl
  refine ⟨⟨C.J,C.e,C.good,C.rect,C.total.trans (ok.space.slices_total hd h.view.slices hp),
    fun n j ↦ (C.idx n j).i, e.trans C.iso, ?_⟩, ?_⟩
  · intro r z z' hz
    exact C.integers (onSpots g r) (e z) (e z')
      (ok.beam_integers h (e z).2 (e z').2 (b z) (b z') r hz)
  · intro u hu z
    exact (Gauge.ClosedOn.beam ((Gauge.lift_closed ok hu).1.reads x y) hd good
      h.view hl hp z.2 (e z).2 (b z)).trans (hc u hu _)

public theorem chart (hd : X.s.Good d) :
    ∃ c : Chart A d, ∀ (g : Gauge A), g.RectRule → ∀ z : A.w d,
      z.1 ∈ g.lift.val d ↔ (c.iso z).1 ∈ g.val c.e := by
  obtain ⟨a,ha⟩ := hd.eventually_zone.exists
  refine zone_induction (fun B ↦ ∀ {I} {d : Plan P S I}, X.s.zone B I d → Charted A d)
    ?_ ?_ a ha
  · rw [Space.zone_empty]
    intro I d hd
    refine ⟨⟨I,d,hd.1,hd.2,EventuallyEq.rfl, fun _ ↦ id, LinearEquiv.refl _ _,
      fun _ _ _ h ↦ h⟩, fun u hu z ↦ ?_⟩
    change z.1 ∈ u.lift.val d ↔ z.1 ∈ u.val d
    rw [(Gauge.lift_closed ok hu).2 hd.1 hd.2]
  · intro x y B B' h ih I d hd
    obtain ⟨_,s⟩ := (ok.cv h.ne hd.1).exists
    exact ok.chart_step s hd.1 (s.view.cv_exact ok.space) Space.spin_local
      (ih (s.view.cv_zone ok.space h hd))

end System.OK

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
