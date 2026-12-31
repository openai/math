module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Assemble

/-!
# Gauge algebra
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]
variable {X : World P S} {A : System X} {I J : ℕ → Type}

namespace Gauge

def nil (A : System X) : Gauge A := ⟨fun _ ↦ ⊥⟩

def meet (g h : Gauge A) : Gauge A := ⟨fun d ↦ g.val d ⊓ h.val d⟩

def join (g h : Gauge A) : Gauge A := ⟨fun d ↦ g.val d ⊔ h.val d⟩

variable [Lattice P] [PartialOrder S] [Turn S]

variable {g h : Gauge A}

theorem meet_rectRule (hg : g.RectRule) (hh : h.RectRule) : (meet g h).RectRule where
  le hd := inf_le_left.trans (hg.le hd)
  read hd he _ _ hc _ _ hz hw hr :=
    ⟨hg.read hd he hc hz.1 hw hr, hh.read hd he hc hz.2 hw hr⟩

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] (ok : A.OK)
include ok

theorem nil_rectRule : (nil A).RectRule where
  le _ := bot_le
  read hd he _ _ hc _ _ hz hw hr := by
    obtain ⟨f, hf⟩ := ok.assemble hd.1.high he.1.high hc
    cases hz
    have eq := ((hf 0 ⟨_, hw⟩).mp hr).symm.trans (map_zero f)
    exact show _ = 0 from congrArg Subtype.val eq

theorem join_rectRule (hg : g.RectRule) (hh : h.RectRule) : (join g h).RectRule where
  le hd := sup_le (hg.le hd) (hh.le hd)
  read hd he _ _ hc _ _ hz hw hr := by
    obtain ⟨f, hf⟩ := ok.assemble hd.1.high he.1.high hc
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    let zx : A.w _ := ⟨x, hg.le hd hx⟩
    let zy : A.w _ := ⟨y, hh.le hd hy⟩
    refine Submodule.mem_sup.mpr ⟨_, hg.read hd he hc hx (f zx).2 ((hf zx _).mpr rfl),
      _, hh.read hd he hc hy (f zy).2 ((hf zy _).mpr rfl), ?_⟩
    exact congrArg Subtype.val ((map_add f zx zy).symm.trans
      ((hf _ ⟨_, hw⟩).mp hr))

variable [Theory] {d : Plan P S I}

theorem sound (hg : g.RectRule) : g.Sound :=
  (Theory.results X).sound ok hg

theorem lift_le (hg : g.RectRule) (hd : X.s.Good d) :
    g.lift.val d ≤ A.w d := (sound ok hg).rule.le hd

theorem lift_mono (hg : g.RectRule) (hh : h.RectRule)
    (hle : ∀ {I} {d}, X.s.rectDomain I d → g.val d ≤ h.val d)
    (hd : X.s.Good d) : g.lift.val d ≤ h.lift.val d := by
  obtain ⟨c, hc⟩ := (Theory.results X).chart ok hd
  intro z hz
  apply (hc h hh ⟨z, lift_le ok hg hd hz⟩).mpr
  exact hle ⟨c.good, c.rect⟩ ((hc g hg ⟨z, _⟩).mp hz)

theorem nil_lift (hd : X.s.Good d) : (nil A).lift.val d = ⊥ := by
  obtain ⟨c, hc⟩ := (Theory.results X).chart ok hd
  apply bot_unique
  intro z hz
  let z' : A.w d := ⟨z, lift_le ok (nil_rectRule ok) hd hz⟩
  have hz' : z' = 0 := c.iso.map_eq_zero_iff.mp <|
    Subtype.ext ((hc _ (nil_rectRule ok) z').mp hz)
  exact congrArg Subtype.val hz'

theorem lift_w (hg : g.RectRule) (hw : ∀ {I} {d}, X.s.rectDomain I d → g.val d = A.w d)
    (hd : X.s.Good d) : g.lift.val d = A.w d := by
  obtain ⟨c, hc⟩ := (Theory.results X).chart ok hd
  refine le_antisymm (lift_le ok hg hd) fun z hz ↦ (hc g hg ⟨z, hz⟩).mpr ?_
  rw [hw ⟨c.good, c.rect⟩]
  exact Subtype.property _

theorem meet_lift (hg : g.RectRule) (hh : h.RectRule) (hd : X.s.Good d) :
    (meet g h).lift.val d = g.lift.val d ⊓ h.lift.val d := by
  have hm := meet_rectRule hg hh
  refine le_antisymm (le_inf (lift_mono ok hm hg (fun _ ↦ inf_le_left) hd)
    (lift_mono ok hm hh (fun _ ↦ inf_le_right) hd)) ?_
  obtain ⟨c, hc⟩ := (Theory.results X).chart ok hd
  rintro z ⟨hz, hz'⟩
  exact (hc _ hm ⟨z, lift_le ok hg hd hz⟩).mpr
    ⟨(hc g hg ⟨z, _⟩).mp hz, (hc h hh ⟨z, _⟩).mp hz'⟩

theorem join_lift (hg : g.RectRule) (hh : h.RectRule) (hd : X.s.Good d) :
    (join g h).lift.val d = g.lift.val d ⊔ h.lift.val d := by
  have hj := join_rectRule ok hg hh
  refine le_antisymm ?_ (sup_le (lift_mono ok hg hj (fun _ ↦ le_sup_left) hd)
    (lift_mono ok hh hj (fun _ ↦ le_sup_right) hd))
  obtain ⟨c, hc⟩ := (Theory.results X).chart ok hd
  intro z hz
  let z' : A.w d := ⟨z, lift_le ok hj hd hz⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ((hc _ hj z').mp hz)
  obtain ⟨v, hv⟩ := c.iso.surjective ⟨x, hg.le ⟨c.good, c.rect⟩ hx⟩
  obtain ⟨w, hw⟩ := c.iso.surjective ⟨y, hh.le ⟨c.good, c.rect⟩ hy⟩
  refine Submodule.mem_sup.mpr ⟨_, (hc _ hg v).mpr (hv.symm ▸ hx),
    _, (hc _ hh w).mpr (hw.symm ▸ hy), ?_⟩
  have : v + w = z' := c.iso.injective <| by
    rw [map_add, hv, hw]; exact Subtype.ext hxy
  exact congrArg Subtype.val this

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
