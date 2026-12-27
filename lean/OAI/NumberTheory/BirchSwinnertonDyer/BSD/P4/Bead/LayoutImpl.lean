module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See

/-!
# Bead gauges are dress gauges

Use soundness at covers to get default addresses in some gauge, then
regauge to the actual chosen hub representative by looking through
the hub window. This implementation file supplies the dressing iso
and validity used in the thin `Layout` interface; importing `LayoutAccess`
allows recovering the exact hub formula for how the dress is seen.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open P2 Log _root_.CategoryTheory CategoryTheory

@[expose] public noncomputable section

variable {C : Context} (B : Bead C) (w : Wrd Unit) (τ : ℕ) (L : Leg)

theorem cell_good : (B.cell w τ L).Good C {(B.x : ℝ)} := by
  apply TCell.good (.singleton B.x.prop) (B.cell_fits ..)
  intro W i hc x hx
  have := hc.one
  have hb := W.b.bounded_finite
  obtain ⟨r,_,rfl⟩ := W.eq_bead_of_cover hb.light hc hx
  exact W.beadTray_soundG hb.light r _ _ _ (W.loose_bounded _ hb) L

namespace LayoutImpl

abbrev defaultDress := (B.cell w τ L).dress C {(B.x : ℝ)}

theorem seesDefault :
    ((tray C B.toSpec w τ).box (hubBase C L)).Sees B.x
      (defaultDress B w τ L) where
  blank := hub_blank ..
  valid := (B.cell_good w τ L).valid
  subset := (hub_range C B.x).ge
  addr := tray_addr C B.toSpec w τ rfl B.x

def dressIso : (B.cell w τ L).raw C {(B.x : ℝ)} ≅ B.word w τ L :=
  ((seesDefault B w τ L).cmp (hubRep C B.toSpec w τ L rfl)).symm

theorem over :
    (Gauge.ofIso _ (dressIso B w τ L)).Over (C.inBlock {(B.x : ℝ)}) := by
  have h := (seesDefault B w τ L).cmp_over (hubRep C B.toSpec w τ L rfl)
  rw [Context.inBlock, C.model.spread_singleton]
  exact ⟨Gauge.valid_ofIso ..,h.2,h.1⟩

theorem valid :
    (Dress.mk (B.cell w τ L) {(B.x : ℝ)} (Gauge.ofIso _ (dressIso B w τ L))).Valid :=
  ⟨B.cell_good w τ L, over ..⟩

end LayoutImpl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
