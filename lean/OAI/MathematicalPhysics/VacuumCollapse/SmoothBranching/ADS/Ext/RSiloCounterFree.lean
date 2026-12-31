module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterSoil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLobby
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveReindex

/-!
# Geometry licenses under freeing the guards

We provide a few elementary tools for managing the soil of a pen
(ADS `breact`), in particular for using the same palette geometry for
moves either with or without guards. See `B.Stave.Law` on freeing
guards, and `R.Silo.Crown.Terrain`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Stave ZoomCalc

variable [Zoom] {β ρ : Type}
  {A B : Ground β ρ → Prop} {t : Toll} {f : β → (ρ → K) → Ruling}

/-! ## Freeing guards on palettes -/

namespace DSL

def Ruling.free (r : Ruling) : Ruling :=
  { r with warp := r.warp.free }

theorem Ruling.Replace.free {r s : Ruling} (h : r.Replace s) :
    r.free.Replace s.free where
  plus := rfl
  minus := rfl
  __ := h

namespace Palette

variable {p q : Palette β ρ}

def free (p : Palette β ρ) : Palette β ρ :=
  { p with rule b v := (p.rule b v).free }

theorem Replace.free (h : p.Replace q) : p.free.Replace q.free where
  band := h.band
  rule b v := (h.rule b v).free

theorem Quality.free {w η cost} (h : p.Quality w η cost) :
    p.free.Quality w η cost where
  warp b := (h.warp b).free
  __ := h

private theorem no_guard (n : ℕ) : flare n 1 = 1 := by
  have h : (1:K) ≤ 2^n := one_le_pow₀ (by norm_num)
  rw [flare, K.smoothTransition.one_of_one_le]
  · simp
  · rw [pow_succ]
    linarith

theorem Installed.free {w} (h : p.Installed w A) (ha : A 1) :
    p.free.Installed w A where
  limit side n _ := ⟨1, ha, fun _ _ _ _ => by cases side <;> exact no_guard n⟩
  __ := h

end Palette
end DSL

theorem Toll.Token.free (h : t.Token f) : t.Token (fun b v => (f b v).free) := by
  obtain ⟨g, hr, hq⟩ := h
  exact ⟨_, hr.free, hq.free⟩

namespace Counter

namespace Soil

def free (s : Soil β ρ) : Soil β ρ :=
  { s with stave b := (s.stave b).free }

theorem Aura.free {s : Soil β ρ} (h : s.Aura t) : s.free.Aura t :=
  fun e => (h e).free

end Soil

/-! ## Anchor licenses -/

variable [Request] [Design]

namespace Anchor

theorem mono (h : Anchor t A f) (hab : ∀ x, A x → B x) : Anchor t B f :=
  ⟨h.quality, h.installed.mono hab⟩

theorem free (h : Anchor t A f) (ha : A 1) : Anchor t A (fun b v => (f b v).free) :=
  ⟨h.quality.free, h.installed.free ha⟩

variable {p : Palette β ρ}

/-- Applying an anchor license at an actual bandwidth. -/
theorem quality' (h : Anchor t A p.rule) (hp : 0 ≤ p.band) :
    p.Quality t.charge t.charge t.fee where
  band := hp
  __ := h.quality

theorem installed' (h : Anchor t A p.rule) :
    p.Installed t.wide A where
  __ := h.installed

end Anchor

variable [Forecast] {z : Year} {p : Leaflet K} {a : Year.Cell}

namespace Soil

variable {s : Soil β ρ}

theorem Firm.mono (h : s.Firm t z p a A) (hab : ∀ x, A x → B x) :
    s.Firm t z p a B where
  stocked := h.stocked.mono hab
  installed e := (h.installed e).mono hab
  __ := h

theorem Firm.free (h : s.Firm t z p a A) (ha : A 1) :
    s.free.Firm t z p a A where
  valid := h.valid
  stave b := (h.stave b).free
  mast b := (h.mast b).free
  stocked := h.stocked.free
  installed e := (h.installed e).free ha

theorem Firm.anchor (h : s.Firm t z p a A) (w : ℝ) (e : Bool) :
    Anchor t A (s.palette w e).rule where
  quality :=
    have hq : 0 ≤ t.charge := h.valid.η_nonneg.trans h.valid.η_le
    { band := le_rfl
      nonneg := hq
      fee := hq
      cost_nonneg := h.valid.cost_nonneg
      chart b := ((h.stave b).wing e).chart
      warp b := ((h.stave b).wing e).warp }
  installed := h.installed e

end Soil

/-! ## Generating valid gear -/

omit [Request] [Design] [Forecast] [Zoom] in
private theorem reduce_ratio {x y : ℝ} (hx : 0 < x) (h : 10^100 * x ≤ y) :
    10^6 * x < y :=
  (mul_lt_mul_of_pos_right (by norm_num : (10^6:ℝ) < 10^100) hx).trans_le h

theorem Meter.OK.gear {q : Meter} (h : q.OK) (hz : q.m.Here z)
    {port : K} {tiled : Bool}
    (hp : 0 < port) (hu : port ≤ 1/10) (hl : Low q.t.fee port) :
    (q.t.gear z p a port tiled).Valid where
  η_nonneg := h.toll.η_pos.le
  cost_nonneg := h.toll.fee_nonneg
  offset_nonneg := h.toll.fee_nonneg
  cap_nonneg := h.toll.u_nonneg.trans h.toll.u_le_cap
  η_le := h.toll.η_le
  cost_le := h.toll.fee_max.trans h.toll.η_le
  offset_le := h.toll.fee_max.trans h.toll.η_le
  cap_le := h.toll.cap
  lt_pitch := reduce_ratio h.toll.charge_pos (h.shelf_min hz _ _)
  lt_stitch := reduce_ratio ((z.key a).pos _) ((z.key a).gap _ _ (by decide) (by decide))
  port_pos := hp
  port_le := hu
  port_low := hl

end Counter

/-! ## Crown terrain -/

namespace Crown.Terrain

open Counter

variable [Request] [Design] [Forecast]
  {p : Plan} {e : Terrain p β ρ} {m : Mileage}

theorem Firm.anchor (h : e.Firm m t A) (c : p.tune.Color) :
    Anchor t A (e.palette t c).rule := by
  cases c using p.colorCases with
  | pen i b => rw [palette_pen]; exact (h.soil i).anchor ..
  | guest j => rw [palette_guest]; exact h.guest j

theorem Firm.relax (h : e.Firm m t A) (ha : A 1) (r : Bool) :
    (e.relax r).Firm m t A := by
  cases r
  · exact h
  exact {
    leaflet := h.leaflet
    soil i := (h.soil i).free ha
    guest := h.guest
    against i c hc := by
      have hg := h.against i c hc
      cases c using p.colorCases with
      | pen j b =>
        rw [palette_pen] at hg ⊢
        exact Stave.Against.free hg
      | guest j =>
        rw [palette_guest] at hg ⊢
        exact Stave.Against.free hg }

theorem Aura.relax (h : e.Aura t) (r : Bool) : (e.relax r).Aura t := by
  cases r
  · exact h
  exact {
    soil i := (h.soil i).free
    guest := h.guest }

end Crown.Terrain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
