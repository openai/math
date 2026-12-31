module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ImageAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolPulse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ChartAdd

/-!
# Images on the tuning deck

Reflecting proof, ADS hcell. Bundle the cell image estimates on
the reels used in constructing the excursion in ordinary membranes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra WGeo Hart Pr

variable [Request] [Design] [Block] [Loom]

private theorem leading_fit {s : Seat} {M} (h : s.Head M true)
    {x : Vars} (hx : (s.venue M.r M.sat auxTop).Fit x) :
    (s.venue M.r M.sat auxTop).Fit (s.resolvent false x) :=
  (h.kernel (rest := false)
    ⟨h.good.top, by simp, by simp, by simp⟩).inv_pool ⟨hx, by simp⟩ |>.1

namespace Reel

theorem BandOK.blur {x i p q} (h : BandOK x i p q) {p'} (hp : p ≤ p') : x.Blur i p' where
  m j φ := ((h.m j).hol φ).mono (disc_anti hp)
  f j φ := ((h.f j).hol φ).mono (disc_anti hp)
  u j y φ := ((h.u j).hol φ y).comp (.pair .id (.const y))
    (fun _ ha => ⟨disc_anti hp ha, mem_disc_self⟩)

variable [Book] [Prime] [Through] [Limit] [Selection] [Hart.Theory]
variable {p : Reel} {α : K}

theorem Station.lit (h : p.Station α) : (p.front α).Lit p.meter where
  head := h.head
  ord := rfl
  blur i := (h.base.band i).blur le_rfl

variable [Image]

theorem Station.portrait (h : p.Station α) :
    (p.front α).Portrait p.meter (p.stem α) :=
  Image.portrait h.lit

theorem Station.imprint [Tide] (h : p.Station α) {t : Tune} {χ}
    (ht : t.Fits (p.front α).board) (hs : softTune t)
    (hr : (p.front α).Resounds p.meter t χ) :
    let s := p.front α
    s.Print p.meter (p.stem α)
      (s.whiff (p.drift α) (0, s.refrain p.meter t χ)) 0
      (s.resolvent false (s.strike t)) :=
  Image.inlay h.lit {
    price := .zero
    active := by simp
    fit := hr.fit.mono h.head.good.top.1
    b_fit := leading_fit h.head (hr.strike.mono h.head.good.top.1)
    ball := hr.ball
    bright := hr.bright
    leading := hr.leading
    blur := fun i hi => ((h.stage.probe t ht hs).band i hi).blur (by unfold mar; price [])
  }

theorem Station.dose [SolTheory] (h : p.Station α) (ha : (p.front α).Active 0) :
    let s := p.front α
    s.Print p.meter (p.stem α)
      (s.whiff (p.drift α) (1, s.activate p.meter)) 1
      (s.resolvent false (-s.jdose)) :=
  have hv := SolTheory.activation h.head rfl ha
  Image.inlay h.lit {
    price := .one
    active := fun _ => ha
    fit := hv.fit
    b_fit := leading_fit h.head (h.head.dose rfl ha).1.neg
    ball := hv.ball
    bright := hv.bright
    leading := hv.leading.mono (by linarith only [p.meter.H_pos])
    blur := fun i hi => ((h.stage.broad ha).band i hi).blur (by unfold mar; price [])
  }

open Tone

theorem Sweep.film [Deck] {p : K → Reel} (h : Sweep 3 p) (α : K) :
    Stem.Film (fun t => (p (mon (50*flare)*t)).stem α) := by
  let b (t : K) := mon (50*flare)*t
  have bz : b 0 = 0 := mul_zero _
  have d {t} (ht : t ∈ delta) : b t ∈ delta := patch_subset (mul_mem_patch ht)
  have path := Deck.path h α
  refine Image.film (s := fun t => (p (b t)).front α) (M := fun t => (p (b t)).meter)
    (fun _ ht => (Deck.station (h.reach _ (d ht)) α).lit) ?_ ?_ path.base path.drift ?_
  · intro t ht
    simp only [meter, sat, r, h.ell _ (d ht), h.ts _ (d ht), bz, and_self]
  · intro t ht
    rw [bz]
    exact ⟨path.marks _ (d ht), congrArg (α • ·) (path.wind _ (d ht))⟩
  · intro t ht
    rw [bz]
    apply (path.step _ (mul_mem_patch ht)).high
    price [((Deck.station (h.reach 0 zero_mem_delta) α).head.good.ord rfl).1]

end Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
