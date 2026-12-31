module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveDusk

/-!
# The invariant on packets supported in the work chamber

These packets are in Cartesian coordinates with axial, ghost and
control parameters. They obey packet spectrum and envelope widths
through the station box, plus the dormant condition on physical
E letters near outlets. No ledger needed for individual increments:
the work-support condition itself suffices to re-enter them into
the tapes.

We separate spacetime synchrony (applicable to a matrix-valued
field), and leave out isotropic width and price requirements,
which vary by usage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]
namespace Wave
open Pict

abbrev TLine := Line (Fin 2)

def component (F : TLine) (i j : Fin 4) : Sweep.Score :=
  fun z => F z.1 z.2 i j

variable (f : Gateway)

/-- Packet laws allowing arbitrary E behavior and no Cartesian support restriction. -/
structure Weft (n : ℕ) (U : Sweep.Score) : Prop where
  lifts : Lifts U
  sings (t) : f.road.Sings n (Sweep.slice U t)
  ctrl (t θ a X) : Hol (fun r => U (pack r θ a, X)) (disc 0 t)
  theta (t θ a X) : Hol (fun r => U (pack t r a, X)) (disc 0 θ)

structure Patch (n : ℕ) (U : Sweep.Score) : Prop extends Weft f n U where
  dorm (t) : f.road.Extra (fun ℓ _ x => f.road.Dorm ℓ (x 2)) (Sweep.slice U t)
  fresh (k) : Function.support (fun X => U (k, X)) ⊆ f.c.emit.work

structure Packet (n : ℕ) (F : TLine) : Prop where
  symm : Symm F
  sync : Sync f.c.emit F
  patch (i j) : Patch f n (component F i j)

def cov (F : TLine) (t : K) (z : Cyl) : KM :=
  Pouch.pull f.c.b (F (pack t z.1 (Spool.sky z))) (mid z.2.2)

def den (F : TLine) (t : K) (z : Cyl) : KM :=
  Pouch.pullDen f.c.b (F (pack t z.1 (Spool.sky z))) (mid z.2.2)

variable {f}

theorem Packet.fresh {n} {F} (h : Packet f n F) : Fresh f.c.emit F := by
  intro k X hx
  by_contra ho
  apply hx
  apply Matrix.ext; intro i j
  by_contra e
  exact ho ((h.patch i j).fresh k e)

end Wave

/-! ## Linear operations -/

omit [Request] [Design] [Forecast] in
private theorem sep {x y : KC} (h : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 :=
  (em (x ≠ 0)).imp_right fun e e' => h (by rw [not_not.mp e, e', zero_add])

namespace Road
variable (r : Road) (f g : Song) (k : K × K) (c : KC)

theorem mode_zero : r.mode 0 k = 0 := funext fun _ => fourierCoeffZ_zero _

theorem mode_add : r.mode (f + g) k = r.mode f k + r.mode g k :=
  funext fun _ => fourierCoeffZ_add ..

theorem mode_smul : r.mode (c • f) k = c • r.mode f k :=
  funext fun _ => fourierCoeffZ_smul ..

variable (ℓ : r.r.Label) (θ : K)

theorem env_zero : r.env 0 ℓ θ = 0 := by
  funext _; rw [env, proj, mode_zero, Pi.zero_apply, mul_zero]; rfl

theorem env_add : r.env (f + g) ℓ θ = r.env f ℓ θ + r.env g ℓ θ := by
  funext _; rw [env, proj, mode_add, Pi.add_apply, mul_add]; rfl

theorem env_smul : r.env (c • f) ℓ θ = c • r.env f ℓ θ := by
  funext _; rw [env, proj, mode_smul, Pi.smul_apply, mul_smul_comm]; rfl

variable {r f g} {n : ℕ}

theorem Sings.zero : r.Sings n 0 where
  period _ _ _ _ _ := rfl
  spectrum _ _ h := by rw [mode_zero] at h; exact (h rfl).elim
  hol _ _ _ _ := by rw [env_zero]; exact .const _
  deck _ _ _ _ _ := by rw [env_zero]; rfl

theorem Sings.add (hf : r.Sings n f) (hg : r.Sings n g) : r.Sings n (f + g) where
  period a b d e h := congrArg₂ (· + ·) (hf.period a b d e h) (hg.period a b d e h)
  spectrum a b h := by
    rw [mode_add, Pi.add_apply] at h
    exact (sep h).elim (hf.spectrum a b) (hg.spectrum a b)
  hol a b d e := by rw [env_add]; exact (hf.hol a b d e).add (hg.hol a b d e)
  deck a b d e h := by rw [env_add]; exact congrArg₂ (· + ·) (hf.deck a b d e h) (hg.deck a b d e h)

theorem Sings.smul (hf : r.Sings n f) : r.Sings n (c • f) where
  period a b d e h := congrArg (c • ·) (hf.period a b d e h)
  spectrum a b h := by
    rw [mode_smul, Pi.smul_apply, smul_eq_mul] at h
    exact hf.spectrum a b (right_ne_zero_of_mul h)
  hol a b d e := by rw [env_smul]; exact (Hol.const c).mul (hf.hol a b d e)
  deck a b d e h := by rw [env_smul]; exact congrArg (c • ·) (hf.deck a b d e h)

theorem Sings.mono {m N} (hf : r.Sings m f) (hb : ∀ t x y, r.Braided N t x y)
    (hn : n ≤ N) (hm : m ≤ n) : r.Sings n f where
  period := hf.period
  spectrum a b h := by
    obtain ⟨l, hl, e⟩ := hf.spectrum a b h
    exact ⟨l, hl.mono (hb ..) hn hm, e⟩
  hol := hf.hol
  deck := hf.deck

variable {P : r.r.Label → KV 3 → KV 4 → Prop}

theorem Extra.zero : r.Extra P 0 := by
  intro _ _ _ _ _ _ h
  rw [proj, mode_zero] at h; exact (h rfl).elim

theorem Extra.add (hf : r.Extra P f) (hg : r.Extra P g) : r.Extra P (f + g) := by
  intro _ _ _ _ a b h
  rw [proj, mode_add, Pi.add_apply] at h
  exact (sep h).elim (hf a b) (hg a b)

theorem Extra.smul (hf : r.Extra P f) : r.Extra P (c • f) := by
  intro _ _ _ _ a b h
  rw [proj, mode_smul, Pi.smul_apply, smul_eq_mul] at h
  exact hf a b (right_ne_zero_of_mul h)

end Road

namespace Wave
open Pict Sweep

variable {f : Gateway} {m n : ℕ} {u v : Sweep.Score} (c : KC)

theorem Weft.zero : Weft f n 0 where
  lifts := .const _
  sings _ := .zero
  ctrl _ _ _ _ := .const _
  theta _ _ _ _ := .const _

theorem Weft.add (hu : Weft f n u) (hv : Weft f n v) : Weft f n (u + v) where
  lifts := hu.lifts.add hv.lifts
  sings t := (hu.sings t).add (hv.sings t)
  ctrl a b d e := (hu.ctrl a b d e).add (hv.ctrl a b d e)
  theta a b d e := (hu.theta a b d e).add (hv.theta a b d e)

theorem Weft.smul (hu : Weft f n u) : Weft f n (c • u) where
  lifts := (LiftsOn.const c).mul hu.lifts
  sings t := (hu.sings t).smul _
  ctrl a b d e := (Hol.const c).mul (hu.ctrl a b d e)
  theta a b d e := (Hol.const c).mul (hu.theta a b d e)

theorem Weft.mono (hu : Weft f m u) (hf : f.Won) (hn : n ≤ f.c.wall)
    (hm : m ≤ n) : Weft f n u where
  lifts := hu.lifts
  sings t := (hu.sings t).mono hf.braided hn hm
  ctrl := hu.ctrl
  theta := hu.theta

theorem Patch.zero : Patch f n 0 where
  toWeft := .zero
  dorm _ := .zero
  fresh _ _ h := (h rfl).elim

theorem Patch.add (hu : Patch f n u) (hv : Patch f n v) : Patch f n (u + v) where
  toWeft := hu.toWeft.add hv.toWeft
  dorm t := (hu.dorm t).add (hv.dorm t)
  fresh k x h := (sep (show u (k, x) + v (k, x) ≠ 0 from h)).elim
    (fun h => hu.fresh k h) (fun h => hv.fresh k h)

theorem Patch.smul (hu : Patch f n u) : Patch f n (c • u) where
  toWeft := hu.toWeft.smul c
  dorm t := (hu.dorm t).smul _
  fresh k x h := hu.fresh k (right_ne_zero_of_mul (show c * u (k, x) ≠ 0 from h))

theorem Patch.mono (hu : Patch f m u) (hf : f.Won) (hn : n ≤ f.c.wall)
    (hm : m ≤ n) : Patch f n u where
  toWeft := hu.toWeft.mono hf hn hm
  dorm := hu.dorm
  fresh := hu.fresh

namespace Packet

variable {F G : TLine}

theorem zero : Packet f n 0 where
  symm := .zero
  sync := .zero
  patch _ _ := .zero

theorem add (hF : Packet f n F) (hG : Packet f n G) : Packet f n (F + G) where
  symm := hF.symm.add hG.symm
  sync := hF.sync.add hG.sync
  patch i j := (hF.patch i j).add (hG.patch i j)

theorem sub (hF : Packet f n F) (hG : Packet f n G) : Packet f n (F - G) where
  symm := hF.symm.sub hG.symm
  sync := hF.sync.sub hG.sync
  patch i j := by
    change Patch _ _ (component F i j - component G i j)
    rw [sub_eq_add_neg, ← neg_one_smul KC (component G i j)]
    exact (hF.patch i j).add ((hG.patch i j).smul _)

theorem mono (hF : Packet f m F) (hf : f.Won) (hn : n ≤ f.c.wall)
    (hm : m ≤ n) : Packet f n F where
  symm := hF.symm
  sync := hF.sync
  patch i j := (hF.patch i j).mono hf hn hm

theorem sum {I : Type} {x : I → TLine} {s : Finset I} (h : ∀ i ∈ s, Packet f n (x i)) :
    Packet f n (∑ i ∈ s, x i) :=
  Finset.sum_induction x _ (fun _ _ => Packet.add) Packet.zero h

end Packet
end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
