module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Cloud
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ScanAPI

/-!
# Observing normalized room prices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}

namespace Conservatory

variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A A' : Row L.cat}

namespace Cloud

variable (x : c.Cloud p L A)

def bill (f : Mor A.obj A'.obj) (y : c.Cloud p L A') (J : ℝ)
    (s) (u : c.space p s) : EReal :=
  normalized (scale s) (Film.charge A J s)
    ((c.counter s u).p (scale s * J)
      ((x.patch s u).connect ((screen p L s).map A A' f) (y.patch s u)))

def val (f : Mor A.obj A'.obj) (y : c.Cloud p L A') (J : ℝ)
    (i : c.Sky p) : EReal :=
  (x.chart i).strip.val f (y.chart i).strip J

theorem obs (f : Mor A.obj A'.obj) (y : c.Cloud p L A') (J : ℝ) :
    haze.ObsLim (x.bill f y J) (x.val f y J) := by
  apply c.obs_rep
  intro i
  unfold val Film.Strip.val
  refine (nlim.tendsto ..).congr' ?_
  filter_upwards [x.covers i,y.covers i] with s xs ys
  rw [bill,xs,ys]
  rfl

abbrev Q (y : c.Cloud p L A) (J : ℝ) (i : c.Sky p) :=
  ((c.harp i).film L).price.Q (x.chart i) (y.chart i) J

end Cloud


variable [HaveSys] [Finite D]

variable (c p L) in
structure Roof where
  k (i : c.Sky p) : ((c.harp i).film L).price.Recovery
  res (i : c.Sky p) : ((c.harp i).film L).Results
  scans (i : c.Sky p) : ((c.harp i).stand L).Scans (k i)
  voice (i : c.Sky p) : (c.harp i).Voice L (k i)

namespace Roof

variable (r : c.Roof p L) (x y : c.Cloud p L A) {J : ℝ}
include r

theorem within (hJ : 0 < J) (i : c.Sky p) :
    x.val (aid _) y J i ∈ Set.Ioo ⊥ ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr ?_,(r.res i).finite rfl (x.chart i) _ (y.chart i) hJ⟩
  intro e
  have h : 0 < (expAt J (x.val (aid _) y J i)).toReal / A.dim :=
    (Real.exp_pos _).trans_le ((r.k i).lower (x.chart i) (y.chart i) hJ)
  rw [e,expAt.bot hJ,ENNReal.toReal_zero,zero_div] at h
  exact lt_irrefl _ h


theorem obs_identity (hJ : 0 < J) :
    haze.ObsLim (fun s u => (x.bill (aid _) y J s u).toReal)
      (fun i => (x.val (aid _) y J i).toReal) := by
  intro t
  have k := r.within x y hJ (haze.cls t)
  exact (EReal.tendsto_toReal k.2.ne k.1.ne').comp (x.obs (aid _) y J t)

theorem bill_identity (hJ : 0 < J) :
    ∀ᶠ s in haze.f, ∀ u, x.bill (aid _) y J s u ∈ Set.Ioo ⊥ ⊤ := by
  have : ∀ s, Nonempty (c.space p s) := fun s => (c.means p s).nonempty
  refine haze.eventually_forall.mpr (fun t => ?_)
  exact (x.obs (aid _) y J t).eventually (isOpen_Ioo.mem_nhds (r.within x y hJ _))

theorem obs_Q (hJ : 0 < J) :
    haze.ObsLim
      (fun s u => (expAt J (x.bill (aid _) y J s u)).toReal / A.dim)
      (x.Q y J) := by
  intro t
  have k := r.within x y hJ (haze.cls t)
  exact ((ENNReal.tendsto_toReal ((expAt.lt_top hJ).mpr k.2).ne).comp
    (expAt.tendsto hJ tendsto_const_nhds (x.obs (aid _) y J t))).div_const A.dim

end Roof
end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
