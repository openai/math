module
public import OAI.NumberTheory.EllipticRank.Bisq.Pile
public import OAI.NumberTheory.EllipticRank.Bisq.Splinter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}

/-- A firing precision between gS and topS. -/
structure Fire where
  g : Scale
  lo : gS ≤ g
  hi : g ≤ topS

namespace Fire

def high : Fire := ⟨topS,by trop,le_rfl⟩
def low : Fire := ⟨gS,le_rfl,by trop⟩

variable (f : Fire) (z : Archive)

abbrev chamber := z.rawDeck.volView f.g (by trop [f.hi])

abbrev shed : z.Z.Drop (f.chamber z) :=
  (f.chamber z).drop (h := topS) (by trop [f.hi])

theorem shed_high (x : z.Z.Pt) : high.shed z x = x := by
  obtain ⟨X,h⟩ := x.lift_raw
  exact ((high.chamber z).drop_rep (h := topS) _ h h.fits).uniq h

theorem shed_flash (u) :
    f.shed z (z.Z.flashFlag u) = (f.chamber z).flashFlag u :=
  (f.chamber z).drop_project (h := topS) _ (Sub.flag_fits ..)

end Fire

open Shim

@[internal] def logs := Qbits 980 + Qbits 2000000 + 1

theorem double : width logs = short + short := by
  unfold logs short steps QN width
  standardize
  push_cast
  rw [pow_succ, pow_add,mul_two]

theorem double_cast : (width logs : ℝˢ) = short + (short : ℝˢ) := by
  rw [double]; standardize; push_cast; rfl

variable {f : Fire} {p : (f.chamber z).Pt → Prop}

theorem Dust.hot (x : Dust z) (K : Arena.Kiln p)
    (bake : ∀ t, p (f.shed z (z.Z.flashFlag (x.val.cut t))))
    (b : x.Box short) : p (f.shed z x.valPt) := by
  have t : ((-short : ℤˢ):ℝˢ) = -(short:ℝˢ) := by standardize; push_cast; rfl
  have w : x.val.Within ((-short : ℤˢ):ℝˢ)
      (((-short:ℤˢ):ℝˢ) + width logs) := by
    rw [show (((-short:ℤˢ):ℝˢ) + width logs) = short by rw [t,double_cast]; ring]
    exact b.within
  have u := steps_eq 980
  change (short:ℝˢ) = _ at u
  refine Arena.Obj.Splinter.kiln K (fun r => by rw [← f.shed_flash z]; exact bake r) b.integral ?_ ?_ ?_
    (δ := δ) (by trop) ?_ ?_ w
    ((f.chamber z).drop_rep _ x.projects ⟨_,by trop [f.lo],x.toRaw_box 980 b⟩)
  · rw [logs,hnatCast_add,hnatCast_add,hnatCast_one]
    trop [f.lo]
  · rw [t]; trop
  · rw [double_cast]; trop
  · rw [t]; trop [f.lo]
  · rw [double_cast]; trop [f.lo]

namespace Pile

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (x y : Pile z)

theorem heat (K : Arena.Kiln p)
    (raw : z.RawBaking (fun u => p (f.shed z u)))
    (pure : ∀ i t, z.PureCut ((x.grain i).val.cut t))
    (b : ∀ i, (x.grain i).Box short)
    (actor : ∀ i j, isnd i = isnd j → x.grain i = x.grain j) :
    p (f.shed z x.plant) := by
  refine x.paved.hot K (fun t => ?_) (x.box b)
  rw [cut]
  exact raw _ (x.rows t) (fun i => pure i t)
    (fun i j e => by rw [actor i j e])
