module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Stock
public import OAI.NumberTheory.EllipticRank.XTR.Grade
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Rank
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Tray

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open Dither
open HX.Obj Tally

abbrev height := QN 509400000
abbrev courses := height-1
abbrev breadth := QN 509600000
abbrev tread := (Q 509200000)⁻¹
abbrev depth := courses * tread / 2
abbrev skips := QN 509050000

attribute [scoped trop_unfold] height breadth tread depth skips

abbrev Throw := HFin breadth
abbrev Level := HFin (courses+1)
abbrev Jog := HFin skips
abbrev Rain := Throw ×ᵢ Level ×ᵢ Jog
abbrev Samples (T : NSA.Obj.{0}) := T ×ᵢ Rain

theorem count : courses+1=height := by unfold courses; xtrop +cash

@[scoped trop_trigger hnatCast] theorem cast_courses :
    (courses:ℝˢ) = height - (1:ℝˢ) := by xtrop +cash [count]

scoped instance : Nonempty Level := by standardize; infer_instance
scoped instance : Nonempty Jog := by
  have : 0 < skips := by xtrop +cash
  standardize with this; exact Fin.pos_iff_nonempty.mp this
scoped instance : Nonempty Throw := by
  have : 0 < breadth := by xtrop +cash
  standardize with this; exact Fin.pos_iff_nonempty.mp this

variable (G : Scale) [Deep G]

scoped instance : G.Small Level := Scale.small_hFin (by xtrop +cash)
scoped instance : G.Small Jog := Scale.small_hFin (by trop)
scoped instance : G.Small Throw := Scale.small_hFin (by trop)

scoped instance : Testable Level := Fits.test (.of (by xtrop +cash))
scoped instance : Testable Jog := Fits.test (.of (by trop))
scoped instance : Testable Throw := Fits.test (.of (by trop))

abbrev bins : Bins G where
  n := courses
  k := breadth
  a := -depth
  h := tread
  mn := by trop
  mk' := by trop
  ma := by trop
  mh := by trop
  pos := by xtrop +cash
  nn := by trop

theorem right_edge : (bins G).b = depth := by simp only [Bins.b,depth]; ring
@[scoped trop_trigger Bins.ht] theorem ht : (bins G).ht = G.res tread := rfl
@[scoped trop_trigger Bins.err] theorem err :
    (bins G).err = G.res (tread / breadth) := rfl

@[scoped trop_unfold] abbrev countR := G.res height

variable {G} {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]

/-- Pay for all layers. -/
theorem pay_layers (f : Samples T → G.R) (l : Legal f := by legal) :
    countR G * ravg f =
      ravg (fun t => ravg (fun i : Throw => Scale.sum (fun j : Level =>
        ravg (fun k : Jog => f (ipair t (ipair i (ipair j k))))))) := by
  rw [ravg_prod l]
  focus_sum; intro t
  rw [ravg_prod (by legal)]
  focus_sum; intro i
  rw [ravg_prod (by legal),ravg,rexpect_unif (by legal)]
  rw [hcard_hFin,count]
  exact mul_div_cancel₀ _ (by rtrop)

abbrev At (f : T → Throw → Level → Jog → G.R) (w : Samples T) :=
  f (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w))) (isnd (isnd (isnd w)))

theorem pay_at (f : T → Throw → Level → Jog → G.R) (l : Legal f := by legal) :
    countR G * ravg (At f) =
      ravg (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j)))) := by
  rw [pay_layers (At f) (by unfold At; legal)]
  simp only [At,ifst_ipair,isnd_ipair]

namespace Stock

variable {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
    {pos : 0 < V.dim} (z : Stock T pos)

/-- Sector: layer j at shift i. -/
abbrev part (t : T) (i : Throw) (j : Level) : V.Sector :=
  (bins G).part i (z.X full t) j
@[legal] theorem legal_part : Legal z.part := by unfold part; legal

abbrev piece (w : Samples T) :=
  z.part (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w)))

@[legal] theorem legal_piece : Legal z.piece := by unfold piece; legal

theorem capacity : countR G * ravg (fun w => (z.piece w).obj.dim) = V.dim := by
  refine (pay_at (fun t i j _ => (z.part t i j).obj.dim)).trans ?_
  focus_sum; intro t; focus_sum; intro i
  simp only [ravg_const]
  exact Slices.dim ((bins G).slices i (z.X full t))

abbrev tray : Tray (room (Samples T) pos) where
  box := z.piece
  legal := by legal
  pos := by
    change 0 < ravg (fun w => (z.piece w).obj.dim)
    rtrop only [z.capacity,pos]

/-- Average sector length fraction is inverse layer count. -/
@[scoped trop_trigger Tray.share] theorem share :
    z.tray.share = (countR G)⁻¹ := by
  unfold Tray.share; rw [room_mass]
  change ravg (fun w => (z.piece w).obj.dim) / _ = _
  rw [div_eq_iff pos.ne',← z.capacity, inv_mul_cancel_left₀ (by rtrop)]

theorem pay_room (pos : 0 < V.dim) (f : T → Throw → Level → Jog → G.R)
    (l : Legal f := by legal) :
    countR G * (room (Samples T) pos).mean (At f) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j)))) (by have h : Legal f := l; legal) := by
  unfold stat mean; rw [room_mass,room_mass,←mul_div_assoc,pay_at f]

/-- Tray lab statistics: instead of uniform average over layers
normalized by expected layer mass, sum over layers normalized by ambient mass. -/
theorem pay_tray (f : T → Throw → Level → Jog → G.R) (l : Legal f := by legal) :
    z.tray.lab.mean (At f) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (fun j => ravg (f t i j)))) (by have h : Legal f := l; legal) := by
  have h := z.tray.rebase (At f)
  rw [z.share] at h
  refine Eq.trans ?_ (pay_room pos f)
  rw [← h,mul_inv_cancel_left₀ (by rtrop)]

theorem pay_tray_const (f : T → Throw → Level → G.R) (l : Legal f := by legal) :
    z.tray.lab.mean (At (fun t i j _ => f t i j)) =
      (room T pos).stat (fun t => ravg (fun i => Scale.sum (f t i))) (by have h : Legal f := l; legal) := by
  rw [pay_tray z (fun t i j _ => f t i j)]
  simp only [ravg_const]

end Stock
