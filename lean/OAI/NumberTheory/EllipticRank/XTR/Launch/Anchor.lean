module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Bounce
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Silent
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Project

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

open Room

private theorem low_mark :
    -2 * G.res (bins G).a = (bins G).ht * (countR G - 1) := by
  rw [ht, countR, show (bins G).a = -depth from rfl,depth,cast_courses]
  rw [Scale.res_neg,Scale.res_div,Scale.res_mul,Scale.res_sub]
  · simp; ring
  all_goals trop

private theorem page (x : V.Flag) (A : V.Sub) :
    |(bins G).ht *
      (ravg (fun i => Scale.sum (fun j =>
        (((bins G).part i x j).lo ⊓ A).dim +
        (((bins G).part i x j).hi ⊓ A).dim))
        - countR G * A.dim) -
      2 * A.flag.pair ((bins G).trim x)| ≤
      2 * ((bins G).err * A.dim) := by
  rw [Sub.pair_flag]
  have h := (bins G).incidence x A
  have e :
      ravg (fun i => Scale.sum (fun j =>
        (((bins G).part i x j).lo ⊓ A).dim +
        (((bins G).part i x j).hi ⊓ A).dim)) -
      2*ravg (fun i => Scale.sum (fun j => (((bins G).part i x j).lo ⊓ A).dim)) =
      A.dim := by
    focus_sum; intro i
    have k := ((bins G).slices i x).sum_drop (fun b => (b ⊓ A).dim)
    simp only [top_inf_eq,bot_inf_eq,Sub.dim_bot,sub_zero] at k
    rw [← k]; focus_sum; intro; unfold Bins.part; ring
  apply abs_le.mpr
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor <;> linarith only [congrArg (fun a => a * A.dim) (low_mark (G:=G)),
    congrArg (fun a => (bins G).ht * a) e, h₁,h₂]

variable (A : V.Sub)
local notation "FC" => fixedCut (Ω:=T) pos A
local notation "FD" => fixedCut (Ω:=Samples T) pos A

/-- Expected normalized sum of endpoint intersections with fixed cut. -/
def mix := (z.tray.lo ⊓ FD).dim + (z.tray.hi ⊓ FD).dim

/-- Estimate via shifted quadrature; endpoint effects cancel. -/
theorem mix_error :
    |(bins G).ht * (countR G * z.mix A - countR G * (FC).dim) -
      2*(FC).bit.pair z.trim| ≤ 2*((bins G).err * (FC).dim) := by
  have h : z.mix A = (room (Samples T) pos).stat (At (fun t i j _ =>
        ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)) (by unfold At; legal) := by
    unfold mix; pilot (room (Samples T) pos); intro; rfl
  rw [h,stat,pay_room pos (fun t i j _ =>
        ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)]
  pilot (room T pos); intro t
  simp only [ravg_const]
  exact page (z.X full t) A

theorem trim_pair_le : (FC).bit.pair z.trim ≤ₐ[ruby G] 0 := by
  have e : (FC).bit.energy = (FC).dim := by
    pilot (room T pos); intro; rw [Sub.pair_flag,Sub.moment_flag,inf_idem]
  have h := z.silent (FC).bit (fun _ => Ray.ext (funext (fun _ => rfl)))
    (by trop only [e,(FC).unit])
  trop only [h,z.trim_near.pair_r (show (FC).bit.Mild (ruby G) by trop only [e,(FC).unit])]

theorem trim_pair_ge (h : A = ⊤) : 0 ≤ₐ[ruby G] (FC).bit.pair z.trim := by
  let Z := Lab.const (room T pos) (-1) (by trop)
  have w : Z.energy = 1 := by
    unfold Z; pilot (room T pos); intro t; stage (z.trim t) (z.trim t); norm_num
  have n : Z.pair z.trim + (FC).bit.pair z.trim = 0 := by
    unfold Z; pilot (room T pos); intro t; rw [Sub.pair_flag,h,Flag.moment_top]
    stage ((bins G).trim (z.X full t)) ((bins G).trim (z.X full t)); intros; ring
  trop only [z.silent Z (fun _ => Ray.ext (funext (fun _ => rfl))) (by trop only [w]),
    z.trim_near.pair_r (show Z.Mild (ruby G) by trop only [w]),n]

theorem high_mix :
    z.mix A ≤ (FD).dim + (pearl G)⁻¹ * z.tray.share := by
  have e : (FD).dim = (FC).dim := by
    simp only [Cut.dim,mean,fixed_val,ravg_const,room_mass]
  have h := z.mix_error A
  rw [← mul_sub] at h
  rw [e]
  xrtrop only [h,z.trim_pair_le A,(FC).unit,z.share]

theorem low_mix :
    1 - (pearl G)⁻¹ * z.tray.share ≤ z.tray.lo.dim + z.tray.hi.dim := by
  have e : z.mix ⊤ = z.tray.lo.dim + z.tray.hi.dim := by
    unfold mix; pilot (room (Samples T) pos); intro; rw [inf_top_eq,inf_top_eq]
  have d : (fixedCut (Ω:=T) pos ⊤).dim = 1 := by
    pilot (room T pos); intro; exact Sub.dim_top
  have h := z.mix_error ⊤
  rw [←mul_sub,d,e] at h
  xrtrop only [h,z.trim_pair_ge ⊤ rfl,z.share]

/-- Pad with same endpoints. -/
theorem packed : z.tray.Packed (peak G) := by
  refine ⟨z.tray.lo,z.tray.hi,_,?_,fun w => (z.piece w).le,
    ?_, ⟨z.low_mix,z.high_mix⟩⟩
  · rtrop
  · exact ⟨by rw [add_comm z.tray.hi.dim]; exact z.low_mix, fun A => by
      intro; rw [add_comm]; exact z.high_mix A⟩
