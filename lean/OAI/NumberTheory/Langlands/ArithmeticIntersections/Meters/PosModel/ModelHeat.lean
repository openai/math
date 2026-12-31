module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
public import OAI.NumberTheory.Langlands.RayDefs
public import OAI.NumberTheory.Langlands.Digit.Direct
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-! # Heat rays of positive digit readings -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel

open Digit Jensen BLine Set
variable {p : Nat.Primes} {D : ALab finiteKit} [PPower p D]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C}
variable {M : PosModel p T} {w : ℝ} {g : Rack.Gens T (Tilt p (Cp p))}
local notation "Gr" => Tilt p (Cp p)

open _root_.Filter Topology

variable {E : ALab finiteKit} [PPower p E]
variable [ShellAPI]
local notation "L" => physical p D
local notation "R" => physical p E

variable {X X' : DShell p D} {Y Y' : DShell p E} {W : DShell p (D × E)} {s t : ℝ}

local instance : PPower p (D.prod E) := inferInstanceAs (PPower p (D × E))

lemma positive_std : Positive (L).std := ⟨isShellOn_std, fun _ _ => le_rfl⟩

lemma Positive.delta (hX : Positive X) (ht : 0 ≤ t) : Positive (Digit.delta t X) :=
  ⟨hX.1.delta _,fun _ hu => (shift_le (by positivity)).trans (hX.2 _ hu)⟩

lemma Positive.direct (hX : Positive X) (hY : Positive Y) : Positive (Digit.direct X Y) :=
  ⟨hX.1.direct hY.1,fun _ hu => (dprod_mono (hX.2 _ hu) (hY.2 _ hu)).trans_eq dprod_std⟩

lemma Positive.left (hW : Positive W) : Positive (Digit.left W) := by
  refine ⟨hW.1.left,fun u hu => ?_⟩
  have h := hW.2 u hu
  rw [← dprod_std] at h
  exact (Submodule.comap_mono h).trans_eq (dprod_left ..)

lemma Positive.right (hW : Positive W) : Positive (Digit.right W) := by
  refine ⟨hW.1.right,fun u hu => ?_⟩
  have h := hW.2 u hu
  rw [← dprod_std] at h
  exact (Submodule.map_mono h).trans_eq (dprod_right ..)

def track (M : PosModel p T) (D E : ALab finiteKit)
    (X : DShell p D) (Y : DShell p E) (t : ℝ) : T (M.row (D.prod E)) :=
  M.read (D.prod E) (Digit.direct X (delta t Y))

def pipe (M : PosModel p T) (D E : ALab finiteKit) : Tits (T (M.row (D.prod E))) :=
  titsEnd (M.track D E (physical p D).std (physical p E).std)

namespace Valid
variable (hM : M.Valid w)
include hM

lemma dist_track_sq (hX : Positive X) (hY : Positive Y) (hX' : Positive X') (hY' : Positive Y')
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (M.track D E X Y s) (M.track D E X' Y' t)^2 = w * ((L).dSq X X' +
      ((R).dSq Y Y' + 2 * (s-t) * ((R).cost Y - (R).cost Y') + (s-t)^2 * (R).mass)) := by
  have hy := hY.delta hs
  have hy' := hY'.delta ht
  unfold track
  rw [hM.dist_sq _ (hX.direct hy) (hX'.direct hy'), ← (R).dSq_delta_delta hY.1 hY'.1]
  exact congrArg _ (dSq_direct hX.1 hy.1 hX'.1 hy'.1)

lemma dist_track_self (hX : Positive X) (hY : Positive Y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (M.track D E X Y s) (M.track D E X Y t) = |s-t| * √(w * (R).mass) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [hM.dist_track_sq hX hY hX hY hs ht, (L).dSq_self hX.1,(R).dSq_self hY.1,
    mul_pow,sq_abs,Real.sq_sqrt (mul_nonneg hM.nonneg (R).mass_nonneg)]
  ring

lemma track_ray (hX : Positive X) (hY : Positive Y) : IsGeoRay (M.track D E X Y) :=
  .of_dist _ (fun _ _ => hM.dist_track_self hX hY)

lemma pipe_speed : dist (M.pipe D E) 0 ^ 2 = w * (R).mass := by
  unfold pipe
  rw [(hM.track_ray positive_std positive_std).speed,
    hM.dist_track_self positive_std positive_std zero_le_one le_rfl]
  simpa using Real.sq_sqrt (mul_nonneg hM.nonneg (R).mass_nonneg)

lemma track_std_zero : M.track D E (L).std (R).std 0 = 0 := by
  change M.read (D.prod E) (Digit.direct _ ((R).delta 0 _)) = 0
  rw [(R).delta_zero]
  exact (congrArg (M.read (D.prod E)) direct_std).trans (hM.zero _)

lemma pipe_origin (ht : 0 ≤ t) :
    (M.pipe D E).ray 0 t = M.track D E (L).std (R).std t := by
  rw [← hM.track_std_zero]
  exact (hM.track_ray positive_std positive_std).titsEnd_ray ht

lemma pipe_track (hX : Positive X) (hY : Positive Y) (ht : 0 ≤ t) :
    (M.pipe D E).ray (M.track D E X Y 0) t = M.track D E X Y t := by
  let a := dist (M.track D E X Y 0) (M.track D E (L).std (R).std 0)
  refine ((hM.track_ray hX hY).asymptotic_bounded _ 0 a ?_ ht).symm
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  unfold a
  apply le_of_eq
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [hM.pipe_origin ht,hM.dist_track_sq hX hY positive_std positive_std ht ht,
    hM.dist_track_sq hX hY positive_std positive_std le_rfl le_rfl,sub_self,sub_self]

lemma pipe_buse_track (hX : Positive X) (hY : Positive Y) :
    (M.pipe D E).busemann 0 (M.track D E X Y 0) = -w * (R).cost Y := by
  let a := w * ((L).dSq X (L).std + (R).dSq Y (R).std) / 2
  have lim : Tendsto (fun t : ℝ => -w * (R).cost Y + a / t) atTop
      (𝓝 (-w * (R).cost Y)) := by
    simpa using tendsto_const_nhds (x := -w * (R).cost Y) |>.add
      (tendsto_const_nhds (x := a) |>.div_atTop tendsto_id)
  apply tendsto_nhds_unique (Tits.tendsto_Q ..)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Tits.Q,hM.pipe_speed,hM.pipe_origin ht.le,
    hM.dist_track_sq hX hY positive_std positive_std le_rfl ht.le,(R).cost_std]
  unfold a
  field_simp
  ring

variable {a b : ℝ}

lemma dist_heated (hW : Positive W) (hb : BetweenOn a b W (-logP p) 0)
    (ht : 0 ≤ t) (ht' : b-a ≤ t) :
    dist (M.read (D.prod E) W) (M.track D E (left W) (right W) t)^2 =
      t^2 * dist (M.pipe D E) 0 ^ 2 := by
  unfold track
  rw [hM.dist_sq (D.prod E) hW (hW.left.direct (hW.right.delta ht)), hM.pipe_speed]
  rw [mul_left_comm (t^2)]
  exact congrArg _ (dSq_heated hW.1 hb ht')

lemma pipe_buse (hW : Positive W) :
    (M.pipe D E).busemann 0 (M.read (D.prod E) W) = -w * (R).cost (right W) := by
  rw [← hM.pipe_buse_track hW.left hW.right, ← sub_eq_zero, Tits.busemann_sub]
  obtain ⟨a,b,hb⟩ := hW.1.bounded
  apply tendsto_nhds_unique (Tits.tendsto_Q ..)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ),eventually_ge_atTop (b-a)] with t ht ht'
  rw [Tits.Q,hM.pipe_track hW.left hW.right ht,hM.dist_heated hW hb ht ht',sub_self,zero_div]

lemma pipe_heat (hW : Positive W) (hb : BetweenOn a b W (-logP p) 0)
    (ht : 0 ≤ t) (ht' : b-a ≤ t) :
    (M.pipe D E).ray (M.read (D.prod E) W) t = M.read (D.prod E) (heated t W) := by
  change _ = M.track D E (left W) (right W) t
  symm
  apply Tits.eq_ray _ _ _ ht
  · apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [hM.dist_heated hW hb ht ht',mul_pow]
  · rw [← hM.pipe_track hW.left hW.right ht, ← Tits.busemann_sub _ 0,
      Tits.busemann_ray' _ _ _ ht,hM.pipe_buse hW,hM.pipe_buse_track hW.left hW.right]
    exact le_of_eq (by ring)

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
