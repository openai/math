module
public import OAI.NumberTheory.EllipticRank.Rebase.Balance
public import OAI.NumberTheory.EllipticRank.Rebase.Half

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open VF

namespace Params
variable (z : Params)

theorem zero_seat : z.Seat 0 := by
  rw [Seat,show ((0:ℕˢ):ℤˢ) = 0 by standardize; rfl]
  rw [load_zero]
  trop

theorem unwind_seat_zero (p m) : z.unwind p 0 m = m := by
  rw [unwind,show ((0:ℕˢ):ℤˢ) = 0 by standardize; rfl]
  simp

theorem wide_floor : z.Wide z.floorWide := by trop

end Params

namespace Plates
section
variable {plain : Bool} (z : Plates plain)
variable [Pages z]
variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem double_one : z.ver₂ s p 1 = Hom.id _ := by
  have hw := z.wide_floor
  have e := z.ey₂_vy₂ hs hp hw.1.diag
  rw [z.vy₂_one hp hw.1, Hom.comp_id] at e
  ext y
  obtain ⟨x,rfl⟩ := (z.ey₂_wide hs hp hw).1 y
  simpa using (Hom.congr e x).symm

theorem wrap_pour {q} (hq : z.Seat q) (m) : Wrap (z.pour s p q m) z.B :=
  ⟨z.pour_surj hs hp hq m,z.roll_le_tray hs hp hq m,z.pour_ker hs hp hq m⟩

theorem tray_base : z.tray s p 0 .canon = (z.Y₂ s p).rollIm (z.B/2) := by
  simpa only [Params.unwind_seat_zero] using z.tray_unwind hs hp z.zero_seat

theorem mount_ey {x} (hx : z.Width x) :
    Mounts (z.ey₂ s p x) (z.ey s p x) (z.slice x p) (z.pour s p 0 .canon) := by
  have h := z.pour_ey hs hp z.zero_seat hx
  rwa [show ((0:ℕˢ):ℤˢ) = 0 by standardize; rfl,z.powMat_zero,
    z.double_one hs hp,Hom.id_comp] at h

theorem dim_eye_arc {x} (hx : z.Width x) (e : s.t * p.log = x)
    {T} (t : T ≤ (z.arc p x s.a s.b).range) :
    ((z.ey s p x).image T).dim = T.dim := by
  have i := ((z.ey_arc_surj hs hp hx e).range)
  rw [Hom.range,Hom.image_comp,Hom.image_top] at i
  have d := (z.ey s p x).dim_inf_ker_add_image (z.arc p x s.a s.b).range
  have f := z.arc_free_mass hp hx s.a_pos s.lt.le (slot_slice p s).2.2
  rw [show x * (hlog (s.b/s.a) / p.log) = s.mu from e ▸ slot_share p s] at f
  rw [i,f.dim,Obj.Sub.dim_top,(z.free_Y_mass hs hp z.valid_canon).dim] at d
  apply sub_eq_zero.mp
  linarith [Obj.Sub.dim_mono (inf_le_inf t (le_refl (z.ey s p x).ker)),
    (T ⊓ (z.ey s p x).ker).dim_nonneg, (z.ey s p x).dim_inf_ker_add_image T]

end

variable (z : Plates true)

/-- Double-bar slot binding, defined via evaluation at one wide width. -/
def knot₂ (U : z.C.Zone z.w) (s p) :=
  (z.ey₂ s p z.floorWide).image (z.bind₂ U p z.floorWide)

/-- Single-bar slot binding in each mode, via pouring. -/
def knot (U : z.C.Zone z.w) (s p m) :=
  drip (z.pour s p 0 m) (z.knot₂ U s p)

@[legal] theorem legal_knot₂ : Legal z.knot₂ := by unfold knot₂; legal
@[legal] theorem legal_knot : Legal z.knot := by unfold knot; legal

theorem knot₂_mono {U V} (h : U ≤ V) (s p) :
    z.knot₂ U s p ≤ z.knot₂ V s p :=
  Hom.image_mono _ (z.bind₂_mono h ..)

theorem knot_mono {U V} (h : U ≤ V) (s p m) :
    z.knot U s p m ≤ z.knot V s p m :=
  drip_mono _ (z.knot₂_mono h ..)

end Plates

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

theorem dim_eye {x} (hx : z.Width x) :
    ((z.ey s p x).image (z.bind U p x)).dim =
      (((z.ey₂ s p x).image (z.bind₂ U p x)).roll z.B).dim :=
  dim_crop (z.mount_ey hs hp hx) (z.wrap_pour hs hp z.zero_seat _)
    (z.free_V₂_dim hp _) (z.free_Y₂_mass hs hp)
    (half_pos z.B_pos).le (half_lt_self z.B_pos).le rfl
    (z.tray_base hs hp) (u.free_bind₂ hp hx)

theorem dim_eye_arc {x} (e : s.t*p.log = x) :
    ((z.ey s p x).image ((z.arc p x s.a s.b).image (z.bind U p x))).dim =
      z.B * (z.mass U * z.G.res s.mu) := by
  have slim : z.Slim x := by trop
  have hx := z.slim_width slim
  rw [z.dim_eye_arc hs hp hx e (Hom.image_le_range ..), ← Plates.heat,
    u.heat_eq hp slim (slot_slice p s)]
  rw [← slot_share p s,e, Scale.res_mul (by trop) ((slot_slice p s).share_mod _)]
  ring

theorem ey₂_mono {x y} (hx : z.Width x) (hy : z.Width y) (h : x ≤ₐ[z.sharp.v] y) :
    (z.ey₂ s p x).image (z.bind₂ U p x) ≤ (z.ey₂ s p y).image (z.bind₂ U p y) := by
  have i := (z.ey₂ s p y).image_mono (u.vy₂ hp (hx.pass hy h))
  rwa [← Hom.image_comp,z.ey₂_vy₂ hs hp (hx.pass hy h),z.double_one hs hp,Hom.id_comp] at i

/-- Double-bar evaluation on binding is sharp: kernel is reduced cold
kernel on cut; image free of expected density. -/
theorem kernel_eye {x} (hx : z.Wide x) :
    z.bind₂ U p x ⊓ (z.ey₂ s p x).ker =
      z.onDouble p (z.restrict U x ⊓ (z.ev s x).ker) ∧
    ((z.ey₂ s p x).image (z.bind₂ U p x)).Free (2*z.B) (z.mass U * z.G.res s.mu) := by
  let J := (z.ey₂ s p x).image (z.bind₂ U p x)
  have b := z.B_pos
  have lower : 2*z.B * (z.mass U * z.G.res s.mu) ≤ J.dim := by
    have slim : z.Slim (s.t*p.log) := by trop
    have hw := z.slim_width slim
    have i : z.B * (z.mass U * z.G.res s.mu) ≤ (J.roll z.B).dim := by
      rw [← u.dim_eye_arc hs hp rfl]
      apply le_trans (Sub.dim_mono (Hom.image_mono _ (u.arc hp slim s.a_pos s.b)))
      rw [u.dim_eye hs hp hw]
      exact Sub.dim_mono (Sub.roll_mono _ (u.ey₂_mono hs hp hw hx.width (by trop)))
    have k : J.roll (2*z.B) = ⊥ :=
      bot_unique ((Sub.roll_le_rollIm ..).trans (z.free_Y₂_mass hs hp).kill.le)
    have pos : 0 < 2*z.B := by linarith
    have c := Sub.roll_chord k (mul_div_cancel₀ J.dim pos.ne').symm b.le (by linarith)
    rw [show 2*z.B-z.B=z.B by ring, ← mul_div_assoc, le_div_iff₀ pos] at c
    apply le_of_mul_le_mul_left _ b
    linarith [mul_le_mul_of_nonneg_right i pos.le]
  have incl : z.onDouble p (z.restrict U x ⊓ (z.ev s x).ker) ≤
      z.bind₂ U p x ⊓ (z.ey₂ s p x).ker := by
    apply le_inf (z.onDouble_mono p inf_le_left)
    rw [← Sub.zone_le, z.zone_onDouble, (z.ey₂_wide hs hp hx).2]
    exact z.Q.red_mono _ (Sub.zone_le.mpr inf_le_right)
  have d := (z.ev s x).dim_inf_ker_add_image (z.restrict U x)
  rw [u.ev_eq hs hx.width (by trop), u.dim_restrict hx.width,u.dim_restrict hs.mu] at d
  have eq := (Sub.eq_of_le_of_dim_ge incl (by
    rw [(z.free_onDouble hp _).dim]
    have w := (z.ey₂ s p x).dim_inf_ker_add_image (z.bind₂ U p x)
    rw [(u.free_bind₂ hp hx.width).dim, ← d, mul_add] at w
    unfold J at lower
    linarith only [w,lower])).symm
  refine ⟨eq,?_⟩
  have k := z.free_onDouble hp (z.restrict U x ⊓ (z.ev s x).ker)
  rw [← eq] at k
  have j := (u.free_bind₂ hp hx.width).image _ k
  rwa [← d, add_sub_cancel_left] at j

theorem free_knot₂ :
    (z.knot₂ U s p).Free (2*z.B) (z.mass U * z.G.res s.mu) :=
  (u.kernel_eye hs hp z.wide_floor).2

theorem free_knot (m) :
    (z.knot U s p m).Free z.B (z.mass U * z.G.res s.mu) :=
  (z.wrap_pour hs hp z.zero_seat m).free_drip (z.free_Y₂_mass hs hp) (u.free_knot₂ hs hp)

/-- Independence of wide width. -/
theorem ey₂_eq {x} (hx : z.Wide x) :
    (z.ey₂ s p x).image (z.bind₂ U p x) = z.knot₂ U s p := by
  symm
  apply Sub.eq_of_le_of_dim_ge (u.ey₂_mono hs hp z.wide_floor.width hx.width (by trop))
  rw [(u.kernel_eye hs hp hx).2.dim,(u.kernel_eye hs hp z.wide_floor).2.dim]

theorem ey₂ {x} (hx : z.Width x) :
    (z.ey₂ s p x).image (z.bind₂ U p x) ≤ z.knot₂ U s p := by
  rcases le_total x z.floorWide with h|h
  · exact u.ey₂_mono hs hp hx z.wide_floor.width (by trop)
  exact (u.ey₂_eq hs hp ⟨hx,h⟩).le

theorem ey {x} (hx : z.Width x) :
    (z.ey s p x).image (z.bind U p x) ≤ z.knot U s p .canon :=
  (z.mount_ey hs hp hx).drip_le (u.ey₂ hs hp hx)

theorem ey_arc {x} (e : s.t*p.log = x) :
    (z.ey s p x).image ((z.arc p x s.a s.b).image (z.bind U p x)) =
      z.knot U s p .canon := by
  apply Sub.eq_of_le_of_dim_ge ((Hom.image_mono _
    (u.arc hp (by trop) s.a_pos s.b)).trans (u.ey hs hp (by trop)))
  rw [u.dim_eye_arc hs hp e,(u.free_knot hs hp _).dim]

theorem ey_eq {x} (hx : z.Width x) (h : s.t*p.log ≤ₐ[z.sharp.v] x) :
    (z.ey s p x).image (z.bind U p x) = z.knot U s p .canon := by
  apply Sub.eq_of_le_of_dim_ge (u.ey hs hp hx)
  have hw : z.Width (s.t*p.log) := by trop
  rw [← u.ey_arc hs hp rfl]
  apply le_trans (Sub.dim_mono (Hom.image_mono _ (u.arc hp (by trop) s.a_pos s.b)))
  rw [u.dim_eye hs hp hx,u.dim_eye hs hp hw]
  exact Sub.dim_mono (Sub.roll_mono _ (u.ey₂_mono hs hp hw hx h))

set_option linter.unusedSectionVars false in
theorem res₂ {t} (ht : t ≤ s) :
    (z.res₂ s t p).image (z.knot₂ U s p) = z.knot₂ U t p := by
  unfold Plates.knot₂
  rw [← Hom.image_comp,z.res₂_ey₂ hs ht hp z.wide_floor.width]

theorem resY {t m} (ht : t ≤ s) (hm : z.Valid m) :
    (z.resY s t p m).image (z.knot U s p m) ≤ z.knot U t p m :=
  (z.pour_res hs ht hp z.zero_seat hm).drip_le (u.res₂ hs hp ht).le

theorem ver₂_short {A} (ha : z.OK A) (small : z.d.Mod (z.ht A)) :
    (z.ver₂ s p A).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  have hy : z.Width (z.floorWide + z.ht A) := by trop
  have i : z.Pass z.floorWide _ A := ⟨z.wide_floor.width,hy,ha,by trop⟩
  unfold Plates.knot₂
  rw [← Hom.image_comp, ← z.ey₂_vy₂ hs hp i,Hom.image_comp]
  exact (Hom.image_mono _ (u.vy₂ hp i)).trans (u.ey₂ hs hp hy)

theorem drip_pour {q m} (hq : z.Seat q) (hm : z.Valid m) :
    drip (z.pour s p q m) (z.knot₂ U s p) = z.knot U s p m := by
  symm
  apply Sub.eq_of_le_of_dim_ge
  · have e := z.pour_more hs hp z.zero_seat hq hm (by standardize; exact Nat.zero_le _)
    rw [show ((0:ℕˢ):ℤˢ) = 0 by standardize; rfl,sub_zero] at e
    rw [← image_identity (z.knot U s p m)]
    exact e.drip_le (u.ver₂_short hs hp (z.ok_powMat z.q q) (by trop [show z.Has z.q from z.q_mem]))
  · rw [((z.wrap_pour hs hp hq m).free_drip (z.free_Y₂_mass hs hp) (u.free_knot₂ hs hp)).dim,
      (u.free_knot hs hp m).dim]

end Sync
end OAI.NumberTheory.RankCircuits.Square
