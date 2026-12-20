module

public import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Floodgate
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Almanac

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

/-- Raw recorded range. -/
@[internal,trop_unfold] def rangeLog (x : ℝˢ) : ℝˢ := z.n * (x - z.fold)

variable {R : z.feed.sig.Wire} {r : z.Horn R} {I : NSA.Obj.{0}}

/-- At capacity. -/
structure Laden (x : z.Pool R) (f : z.Lineup I r) : Prop extends z.Cued x r where
  focus : z.Focus x f (z.rangeLog z.master)
  mass : z.G.Mod (z.cfg.multiple I)
  weight : (z.rc x).dim = z.base.unit * (z.G.res (z.cfg.multiple I) * z.G.res z.master)

lemma full_mod : z.G.Mod z.master := by trop only [z.v.range,z.facts]

variable {x : z.Pool R} {f : z.Lineup I r} {p : HPrime}

lemma cargo (h : z.Laden x f) :
    z.heard x (Knobs.id (K := z.feed.knobs) R) =ₐ[z.G.v]
      z.strings * (z.cfg.multiple I * z.master) := by
  refine (z.size_image h.toFeed _).symm.trans ?_
  rw [Zone.image_id,h.weight,←Scale.res_mul h.mass z.full_mod,z.unit,
      ←Scale.res_mul z.strings_spec.2.2 (h.mass.mul z.full_mod)]
  rtrop only [z.strings_spec,h.mass,z.full_mod]

variable [PrismAPI] [HFinite I]

lemma weight_flood (h : z.Laden x f) (hp : z.cfg.Has p) :
    (z.flood p x).dim.val =ₐ[z.G.v]
      z.strings * z.cfg.vol (I := I) (p := p) z.cfg.sea z.cfg.earth := by
  refine AlmostEq.trans ?_ ((z.cfg.vol_all hp h.mass).symm.mul_left z.strings_spec.2.2)
  have d : 2*z.base.B = z.G.res (2*z.bar) := by
    unfold Params.B
    rw [Scale.res_mul, Scale.res_ofNat]
    · trop
    · trop only [z.facts,z.v.range]
  have m : z.G.Mod (2*z.bar) := by trop only [z.facts,z.v.range]
  rw [flood,Chassis.red₂,z.base.Q.dim_red_pos hp,h.weight,d,mul_left_comm,z.unit,
    ←Scale.res_mul h.mass z.full_mod, ←Scale.res_mul m (h.mass.mul z.full_mod),
    ←Scale.res_mul z.strings_spec.2.2 (m.mul (h.mass.mul z.full_mod))]
  rtrop only [z.strings_spec,m,h.mass,z.full_mod]

variable [z.toPlayhouse.OffBook]

lemma lock_sea (h : z.Laden x f) (hp : z.cfg.Has p) :
    z.lock x f (z.cfg.sea (p := p)) = ⊥ := by
  rw [← z.cfg.crates_master]
  apply z.lock_digit hp h.toCued h.focus le_rfl
  have l : z.master ≤ z.cfg.fare p (z.cfg.countMaster p) := (z.cfg.fare_step ..).1
  apply le_trans _ (mul_le_mul_of_nonneg_left l (by trop))
  rw [rangeLog,mul_sub]
  trop only [z.facts,z.weather]

omit [PrismAPI] [HFinite I] in
private lemma lower_err (h : z.Laden x f) :
    2*z.bar * ((z.rangeLog z.master + 8)*(z.strings * z.cfg.multiple I / z.n)
        - z.heard x (Knobs.id (K := z.feed.knobs) R))
    =ₐ[z.G.v] 0 := by
  have b : z.G.Mod (2*z.bar) := by trop only [z.facts,z.v.range]
  have g : (z.rangeLog z.master + 8)/z.n =ₐ[z.G.v] z.master := by
    rw [add_div,rangeLog,mul_div_cancel_left₀ _ (by trop)]
    trop only [z.facts,z.v.range,z.weather]
  have k := (g.mul_left h.mass).mul_left z.strings_spec.2.2
  rw [←mul_div_assoc,mul_comm (z.rangeLog z.master + 8),mul_div_assoc,mul_assoc z.strings]
  trop only [b,k,z.cargo h]

variable [Spectrum.WAPI] (g : Provisions z.p)
include g

open Params

lemma weight_lock (h : z.Laden x f) (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (hX : z.cfg.sea ≤ X) :
    (z.lock x f X).dim.val =ₐ[z.G.v] z.strings * z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) := by
  have t := z.weight_flood h hp
  rw [← z.cfg.vol_add link_rect (le_inf hX Land.sea_earth) inf_le_right,
      z.cfg.vol_inf,mul_add] at t
  have e : 2*z.bar * (8 * (z.strings * z.cfg.multiple I / z.n)) =ₐ[z.G.v] 0 := by
    trop only [z.facts,z.v.range,z.strings_spec,h.mass]
  have r : 0 ≤ z.rangeLog z.master := by trop only [z.facts,z.weather]
  have price (Y : z.cfg.Land p I) :
      ((z.flood p x).dim - (z.lock x f Y).dim).val =ₐ[z.G.v]
        z.meter p x (z.siren f Y) :=
    z.muted_meter hp h.toCued (z.valid_siren ..)
  have b := price z.cfg.sea
  rw [z.lock_sea h hp,Zone.dim_bot,sub_zero] at b
  rtrop only [t,e,b,price X,z.lower_err h,z.lock_meter g r h.focus hp hX]

lemma lock_earth (h : z.Laden x f) (hp : z.cfg.Has p) :
    z.lock x f (z.cfg.earth (p := p)) = z.flood p x := by
  refine Zone.eq_of_le_of_dim_ge (z.lock_le h.toCued ..) ?_
  have d := z.weight_lock g h hp Land.sea_earth
  rw [inf_idem] at d
  rtrop only [d,z.weight_flood h hp]

end Run

end OAI.NumberTheory.EllipticRank.Casting
