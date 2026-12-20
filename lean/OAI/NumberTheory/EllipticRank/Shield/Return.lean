module

public import OAI.NumberTheory.EllipticRank.Shield.Lane
public import OAI.NumberTheory.RankCircuits.Rectangle.Rates

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev can (s : Slot) := t.Y s .canon
abbrev sep (s : Slot) := t.Y s .sep
abbrev change (s : Slot) : t.can s ⟶ₕ t.sep s := z.changeY s t.p .canon .sep

abbrev steps := z.gapBill t.s t.p .sep .canon
abbrev clear := z.vertical t.p (z.powMat t.p t.steps)

abbrev R (s : Slot) : t.sep s ⟶ₕ t.can s := z.fly s t.p .sep .canon t.clear
abbrev walk (s : Slot) : (t.can s).End := z.powY s t.p .canon t.steps

abbrev wall := t.C.range

abbrev late (s : Slot) := (t.sep s).rollIm (z.B / 2)

@[legal] lemma legal_change : Legal t.change := by unfold change; legal
@[legal] lemma legal_can : Legal t.can := by unfold can; legal
@[legal] lemma legal_sep : Legal t.sep := by unfold sep; legal
@[legal] lemma legal_R : Legal t.R := by unfold R; legal
@[legal] lemma legal_walk : Legal t.walk := by unfold walk; legal

lemma load_steps : z.d.Mod (z.load t.steps) :=
  z.mod_gapBill t.live t.has z.valid_sep z.valid_canon

variable [Pages z]

lemma flies_change (s) : z.Sub s t.p .canon .sep :=
  z.sub_shape Mode.sep.shape_min (by simp) s t.p

section
variable {s : Slot} (h : s ≤ t.s)
include h

lemma flies_R : z.Flies s t.p .sep .canon t.clear :=
  z.flies_res t.live h (z.flies_gapBill ..)

lemma R_change : (t.R s).comp (t.change s) = t.walk s :=
  z.fly_changeY (t.live.mono h) t.has z.valid_canon z.valid_sep z.valid_canon
    (t.flies_R h) (t.flies_change s)

lemma change_v {M} (g : z.k.IntegralAt t.p M) :
    (t.change s).comp (t.vv s .canon M) = (t.vv s .sep M).comp (t.change s) :=
  (z.changeY_fly (t.live.mono h) t.has z.valid_canon z.valid_canon z.valid_sep
    (t.flies_change s) (z.fliesV g ..)).trans
    (z.fly_changeY (t.live.mono h) t.has z.valid_canon z.valid_sep z.valid_sep
      (z.fliesV g ..) (t.flies_change s)).symm

lemma change_lane (A) :
    (t.change s).comp (t.lane s .canon A) = (t.lane s .sep A).comp (t.change s) :=
  t.change_v h ((z.ok_fromInt _).integralAt _)

lemma R_v {M} (g : z.k.IntegralAt t.p M) :
    (t.R s).comp (t.vv s .sep M) = (t.vv s .canon M).comp (t.R s) := by
  unfold R vv Plates.verY
  rw [← z.fly_mul (t.live.mono h) t.has z.valid_sep z.valid_sep z.valid_canon
      (t.flies_R h) (z.fliesV g ..),
    ← z.fly_mul (t.live.mono h) t.has z.valid_sep z.valid_canon z.valid_canon
      (z.fliesV g ..) (t.flies_R h), z.powComm]

lemma R_lane (A) :
    (t.R s).comp (t.lane s .sep A) = (t.lane s .canon A).comp (t.R s) :=
  t.R_v h ((z.ok_fromInt _).integralAt _)

lemma walk_lane (A) :
    (t.walk s).comp (t.lane s .canon A) = (t.lane s .canon A).comp (t.walk s) :=
  z.powY_fly (t.live.mono h) t.has z.valid_canon z.valid_canon (t.flies ..) _

lemma late_range : t.late s ≤ (t.change s).range :=
  le_trans (Obj.rollIm_anti _ (show z.B/10 ≤ z.B/2 by unfold Params.B; rtrop))
    (z.change_bar (t.live.mono h) t.has z.valid_canon z.valid_sep (t.flies_change s))

lemma late_R : (t.can s).rollIm (z.B/2) ≤ (t.R s).range := by
  refine le_trans (b := (t.walk s).range) ?_ ?_
  · have hb : z.B/2 = z.G.res (z.bar/2) := by unfold Params.B; rtrop
    rw [hb]
    have hs := t.live.mono h
    have hp := t.has
    apply z.le_powY_range hs hp z.valid_canon (by trop)
    unfold Mode.flag; split <;> trop [t.load_steps]
  · rw [← t.R_change h, Hom.range, Hom.image_comp]
    exact Hom.image_le_range ..

lemma free_can : (t.can s).Free z.B (z.unit * z.G.res s.mu) :=
  z.free_Y_mass (t.live.mono h) t.has z.valid_canon

lemma free_sep : (t.sep s).Free z.B (z.unit * z.G.res s.mu) :=
  z.free_Y_mass (t.live.mono h) t.has z.valid_sep

lemma R_ker : (t.R s).ker ≤ t.late s := by
  have k := Hom.ker_suffix (t.free_sep h) (t.free_can h) (t.late_R h)
  rwa [sub_half] at k

end

lemma late_wall : t.late t.s ≤ t.wall := t.late_range le_rfl

lemma v_wall {M} (g : z.k.IntegralAt t.p M) (h : (t.vert M).Bijective) :
    (t.vert M).image t.wall = t.wall := by
  refine Obj.Sub.eq_of_le_of_dim_ge ?_ (h.1.dim_image _).ge
  change (t.vv _ _ _).image ((t.change _).image ⊤) ≤ _
  rw [← Hom.image_comp, ← t.change_v le_rfl g, Hom.image_comp]
  exact Hom.image_le_range ..

end Deck

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev cut := z.notch t.s
abbrev trim (i : ℕˢ) := z.resY t.s (t.cut i) t.p .canon

abbrev tail (i : ℕˢ) := z.tailY t.s t.p .canon i
abbrev endSep (i : ℕˢ) := z.tailY t.s t.p .sep i
abbrev tailMass (i : ℕˢ) :=
  z.unit * z.G.res t.s.mu - z.unit * z.G.res (t.cut i).mu

@[legal] lemma legal_cut : Legal t.cut := by unfold cut; legal
@[legal] lemma legal_trim : Legal t.trim := by unfold trim; legal

lemma cut_le (i) : t.cut i ≤ t.s := z.notch_le ..

lemma cut_live (i) : z.Live (t.cut i) := t.live.mono (t.cut_le i)

variable [Pages z]

lemma trim_surj (i) : (t.trim i).Surjective :=
  z.resY_surj_canon t.live (t.cut_le i) t.has

lemma free_tail (i) : (t.tail i).Free z.B (t.tailMass i) := by
  have r := Obj.Sub.Free.kernel (t.free_can le_rfl) (t.trim i)
    (k := z.unit * z.G.res (t.cut i).mu)
  rw [Hom.image_top, (t.trim_surj i).range, top_inf_eq] at r
  exact r (t.free_can (t.cut_le i))

lemma R_endSep (i) : (t.R t.s).image (t.endSep i) ≤ t.tail i :=
  z.fly_tailY t.live t.has z.valid_sep z.valid_canon (t.flies_R le_rfl) i

lemma return_suffix {i} {U : t.Sep.Sub} (h : U ≤ t.endSep i)
    (k : U.Free z.B (t.tailMass i)) :
    (t.R t.s).preimage (t.tail i) ≤ U ⊔ t.late t.s := by
  have r := Hom.preimage_suffix (t.free_sep le_rfl) (t.free_can le_rfl)
    k (t.free_tail i) (t.late_R le_rfl)
    ((Hom.image_mono _ h).trans (t.R_endSep i))
  rwa [sub_half] at r

lemma trim_lane (i A) :
    (t.trim i).comp (t.lane t.s .canon A) =
      (t.lane (t.cut i) .canon A).comp (t.trim i) :=
  z.resY_fly t.live (t.cut_le i) t.has z.valid_canon z.valid_canon (t.flies ..)

lemma v_tail (i) {M} (g : z.k.IntegralAt t.p M) {x : t.Can.El ⊤} (hx : x ∈ₕ t.tail i) :
    t.vv t.s .canon M x ∈ₕ t.tail i :=
  Hom.image_le_iff.mp
    (z.fly_tailY t.live t.has z.valid_canon z.valid_canon (z.fliesV g ..) i) hx

lemma lane_tail (A) {i} {x : t.Can.El ⊤} (hx : x ∈ₕ t.tail i) :
    t.lane t.s .canon A x ∈ₕ t.tail i :=
  t.v_tail i ((z.ok_fromInt _).integralAt _) hx

lemma tail_anti {i j} (h : i ≤ j) : t.tail j ≤ t.tail i :=
  z.tailY_anti t.live t.has z.valid_canon h
