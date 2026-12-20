module
public import OAI.NumberTheory.BSD.AG.Metric.Norm
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Stage.SubCoord
public import OAI.NumberTheory.BSD.AG.Metric.SupOrd

public section

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits RankCircuits.EC ShaFiniteness

variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
variable {L M : Line (stage E A t J)}

lemma Thetalike.theta_row (E : Geo) (u : A) (t J c v) :
    Thetalike ((Curve.θ _).pull (row E u t J c v)) :=
  .theta (row_comp_mul _)

lemma thetalike_line [GradeAPI] (E : Geo) (u : A) (t J W) :
    Thetalike (line E u t J W) :=
  line_induction E u t J W Thetalike .zero
    (fun _ _ => Thetalike.add)
    (fun _ => Thetalike.neg)
    (fun _ _ _ => .theta_row ..)

lemma Thetalike.pull_sub (hL : Thetalike L) (u : A) (t' I N) :
    Thetalike (L.pull (stage.sub E u t' I t J N)) :=
  hL.pull (sub_comp_mul _)

variable [MetricAPI]

lemma metric_ratio (hL : Thetalike L) (hM : Thetalike M)
    (h : Rel L M) (w : World) (x : stage E A t J (.of ℂ)) :
    w.v ((ratio L M).val x) * metric M w x = metric L w x :=
  metric_iso hL hM h.iso h.origin_one w x

lemma fee_ratio (hL : Thetalike L) (hM : Thetalike M)
    (h : Rel L M) (w : World) (s : Val (stage E A t J)) (x) :
    fee M w ((ratio L M).val * s) x = fee L w s x :=
  fee_iso hL hM h.iso h.origin_one w s x

lemma sNorm_ratio (hL : Thetalike L) (hM : Thetalike M)
    (h : Rel L M) (e : A →+* ℂ) (w : World) (s : Val (stage E A t J)) :
    sNorm M e w ((ratio L M).val * s) = sNorm L e w s :=
  sNorm_iso hL hM h.iso h.origin_one e w s

lemma sNorm_pull_sub_le (hL : Thetalike L) {s} (hs : L.Section s)
    (u : A) (t' I N) (e : A →+* ℂ) (w : World) :
    sNorm (L.pull (sub E u t' I t J N)) e w ((sub E u t' I t J N).val s)
      ≤ sNorm L e w s :=
  sNorm_pull_le hL hs (sub_comp_mul _) (fun _ => rfl) w

lemma sNorm_pull_sub (hL : Thetalike L) {u : A} {t' I N} {e : A →+* ℂ}
    (hsurj : Function.Surjective (subAt E u t' I t J N (R := .of ℂ) e))
    (w : World) (s : Val (stage E A t J)) :
    sNorm (L.pull (sub E u t' I t J N)) e w ((sub E u t' I t J N).val s)
      = sNorm L e w s :=
  sNorm_pull hL (sub_comp_mul _) (fun _ => rfl) hsurj w s

lemma metric_theta_row (E : Geo) (u : A) (t J c v)
    (w : World) (x) :
    metric ((Curve.θ _).pull (row E u t J c v)) w x =
      green (c.geo E) w (Curve.toPt _ (row E u t J c v x)) :=
  metric_theta (row_comp_mul _) w x

lemma metric_line_axis_nsmul [GradeAPI] (E : Geo) (u : A) (t J)
    (i : Axis) (n : ℕ) (w : World) (x) :
    metric (line E u t J (n • i.sq)) w x =
      green (i.color.geo E) w (Curve.toPt _ (coord E A t J i x)) ^ n := by
  rw [line_axis_nsmul, metric_nsmul (.theta_coord i), metric_theta_coord]

end OAI.NumberTheory.BSD.AG.stage

namespace OAI.NumberTheory.BSD
open RankCircuits RankCircuits.EC AG AG.stage

/-- Metric bridge with ordinary marker sections. -/
class SupOrdBridge : Prop where
  supOrd_encode {E : Geo} {J : Scope} {W : Width}
    (hw : RawWidth false W) (hj : W.In J)
    {L : Line (stage E Kalg false J)}
    (hL : Thetalike L) (hr : Rel L (line E Kalg.I false J W))
    {s} (hs : L.Section s) (w : World) :
    supOrd E W w (encode L s) = sNorm L (algebraMap Kalg ℂ) w s
  supOrd_eq_decode {E : Geo} {J : Scope} {W : Width}
    (hw : RawWidth false W) (hj : W.In J)
    {L : Line (stage E Kalg false J)}
    (hL : Thetalike L) (hr : Rel L (line E Kalg.I false J W))
    (w : World) (s : MarkVal) :
    supOrd E W w s = sNorm L (algebraMap Kalg ℂ) w (decode L s)

export SupOrdBridge (supOrd_encode supOrd_eq_decode)

variable [SupOrdBridge] [GradeAPI] {E : Geo} {J : Scope} {W : Width}

lemma supOrd_encode_line
    (hw : RawWidth false W) (hj : W.In J)
    {s} (hs : (line E Kalg.I false J W).Section s)
    (w : World) :
    supOrd E W w (encode (line E Kalg.I false J W) s) =
      sNorm (line E Kalg.I false J W) (algebraMap Kalg ℂ) w s :=
  supOrd_encode hw hj (thetalike_line ..) (.refl _) hs w

lemma supOrd_eq_decode_line (E : Geo)
    (hw : RawWidth false W) (hj : W.In J) (w : World) (s : MarkVal) :
    supOrd E W w s =
      sNorm (line E Kalg.I false J W) (algebraMap Kalg ℂ) w
        (decode (line E Kalg.I false J W) s) :=
  supOrd_eq_decode hw hj (thetalike_line ..) (.refl _) w s

end OAI.NumberTheory.BSD
