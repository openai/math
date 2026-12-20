module
public import OAI.NumberTheory.EllipticRank.Gate.Song.Echo
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Actions

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

namespace Frame
variable {t : Theater} {r : Shard} {F : t.Frame r}
open Housing Track Arrow Lyric
attribute [local instance] stringMod
namespace Band
variable (o : F.Band) {a b c d : t.stock.Table}

/-- Response entropy small. -/
def Quiet (L : Lyric (t.S r)) (a b c d) :=
  ∀ x, (o.response L a b c d x).H ≤ t.s^2

lemma quiet_square (ha : Gate t.stock a) (hb : Gate t.stock b)
    (hc : Gate t.stock c) (hd : Gate t.stock d)
    (sq : Square t.toEnv t.stock c a d b) :
    o.Quiet (Lyric.square _) a b c d := by
  intro x
  simp only [response,Lyric.square,map_zero,map_neg,zero_add]
  rw [← sub_eq_add_neg,← sub_map]
  exact (map_cap ..).trans (o.square hc ha hd hb sq _)

lemma quiet_add : o.Quiet (Lyric.add _) a b (a+b) d := by
  intro x
  simp only [response,Lyric.add,map_zero,map_neg,zero_add,add_zero]
  have h (z : F.Line) : o.play a z + o.play b z = o.play (a+b) z :=
    Subtype.ext (wave_sum o.mic a b).symm
  rw [← add_map,h,add_neg_cancel,Track.zero]
  exact sq_nonneg _

lemma quiet_slide {s m : (t.S r).Hom (t.S r)}
    (h : ∀ f : t.Note r, t.Tune _ f →
      Agree (t.wave o.mic b (transpose m f)) (transpose s (t.wave o.mic a f))) :
    o.Quiet (slide s m) a b c d := by
  intro x
  simp only [response,slide,map_zero,map_neg,zero_add,add_zero]
  rw [← sub_eq_add_neg,Track.map_comp (b := t.S r),← sub_map]
  refine (map_cap ..).trans ?_
  refine (change_le (y := 0) ?_).trans (by rw [Track.zero]; exact sq_nonneg _)
  exact agree_zero.mpr (h _ x.fst.tune).symm

lemma quiet_lane (L) :
    o.Quiet (slide (t.laneMul r L) (t.laneMul r L)) a a c d :=
  quiet_slide _ (fun _ hf => wave_lane o.mic hf L)

lemma quiet_post {s} (hs : Scalar t.stock s) :
    o.Quiet (slide (t.slotMul r s) LinearMap.id) a (t.stock.post s a) c d :=
  quiet_slide _ (fun f _ => wave_post o.mic (a := a) (f := f) hs)

lemma quiet_pre {s} (hs : Scalar t.stock s) :
    o.Quiet (slide LinearMap.id (t.slotMul r s)) (t.stock.pre a s) a c d :=
  quiet_slide _ (fun _ hf => wave_pre o.mic (a := a) hs hf)

lemma quiet_missing (h : Missing t.toEnv t.stock a) :
    o.Quiet (slide LinearMap.id 0) a a c d :=
  quiet_slide _ (fun _ hf => (wave_nil (a := a) o.mic).trans (wave_missing o.mic hf h).symm)

lemma response_mask (x : F.Duet) :
    o.response (mask _) a b c d x = (o.play a x.fst).pair (o.play b x.snd) := by
  simp only [response,mask,map_zero,zero_add,add_zero]
  refine Track.ext fun u i => ?_
  let p := (o.play a x.fst).sig u i
  let q := (o.play b x.snd).sig u i
  change (p,0) + (0,q) = (p,q)
  simp
