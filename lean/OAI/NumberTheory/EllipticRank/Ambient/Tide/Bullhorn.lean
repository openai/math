module

public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Mayday
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.ThroughSlot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)

/-- Raw winding of a played line in a cable. -/
def wind : (P.Path → F.Line) →+ F.Sock.Label where
  toFun s i := F.tape.symm (fun a => F.record (s a) i)
  map_zero' := by funext i; apply F.tape.injective; simp; rfl
  map_add' x y := by funext i; apply F.tape.injective; simp; rfl

lemma wind_spool (s : P.Path → F.Line) (a i) :
    F.spool a (F.wind s i) = F.record (s a) i :=
  congrFun (F.tape.apply_symm_apply _) a

/-- Integer playback on every path. -/
abbrev bull : Voice F.Sock where
  Band := P.Path → F.Line
  code u a := F.replay (fun i => F.spool a (u i))
  cast := F.wind
  cast_code v := by funext i; apply F.spool_ext; intro a; rw [wind_spool,F.record_replay]

abbrev music (a : P.Path) : F.bull.Band →+ F.Line := Pi.evalAddMonoidHom _ a

lemma music_code (u a) :
    F.music a (F.bull.code u) = F.replay (fun i => F.spool a (u i)) :=
  rfl

open Real
lemma audible {f : Flyer P.toScenery} {k : P.U}
    (cover : P.Curtained) (h : f.Print (P.item k).sku P.tix)
    (le : ∀ a, P.n * (f.span a - P.fold) + 4 ≤ P.n * P.dial.width) :
    P.Audible (F.lot k) F.bull := by
  let x := F.lot k
  let t := x.prod x
  intro u v e
  funext a
  let w := P.n * (f.span a - P.fold)
  have r : 2 * exp (max w w + 1) < (2:ℝ)^P.dial.k := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (exp_pos _).ne',log_exp,log_pow,max_self]
    have b := le a
    rw [Dial.width,mul_div_cancel₀ _ (show (P.n : ℝ) ≠ 0 from P.stage.n_pos.ne')] at b
    unfold w; linarith only [b,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have box (s) : F.Box (max w w + 1) (P.diffSong F.bull (P.call t s) a) := by
    rw [diffSong,sub_eq_add_neg]
    exact ((F.released_blend (Projects.fst x x) h cover a).range s).add
      ((F.released_blend (Projects.snd x x) h cover a).range s).neg
  apply (box u).eq_of_record (box v) r
  funext i
  simpa only [hear,delta,LinearMap.sub_apply,diffSong,
    bull,Pi.sub_apply,map_sub,F.record_replay] using!
    congrArg (F.spool a) (congrFun e i)

end Production.Panel

namespace Run
variable (z : Run)

@[internal] def bull : z.Horn z.Sock := ℙᶠ(F.bull)

variable [z.toPlayhouse.OffBook]

lemma horn_on {k} {f : Advert z.toPlayhouse} (b : f.Fit) (h : f.Print k) :
    z.Cued (z.lot k) z.bull := by
  refine ⟨z.feed_lot k,z.clear (z.feed_lot k) ?_⟩
  have cover := z.curtain
  have l (a) : z.n * (f.width a - z.fold) + 4 ≤ z.n * z.widthTape := by
    have d : 0 ≤ f.width a ∧ f.width a ≤ z.master := b.nominal a
    trop only [z.tape,z.facts,z.weather,d]
  gstd with cover h l
  exact F.audible cover h l

end Run

end OAI.NumberTheory.EllipticRank.Casting
