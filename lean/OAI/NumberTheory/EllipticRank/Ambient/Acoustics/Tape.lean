module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Sings
public import OAI.NumberTheory.EllipticRank.Arrow.Raw
public import OAI.NumberTheory.EllipticRank.Gate.Tone

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems DeskTheory DeskTheory.Proof ANG Real

namespace Scenery
variable (z : Scenery) {r : Shard}

abbrev Duo (r : Shard) := z.stage.Pair r

/-- Cyclic recording. -/
def record : z.Song r →+ (z.Raw r).Label where
  toFun f i := (z.Raw r).coord.symm (fun a => z.encode (f (i,a.1)) a.2)
  map_zero' := by funext; simp; rfl
  map_add' _ _ := by funext; simp

lemma record_coord (f : z.Song r) (v : z.Seat r) (i) :
    (z.Raw r).coord (z.record f v.1) (v.2,i) = z.encode (f v) i :=
  congrFun ((z.Raw r).coord.apply_symm_apply _) _

/-- Canonical playback. -/
def replay (b : (z.Raw r).Label) : z.Song r :=
  fun v => z.decode (fun i => ((z.Raw r).coord (b v.1) (v.2,i)).valMinAbs)

lemma replay_coord (b : (z.Raw r).Label) (v) (i) :
    z.encode (z.replay b v) i = ((z.Raw r).coord (b v.1) (v.2,i)).valMinAbs :=
  congrFun (z.encode.apply_symm_apply _) _

@[simp] lemma record_replay (b : (z.Raw r).Label) :
    z.record (z.replay b) = b := by
  funext i
  apply (z.Raw r).coord.injective
  funext j
  obtain ⟨l,j⟩ := j
  rw [z.record_coord _ (i,l) j,replay_coord,ZMod.coe_valMinAbs]

@[simp] lemma replay_zero : z.replay (0 : (z.Raw r).Label) = 0 := by
  funext v; apply z.encode.injective; funext i
  rw [replay_coord, Pi.zero_apply,map_zero,Pi.zero_apply,ZMod.valMinAbs_zero,
      Pi.zero_apply,map_zero,Pi.zero_apply]

def channel : z.Path → (z.Duo r).Hom (z.Raw r)
  | .inl j => (z.pick r j).comp (LinearMap.fst ..)
  | .inr j => (z.pick r j).comp (LinearMap.snd ..)

lemma channel_ext {b c : (z.Duo r).Sig}
    (h : ∀ a, z.channel a b = z.channel a c) : b = c :=
  Prod.ext
    ((z.pack r).injective (funext fun j => h (.inl j)))
    ((z.pack r).injective (funext fun j => h (.inr j)))

abbrev album (b : (z.Duo r).Label) (a) :=
  z.replay (fun i => z.channel a (b i))

lemma album_injective : Function.Injective (@album z r) :=
  fun _ _ h => funext fun _ => z.channel_ext fun a =>
    congrFun (by simpa only [album,record_replay] using congrArg z.record (congrFun h a)) _

lemma album_eq (b : (z.Duo r).Label) (a v) :
    z.album b a v = z.unpack a (z.stage.lineLift r v.1 v.2 b) := by
  cases a <;> rfl

lemma album_coord (b : (z.Duo r).Label) (a v i) :
    z.encode (z.album b a v) i = z.stage.lineLift r v.1 v.2 b (z.walk a i) := by
  rw [album_eq]; exact congrFun (z.encode.apply_symm_apply _) _

abbrev Demo (r : Shard) := z.theater.Reg r (z.Duo r)

lemma hue_album {p : z.Demo r} (h : z.theater.Tone r _ p) (a v) :
    Hue z.chart (Kit.st p.desk.2) (z.aperture v) (fun u => z.album (p.signal u) a v) := by
  refine Hue.by_pi (fun i u => z.encode (z.album (p.signal u) a v) i)
    (fun i => ?_) (fun _ _ e => z.encode.injective (funext e))
  simp_rw [album_coord]
  let s := z.stage.line r v.2 (z.walk a i)
  have e : z.aperture v = z.stage.site v.1.2 ((z.Duo r).cell s) := by cases a <;> rfl
  rw [e]
  exact Hue.by_eq (h v.1 s) fun _ _ => congrArg ZMod.valMinAbs

lemma timbre_album {p : z.Demo r} (h : z.theater.Tone r _ p) (a) :
    z.Timbre p.desk.2.ctx (fun u => z.album (p.signal u) a) :=
  timbre_of (c := p.desk.2.ctx) (i := ())
    (f := fun u => z.album (p.signal u) a) (z.hue_album h a)

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
