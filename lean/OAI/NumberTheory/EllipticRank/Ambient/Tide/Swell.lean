module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Raft
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Delay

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

namespace Run
variable (z : Run) {R : z.feed.sig.Wire} {r : z.Horn R} {o : Obs z.G}

lemma muted_wait {x : z.Pool R} {p : HPrime} {y : z.H.Pin o R}
    (q : z.Cued x r) (m : y ∈ₕ z.flood p x) {u : z.Call r} (v : z.Valid u)
    {a} (pos : 0 ≤ a) (mod : z.G.Mod a) :
    y.roll (z.G.res a) ∈ₕ z.mute p x u ↔ y ∈ₕ z.mute p x (z.feed.waitCmd u a) := by
  rw [mute,mute,z.press.mute_wait _ q.listen v pos mod,Zone.mem_rollPre,and_iff_right m]

variable [PrismAPI] [z.toPlayhouse.OffBook]
  {I : NSA.Obj.{0}} [fin : HFinite I]
  {p : HPrime} {d : z.cfg.Pulse p} {t : z.G.R}

lemma roll_lock {x : z.Pool R} {y : z.H.Pin o R}
    (hp : z.cfg.Has p) (q : z.Cued x r) (k : z.cfg.Plays d t)
    (f : z.Lineup I r) {X : z.cfg.Land p I} (h : z.cfg.sea ≤ X)
    (m : y ∈ₕ z.flood p x) :
    y.roll t ∈ₕ z.lock x f X ↔ y ∈ₕ z.lock x f ((z.cfg.time d).pull X) := by
  have v := z.valid_siren f X
  have w := z.valid_siren f ((z.cfg.time d).pull X)
  have s := z.score
  unfold lock
  constructor
  · obtain ⟨a,pos,mod,rfl,lo⟩ := k.low
    rw [z.muted_wait q m v pos mod]
    intro u
    refine z.bonus hp q (v.waitCmd pos) w ?_ u
    have nn : 0 ≤ a*z.n := by trop
    dstd with hp h nn lo fin s
    let := fin
    let := s.laws
    exact P.delay_lo _ _ _ hp d h nn lo
  · obtain ⟨a,pos,mod,rfl,hi⟩ := k.high
    rw [z.muted_wait q m v pos mod]
    intro u
    refine z.bonus hp q w (v.waitCmd pos) ?_ u
    have nn : 0 ≤ a*z.n := by trop
    dstd with hp h nn hi fin s
    let := fin
    let := s.laws
    exact P.delay_hi _ _ _ hp d h nn hi

lemma raft_roll [z.Starry] {x : z.H.Pin o z.String}
    (hp : z.cfg.Has p) (k : z.cfg.Plays d t)
    {X : z.cfg.soil p} (h : z.cfg.sea ≤ X)
    (m : x ∈ₕ z.fleet p) :
    x.roll t ∈ₕ z.raft X ↔ x ∈ₕ z.raft ((z.cfg.time d).pull X) := by
  have : HFinite z.cfg.L := z.toPlayhouse.fin
  obtain ⟨y,n,rfl⟩ := (z.anchor p).lift m
  rw [raft,raft,← Pin.act_roll,
      (z.anchor p).mem (z.lock_le z.aboard ..) (Zone.roll_mem _ t n),
      (z.anchor p).mem (z.lock_le z.aboard ..) n]
  exact z.roll_lock hp z.aboard k z.halyard h n

end Run

end OAI.NumberTheory.EllipticRank.Casting
