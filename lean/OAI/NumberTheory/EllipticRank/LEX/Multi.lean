module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Extension
public import OAI.NumberTheory.EllipticRank.LEX.Graft

/-! Block attachment of many scales to a reel (cf. DeskTheory.Attach). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField

namespace Reel
variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- Attachment on n slow scales, with a final change of port and origin. -/
structure Multi (C : Costs S K) (α β : Type) where
  n : ℕ
  cue : Clock → Shot C α
  depth : Clock → ℝ
  out : α → β

namespace Multi
variable (m : Multi C α β)

/-- Play the attachment before changing port. -/
def pre (x : Reel C Ω α) : Reel C Ω α where
  port := x.port
  shot s := x.shot (drop m.n s) + Shot.pull x.port (m.cue s)

/-- Reel after the attachment and port switch. -/
def emit (x : Reel C Ω α) : Reel C Ω β :=
  (m.pre x).rebase m.out (-m.depth)

def script (s : Clock) : Script S K α :=
  ⟨(m.cue s).cfg, (m.cue s).q, m.depth s⟩

variable {m} {x : Reel C Ω α}

@[simp] lemma emit_port : (m.emit x).port = m.out ∘ x.port := rfl

lemma play (s : Clock) :
    Play x (m.emit x) (m.script s) (drop m.n s) s where
  cfg := by simp [script,emit,pre,shift_shift]
  q := rfl

variable [Finite Ω] [Nonempty Ω]

structure Booked (m : Multi C α β) (x : Reel C Ω α) : Prop where
  stock : x.Stock
  cue : Short m.n m.cue
  depth : Short m.n m.depth
  good (s) : (m.cue s).cfg.Good
  depth_pos {s} : 0 ≤ s → 0 ≤ m.depth s
  depth_add (s t) : m.depth (s+t) = m.depth s + m.depth t
  depth_smul (r : ℝ) (s) : m.depth (r • s) = r * m.depth s
  adv (s t) : (m.cue s).Adv (m.cue t) (m.cue (s+t))
  hom {r : ℝ} : 0 ≤ r → ∀ s, m.cue (r • s) = Shot.scale r (m.cue s)
  onto : Function.Surjective m.out
  held (s) : (m.cue s).cfg.Holds (S.core (m.depth s)) m.out
  capture (a : Clock) :
    Tendsto (fun s => x.price .cold (m.cue (s-a)).cfg - (m.cue (s-a)).q)
      horizon (𝓝 0)

lemma pre_bill (v : Flavor K) (s : Clock) :
    ((m.pre x).shot s).bill v =
      (x.trial (m.cue s).cfg (drop m.n s)).bill v - (m.cue s).q := by
  simp [pre,Shot.bill,sub_add_eq_sub_sub]

namespace Booked
variable (h : m.Booked x)
include h

lemma pre : (m.pre x).Stock where
  light := (h.stock.light.drop m.n).combine h.cue.light (fun u v => u + Shot.pull x.port v)
  valid hs := (h.stock.valid (drop_nonneg _ hs)).add ((good_pull _).mpr (h.good _))

  capture a := by
    refine tendsto_graft (n := m.n) ?_ (h.capture a)
    refine .of_forall fun s => ?_
    refine ((h.stock.roll.tendsto_sub _ (h.good (s-a)) (drop m.n a)).sub_const _).congr fun t => ?_
    have e : m.cue (graft m.n s t - a) = m.cue (s-a) := h.cue _ _ fun i hi =>
      congrArg (· - a i) (graft_lt _ _ _ hi)
    rw [pre_bill,e,drop_sub,drop_graft]
  onto := h.stock.onto
  ported _ hs := (h.stock.ported (drop_nonneg _ hs)).add
  joined := by
    refine ⟨rfl,rfl,fun {s t} hs ht => ?_⟩
    simp only [Multi.pre,drop_add]
    exact (h.stock.joined.adv (drop_nonneg _ hs) (drop_nonneg _ ht)).add
      ((h.adv s t).pull _)
  hom := by
    intro r hr s hs
    simp only [Multi.pre,drop_smul,h.hom hr,h.stock.hom hr (drop_nonneg _ hs),
      Shot.pull_scale,map_add]

lemma emit : (m.emit x).Stock := by
  refine h.pre.rebase h.onto (h.depth.light.map (-·)) ?_
    (fun _ _ => by simp [h.depth_add]; exact add_comm .. ) (fun _ _ => by simp [h.depth_smul])
  intro s _
  have t : ((m.pre x).shot s).cfg.Holds (S.core (m.depth s)) (m.out ∘ x.port) :=
    ((h.held s).pull _).add_left
  simpa [Scene.shift_core] using! t.shift (-m.depth s)

lemma play_graft (s t) :
    Play x (m.emit x) (m.script s) t (graft m.n s t) := by
  simpa only [drop_graft,script,h.cue.graft_eq,h.depth.graft_eq] using
    play (m := m) (x := x) (graft m.n s t)

lemma playable {s} (hs : 0 ≤ s) : OpenScript x (m.emit x) (m.script s) where
  good := h.good s
  pos := h.depth_pos hs
  play ht := ⟨_,graft_nonneg _ hs ht,h.play_graft ..⟩

lemma scripted : Scripted x (m.emit x) m.out where
  port := rfl
  cover ht := ⟨_,h.playable ht,_, drop_nonneg _ ht,play _⟩
  zero := by
    refine ⟨(m.cue 0).cfg,?_⟩
    have p := h.playable (s := (0 : ℝ) • (0 : Clock)) (by simp)
    simpa only [script,h.hom le_rfl,h.depth_smul,Shot.cfg_scale,Shot.q_scale,zero_mul] using p

/-- Compute post-attachment price by a limit. -/
lemma price (v : Flavor K) {T : Config S K β} (hT : T.Good) {r : ℝ}
    (tr : Tendsto (fun s =>
      x.price v ((m.cue s).cfg + pull m.out (shift (m.depth s) T)) - (m.cue s).q)
      horizon (𝓝 r)) :
    (m.emit x).price v T = r := by
  refine tendsto_nhds_unique (h.emit.roll.tendsto v hT) (tendsto_graft (n := m.n) ?_ tr)
  filter_upwards [eventually_ge 0] with s hs
  refine ((h.stock.roll.tendsto v
    ((h.good s).add ((good_pull _).mpr ((good_shift _).mpr hT)))).sub_const _).congr' ?_
  filter_upwards [eventually_ge 0] with t ht
  exact ((h.play_graft s t).bill emit_port h.emit.toPulse (graft_nonneg _ hs ht) v hT).symm

lemma duet {γ : Type} [Finite Ω'] [Nonempty Ω'] {z : Reel C Ω' γ} (hz : z.Ready)
    {s} (hs : 0 ≤ s) (v : Flavor K)
    {T : Config S K (β × γ)} (hT : T.Good) :
    ((m.emit x).prod z).price v T ≤
      (x.prod z).price v (send (m.depth s) Prod.snd + (m.script s).augment m.out T)
      - (m.depth s * z.e + (m.cue s).q) := by
  let p := h.playable hs
  rw [h.stock.roll.move_snd hz (h.depth_pos hs) v (p.good_aug _ hT),sub_add_eq_sub_sub,add_sub_cancel_right]
  exact p.le_duet emit_port h.stock.roll h.emit.roll hz.roll v hT

end Booked
end Multi

end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
