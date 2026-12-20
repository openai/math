module
public import OAI.NumberTheory.RankCircuits.Ramp.Flicker
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Snap
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Short
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Urn
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Replay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env}

namespace Bands
open HChannel Hearth

@[brief] theorem expUbrief (b : Budget) (i : ℕ) : Brief b (expU i) := by unfold expU; brief

theorem playListen (a : Schema E) (r : Row) {t} (h : Terse t) :
    Playable (listenKeys a 1 r t) := by
  apply playable; intro j hj
  rw [listen_boil]
  refine ⟨by brief [terse_tick hj], ?_⟩
  rw [Gentle,boil_out,Room,Pair,info_prod,info_zmod,side_cast]
  trop

theorem playActive (a : Schema E) {f : Fuel} (p : f.OK) :
    Playable (activeKeys a 1 (skipFuel f)) := by
  cases f using Fuel.cases with
  | one =>
    rw [skipFuel_one,active_one]
    simp at p
    exact playListen a _ (skip_terse p)
  | pair =>
    rw [skipFuel_pair,active_pair]
    simp at p
    exact (playListen a _ (skip_terse p.2.1)).joint (playListen a _ (skip_terse p.2.2))

theorem passive_tuneful {f : Fuel} (p : f.OK) :
    Tuneful (delta (passive (1 : ReadPerm E) (skipFuel f))) :=
  delta_tuneful (by brief [skipFuel_terse p]) (by trop [info_letters_bound E])

/-- Beacon and passive letters, independent material from the
active letters. -/
@[internal] def backdrop (E : EC.Env) (b : Tile) (f : Fuel) : Keys E :=
  jointKeys (beaconKeys (frame b) 1) (reads (passive 1 (skipFuel f)))

theorem playBackdrop {f : Fuel} (p : f.OK) (b) : Playable (backdrop E b f) :=
  (playable_beacon E (by brief)).joint (playable (fun _ _ => by rw [reads_val]; exact passive_tuneful p))

theorem playTrial (a : Schema E) {f : Fuel} (p : f.OK) (b) :
    Playable (trialKeys a (skipFuel f) b 1) :=
  (playBackdrop p b).joint (playActive a p)

private theorem replayJoint (k l : Keys E) (o : ReadPerm E) :
    replay (jointKeys k l) o = jointKeys (replay k o) (replay l o) := by standardize; rfl

private theorem replayBeacon (b : Tile) (o : ReadPerm E) :
    replay (beaconKeys (frame b) 1) o = beaconKeys (frame b) o := by
  apply arr_ext; intro n
  rw [replay_eval, beaconKeys_val, beaconKeys_val]
  exact pull_precomp _ _ _ _ (fun _ => by standardize; rfl)

private theorem replayListen (a : Schema E) (o : ReadPerm E) (r t) :
    replay (listenKeys a 1 r t) o = listenKeys a o r t := by
  apply arr_ext; intro n
  rw [replay_eval, listenKeys_val, listenKeys_val]
  exact pull_precomp _ _ _ _ (fun _ => by standardize; rfl)

private theorem trialReplay (a : Schema E) (f : Fuel) (b : Tile) (o : ReadPerm E) :
    replay (trialKeys a f b 1) o = trialKeys a f b o := by
  rw [trialKeys,trialKeys,replayJoint,replayJoint,replayBeacon,
    show replay (reads (passive 1 f)) o = reads (passive o f) by standardize; rfl]
  cases f using Fuel.cases
  · rw [active_one,active_one,replayListen]
  rw [active_pair,active_pair,replayJoint,replayListen,replayListen]

end Bands

namespace Console
variable {A : Arena topS} {V : A.Obj} (c : Console E V)
open Bands Hearth

def packedBar : Keys E ⟶ᵢ Sheet E := opack (c.bar tickDepth)
private theorem packedBar_val (k) : packedBar c k = c.bar tickDepth k := by
  unfold packedBar; standardize; rfl

def headFmt : Tile ⟶ᵢ Keys E := opack fun b => beaconKeys (frame b) 1
private theorem headFmt_val (b) :
    headFmt (E:=E) b = beaconKeys (frame b) 1 := by
  unfold headFmt; standardize; rfl

def slotFmt : Schema E ⟶ᵢ Row ⟶ᵢ ℝˢ ⟶ᵢ Keys E :=
  opack fun a => opack fun r => opack (listenKeys a 1 r)

private theorem slotFmt_val (a : Schema E) (r t) : slotFmt a r t = listenKeys a 1 r t := by
  unfold slotFmt; standardize; rfl

open Classical in
def activeFmt : Schema E ⟶ᵢ FuelObj ⟶ᵢ Keys E :=
  opack fun a => opack fun (f : Fuel) =>
    let k := slotFmt a f.firstRow f.firstTime
    if f.Multiple then jointKeys k (slotFmt a f.lastRow f.lastTime) else k

private theorem activeFmt_val (a : Schema E) (f) : activeFmt a f = activeKeys a 1 f := by
  unfold activeKeys; rw [← slotFmt_val]
  dsimp only
  rw [← slotFmt_val]
  unfold activeFmt; standardize; rfl

/-- Internal table underlying trial points (`trial_recipe` for
semantics on OK fuel). -/
def enamelwork : Enamel E :=
  opack fun f => opack fun a => opack fun b =>
    packedBar c (jointKeys (jointKeys (headFmt b) (reads (passive 1 (skipFuel f))))
      (activeFmt a (skipFuel f)))

variable [Oven V]

theorem trial_recipe {f : Fuel} (ok : f.OK) (a b) :
    (c.urn c.enamelwork).trial f a b = c.rise (trialKeys a (skipFuel f) b 1) := by
  refine Eq.trans ?_ (c.word_bar (playTrial a ok b))
  refine congrArg c.coat ?_
  change c.enamelwork f a b = _
  rw [← packedBar_val,trialKeys,← headFmt_val,← activeFmt_val]
  unfold enamelwork; standardize; rfl

/-- Inset stability from snapped price comparison and leaf
TV stability. -/
theorem trial_whisper (a : Schema E) (b : Tile)
    {f : Fuel} (ok : f.OK) {r t} (hf : f.Has r t)
    (i : Col) (z : GridM E)
    (small : hushS.Mod (drift a r z ^ 2 * price E r t i)) :
    let x := (c.urn c.enamelwork).trial f a b
    x.Near gS (c.twist (advance (inset r i z)) x) := by
  dsimp only
  have terse : Terse (advance (inset r i z)) := by brief [grid_terse z]
  have w := playTrial a ok b
  rw [c.trial_recipe ok]
  unfold rise
  rw [c.twist_word (by brief) w]
  apply c.match_word (by trop) (by trop) w (replay_playable w (by brief))
  intro j _
  rw [trialReplay, ← show insetRead 1 r i z = advance (inset r i z) by rw [insetRead,mul_one]]
  have s : hushS.Mod (drift a r z ^ 2 * price E r (skipTime t) i) := by
    trop [skip_price (E:=E) r i (ok.cap hf), price_pos E r (skipTime t) i]
  obtain ⟨v,u,h⟩ := whisper_leaf a b 1 (skip_ok ok) (skip_has hf) i z s j
  exact ⟨v,by trop,h⟩
