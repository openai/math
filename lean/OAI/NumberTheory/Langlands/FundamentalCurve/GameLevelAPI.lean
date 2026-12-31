module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Game
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.BinaryResults
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Workshop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Wired

/-!
# Game API (without horizon)

Use together with the score APIs (HaveLevelScores etc),
HaveGeometry, HaveCylRules. `HaveGame` supplies:
* `L.denoms.Laws`, `L.denoms.Workshop`, `L.selection`: gates &
  binary selection including residue compatibility.
* `L.configured`, `L.bg_iff`, `L.empty_bg`: the game uses the prescribed
  backgrounds at each word.
* `L.amplifies`, `L.hasClear`.
* `L.operators : L.game.OperatorRules L.score`: bounds and unary
  configurations.
* At full level: `L.game.GraphRules`.

`fc:binary:selection` (4), i.e. horizon, is a separate API.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

class Table (L : T.Level) : Prop where
  denoms_laws : L.denoms.Laws
  configured : L.denoms.Configured L.frame
  amplifies (c) : L.frame.Amplifies (L.game.stage c)
  hasClear {c : Context L.ground.Z} : 0 < c.n → L.frame.HasClear (L.game.stage c)
  operators : L.game.OperatorRules L.score

class Playing (L : T.Level) : Prop extends L.Table where
  selection : L.denoms.Selection
  workshop : L.denoms.Workshop

attribute [instance] Table.denoms_laws Playing.workshop

export Table (configured amplifies operators hasClear)
export Playing (selection)

variable (L : T.Level) [L.Table]

/-- The background at each word is exactly as prescribed by
`fc:topos:operators`. -/
theorem bg_iff {c : Context L.ground.Z} (hc : 0 < c.n) (w : B.pool.Word)
    (f : c.Pose → Mor w.baseObj w.baseObj) :
    (fun p => B.put w (f p)) ∈ (L.game.stage c).bg w.rows ↔ L.denoms.Background c f :=
  (L.configured).put_iff hc w f

theorem empty_bg {c : Context L.ground.Z} (hc : c.n = 0) (I) :
    (L.game.stage c).bg I = ⊥ :=
  (L.configured).empty hc I

end Tower.Level

class HaveGame : Prop where
  playing {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.Playing
  graphs {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] : (Tower.Level.full (T := T)).game.GraphRules

attribute [instance] HaveGame.playing HaveGame.graphs

end OAI.NumberTheory.Langlands.FundamentalCurve
