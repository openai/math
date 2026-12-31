module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Intake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Gilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex.Cord
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pier
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionTuple
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SectorPeak
public import OAI.NumberTheory.Langlands.LatticeModifications.Discharge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.PeakBody.PeakSkiff
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Gilt.CordPull
import OAI.NumberTheory.Langlands.LatticeModifications.Cap

/-! # Paying for masks in product towers -/

/-! ## Pebble: Shared manipulation of the slate prices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

open AG Space _root_.CategoryTheory GD ECy

variable {R : Roster} {S : Shape R} {c : S.Center}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E]
  {T : Trait S} {n : ℕ+} {L : c.Latch T n}
  {J : c.Codex}

section
omit [ChainOrientation R.p R.k R.n R.E]

structure Slate (L : c.Latch T n) (J : c.Codex) extends L.Gilt J where
  stripe : Stripe L.cloak.q (L.M.farm.deposit S.dim θ) y
  tiled : L.M.lug.gd.Tiled
  base : L.M.lug.gd.TileBase

lemma exists_slate
    [Brooke.Bay R] [LandAPI S] [ChartedAPI R.k] [TileAPI R.k]
    (g : L.Gilt J) (high : (Layer.plain S L.level).Gilded) :
    Nonempty (L.Slate J) := by
  have : NeZero L.level := ⟨Nat.ne_zero_of_lt L.pos⟩
  obtain ⟨t,b⟩ := Model.screen_tiles L.pol high
  exact ⟨⟨g,⟨(Model.surface L.pol.toValid).chart,L.cloak.surface.chart,
    g.dim,L.cloak.q_closed,g.clip⟩,t,b⟩⟩

end

variable (L) {P : Payload R.k} (B : Fuselage S L.level P)
  (v : (S.Panel → ℝ) × ℝ)

abbrev pebble : L.M.lug.gd.lineR := L.thread v.1 + v.2 • L.tip

abbrev ore : (B.planeG L.M.lug).lineR :=
  linePull (B.planeAct L.M.lug).map (L.pebble v)

namespace Slate

variable {L} (j : L.Slate J) (D : S.Batan)

lemma embeds :
    linePull j.act (J.trimCord D v) =
      linePull L.cloak.q_equivariant.map (L.pebble v) :=
  j.pull_trimCord D v

set_option backward.isDefEq.respectTransparency.types false in
lemma ore_fork :
    linePull (B.forkMap L.cloak.qHom) (L.ore B v) =
      linePull (B.planeAct L.cloak.Q).map (linePull j.act (J.trimCord D v)) := by
  rw [ore, j.embeds, ← linePull_trans, ← linePull_trans]
  exact LinearMap.congr_fun (linePull_eq_of_arr _ _ rfl) _

include j

variable [ChartedAPI R.k] [TileAPI R.k]

lemma embeds_port : linePull j.act (J.trimCord D v) ∈ Cup.port _ := by
  rw [j.embeds]
  exact Cup.port_pull (j.tiled.mem_port j.base _) _

omit [ChainOrientation R.p R.k R.n R.E] in
lemma ore_port : L.ore B v ∈ Cup.port _ :=
  Cup.port_pull (j.tiled.mem_port j.base _) _

end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuselage.Load
open AG Space _root_.CategoryTheory GD

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)]
  {S : Shape R} {A : Ordnance S} {O K : Layer S}
  {c : S.Center} {n : ℕ+} {L : c.Latch A.T n}
  {P : Payload R.k} {B : Fuselage S L.level P}
  {X : A.Cell K} {N : Farm O} {W : N.Skiff P}
  {a : N.Map X.farm} {q : X.Over L.M} (g : B.Load W a q)

lemma carry_ore (v) :
    g.carry (L.ore B v) = N.hrz v.1 - v.2 • N.cl (a.transplant.fee (L.cloak.face q)) := by
  let x : L.M.lug.gd.lineR := L.thread v.1
  let z : L.M.lug.gd.lineR := L.tip
  change g.carry (linePull (B.planeAct L.M.lug).map (x + v.2 • z)) = _
  rw [map_add,map_smul,map_add,map_smul]
  unfold x z
  rw [g.carry_thread,g.carry_tip,smul_neg,sub_eq_add_neg]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuselage.Load

end

/-! ## Dust: The payout on a bare slate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.ECy

open Space _root_.CategoryTheory

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
  [ChartDimAPI k] [ECyAPI k] {X Y : Space k} {f : Y ⟶ X}

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
lemma push_cap_pt [IsIso f]
    (s : IsPullback (toPt Y) f (𝟙 _) (toPt X))
    (hx : Charted X) (hy : Charted Y)
    (dy : DimLE Y n) (z : ECy X n) :
    push f (cap ((Op.unit _).base s) n z) = z := by
  have e : ((Op.unit _).base s).HasDegree (n-n) := by
    rw [sub_self]
    exact (Op.HasDegree.one _).base _
  apply ECy.ext
  intro U u hu
  have := hu.good
  have t : IsPullback (u ≫ inv f) (𝟙 _) f u := .of_vert_isIso ⟨by simp⟩
  rw [eval_push (PQPProper.of_isIso f) hu t,
    eval_cap hx hy (PQPRep.of_isIso f) dy e hu t, Op.base_act]
  change BM.push _ ((Op.unit _).act (.id_vert (toPt U)) _) = _
  rw [Op.unit_act, BMLaws.push_id]

end OAI.NumberTheory.Langlands.AG.ECy

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuselage

open AG Space _root_.CategoryTheory GD ECy
open Payload

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)]
  {l : ℕ} (B : Fuselage S l (bare R.k))

def solo (S : Shape R) (h : 1 ≤ (l : ℕ∞)) : Fuselage S l (bare R.k) :=
  ⟨h,(Action.trivial _).rightConst _⟩

def soloLoad
    {A : Ordnance S} {O K : Layer S}
    {X : A.Cell K} {N : Farm O} (W : N.Skiff (bare R.k))
    {M : Model (.plain S l) A.T} (a : N.Map X.farm) (q : X.Over M) :
    B.Load W a q :=
  ⟨(B.jetAct M.lug (q.high a)).viaTurn (q.aft_eqv a).map _ (fun _ => rfl),rfl⟩

variable [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [ECyAPI R.k] [Cup.API R.k] [S.WeightLaw]

lemma fold [NeZero l]
    (p : (bare R.k).Valid)
    {Z : Lug S l} (z : Z.Surface) (hd : DimLE Z.space B.altitude)
    {ls : List Z.gd.lineR} (port : ∀ x ∈ ls, x ∈ Cup.port _)
    (y : ECy Z.space B.altitude) :
    (S.rawDegree l).cup.app (B.planeG Z) (B.vector Z)
        (ls.map (linePull (B.planeAct Z).map)) (B.planeCap Z y) =
      (S.rawDegree l).cup.app Z.gd Z.map ls y := by
  let f : B.plane Z ⟶ Z.space := prod.fst
  have : IsIso f := ⟨prod.lift (𝟙 _) (toPt _),rfl,rfl⟩
  have chart := (B.plane_stage p z).charted
  have dim := Charted.dimLE_etale chart z.chart (ChartedAPI.etale_isIso f) hd
  have e : ECy.push f (B.planeCap Z y) = y :=
    ECy.push_cap_pt (f := f) (prod.isPullback _ _).flip z.chart chart dim y
  exact ((S.weight l).valid.laws.push z.stage hd chart dim (.of_isIso f)
    (B.planeAct Z).map (.action _) port (B.planeCap Z y)).symm.trans
    (congrArg ((S.rawDegree l).cup.app Z.gd Z.map ls) e)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fuselage

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Slate

open AG Space _root_.CategoryTheory GD

variable {R : Roster} {S : Shape R} {c : S.Center}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E]
  {T : Trait S} {n : ℕ+} {L : c.Latch T n}
  {J : c.Codex}
  [ChartDimAPI R.k] [ECyAPI R.k] [Cup.API R.k] [S.WeightLaw]
  [Brooke.Bay R] [TileAPI R.k]
  [JetOrientation R.p R.k R.n R.E] [ChowPointAPI R.k]
  [ArenaLaws R] [TrimOrientLaws R] [AngleLaw R]
  [S.ExhibitLaw] [S.Nominal]

lemma bare_table (j : L.Slate J) (D : S.Batan)
    (B : Fuselage S L.level (Payload.bare R.k))
    (p : (Payload.bare R.k).Valid)
    {ls} (hl : List.length ls = S.dim) :
    earning B j.y (ls.map (L.ore B)) = (J.form D).table ls := by
  have : NeZero L.level := ⟨Nat.ne_zero_of_lt L.pos⟩
  let li := ls.map (J.trimCord D)
  have port : ∀ x ∈ li, linePull j.act x ∈ Cup.port _ := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact j.embeds_port v D
  have list : (ls.map (L.ore B)).map (linePull (B.forkMap L.cloak.qHom)) =
      (li.map (linePull j.act)).map (linePull (B.planeAct L.cloak.Q).map) := by
    simp_rw [li,List.map_map,Function.comp_def,j.ore_fork B _ D]
  rw [earning,list,B.fold p L.cloak.surface j.stripe.ydim,J.form_table _ hl]
  · exact S.exhibit j.fits J.sq j.sq J.pqp J.dim J.proper J.cart L.cloak.Q.cart
      j.act j.arr li (by simp [li,hl]) port _ (J.stain_list D ls) J.op
      (by rw [sub_self]; exact J.degree) rfl j.y j.eval
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact port v hv

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Slate

end

/-! ## Flight: The payout on a flying slate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

open AG Space GD _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {c : S.Center}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {n : ℕ+} {T : Trait S} {f : Fan S} (K : f.Glider)
  (L : c.Latch T n)

abbrev wing : Fuselage S L.level f.payload :=
  ⟨L.high,K.rudder⟩

abbrev wingXi : ((L.wing K).planeG L.M.lug).lineR :=
  K.tip ((L.wing K).floor L.M.lug)

section Lift

variable {A : Ordnance S} {L : c.Latch A.T n} {X : A.Rig} {Y : A.PeakBody f}

lemma lift_wing (hk : K.Valid)
    (d : X.Dock Y) (q : X.cell.Over L.M) (h : Y.Dorsal) :
    ∃ g : (L.wing K).Load Y.skiff d.phi q, g.carry (L.wingXi K) = Y.P.xi := by
  let B := L.wing K
  let F := B.floor L.M.lug
  let s := q.aft_eqv d.phi
  let t := L.M.lug.twist_equivariant (r := Y.O.reed) (q.high d.phi)
  have e : s.map.arr ≫ (t.map.trans F).arr = Y.one.arr := by
    change _ ≫ t.map.arr ≫ F.arr = _
    rw [← Category.assoc, s.arr_comp t (q.relay d.phi).equivariant rfl]
    have E := (q.relay d.phi).arr_low L.high
    erw [L.M.special.lowMap_arr] at E
    exact E
  obtain ⟨G,a,b⟩ := hk.lift_self (t.map.trans F) Y h s.map e
  refine ⟨⟨G,a⟩, ?_⟩
  have p : linePull (B.downMap L.M.lug (r := Y.O.reed) (q.high d.phi)) (L.wingXi K) =
      K.tip (t.map.trans F) :=
    K.pull_tip t.map (U := F) rfl
  exact (congrArg (linePull G) p).trans b

end Lift

abbrev airPrice (v : (S.Panel → ℝ) × ℝ) (z : ℝ) :=
  L.ore (L.wing K) v + z • L.wingXi K

variable [ChartChow R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChartedAPI R.k] [TileAPI R.k]
  {J : c.Codex} {L} (j : L.Slate J)

include j in
lemma Slate.air_port (hk : K.Valid) (x : ((L.wing K).planeG L.M.lug).lineR) :
    x ∈ Cup.port _ := by
  obtain ⟨t,b⟩ := hk.tile ((L.wing K).floor L.M.lug) j.tiled j.base
  exact t.mem_port b _

open Ribbon

lemma Slate.air_pay [ChainOrientation R.p R.k R.n R.E]
    (D : S.Batan) (pos : ∀ i, 0 < S.panelDim i)
    (hk : K.Valid) (peak : K.SectorPeak)
    (v) {z} (hz : 0 ≤ z) :
    earning (L.wing K) j.y
        (List.replicate (L.wing K).loadDim (L.airPrice K v z)) /
          (L.wing K).loadDim.factorial =
      charge S.panelDim f.speed (fun i => (xi S i,0)) (J.form D) v z := by
  let B := L.wing K
  let H := L.cloak.qHom
  let F := B.floor L.cloak.Q
  let bill : (B.planeG L.cloak.Q).lineR :=
    linePull (B.planeAct L.cloak.Q).map (linePull j.act (J.trimCord D v)) + z • K.tip F
  have e : linePull (B.forkMap H) (L.airPrice K v z) = bill := by
    have ep : linePull (B.forkMap H) (L.wingXi K) = K.tip F :=
      K.pull_tip H.eqv.map (B.fork_arr H)
    rw [airPrice,map_add,map_smul,ep,j.ore_fork B v D]
  have port : bill ∈ Cup.port _ := by
    rw [← e]
    exact Cup.port_pull (j.air_port K hk _) _
  rw [earning,List.map_replicate,e,
    ← J.pay_cap D _ _ _ _ (fun _ h => J.form_table D h)]
  have : NeZero L.level := ⟨Nat.ne_zero_of_lt L.pos⟩
  have ht : B.trimDim = L.size + S.dim := by
    change _ + ((S.dim + S.dim : ℕ) : ℤ) = _
    rw [Nat.cast_add,← add_assoc]
  exact peak.cup j.fits pos J.sq j.sq J.pqp J.dim J.proper J.cart L.cloak.Q.cart
    j.act j.arr _ _ (J.stain_trimCord D v) J.op (by rw [sub_self]; exact J.degree)
    rfl j.y j.eval ht D hz port

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

end
