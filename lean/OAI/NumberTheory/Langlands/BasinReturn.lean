module

public import OAI.NumberTheory.Langlands.Pontoon
public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Algebra
import OAI.NumberTheory.Langlands.AG.Gleam
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.PerfectionPullback

/-!
# Extending an exhibit

Add a proper flat family, trivialized on the raw atlas.  The raw stage uses
a perfect model of the fibre; push through the equivalence before applying
`SkinAPI`. The arena area is computed using ordinary flat orientations,
not their perfect-model substitutes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open AG AG.Space _root_.CategoryTheory

namespace Payload

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

/-- A comparison with an ordinary flatly-oriented fibre. -/
structure Mold (P : Payload k) (p : ℕ) {W : Space k} (v : P.space ⟶ W) : Prop where
  perfect : PerfectEquiv p v
  flat : BFlat W.toPt P.dim
  be : BEquiv v
  op_eq : P.op = (flatOp W.toPt).thenAs be.op (show v ≫ _ = toPt _ from rfl)

variable {P : Payload k} {p : ℕ} {W : Space k} {v : P.space ⟶ W}

lemma Mold.push_prod [FlatBasic k] (hv : P.Mold p v)
    {Y : Space k} [Good Y] (x : CH Y) :
    push (prod.map (𝟙 Y) v) ((P.prodOp Y).eval x) =
      (flatOp (prod.fst (Y := W))).eval x := by
  have s := (prod.isPullback Y W).flip
  rw [← flatOp_base hv.flat s]
  rw [prodOp, hv.op_eq]
  exact ((flatOp _).push_eq_iff hv.flat.rep hv.be _ s (prod.map_snd_pb Y v)
    (show prod.map (𝟙 Y) v ≫ prod.fst = prod.fst from rfl)
    (prod.isPullback ..).flip _ _).mpr rfl

end Payload


lemma _root_.OAI.NumberTheory.Langlands.AG.BFlat.add_dim {k : Type} [Field k] [ChowBM k]
    [Biv (Space k)] [Orientation k] [FlatCyclesAPI k]
    {X Y : Space k} [Good X] {f : Y ⟶ X} {m n : ℕ}
    (hf : BFlat f m) (hd : DimLE X n) :
    DimLE Y ((n + m : ℕ) : ℤ) := by
  have := hf.rep.source
  rw [DimLE, dimBound_natCast, dim_le_nat (CycleAPI.dim_finite X)] at hd
  rw [DimLE, dimBound_natCast, dim_le_nat (CycleAPI.dim_finite Y), Nat.cast_add]
  intro y _
  exact (hf.dim_le y).trans (add_le_add_left (hd (Set.mem_univ _)) _)

namespace Shape.Basin
open GD Vol

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)]
  [ChainOrientation R.p R.k R.n R.E] [ChernAPI R.k]
variable {l : ℕ} [NeZero l]
variable [ChartedAPI R.k] [S.Veranda] [ChartChowAPI R.k] [FlatCyclesAPI R.k]
variable {h : S.Fits 1 l} (D : Basin h)

/-- Comparison after pushing to the ordinary product. -/
lemma eval_swell {P : Payload R.k} (hp : P.Valid)
    {W : Space R.k} {v : P.space ⟶ W} (hv : P.Mold R.p v)
    {Z : Space R.k} {a : Z ⟶ D.Z} {w : D.Y ×ₛ W ⟶ Z}
    (s : IsPullback prod.fst w (D.u ≫ D.w) a)
    (flat : BFlat a P.dim)
    {n : ℤ} (hn : n = D.n + P.dim)
    [Good (S.atlas l)] :
    push (prod.map (𝟙 D.Y) v) (ECy.eval (𝟙 _) (P.swell n D.y)) =
      ((D.α.thenOp (flatOp a)).base (s.paste_horiz (D.s.paste_vert D.sq)).flip).eval
        ((S.atlasOp l).eval (ptClass _)) := by
  have := D.cy.good
  rw [hp.eval_swell D.cy hn, hv.push_prod, D.eval]
  rw [Op.thenOp, Op.thenAs_base _ _ D.proper.rep flat.rep (D.s.paste_vert D.sq).flip s.flip rfl,
    Op.thenAs_eval _ _ _ (flat.rep.base s.flip), flatOp_base flat]

variable [S.SkinAPI] {K : S.Pontoon}


lemma return_of_flat (hp : K.payload.Valid)
    {W : Space R.k} {v : K.payload.space ⟶ W}
    (hv : K.payload.Mold R.p v)
    {Z X : Space R.k} {a : Z ⟶ D.Z} {q : X ⟶ D.X}
    {w : X ⟶ Z} (sq : IsPullback q w D.w a)
    {u : D.Y ×ₛ W ⟶ X} (s : IsPullback prod.fst u D.u q)
    (flat : BFlat a K.payload.dim) (ha : BProper a)
    {G : GD X} {Q : G.Map D.G q} (cQ : Cup.Cart Q)
    (U : (D.sky K).gd.Map G (prod.map (𝟙 _) v ≫ u))
    (e : U.arr ≫ Q.arr = (D.sky K).map.arr ≫ D.U.arr)
    {ξ : K.rudder.gd.lineR} {c : RA Z} (x : G.lineR)
    (eu : linePull U x = K.rudder.lineWhisker D.low ξ)
    (ew : G.stain x = RA.pull w c) :
    D.Return K ξ (RA.area S.arenaOrient (RA.integral D.α
      (RA.integral (flatOp a) (dp (D.d + K.payload.dim) (RA.pull a D.b + c))))) := by
  intro n hn hbill
  have := D.cz.good
  let P := (D.sky K).map
  let x' := linePull Q D.x + x
  let N := D.d + K.payload.dim
  let α := D.α.thenOp (flatOp a)
  have hα : α.HasDegree ((S.dim : ℤ) - N) := by
    rw [show (S.dim : ℤ) - N = (S.dim - D.d : ℤ) + -(K.payload.dim : ℤ) by unfold N; omega]
    exact D.ha.thenAs flat.degree rfl
  have pα := ha.comp D.proper
  have cP : Cup.Cart P := .action _
  have cY := hp.prodPQP D.cy
  have e' : (P.trans D.P).arr ≫ (S.bridgeMap h).arr = U.arr ≫ (Q.trans D.F).arr := by
    change (P.arr ≫ D.P.arr) ≫ _ = U.arr ≫ Q.arr ≫ D.F.arr
    rw [Category.assoc, D.e, ← Category.assoc, ← Category.assoc U.arr, e]
  have ex : D.bill K ξ = linePull U x' := by
    have hpull := linePull_eq_of_arr (U.trans Q) (P.trans D.U) e
    unfold x'
    rw [map_add, ← linePull_trans, hpull, linePull_trans, eu]
    rfl
  have eb : ((List.replicate N x').map G.stain).prod = RA.pull w ((RA.pull a D.b + c) ^ N) := by
    rw [List.map_replicate, List.prod_replicate]
    unfold x'
    rw [map_add, stain_pull, D.hb, ew, ← RA.pull_comp, sq.w, RA.pull_comp, map_pow, map_add]
  have port (b) (hb : b ∈ List.replicate N x') : linePull U b ∈ Cup.port (D.sky K).gd := by
    rw [(List.mem_replicate.mp hb).2, ← ex]
    exact hbill

  have hn' : n = S.overhead l + (N : ℤ) := by
    rw [hn, D.hn, add_assoc, ← Nat.cast_add]
  have eqn := SkinAPI.cup (m := 1) h (sq.paste_horiz D.sq) (s.paste_horiz D.s)
    (hv.perfect.base (prod.map_snd_pb D.Y v)) cY
    (flat.add_dim D.hd) pα (cQ.trans D.cF) (cP.trans D.cP) U rfl rfl e'
    _ (by rw [List.length_replicate]) port _ eb α hα hn' (K.payload.swell n D.y)
    (fun {_} => D.eval_swell hp hv (s.paste_vert sq) flat hn)
  rw [ex, ← List.map_replicate, eqn]
  rw [dp, map_smul, map_smul, map_smul, smul_eq_mul, div_eq_inv_mul]
  unfold α
  rw [Op.thenOp, RA.integral_thenAs _ _ D.proper ha]

end Shape.Basin
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
