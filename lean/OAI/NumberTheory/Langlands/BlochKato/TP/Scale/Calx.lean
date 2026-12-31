module

public import OAI.NumberTheory.Langlands.BlochKato.TP.IPCStir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Divide
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Select.Inter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Boarded

/-!
# Compatibility of mixing and scalar coefficients

Promotion intertwines the mixing actions. As a consequence, the
action of ordinary uniform reals stirs; on small row integers that come
from mixing, the row-scalar action is simply the induced action of those
mixes.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale
open Function Studio DC Filter
namespace Dust
variable {R : Type} [Ring R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {F : Fabric R (HD I K)}
variable {a : Dust F} {s : F.Spin}
variable {c : Set (HD I K)}

theorem Promotes.stirs
    {G : Fabric R (HD I K)} {b : Dust G} {s' : G.Spin} {g : a.Good c} {g' : b.Good c}
    {d : HZ} {r : HD I K} {f : F.Op G c r} {p : a.X.Op b.X c r}
    (pr : Promotes g g' d f p) (h : a.Stir s) (h' : b.Stir s')
    {m : I.Mix} (st : f.Stirs s s' m) :
    p.Stirs h.spinX h'.spinX m := by
  apply Fabric.Op.Stirs.of_spread
  intro hc t u e ht hu x
  obtain ⟨v, hv⟩ := (g.win t).exists_rep 1 x
  have hd := pr.den.mul Den.one
  have hh := h'.act_rep hc hu g' hd (pr.rep e .one hv)
  rw [st e ht hu] at hh
  exact hh.unique (pr.rep e .one (h.act_rep hc ht g .one hv)) hd

variable {g : a.Good c} {J : ℕ → Type} {ψ : Zrows J →+* F.Op F c 0}

theorem Select.uniform_stirs (r : Select g ψ) (h : a.Stir s) (d : HZ) (m) :
    (ψ (fun n _ => d.rep n)).Stirs s s m := by
  apply Fabric.Op.Stirs.of_spread
  intro hc t u e ht hu x
  have tu : t ≤ u := (add_zero t).ge.trans e
  rw [← Fabric.Op.post _ (add_zero t).le tu, Hom.comp_f,
    LinearMap.comp_apply, LinearMap.comp_apply, s.act_up tu hc ht hu]
  rw [← Fabric.Op.diag, r.uniform, h.act_hz hc ht]

theorem Select.const_stirs (r : Select g ψ) (h : a.Stir s) (x : ℝ) (m) :
    (r.act (Aqp.const J x)).Stirs h.spinX h.spinX m := by
  let d : HZ := uf.cls (fun n => ⌊(q n : ℝ) * x⌋)
  have hd : Round Q (fun n _ => d.rep n) (Aqp.const J x) := by
    obtain ⟨den, err⟩ := Round.floor_round (Aqp.const J x)
    refine ⟨den, fun a => ?_⟩
    rw [a.eval_repeat]
    specialize err a
    rw [show Round.floor (Aqp.const J x) = (fun n _ => ⌊(q n : ℝ) * x⌋) from rfl,
      a.eval_uniform] at err
    exact err
  exact (r.promotes hd).stirs h h (r.uniform_stirs h d m)

section
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {G : Fabric R T} {b : Dust G} {φ : Zrows J →+* G.A.End} (r : b.Row φ)

/-- Action of the row scalars by operators on X. -/
def Row.coef : Aqp J →+* b.X.Op b.X ∅ 0 :=
  (r.select r.toOK.good_empty).act

theorem Row.coef_cut {S : Set T} (g : b.Good S) (x) :
    (r.coef x).cut (Set.empty_subset S) = (r.select g).act x :=
  Select.act_restrict _ _ (G.covers_subset (Set.empty_subset S)) _
    (fun z => r.token_restrict z _) x

theorem Row.coef_promotes {S : Set T} (g : b.Good S) {d z x} (e : Round d z x) :
    Promotes g g d (r.token S z) ((r.coef x).cut (Set.empty_subset S)) := by
  rw [r.coef_cut g]
  exact (r.select g).promotes e

end

variable {φ : Zrows J →+* F.A.End}

theorem Row.coef_const_stirs (r : a.Row φ) (h : a.Stir s) (x : ℝ) (m) :
    (r.coef (Aqp.const J x)).Stirs h.spinX h.spinX m :=
  Select.const_stirs _ h x m

private theorem op_congr {m m' : F.A.End} {d : HD I K}
    (h : F.Carries F m d) (k : F.Carries F m' d) (e : m = m') :
    h.op c = k.op c := by cases e; rfl

variable (r : a.Row φ) (h : a.Stir s) {z : Zrows J}
variable (p : Zrows I) (hp : Batch.QEntries p) (e : φ z = s.mix (I.diag p hp))
include e

theorem Row.token_single :
    r.token ∅ z = s.single p hp := by
  rw [r.token_eq]
  exact op_congr _ _ e

theorem Row.coef_single {x : Aqp J} (hz : Round 1 z x) :
    r.coef x = h.spinX.single p hp := by
  refine ((r.select _).promotes hz).unique ?_
  rw [r.token_single p hp e]
  exact (h.wand (I.diag p hp)).promotes r.toOK.good_empty
    (s.acts_all _ (fun _ => .diag p hp))

theorem Row.bridgeOp_single (hz : Thin z) :
    r.bridgeOp hz c =
      (h.spinBridge.single p hp).cut (Set.empty_subset c) := by
  unfold Fabric.Op.cut Fabric.Spin.single
  rw [Fabric.Carries.restrict_op]
  unfold bridgeOp
  apply op_congr
  change (r.wand hz).liftBridge = (h.wand _).liftBridge
  congr 1

end Dust

variable {J : ℕ → Type} {z : Zrows J}

theorem Selector.eval_intRows (a : Selector J) (z : Zrows J) :
    a.eval (fun n i => (z n i : ℝ)) = (a.eval z).intReal := by
  rw [a.eval_def, a.eval_def]
  ultra [a.large] with n hn
  rw [a.fn_eq hn, a.fn_eq hn]

namespace Batch.QEntries

def castRows (h : Batch.QEntries z) : Aqp J :=
  ⟨fun n i => (z n i : ℝ), mem_Aqp.mpr ((Selector.test_qp _).mpr (by
    obtain ⟨c, hc, k⟩ := h
    exact ⟨uf.cls c, hc, by
      filter_upwards [UFrame.Germ.rep_cls (U := uf) c, k] with n e hn i
      rw [e]
      exact hn i⟩))⟩

theorem roundRows (h : Batch.QEntries z) : Round 1 z h.castRows := by
  refine ⟨.one, fun a => ?_⟩
  dsimp [castRows]
  rw [a.eval_intRows, intReal_one, div_one, sub_self, mul_zero]
  exact qp_zero

theorem thin (h : Batch.QEntries z) : Dust.Thin z := by
  intro a
  rw [← a.eval_intRows]
  exact mem_Aqp.mp h.castRows.property a

end Batch.QEntries

namespace Dust
variable {R : Type} [Ring R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {F : Fabric R (HD I K)}
variable {a : Dust F} {s : F.Spin}
variable {c : Set (HD I K)} {t : HD I K}
variable {φ : Zrows I →+* F.A.End}

/-- At a good cut and input twist with positive-degree vanishing, feedback
divisibility ascends from raw to bridge. -/
theorem Row.act_divide (r : a.Row φ) (h : a.Stir s)
    (pos : F.Pos) {Use} (b : a.Boarded Use)
    (reg : ∀ G, Use G → G.Reg c)
    (van : ∀ G, Use G → (G.slot c t).Van 1)
    {q} (hq : Batch.QEntries q) (diag : φ q = s.mix (I.diag q hq))
    (hq' : Factor q) {m} (w : a.Wand m) {fee} (k : F.Carries F m fee)
    {u} (e : t + fee ≤ u)
    (v : ∀ x, ∃ y, (k.map c e).H 0 x = (s.act (I.diag q hq) c u).H 0 y) :
    ∀ x, ∃ y, ((w.carriesBridge k).map c e).H 0 x =
      (h.spinBridge.act (I.diag q hq) c u).H 0 y := by
  have g := b.good reg
  have big := g.gate_epi t 0 (b.piece_van van b.toOK.elig_axle)
  rw [s.act_single, ← r.token_single q hq diag, Fabric.Op.cut,
    r.token_restrict, r.token_diag] at v
  rw [h.spinBridge.act_single, ← r.bridgeOp_single h q hq diag hq.thin]
  exact r.divide g (pos.slot c u) big hq.thin hq' w k e v

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
