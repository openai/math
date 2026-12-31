module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Award.RetentionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch.PitchRelay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch.PitchInitial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pitch.PitchScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Plus
public import OAI.NumberTheory.Langlands.Resizes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrintProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.JunctionOps

/-! # Common divisions of retained profiles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Carry Selection

section
variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}

namespace Arith.RowBridge

variable {A B C D : ∀ i, Row (R i).B} {X Y Z W : Row S.B}

lemma Akin.inverse {a : RowBridge p A X} {b : RowBridge p B Y}
    {e : ∀ i, (A i).Iso (B i)} {f : X.Iso Y} (h : a.Akin b e f) :
    b.Akin a (fun i => (e i).symm) f.symm := by
  obtain ⟨g,hg⟩ := b.lifting a (fun i => (e i).symm)
  have eq := (h.trans hg).agree a.akinRefl (fun i => (e i).self_trans_symm)
  have r : f.symm = g := by
    have assoc : (f.symm.trans f).trans g = f.symm.trans (f.trans g) :=
      GA.seq_assoc (G := Row.core _) _ _ _
    rw [← Row.Iso.trans_refl f.symm, ← eq, ← assoc,
      Row.Iso.symm_trans_self, Row.Iso.refl_trans]
  exact r ▸ hg

lemma akinMix (a : RowBridge p A X) (b : RowBridge p B Y)
    (c : RowBridge p C Z) (d : RowBridge p D W) :
    ((a.prod b).prod (c.prod d)).Akin ((a.prod c).prod (b.prod d))
      (fun _ => GA.mix4 (G := Row.core _) ..) (GA.mix4 (G := Row.core _) ..) :=
  (a.akinAssoc ..).trans ((a.akinRefl.mul
    ((b.akinAssoc ..).inverse.trans (((b.akinBraid _).mul d.akinRefl).trans
      (c.akinAssoc ..)))).trans (a.akinAssoc ..).inverse)

end Arith.RowBridge

lemma Carry.exists_bin {G : SG} {A B C : ∀ i, Regs G (R i)} {X Y Z : Regs G S}
    (a : Junction p A X) (b : Junction p B Y) (c : Junction p C Z)
    (w : ∀ i, SGBin (A i).toSGFun (B i).toSGFun (C i).toSGFun) :
    ∃ v : SGBin X.toSGFun Y.toSGFun Z.toSGFun, ∀ L,
      ((a.row L).prod (b.row L)).Akin (c.row L) (fun i => (w i).iso L) (v.iso L) := by
  choose s h using fun L => ((a.row L).prod (b.row L)).lifting (c.row L)
    (fun i => (w i).iso L)
  exact ⟨{
    app := s
    natural e := (((a.iso e).mul (b.iso e)).trans (h _)).agree
      ((h _).trans (c.iso e)) fun i => (w i).natural e
    mul L M := (((a.mul L M).mul (b.mul L M)).trans (h _)).agree
      (((a.row L).akinMix ..).trans (((h L).mul (h M)).trans (c.mul L M))) fun i => (w i).mul L M
    unit := ((a.unit.mul b.unit).trans (h _)).agree
      ((RowBridge.one p).akinLeft.trans c.unit) fun i => (w i).unit }, h⟩

end

namespace Pitch
open Digit

variable [HaveSun]

structure Concord (o : OrdFrame) {B : Base} (F : PosReal → Regs o.kit.groupoid B.R)
    (m : Marking B) where
  mix : Mixer F
  see (t) (p : Nat.Primes) (D : o.replica) [∀ i, PPower p (D.seq i)] :
    Slots p D → (B.prime p).system ((F t).row D.obj.lab)
  plays (t) (p : Nat.Primes) (D : o.replica) [∀ i, PPower p (D.seq i)] :
    Plays (profile p D t) (o.digit p D).std (see t p D)
  playsOn (t) (p : Nat.Primes) (D : o.replica) [∀ i, PPower p (D.seq i)] {S V u} :
    Study.Domain S V → BranchMovesOn o.digitScale S V u →
    Played m (see t p D) S V u
  divides (p : Nat.Primes) (D : o.replica) [∀ i, PPower p (D.seq i)] (i) :
    Divides mix (B.prime p).system (fun t => see t p D i)

variable {o : OrdFrame} {B : Base}

theorem initial [Full B.R] [Digit.API] {T : PlaceTower} {C : GField → ℝ}
    {X : BX.Ordinary B T C o} {m : Marking B}
    (h : X.Correct) (tests : X.PrintedMoves m) (div : X.Plus) :
    ∃ z : Concord o X.lift.regs m,
      ∀ t (p : Nat.Primes) (D : o.replica) [∀ i, PPower p (D.seq i)],
        z.see t p D = X.printed t p D := by
  obtain ⟨w,hw⟩ := div
  exact ⟨{
    mix := w
    see t p D _ := X.printed t p D
    plays t p D _ := plays_ord p D t h
    playsOn t p D _ _ _ _ d b := played_ord p D t tests d b
    divides p D _ := h.divides_printed hw p D }, fun _ _ _ _ => rfl⟩

theorem onward [Enamel] {I : Type} {U : UFrame I} {A : I → Base}
    (r : Base.Relay U A B) [∀ i, Full (A i).R]
    {F : ∀ i, PosReal → Regs o.kit.groupoid (A i).R}
    {G : PosReal → Regs o.kit.groupoid B.R}
    (j : ∀ t, Junction r.p (fun i => F i t) (G t))
    {m : ∀ i, Marking (A i)} (hm : ∀ i, (m i).Sound)
    (u : ∀ i, Concord o (F i) (m i)) :
    ∃ v : Concord o G (maxPlace r m),
      (∀ t (p : Nat.Primes) (D : o.replica) [∀ i, PPower p (D.seq i)] (k),
        (r.prime p).Placed ((j t).row D.obj.lab)
          (fun i => (u i).see t p D k) (v.see t p D k)) ∧
      ∀ {a b t : PosReal} (h : a.val + b.val = t.val) L,
        (((j a).row L).prod ((j b).row L)).Akin ((j t).row L)
          (fun i => ((u i).mix h).iso L) ((v.mix h).iso L) := by
  choose w akin using fun {a b t : PosReal} (h : a.val + b.val = t.val) =>
    exists_bin (j a) (j b) (j t) (fun i => (u i).mix h)
  choose see play loc using fun t (p : Nat.Primes) (D : o.replica) [pp : ∀ i, PPower p (D.seq i)] =>
    place r (fun i => (u i).plays t p D) ((j t).row _)
  refine ⟨{
    mix := w
    see := see
    plays := play
    playsOn t p D _ _ _ _ d h := played_place r (fun i => (u i).plays t p D)
      (play ..) (loc t p D) m hm d (fun i => (u i).playsOn _ _ _ d h)
    divides := ?_ }, loc, akin⟩
  intro p D _ k a b t h
  exact (((loc a p D k).loc.mul (loc b p D k).loc).act (akin h _)).agree
    (loc t p D k).loc (.of_forall fun i => (u i).divides p D k h)

section
open Persistence
variable {F : PosReal → Regs o.kit.groupoid B.R}
    (c : PosReal) {m : Marking B}

omit [HaveSun] in
lemma prior_eq {a b t : PosReal} (h : a.val + b.val = t.val) :
    (prior c a).val + (prior c b).val = (prior c t).val :=
  (add_div ..).symm.trans (congrArg (· / _) h)

omit [HaveSun] in
private lemma profile_scale (p : Nat.Primes) (D : o.replica) (t) :
    profile p D t = fun k l => c.val^2 * profile p D (prior c t) k l := by
  funext k l
  have e : c.val^2 * (prior c t).val = t.val := by
    rw [sq]
    exact mul_div_cancel₀ _ (mul_ne_zero c.prop.ne' c.prop.ne')
  unfold profile
  rw [← mul_assoc, e]

theorem resize [EvalSimplex] (hm : m.Sound) (u : Concord o F m) :
    ∃ v : Concord o (fun t => Award.rescaled c (F (prior c t))) (maxScale c m),
      (∀ t (p : Nat.Primes) (D : o.replica) [∀ i, PPower p (D.seq i)] k,
        v.see t p D k = ((B.prime p).scales_scale c).resize (u.see (prior c t) p D k)) ∧
      ∀ {a b t : PosReal} (h : a.val + b.val = t.val),
        v.mix h = (u.mix (prior_eq c h)).post (B.R.scaleRow c).asSGFun := by
  refine ⟨{
    mix := fun h => (u.mix (prior_eq c h)).post _
    see t p D _ k := ((B.prime p).scales_scale c).resize (u.see (prior c t) p D k)
    plays t p D _ := by rw [profile_scale c p D t]; exact plays_scale c (u.plays _ p D)
    playsOn t p D _ _ _ _ d b := played_scale c (u.plays _ p D) hm d (u.playsOn _ _ _ d b)
    divides := ?_ }, fun _ _ _ _ _ => rfl, fun _ => rfl⟩
  intro p D _ k a b t h
  let l := (u.mix (prior_eq c h)).iso D.obj.lab
  change ((B.scale c).prime p).system.act
    (((B.R.scaleRow c).mulIso _ _).trans ((B.R.scaleRow c).rowIso l)) _ = _
  have d := u.divides p D k (prior_eq c h)
  simp only at d ⊢
  erw [LMS.act_trans, ← d, LMS.Resize.map_act, LMS.Resize.map_mul]
  rfl
end
end Pitch
end OAI.NumberTheory.Langlands.ArithmeticIntersections
