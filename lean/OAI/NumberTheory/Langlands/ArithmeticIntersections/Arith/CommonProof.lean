module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
# Neutral tails and common spectators

Pass to a countable ultrapower, then return, fixing the given sequence
of bundles.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open Filter

private theorem iso_eventually
    {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S} {A B : ∀ i, (R i).Bundle} {X Y : S.Bundle}
    (a : Bridge p A X) (b : Bridge p B Y)
    (h : ∀ᶠ i in U.f, Nonempty (IsoA (A i).obj (B i).obj)) :
    Nonempty (IsoA X.obj Y.obj) := by
  classical
  let f (i) := if h : Nonempty (IsoA (A i).obj (B i).obj) then h.some.hom else 0
  let g (i) := if h : Nonempty (IsoA (A i).obj (B i).obj) then h.some.inv else 0
  refine ⟨⟨a.mor b f, b.mor a g, ?_, ?_⟩⟩
  · rw [← a.mor_seq, ← a.mor_aid]
    exact a.mor_congr a (h.mono fun i hi ↦ by simp [f,g,hi])
  · rw [← b.mor_seq, ← b.mor_aid]
    exact b.mor_congr b (h.mono fun i hi ↦ by simp [f,g,hi])


variable {R : Arith}

private noncomputable def word (y : ℕ → R.Bundle) : ℕ → ℕ → R.Bundle
  | 0, n => y n
  | k+1, n => (y n).tensor (word y k (n+1))

private lemma bRank_tensor (a b : R.Bundle) :
    (a.tensor b).rank = a.rank * b.rank :=
  R.rank_tensor _ _

variable [R.NeutralTensor]

public theorem EC.neutralTails [LimitsAPI] [DiagonalAPI] {Λ} (h : EC R Λ)
    (y : ℕ → R.Bundle) (hy : ∀ n, (y n).Neutral) (hr : ∀ n, (y n).rank = 1) :
    ∃ z : ℕ → R.Bundle, (∀ n, (z n).Neutral) ∧ (∀ n, (z n).rank = 1) ∧
      ∀ n, Nonempty (IsoA ((y n).inB ⊗ₒ (z (n+1)).inB) (z n).inB) := by
  let := h.full
  obtain ⟨T,L,s,l,m,d,b,_,_,_,_,_⟩ := h.exists_loop UFrame.omega
  have he : ∀ᶠ r in b.l, ∀ n, (r.backC (y n).obj).IsIso :=
    eventually_countable_forall.mpr (fun _ => b.isoC _)
  obtain ⟨r,e⟩ := he.exists
  let p := l.passAlong r.toMap r.strong (reg_of_coherent R)
  let D := d.passAlong r.toMap r.strong (reg_of_coherent R)
  have hw (k n) : (word y k n).Neutral ∧ (word y k n).rank = 1 := by
    induction k generalizing n with
    | zero => rw [word]; exact ⟨hy _,hr _⟩
    | succ k ih =>
      rw [word, bRank_tensor, hr, (ih _).2, one_mul]
      exact ⟨(hy _).tensor (ih _).1, rfl⟩
  let A (n i) := word y (i-n) n
  have u (n) : UI (R := fun _ => R) UFrame.omega (A n) :=
    UI.of_neutral ⟨1, .of_forall fun i => (hw _ _).2.le⟩ (.of_forall fun _ => (hw _ _).1)
  let z (n) := p.lim (u n)
  let b (n) : Bridge p (A n) (z n) := p.bridge (u n)
  refine ⟨z, fun n => (b n).neutral (.of_forall fun _ => (hw _ _).1), fun n => ?_, fun n => ?_⟩
  · exact tendsto_nhds_unique (b n).tendsto_rank
      (tendsto_const_nhds.congr' (.of_forall fun _ => (hw _ _).2.symm))
  · let x := (m.seq r.toMap).bundle (y n)
    have f : Nonempty (IsoA (x.tensor (z (n+1))).obj (z n).obj) := by
      refine iso_eventually ((D.bridge (y n)).tensor (b (n+1))) (b n) ?_
      apply UFrame.omega_le_atTop
      filter_upwards [eventually_gt_atTop n] with i hi
      unfold A
      rw [show i-n = (i-(n+1))+1 by omega, word]
      exact ⟨.refl _⟩
    obtain ⟨g,hg,hg'⟩ := e n
    let a : IsoA x.obj (y n).obj := ⟨_,g,hg,hg'⟩
    exact ⟨isoObj ((a.symm.tensor (.refl _)).trans f.some)⟩

private lemma peel
    (v z : ℕ → R.Bundle)
    (hv : ∀ n, (v n).Neutral)
    (e : ∀ n, Nonempty (IsoA ((v n).inB ⊗ₒ (z (n+1)).inB) (z n).inB))
    (X : R.B) (n : ℕ) :
    (∃ B : R.Bundle, B.Neutral ∧ Nonempty (IsoA (X ⊗ₒ B.inB) (z n).inB)) →
    ∃ B : R.Bundle, B.Neutral ∧ Nonempty (IsoA (X ⊗ₒ B.inB) (z 0).inB) := by
  induction n with
  | zero => exact id
  | succ n ih =>
    rintro ⟨B,hb,⟨a⟩⟩
    refine ih ⟨B.tensor (v n), hb.tensor (hv n), ⟨?_⟩⟩
    exact (tAssoc X B.inB _).symm.trans (((a.tensor (.refl (v n).inB)).trans
      (tBraid ..)).trans (e n).some)

public theorem DescentScope.commonSpectators [LimitsAPI] [DiagonalAPI]
    (h : R.DescentScope) : CommonSpectators R := by
  intro y hy hr
  change ℕ → R.Bundle at y
  change ∀ n, 0 < (y n).rank at hr
  choose x hx hp using fun n => h.2.2 ((y n).rank)⁻¹ (inv_pos.mpr (hr n))
  let v n := (y n).tensor (x n)
  have hv (n) : (v n).Neutral := (hy n).tensor (hx n)
  have hw (n) : (v n).rank = 1 := by
    rw [bRank_tensor, hp, mul_inv_cancel₀ (hr n).ne']

  obtain ⟨Λ,ec⟩ := h.1
  obtain ⟨z,hz,hzr,e⟩ := ec.neutralTails v hv hw
  have hp : 0 < (z 0).rank := (hzr 0).symm ▸ one_pos
  refine ⟨(z 0).inB, hz 0, hp, fun n => ?_⟩
  apply peel v z hv e (y n).inB n
  exact ⟨_,(hx n).tensor (hz (n+1)),⟨(tAssoc (y n).inB (x n).inB _).symm.trans (e n).some⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
