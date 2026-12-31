module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# A graph in functorial wire coordinates
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open scoped Ac

section

variable {C M D : Ac} (m : AF C M) {U V : C}

/-- The graph arrow. -/
def fork (g : Mor (m U) (m V)) : Mor (m U) (m (bip U V)) :=
  m.map bip.inl + g ≫ₐ m.map bip.inr

theorem fork_monic [Abel M] (g : Mor (m U) (m V)) : (fork m g).Monic := by
  have h : fork m g ≫ₐ m.map bip.fst = aid _ := by
    simp [fork, Mor.add_seq, Mor.seq_assoc, ← AF.map_seq]
  exact .of_seq (g := m.map bip.fst) (h.symm ▸ (Mor.IsIso.aid _).monic)

variable [Abel M] [Abel D]

theorem push_fork (F : AF M D) (n : AF C D) (e : AI (m.seq F) n)
    (g : Mor (m U) (m V)) :
    (e.app _).hom.push (F.sub (fork m g).range) =
      (fork n ((e.app U).inv ≫ₐ F.map g ≫ₐ (e.app V).hom)).range := by
  rw [F.sub_range_of_monic (fork_monic ..), ← Mor.range_seq,
    ← (e.app U).hom_epic.range_seq (fork n _)]
  congr 1
  simp [fork, Mor.add_seq, Mor.seq_add, Mor.seq_assoc, show ∀ X Y (f : Mor X Y),
    F.map (m.map f) ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ n.map f from fun _ _ f => e.natural f]

theorem fork_quot {P : M} (g : Mor (m U) (m V)) (a : Mor P (m U)) (b : Mor P (m V)) :
    Nonempty (IsoA ((a ≫ₐ m.map bip.inl + b ≫ₐ m.map bip.inr).range ⊔
      (fork m g).range).quot (b - a ≫ₐ g).range.quot) := by
  let k : Mor (m (bip U V)) (m V) := m.map bip.snd - m.map bip.fst ≫ₐ g
  have hl : m.map bip.inl ≫ₐ k = -g := by
    simp [k, Mor.seq_sub, ← Mor.seq_assoc, ← AF.map_seq]
  have hr : m.map bip.inr ≫ₐ k = aid _ := by
    simp [k, Mor.seq_sub, ← Mor.seq_assoc, ← AF.map_seq]
  have hk : k.Epic := .of_seq (f := m.map bip.inr) (hr.symm ▸ (Mor.IsIso.aid _).epic)
  have hz : fork m g ≫ₐ k = 0 := by
    rw [fork, Mor.add_seq, hl, Mor.seq_assoc, hr, Mor.seq_aid, neg_add_cancel]
  have dec : m.map bip.fst ≫ₐ fork m g + k ≫ₐ m.map bip.inr = aid _ := by
    unfold fork k
    rw [Mor.seq_add, Mor.sub_seq, Mor.seq_assoc, add_add_sub_cancel _ _ _,
      ← AF.map_seq, ← AF.map_seq, ← AF.map_add, bip.total, AF.map_aid]
  have heq : (fork m g).range = k.ker := by
    refine (Mor.range_le_ker_iff.mpr hz).antisymm ?_
    let i := k.ker.incl
    have hi : i.range = k.ker := Sb.range_incl _
    have hi0 := Mor.range_le_ker_iff.mp hi.le
    have he := congrArg (i ≫ₐ ·) dec
    rw [Mor.seq_add, ← Mor.seq_assoc, ← Mor.seq_assoc i k, hi0, Mor.zero_seq, add_zero,
      Mor.seq_aid] at he
    rw [← hi, ← he]
    exact Mor.range_seq_le ..
  have hrng : (b - a ≫ₐ g).range =
      k.push (a ≫ₐ m.map bip.inl + b ≫ₐ m.map bip.inr).range := by
    rw [← Mor.range_seq, Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc, hl, hr, Mor.seq_neg,
      Mor.seq_aid, sub_eq_neg_add]
  refine ⟨(Sb.proj_epic _).iso (hk.seq (Sb.proj_epic _)) ?_⟩
  rw [Sb.ker_proj, Mor.ker_seq, Sb.ker_proj, hrng, Mor.pull_push, heq]

end

open ArithmeticIntersections Arith
variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M] {m : TFun N M}

variable (c : Corner R m) {U V : N}

abbrev both (U V : N) := (c.bund U).bip (c.bund V)

def spanIso (U V : N) : IsoA (c.both U V).obj (c.coh (bip U V)) :=
  (c.coh.toAF.bipIso U V).symm

theorem span_map (U V : N) :
    (c.both U V).map (c.bund (bip U V)) (c.spanIso U V).hom =
      bip.desc ((c.wire.seq R.nGenT).map bip.inl) ((c.wire.seq R.nGenT).map bip.inr) :=
  Bundle.map_desc ..

variable [Abel M]

theorem high_fork (g : Mor (m U) (m V)) :
    c.high (fork m.toAF g).range =
      ((c.both U V).map (c.bund (bip U V)) (c.spanIso U V).hom).push (c.gen g).graph := by
  rw [span_map, ← bip.range_graph, ← Mor.range_seq, bip.lift_desc, Mor.aid_seq]
  exact push_fork m.toAF c.emb.toAF _ c.iso.toAI g

variable {g : Mor (m U) (m V)}

theorem rational_fork (hg : c.Rational g) : c.IsRational (fork m.toAF g).range := by
  change (c.bund _).Rational (c.high _)
  rw [high_fork]
  exact (Bundle.Rat.rational hg).push ..

omit [Abel M] in
def spanRoof (hg : c.Rational g) : c.Roof g where
  P := ((c.bund U).graph (c.bund V) (c.gen g)).obj
  den := (c.bund U).src (c.bund V) (c.gen g)
  num := (c.bund U).tgt (c.bund V) (c.gen g)
  isIso := (R.exact.map_monic (Bundle.Rat.src_monic hg)).isIso (Bundle.Rat.src_gen_epic hg)
  roof := Bundle.Rat.roof hg

omit [R.NeutralTensor] in
theorem sat_push_iso {A B : R.Bundle} {x : A.Cut} (hx : A.Rational x) (i : IsoA A.obj B.obj) :
    B.sat ((A.map B i.hom).push x) = i.hom.push (A.sat x) := by
  have h := (hx.push B i.hom).sat_pull A i.hom
  rw [(A.map_isIso B i.hom_isIso).monic.pull_push] at h
  rw [h, i.hom_epic.push_pull]

theorem double_fork (hg : c.Rational g) :
    (c.double (fork m.toAF g).range).a =
      ((c.spanRoof hg).den ≫ₐ c.coh.map bip.inl + (c.spanRoof hg).num ≫ₐ c.coh.map bip.inr).range := by
  change (c.bund _).sat (c.high _) = _
  rw [high_fork, sat_push_iso (Bundle.Rat.rational hg), ← bip.lift_desc, Mor.range_seq]
  have h : (bip.lift (c.spanRoof hg).den (c.spanRoof hg).num).range =
      (c.bund U).graph (c.bund V) (c.gen g) := by
    rw [spanRoof, Bundle.lift_src_tgt, Sb.range_incl]
  rw [h]
  rfl

namespace Meeting

variable {c} {j : Map R S} (D : Meeting c j)

theorem Q_fork (hg : c.Rational g) :
    Nonempty (IsoA (D.Q (c.double (fork m.toAF g).range)) (D.block (c.spanRoof hg))) := by
  have hb : D.sub (fork m.toAF g).range =
      (fork (c.coh.seq j.cT).toAF (D.arrow g)).range :=
    push_fork m.toAF D.read.toAF _ D.iso.toAI g
  unfold Q rel
  rw [double_fork c hg]
  dsimp only [double]
  rw [j.exactC.sub_range, AF.map_add, AF.map_seq, AF.map_seq, hb]
  exact fork_quot (c.coh.seq j.cT).toAF (D.arrow g) (j.c.map _) (j.c.map _)

variable [Measured M]

/-- A rational graph pair. The diagonal dimension formula applies;
its quotient is precisely a difference block for a suitable roof. -/
public theorem graph (hg : c.Rational g) :
    ∃ (b : c.Roof g) (p : Sb (m (bip U V))), c.IsRational p ∧
      len M (m (bip U V)) - len M p.obj = len M (m V) ∧
      Nonempty (IsoA (D.Q (c.double p)) (D.block b)) := by
  refine ⟨_,_, rational_fork c hg, ?_, D.Q_fork hg⟩
  change _ - (len M).rk (fork m.toAF g) = _
  rw [(len M).rk_monic (fork_monic ..), (len M).iso (m.toAF.bipIso U V), Length.bip]
  exact add_sub_cancel_left ..

end Meeting

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
