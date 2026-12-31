module

public import OAI.NumberTheory.Langlands.AR.LooseLadderAPI

/-!
# Trace at the corresponding whole row after loose extension

This entails transporting a trace to an isomorphic row (at the passive step).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I J : Type} {U : UFrame J} {k : J → ℝ}

namespace TraceRow

section
variable {C : Ac} [Abel C] [Measured C]
  {X X' : C} (e : IsoA X X')

private theorem pull_rk (V : Sb X') : rk (e.hom.pull V) = rk V := by
  rw [e.pull_eq_push]
  exact (len _).sb_push_monic e.inv_monic V

def pullLimit {L : J → Type} [∀ j, Lattice (L j)] [∀ j, BoundedOrder (L j)]
    [∀ j, Ranked (L j)] (s : RankLimit U L k (Sb X')) : RankLimit U L k (Sb X) where
  toBoundedLatticeHom := (e.sub.symm : BoundedLatticeHom _ _).comp s.toBoundedLatticeHom
  nonneg := s.nonneg
  tendsto_rk' x := by
    change Filter.Tendsto _ _ (nhds (rk (e.hom.pull (s x))))
    rw [pull_rk]
    exact s.tendsto_rk _

omit [Measured C]
variable {Y Y' : C} (i : IsoA Y Y') {f : Mor X Y} {g : Mor X' Y'}

private theorem pull_comm (h : f ≫ₐ i.hom = e.hom ≫ₐ g) (V : Sb Y') :
    e.hom.pull (g.pull V) = f.pull (i.hom.pull V) := by rw [← Mor.seq_pull, ← h, Mor.seq_pull]

private theorem push_comm (h : f ≫ₐ i.hom = e.hom ≫ₐ g) (V : Sb X') :
    i.hom.pull (g.push V) = f.push (e.hom.pull V) := by
  apply i.hom_monic.push_injective
  rw [i.hom_epic.push_pull, ← Mor.seq_push, h, Mor.seq_push, e.hom_epic.push_pull]

end

variable {n : I → ℝ} {R : J → AR n} {X X' : ∀ i, (R i).C} {S : AR n}
  {Y Y' Z Z' : S.C}

/-- Rebase a trace along an iso. -/
def pull (t : TraceRow U k R X S Y') (e : IsoA Y Y') : TraceRow U k R X S Y where
  gen := pullLimit (S.gen.iso e) t.gen
  win v a b := pullLimit ((S.winAt v a b).iso e) (t.win v a b)
  surj_gen := (S.gen.iso e).sub.symm.surjective.comp t.surj_gen
  surj_win v a b := ((S.winAt v a b).iso e).sub.symm.surjective.comp (t.surj_win v a b)
  sp v x a b := by
    change ((S.winAt v a b).map e.hom).pull (t.win _ _ _ _) =
      S.sp v ((S.gen.map e.hom).pull (t.gen x)) a b
    rw [t.sp]
    refine (eq_of_le_of_rk_ge
      (Mor.push_le_iff.mp (S.sp_naturalAt v _ (Mor.push_le_iff.mpr le_rfl) a b)) ?_).symm
    rw [← AF.iso_hom, ← AF.iso_hom S.gen, pull_rk, S.rk_sp, S.rk_sp, pull_rk]
  win_push v a b c d h k x := by
    exact (congrArg (Mor.pull _) (t.win_push v h k x)).trans
      (push_comm ((S.winAt v a b).iso e) ((S.winAt v c d).iso e)
        (((S.win v).map e.hom).seg_nat h k) _)
  win_pull v a b c d h k x := by
    exact (congrArg (Mor.pull _) (t.win_pull v h k x)).trans
      (pull_comm ((S.winAt v a b).iso e) ((S.winAt v c d).iso e)
        (((S.win v).map e.hom).seg_nat h k) _)
  bound x _ lt := by
    change _ ≤ S.d Y ((S.gen.iso e).hom.pull (t.gen x))
    rw [← S.d_iso e, ← AF.iso_hom, (S.gen.iso e).hom_epic.push_pull]
    exact t.bound x lt
  attains y := by
    obtain ⟨x, hx, hy⟩ := t.attains ((S.gen.map e.hom).push y)
    rw [S.d_iso] at hy
    exact ⟨x, (congrArg (Mor.pull _) hx).trans ((S.gen.iso e).hom_monic.pull_push _), hy⟩

theorem Arrow.pull {t : TraceRow U k R X S Y'} {s : TraceRow U k R X' S Z'}
    {f : ∀ i, Mor (X i) (X' i)} {g : Mor Y Z} {g' : Mor Y' Z'}
    (h : t.Arrow s f g')
    (e : IsoA Y Y') (e' : IsoA Z Z') (sq : g ≫ₐ e'.hom = e.hom ≫ₐ g') :
    (t.pull e).Arrow (s.pull e') f g := by
  have nat {C} (F : AF S.C C) :
      F.map g ≫ₐ (F.iso e').hom = (F.iso e).hom ≫ₐ F.map g' := by
    rw [AF.iso_hom, AF.iso_hom, ← AF.map_seq, ← AF.map_seq, sq]
  exact {
    gen_push x := (congrArg (Mor.pull _) (h.gen_push x)).trans (push_comm _ _ (nat S.gen) _)
    gen_pull x := (congrArg (Mor.pull _) (h.gen_pull x)).trans (pull_comm _ _ (nat S.gen) _)
    win_push v a b x :=
      (congrArg (Mor.pull _) (h.win_push v a b x)).trans
        (push_comm _ _ (nat (S.winAt v a b)) _)
    win_pull v a b x :=
      (congrArg (Mor.pull _) (h.win_pull v a b x)).trans
        (pull_comm _ _ (nat (S.winAt v a b)) _)
  }

private theorem move_pull (d : S.Stationary) (v : I) (z : ℝ) {a b} (g : Mor Y Y')
    (x : Sb (S.win v Y' a b)) :
    (d.clock v Y).move z (((S.winAt v a b).map g).pull x) =
      ((S.winAt v _ _).map g).pull ((d.clock v Y').move z x) := by
  rw [d.move_eq, d.move_eq]
  exact (d.shift_exact v z).rebase_pull
    (e := ((d.iso v z).app Y).seg a b) (e' := ((d.iso v z).app Y').seg a b)
    (d.natural_at v z g a b) x

theorem Clocks.pull {t : TraceRow U k R X S Y'} {c d} (h : t.Clocks c d) (e : IsoA Y Y') :
    (t.pull e).Clocks c d :=
  fun v z a b x => (congrArg (Mor.pull _) (h v z a b x)).trans (move_pull d v z e.hom _).symm

/-- Trace at the whole row. -/
def whole (t : TraceRow U k R X S Y) (p : Policy) (sf : S.Flat) :
    TraceRow U k R X (S.loose p) (S.includeWhole p (fun _ => sf.d_top) Y) :=
  { t with }

end TraceRow

variable {n : I → ℝ} {Ω : Type} {L : Panel.Law Ω} {Z : J → Ladder n Ω}
  {X : ∀ i, ((Z i).R 0).C} {W : Ladder n Ω} {Y : (W.R 0).C}

def TraceLadder.whole (t : TraceLadder U k Z X W Y) (h : W.Good L) (p : Policy) :
    TraceLadder U k Z X (h.loose p) (h.whole p 0 Y) where
  base := t.base.whole p (h.flat 0)
  pass := (t.pass.whole p (h.flat 1)).pull (h.looseIso p 0 Y)
  base_clock := t.base_clock
  pass_clock := by
    refine TraceRow.Clocks.pull ?_ _
    exact t.pass_clock
  genSub x := by
    let e := (W.step 0).genIso Y
    change e.hom.pull (t.pass.gen _) = (aid _).push _
    rw [t.genSub]
    exact (e.hom_monic.pull_push _).trans (Mor.aid_push _).symm
  winSub v a b x := by
    let e := (W.step 0).winIso v Y a b
    change e.hom.pull (t.pass.win v a b _) = (aid _).push _
    rw [t.winSub]
    exact (e.hom_monic.pull_push _).trans (Mor.aid_push _).symm
  op w := by
    apply TraceRow.Arrow.pull _ _ _ (h.eval_looseIso p 0 Y w)
    exact { (t.op w) with }

end OAI.NumberTheory.Langlands.AR
