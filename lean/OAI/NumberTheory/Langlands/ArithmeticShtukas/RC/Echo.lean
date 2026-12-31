module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Playback
public import OAI.NumberTheory.Langlands.Law.Pair
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ActionA.RankRestrict
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

section

variable {A B D : Ac.{0}} [Abel D] [Measured D]

theorem rank_square {W X Y Z : D} {f : Mor W X} {g : Mor Y Z}
    (i : IsoA W Y) (j : IsoA X Z) (h : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    (len D).rk f = (len D).rk g := by
  rw [← (len D).rk_epic_seq i.hom_epic, ← h, (len D).rk_seq_monic _ j.hom_monic]

variable {ι : Type} [Fintype ι]

theorem rank_pair (F : BiAF A B D)
    {p p' : Fmt A ι} {q q' : Fmt B ι} (i : p.Iso p') (j : q.Iso q') :
    (len D).rk (p.pair F q) = (len D).rk (p'.pair F q') :=
  rank_square _ _ (Fmt.pair_iso F i j)

variable [Tensor A] [Abel A] [Measured A]

theorem rank_spool (S : ActionA D A) (m : S.IsMeasured) (X : D)
    (p q : Fmt A ι) :
    (len D).rk ((p.map (S.left X)).pair S.toBiAF q) =
      len D X * (len A).rk (p.pair (tensorBi A) q) := by
  rw [← (m.left_scales X).rk_mul, Fmt.map_pair]
  let e : BiAI (S.toBiAF.pre (S.left X) (.id A)) ((tensorBi A).post (S.left X)) :=
    ⟨fun _ _ => S.assoc .., fun _ _ => S.assoc_nat (aid _) _ _⟩
  exact rank_square _ _ (Fmt.pair_biAI e p q)

end

variable {ι : Type} (s : (Map.id R).Spec) (z : Ash R)

abbrev spool := s.act.restrict R.ratClass.genT

namespace Ash

omit [R.NeutralTensor] in
private theorem back {X Y : R.C} (g : Mor X Y) :
    (padMap z).map g ≫ₐ ((braid Y).app z).hom =
      ((braid X).app z).hom ≫ₐ line z g := by
  change ashInc R z ◁ₐ g ≫ₐ (tBraid ..).hom =
    (tBraid ..).hom ≫ₐ g ▷ₐ ashInc R z
  strings

@[expose] def script (p : Fmt R.C ι) : Fmt (Ash R) ι :=
  ⟨addL p.src z, addL p.tgt z, fun j => line z (p.arr j)⟩

def scriptIso (p : Fmt R.C ι) :
    ((p.map R.toRat).map ((spool s).left z)).Iso (script z p) where
  src := (s.move z p.src).trans ((braid p.src).app z)
  tgt := (s.move z p.tgt).trans ((braid p.tgt).app z)
  intertwine j := by
    change (s.act.left z).map (R.η.map (p.arr j)) ≫ₐ _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ line z (p.arr j)
    erw [← Mor.seq_assoc, move_integral,Mor.seq_assoc, back z (p.arr j), Mor.seq_assoc]


omit [R.NeutralTensor] in
theorem link (Y : R.C) {z z' : Ash R} (g : Mor z z') :
    ((spool s).right (R.toRat Y)).map g ≫ₐ (s.move z' Y).hom =
      (s.move z Y).hom ≫ₐ (padBy Y).map g := by
  change s.act.map g (R.ratClass.gen.map (aid _)) ≫ₐ _ = _
  rw [AF.map_aid]
  exact (byIso s Y).natural g

end Ash

namespace Dial
variable [Fintype ι] (d : Dial i U V ι) (p : Fmt R.C ι) (q : Cue c i U V)

theorem rank_read :
    (len _).rk
      (d.row (q.exactRun s (Ash.addL p.tgt z))
        (fun j => Ash.verse z (c.coh d.Y) (p.arr j))) =
      len _ z * (len _).rk ((p.map R.toRat).pair (tensorBi _) (d.fmt q.prog)) := by
  have meas : (spool s).IsMeasured := s.measured.restrict R.rat_scales
  rw [← rank_spool _ meas z,rank_pair _ (Ash.scriptIso s z p) (.refl _),d.pair]
  symm
  refine rank_square (s.move _ (c.coh d.Y)) (s.move _ (c.coh d.Y)) ?_
  exact comm (fun v => (s.move _ (c.coh v)).hom)
    (fun a => q.move s (Ash.addL p.tgt z) (.act a))
    (q.move s (Ash.addL p.tgt z) .gate)
    (fun j => Ash.link s _ (Ash.line z (p.arr j)))

end Dial

namespace Flame.Fueled
variable [Abel N] [Measured N] [Abel M] [Measured M]
  {k : Kit c q.g} {ψ : AF k.p.J R.N} {f : Flame k ψ} {δ : ℝ}
variable (h : f.Fueled δ) (sc : c.wire.Scales 1)
include sc

theorem cheap (Y : R.C) :
    Cheap (q.exactRun s (Ash.addL Y h.ash)) (q.play h.gate Y) (R.rk Y * (δ * f.d)) := by
  refine ⟨fun _ => rfl,?_⟩
  change (len _).rk (Ash.read s _ (c.code q.g) - Ash.spread Y h.gate) ≤ _
  rw [← Ash.spread_read s Y _ k.roof.isIso k.roof.code,
    ← Ash.spread_sub,Ash.spread_rk s]
  exact mul_le_mul_of_nonneg_left (h.debt s sc) (R.rk_nonneg Y)

include s in
theorem error [Fintype ι] (d : Dial i U V ι) (p : Fmt R.C ι) :
    |(len _).rk (d.play q h.gate p) - f.d *
      (len _).rk ((p.map R.toRat).pair (tensorBi _) (d.fmt q.prog))| ≤
      (d.cost * R.rk p.tgt) * δ * f.d := by
  have rank := d.rank_read s h.ash p q
  rw [show len _ h.ash = f.d from rfl] at rank
  rw [abs_sub_comm,← rank,mul_assoc,mul_assoc]
  exact d.row_dist (h.cheap s sc p.tgt)

end Flame.Fueled


omit [R.NeutralTensor] in
theorem fmt_rat [Fintype ι] (x : Fmt R.RatCat ι) :
    ∃ p : Fmt R.C ι, Nonempty ((p.map R.toRat).Iso x) := by
  classical
  let A : R.Bundle := x.src
  let B : R.Bundle := x.tgt
  let f (i : ι) : Mor A.gen B.gen := R.ratClass.gen.map (x.arr i)
  have h (i) : A.Rat B (f i) := (x.arr i).2
  have aux (s : Finset ι) : A.fiber (s.inf (fun i => A.domain B (f i))) = ⊤ := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i _ _ ih =>
      rw [Finset.inf_insert,A.fiber_inf,ih,(h i).fiber_domain,inf_top_eq]
  let U := Finset.univ.inf (fun i => A.domain B (f i))
  have le (i) : U ≤ A.domain B (f i) := Finset.inf_le (Finset.mem_univ i)
  choose g roof using fun i => ((h i).le_domain_iff _).mp (le i)
  have iso : (A.mapIn U.incl).IsIso := by
    apply Mor.Monic.isIso ((R.exact.map_monic U.incl_monic).seq A.iso.hom_monic)
    change (A.mapIn U.incl).Epic
    rw [Mor.epic_iff_range,A.mapIn_range,Sb.range_incl]
    exact aux _
  let ia := @Bundle.Rat.iso R (R.ratBundle U.obj) A iso.iso (A.rat_mapIn U.incl)
  exact ⟨⟨U.obj,B.obj,g⟩,⟨⟨ia,B.toRatIso,fun i => rat_faithful (roof i).symm⟩⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
