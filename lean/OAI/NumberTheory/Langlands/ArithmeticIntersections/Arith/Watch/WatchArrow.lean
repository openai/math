module

public import OAI.NumberTheory.Langlands.WatchBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Observing strict arrows

A watch specializes the arrow at its reading.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch

open scoped Ac
open FundamentalCurve

variable {R : Arith} {A B C : R.Bundle} {D E : R.C} {f : Mor A.gen B.gen} (w : Watch R)

theorem epic_map (i : Mor D E) :
    (w.F.map i).Epic ↔ w.read i.range.quot = 0 := by
  rw [(len_faithful _).epic_iff, (len _).rk_map_right w.rightExact, sub_eq_self]
  rfl

theorem strictAt_iff_epic (hf : A.Rat B f) :
    A.StrictAt B w.read f ↔ (w.F.map (A.src B f)).Epic := by
  rw [epic_map, Bundle.range_src]
  exact ⟨fun h => h.eq, fun h => ⟨hf, h⟩⟩

theorem strictAt_roof {u : Mor D A.obj} {v : Mor D B.obj}
    (hf : A.Rat B f) (h : A.Roof B f u v) (hu : (w.F.map u).Epic) : A.StrictAt B w.read f := by
  obtain ⟨i, rfl, -⟩ := hf.factors h
  rw [AF.map_seq] at hu
  exact (w.strictAt_iff_epic hf).mpr hu.of_seq

private theorem len_graph (hf : A.Rat B f) :
    len w.D (w.F (A.graph B f).obj) = len w.D (w.F A.obj) := by
  rw [(len _).iso (w.F.iso hf.domainIso), w.rank_bundle, w.rank_bundle,
    (A.fiber_top_iff_rk _).mp hf.fiber_domain]


theorem src_iso (hf : A.StrictAt B w.read f) : (w.F.map (A.src B f)).IsIso := by
  have e := (w.strictAt_iff_epic hf.rat).mp hf
  have m := (len_faithful _).monic_iff.mpr
    (((len_faithful _).epic_iff.mp e).trans (w.len_graph hf.rat).symm)
  exact m.isIso e

theorem src_sp (hf : A.StrictAt B w.read f) :
    w.F.map (A.src B f) ≫ₐ w.sp A B f = w.F.map (A.tgt B f) := by
  rw [sp, dite_eq_left (w.src_iso hf)]
  exact (w.src_iso hf).iso.hom_inv_seq _

theorem rank_sp (hf : A.StrictAt B w.read f) :
    (len w.D).rk (w.sp A B f) = A.obsRank B w.read f := by
  rw [← (len _).rk_epic_seq (w.src_iso hf).epic, w.src_sp hf, (len _).rk_map_right w.rightExact,
    Bundle.range_tgt]
  rfl

theorem roof_sp (hf : A.StrictAt B w.read f) {u : Mor D A.obj} {v : Mor D B.obj}
    (h : A.Roof B f u v) :
    w.F.map u ≫ₐ w.sp A B f = w.F.map v := by
  obtain ⟨i, rfl, rfl⟩ := hf.rat.factors h
  rw [AF.map_seq, Mor.seq_assoc, w.src_sp hf, AF.map_seq]

theorem sp_map (i : Mor A.obj B.obj) : w.sp A B (A.map B i) = w.F.map i := by
  have h := w.regular.strictAt (A.integral_map B i)
  simpa using w.roof_sp h (Bundle.roof_aid_iff.mpr rfl)

theorem sp_aid (A : R.Bundle) : w.sp A A (aid _) = aid _ := by simpa using w.sp_map (aid A.obj)


private theorem extend_roof (hf : A.StrictAt B w.read f) (u : Mor D A.obj) :
    ∃ (E : R.C) (i : Mor E D) (v : Mor E B.obj), A.Roof B f (i ≫ₐ u) v ∧ (w.F.map i).Epic := by
  let U := u.pull (A.domain B f)
  obtain ⟨v, h⟩ := (hf.rat.range_le_domain_iff (u := U.incl ≫ₐ u)).mp (by
    rw [Mor.range_seq, Sb.range_incl, Mor.push_le_iff])
  refine ⟨_, _, _, h, ?_⟩
  rw [w.epic_map, Sb.range_incl]
  exact le_antisymm ((w.regular.pull_le u _).trans hf.eq.le) (w.regular.read.nonneg _)

theorem sp_add {g} (hf : A.StrictAt B w.read f) (hg : A.StrictAt B w.read g) :
    w.sp A B (f+g) = w.sp A B f + w.sp A B g := by
  obtain ⟨_, i, v, h, e⟩ := w.extend_roof hg (A.src B f)
  have k := hf.rat.roof.pre i
  have t : (w.F.map (i ≫ₐ A.src B f)).Epic := by
    rw [AF.map_seq]; exact e.seq (w.src_iso hf).epic
  apply t.cancel.mp
  rw [w.roof_sp (hf.add w.regular hg) (k.add h), Mor.seq_add, w.roof_sp hf k,
    w.roof_sp hg h, AF.map_add]


theorem sp_seq {g} (hf : A.StrictAt B w.read f) (hg : B.StrictAt C w.read g) :
    w.sp A C (f ≫ₐ g) = w.sp A B f ≫ₐ w.sp B C g := by
  obtain ⟨_, i, v, h, e⟩ := w.extend_roof hg (A.tgt B f)
  have k := hf.rat.roof.pre i
  have t : (w.F.map (i ≫ₐ A.src B f)).Epic := by
    rw [AF.map_seq]; exact e.seq (w.src_iso hf).epic
  apply t.cancel.mp
  rw [w.roof_sp (hf.seq w.regular hg) (k.seq h), ← Mor.seq_assoc,
    w.roof_sp hf k, w.roof_sp hg h]

theorem sp_neg (hf : A.StrictAt B w.read f) :
    w.sp A B (-f) = -w.sp A B f := by
  have hi : w.sp A B 0 = 0 := by simpa using w.sp_map (0 : Mor A.obj B.obj)
  exact eq_neg_of_add_eq_zero_left (by rw [← w.sp_add hf.neg hf, neg_add_cancel, hi])

theorem strictAt_inv {e : IsoA A.gen B.gen} (hf : A.StrictAt B w.read e.hom) :
    B.StrictAt A w.read e.inv ↔ A.obsRank B w.read e.hom = w.read B.obj := by
  rw [Bundle.obsRank, hf.rat.im_eq_domain, sub_eq_self]
  exact ⟨fun h => h.eq, fun h => ⟨hf.rat.inv, h⟩⟩


theorem graph_sp (hf : A.StrictAt B w.read f) :
    (w.sp A B f).graph =
      (w.F.bipIso ..).hom.push (w.F.sub (A.graph B f)) := by
  have h : w.F.map (A.graph B f).incl ≫ₐ (w.F.bipIso ..).hom =
      w.F.map (A.src B f) ≫ₐ bip.lift (aid _) (w.sp A B f) := by
    rw [← Bundle.lift_src_tgt, w.F.bipIso_lift]
    apply bip.ext_in <;> simp [w.src_sp hf]
  conv_rhs => rw [← (A.graph B f).range_incl]
  rw [w.rightExact.sub_range, ← Mor.range_seq, h, (w.src_iso hf).epic.range_seq, bip.range_graph]


theorem map_short {X Y Z : R.C} [IsBundle X] [IsBundle Y] [IsBundle Z]
    {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p) :
    ShortExactA (w.F.map i) (w.F.map p) :=
  (len _).faithful_map_short (len_faithful _) w.rightExact h (w.regular.add h)


variable {X Y : R.C}

theorem rank_neutral (hx : NeutralObj X) (hy : NeutralObj Y) (i : Mor X Y) :
    (len _).rk (w.F.map i) = w.scale * R.rk i.range.obj := by
  have := hy.isBundle
  have := (hx.coker hy i).isBundle
  rw [(len _).rk_map_right w.rightExact, w.rank_bundle, w.rank_bundle,
    R.rk_exact i.range.short, mul_add, add_sub_cancel_right]

variable (pos : 0 < w.scale)
include pos

theorem mono_neutral (hx : NeutralObj X) (hy : NeutralObj Y) {i : Mor X Y}
    (h : (w.F.map i).Monic) : i.Monic := by
  have := hx.isBundle
  have e := (len _).rk_monic h
  rw [w.rank_neutral hx hy, w.rank_bundle, mul_right_inj' pos.ne',
    R.rk_exact i.short_factor, eq_comm, add_eq_right] at e
  have hz := R.rk_eq_zero_bundle.mp e
  rw [Mor.monic_iff_ker, ← i.ker.range_incl, hz.eq_from i.ker.incl, Mor.range_zero]

theorem epi_neutral (hx : NeutralObj X) (hy : NeutralObj Y) {i : Mor X Y}
    (h : (w.F.map i).Epic) : i.Epic := by
  have := (hx.coker hy i).isBundle
  rw [w.epic_map, read, w.rank_bundle, mul_eq_zero] at h
  have hz := R.rk_eq_zero_bundle.mp (h.resolve_left pos.ne')
  rw [Mor.epic_iff_range, ← i.range.ker_proj, hz.eq_to i.range.proj, Mor.ker_zero]


theorem faithful_neutral (hx : NeutralObj X) (hy : NeutralObj Y) :
    Function.Injective (fun i : Mor X Y => w.F.map i) := by
  intro i j h
  apply sub_eq_zero.mp
  have e : w.F.map (i-j) = 0 := by rw [AF.map_sub]; exact sub_eq_zero.mpr h
  have hh := w.rank_neutral hx hy (i-j)
  rw [e, Length.rk_zero, eq_comm, mul_eq_zero] at hh
  have := hy.isBundle
  have hz := R.rk_eq_zero_bundle.mp (hh.resolve_left pos.ne')
  rw [← (i-j).factor_incl, hz.eq_to (i-j).factor, Mor.zero_seq]
