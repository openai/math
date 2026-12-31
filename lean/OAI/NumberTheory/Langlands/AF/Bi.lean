module

public import OAI.NumberTheory.Langlands.RankAPI
public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.NaturalBi
import Mathlib.Tactic.Linarith

/-!
# Extending scalars in biadditive functors

`CanExtend` collects consequences of generation or rank-generation.
`CanExtend.bi` extends in the second variable from rank scaling on generators,
and extends exactness in the first variable.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.AF

/-- Hypothesis available for rank generation with subobject-complete target,
or plain generation with arbitrary measured target. -/
structure CanExtend {A B : Ac} [Abel B] [Measured B]
    (i : AF A B) (D : Ac) [Abel D] [Measured D] : Prop where
  rank : i.RankGenerates
  naturals : i.ExtendsNaturals (E := D) (fun f => ∃ r, f.Scales r)
  lift (f : AF A D) {r : ℝ} (hr : 0 ≤ r)
      (hf : ∀ ⦃X Y⦄ (a : Mor X Y), (len D).rk (f.map a) = r * (len B).rk (i.map a)) :
    ∃ j : AF B D, j.Scales r ∧ Nonempty (AI (i.seq j) f)

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.AF

variable {A B : Ac.{0}} [Abel B] [Measured B] {i : AF A B} (D : Ac.{0}) [Abel D] [Measured D]

theorem RankGenerates.canExtend [RankGenerationAPI] [LengthComplete D] (hi : i.RankGenerates) :
    i.CanExtend D :=
  ⟨hi, hi.naturals D, fun f _ hr hf => hi.lift f hr hf⟩

theorem Generates.canExtend [GenerationAPI] (hi : i.Generates) : i.CanExtend D :=
  ⟨hi.rankGenerates, (hi.naturals D).mono (by rintro f ⟨_, hf⟩; exact hf.exact),
    fun f _ hr hf => hi.lift f hr hf⟩

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.AF.RankGenerates

variable {A C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]

section
variable {F G H : AF C D} {r s t : ℝ} (hf : F.Scales r) (hg : G.Scales s) (hh : H.Scales t)
  (eq : s = r + t) (u : AT F G) (v : AT G H)
  (d : ∀ X, u.app X ≫ₐ v.app X = 0)

omit [Abel C] [Measured C] [Measured D] in
private theorem nat {X Y} (f : Mor X Y) x :
    u.app Y (F.map f x) = G.map f (u.app X x) := by
  rw [← Mor.seq_apply, u.natural, Mor.seq_apply]

omit [Abel C] [Measured C] [Measured D] in
include d in
private theorem sq (Y) (b) : (∃ a, u.app Y a = b) → v.app Y b = 0 := by
  rintro ⟨a, rfl⟩
  rw [← Mor.seq_apply, d, Mor.zero_apply]

omit [Measured C] [Measured D] in
private theorem submono (h : F.Exact) {X Y} {f : Mor X Y} (hf : f.Monic) (hy : (u.app Y).Monic) :
    (u.app X).Monic :=
  .of_seq (by rw [← u.natural f]; exact (h.map_monic hf).seq hy)

include hf hg hh eq

private theorem add (Y : C) : len D (G Y) = len D (F Y) + len D (H Y) := by
  rw [hf.len_mul, hg.len_mul, hh.len_mul, eq, add_mul]

include d

local notation "SE" X:max => ShortExactA (u.app X) (v.app X)

private theorem buildShort {X} (hm : (u.app X).Monic) (he : (v.app X).Epic) : SE X := by
  refine ⟨hm, (len_faithful D).exact_of_rk_add (d X) ?_, he⟩
  rw [(len D).rk_monic hm, (len D).rk_epic he, ← add hf hg hh eq]

private theorem kernel {X Y Z} {f : Mor X Y} {g : Mor Y Z} (hm : f.Monic) (e : ExactA f g)
    (hy : SE Y) (hz : SE Z) : SE X := by
  have mono := submono u hf.exact hm hy.monic
  have ex : ExactA (u.app X) (v.app X) := by
    intro b
    refine ⟨fun hb => ?_, sq u v d X b⟩
    obtain ⟨a, ha⟩ := (hy.exact (G.map f b)).mp (by rw [nat, hb, Mor.map_zero])
    have e' : F.map g a = 0 := hz.monic (by
      rw [nat, ha, Mor.map_zero]
      exact (hg.exact.map_exact e _).mpr ⟨b, rfl⟩)
    obtain ⟨x, rfl⟩ := (hf.exact.map_exact e _).mp e'
    exact ⟨x, hg.exact.map_monic hm (by rwa [← nat])⟩
  refine ⟨mono, ex, (len_faithful D).epic_of_rk ?_⟩
  have hr := (len D).rk_add ex
  rw [add hf hg hh eq, (len D).rk_monic mono] at hr
  exact add_left_cancel hr

private theorem cokernel {X Y Z} {f : Mor X Y} {g : Mor Y Z} (e : ExactA f g) (hp : g.Epic)
    (hx : SE X) (hy : SE Y) : SE Z := by
  have epi : (v.app Z).Epic :=
    .of_seq (by rw [v.natural g]; exact hy.epic.seq (hh.exact.map_epic hp))
  have ex : ExactA (u.app Z) (v.app Z) := by
    intro b
    refine ⟨fun hb => ?_, sq u v d Z b⟩
    obtain ⟨y, rfl⟩ := hg.exact.map_epic hp b
    rw [nat] at hb
    obtain ⟨a, ha⟩ := (hh.exact.map_exact e _).mp hb
    obtain ⟨x, rfl⟩ := hx.epic a
    obtain ⟨z, hz⟩ := (hy.exact (y - G.map f x)).mp (by rw [Mor.map_sub, nat, ha, sub_self])
    have zero := (hg.exact.map_exact e _).mpr ⟨x, rfl⟩
    exact ⟨F.map g z, by rw [nat, hz, Mor.map_sub, zero, sub_zero]⟩
  refine ⟨(len_faithful D).monic_of_rk ?_, ex, epi⟩
  have hr := (len D).rk_add ex
  rw [add hf hg hh eq, (len D).rk_epic epi] at hr
  exact add_right_cancel hr

private theorem closure {X} (hx : SE X) (S : Sb X)
    (h : ∀ ε > 0, ∃ T : Sb X, (SE T.obj) ∧ (len C).sbDist T S < ε) :
    SE S.obj := by
  apply buildShort hf hg hh eq u v d (submono u hf.exact S.incl_monic hx.monic)
  refine (len_faithful D).epic_of_rk (((len D).rk_le_tgt _).antisymm ?_)
  have rk (T : Sb X) : (len D).rk (v.app T.obj) =
      (len D).sb ((v.app X).push (G.sub T)) := by
    rw [← (len D).rk_seq_monic _ (hh.exact.map_monic T.incl_monic),
        ← v.natural, Length.rk, Mor.range_seq]; rfl
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have p : 0 < t+s+1 := add_pos_of_nonneg_of_pos (add_nonneg hh.nonneg hg.nonneg) zero_lt_one
  obtain ⟨T, ht, he⟩ := h (ε / (t+s+1)) (div_pos hε p)
  have g : (len D).rk (v.app T.obj) - (len D).rk (v.app S.obj) ≤ s * (len C).sbDist T S := by
    rw [rk, rk, ← hg.sbDist_mul]
    exact ((len D).sub_le_sbDist ..).trans ((len D).sbDist_push ..)
  rw [(len D).rk_epic ht.epic, hh.len_mul] at g
  have l := mul_le_mul_of_nonneg_left ((len C).sub_le_sbDist S T) hh.nonneg
  rw [(len C).sbDist_comm, Length.sb, Length.sb] at l
  rw [hh.len_mul]
  linarith only [l, g, (lt_div_iff₀ p).mp he, (len C).sbDist_nonneg T S]

end

/-- A three-term complex of length-scaling functors which is short exact on rank
generators is short exact everywhere, provided scale factors add. -/
theorem short {i : AF A C} (hi : i.RankGenerates)
    {F G H : AF C D} {r s t : ℝ} (hf : F.Scales r) (hg : G.Scales s) (hh : H.Scales t)
    (eq : s = r + t) (u : AT F G) (v : AT G H)
    (d : ∀ X, u.app X ≫ₐ v.app X = 0)
    (h : ∀ a, ShortExactA (u.app (i a)) (v.app (i a))) (X : C) :
    ShortExactA (u.app X) (v.app X) := by

  have hs (a) (S : Sb (i a)) : ShortExactA (u.app S.obj) (v.app S.obj) := by
    refine closure hf hg hh eq u v d (h a) S (fun ε hε => ?_)
    obtain ⟨b, c, f, g, he⟩ := hi.approx S ε hε
    refine ⟨_, ?_, he⟩
    rw [show i.preRange f g = (i.map f ≫ₐ (i.map g).range.proj).ker by
      rw [Mor.ker_seq, Sb.ker_proj]; rfl]
    exact kernel hf hg hh eq u v d (Sb.incl_monic _) (Mor.exact_ker _) (h a)
      (cokernel hf hg hh eq u v d (Mor.exact_range _) (Sb.proj_epic _) (h b) (h c))
  have hm {a Y} {f : Mor Y (i a)} (hf' : f.Monic) : ShortExactA (u.app Y) (v.app Y) :=
    kernel hf hg hh eq u v d hf' f.exact_range (h a)
      (cokernel hf hg hh eq u v d f.range.short.exact f.range.proj_epic (hs _ _) (h a))
  obtain ⟨a, Y, f, p, hf', hp⟩ := hi.subquot X
  exact cokernel hf hg hh eq u v d p.exact_ker hp (hm (p.ker.incl_monic.seq hf')) (hm hf')

end OAI.NumberTheory.Langlands.AF.RankGenerates

namespace OAI.NumberTheory.Langlands.AF

variable {A B C D : Ac} [Abel B] [Measured B] [Abel C] [Measured C] [Abel D] [Measured D]
    {i : AF A B}

/-- Exactness in the untouched variable only needs testing on rank generators,
provided we have scaling in the extension variable. -/
theorem RankGenerates.right_exact (hi : i.RankGenerates) (T : BiAF C B D)
    (hl : ∀ X, (T.left X).Scales (len C X))
    (hr : ∀ a, (T.right (i a)).Exact) (b : B) :
    (T.right b).Exact := by
  intro X Y Z f g h
  refine hi.short (hl X) (hl Y) (hl Z) ((len C).add h) (T.leftAT f) (T.leftAT g)
    (fun b => ?_) (fun a => hr a h) b
  change (T.right b).map f ≫ₐ (T.right b).map g = _
  rw [← map_seq, h.exact.seq_eq_zero, map_zero]

/-- Extend in second variable to a measured bifunctor. -/
theorem CanExtend.bi (hi : i.CanExtend D) (S : BiAF C A D)
    (hl : ∀ X ⦃a b⦄ (f : Mor a b),
      (len D).rk ((S.left X).map f) = len C X * (len B).rk (i.map f))
    (hr : ∀ a, (S.right a).Exact) :
    ∃ T : BiAF C B D, (∀ X, (T.left X).Scales (len C X)) ∧
      (∀ b, (T.right b).Scales (len B b)) ∧ Nonempty (BiAI (T.pre (id C) i) S) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hi.naturals.lift_bi S.flip (fun X F => F.Scales (len C X))
    (fun _ _ h => ⟨_, h⟩)
    (fun X => hi.lift _ ((len C).nonneg X) (hl X))
  let T := U.flip
  let w : BiAI (T.pre (id C) i) S :=
    ⟨fun X a => e.app a X, fun f g => e.natural g f⟩
  have ht (a : A) : (T.right (i a)).Exact := by
    let v : AI (T.right (i a)) (S.right a) :=
      ⟨fun X => w.app X a, fun f => by
        change T.map f (aid (i a)) ≫ₐ _ = _
        rw [← i.map_aid]
        exact w.natural f (aid a)⟩
    exact (hr a).of_iso v.symm
  exact ⟨T, hU, fun b => ⟨hi.rank.right_exact T hU ht b,
    fun X => ((hU X).len_mul b).trans (mul_comm ..), (len B).nonneg _⟩, ⟨w⟩⟩

end OAI.NumberTheory.Langlands.AF
