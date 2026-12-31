module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAperture
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Reading the kernel statements as subquotient calculus

Regard a subquotient as an interval [b,s] in subobjects. In particular,
for b≤s,t≤u, the kernel of [b,s]→[t,u] induced by inclusion is
[b,s⊓t]. Length of an interval is endpoint length difference.
In `RealizationAperture`, s⊓t is `spCross`; we give here facts convenient for
this reading (also prefix bounds).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {R : Arith} {F : GField} {r w : ℝ}
  (A : Palette R F) (X : R.Bundle) (P : Profile F.G → X.Cut)
  (v : FinPlace F) [(A.spec v).Good]
  {s t mid : ℝ}

/-- Upper endpoint of prefix subobject in change-map source.
Image of shorter-window quotient, given as upper endpoint. -/
def prefixAt (s t mid : ℝ) (f a : Profile F.G) :=
  A.sp v s t X (P f) ⊔
    ((A.place v).slide s mid s t X.obj).push (A.sp v s mid X (P (f+a)))

variable {X P} (h : IsSlots X r w P)
include h


lemma base_le (f a : Profile F.G) :
    A.sp v s t X (P f) ≤ A.sp v s t X (P (f+a)) :=
  (A.spec v).sp_mono s t X (h.mono (le_add_of_nonneg_right bot_le))

/-- Base fits and has the expected length by which one subtracts to
get length of the kernel from length of `spCross`. -/
lemma base_step [Arith.EvalRank]
    (f a b : Profile F.G) (hst : s ≤ t) (hw : (f+a+b).mass ≤ w) :
    A.sp v s t X (P f) ≤ spCross A X P v s t (f+a) (f+b) ∧
    (A.place v).len (A.sp v s t X (P f)).obj = (t-s) * (r * f.mass) ∧
    ∀ e : (A.place v).Eval, e.len (A.sp v s t X (P f)).obj = (t-s) * (r * f.mass) := by
  have hf : f.mass ≤ w :=
    (Profile.mass_le_mass ((le_add_of_nonneg_right bot_le).trans
      (le_add_of_nonneg_right bot_le))).trans hw
  refine ⟨le_inf (base_le A v h ..) (base_le A v h ..), ?_, fun e => ?_⟩
  · rw [Palette.sp, (A.spec v).len_sp, Arith.width, max_eq_left (sub_nonneg.mpr hst),
      h.slot_rank, min_eq_right hf]
  · rw [Palette.sp,e.len_sp,Arith.width,max_eq_left (sub_nonneg.mpr hst),
      h.slot_rank,min_eq_right hf]


lemma prefix_through (f a b : Profile F.G) (hs : s ≤ mid) (ht : mid ≤ t) :
    prefixAt A X P v s t mid f a ≤ spCross A X P v s t (f+a) (f+b) ↔
    A.sp v s mid X (P (f+a)) ≤ A.sp v s mid X (P (f+b)) := by
  unfold prefixAt spCross Palette.sp
  rw [le_inf_iff, sup_le_iff, sup_le_iff,
    and_iff_right (base_le A v h f a), and_iff_right (base_le A v h f b),
    Mor.push_le_iff, Mor.push_le_iff,
    (A.spec v).slide_prefix_pull_sp hs ht, (A.spec v).slide_prefix_pull_sp hs ht,
    and_iff_right le_rfl]

lemma prefix_bottom (f a b : Profile F.G) (hs : s ≤ mid) (ht : mid ≤ t) :
    spCross A X P v s t (f+a) (f+b) ≤ prefixAt A X P v s t mid f a ↔
    ((A.place v).slide s t mid t X.obj).push (spCross A X P v s t (f+a) (f+b)) ≤
      A.sp v mid t X (P f) := by
  unfold prefixAt spCross Palette.sp
  rw [Mor.push_le_iff, (A.spec v).slide_pull_sp hs le_rfl,
    (A.spec v).slide_prefix_push_sp hs ht, ((A.place v).slide_exact hs ht X.obj).range,
    inf_comm _ (Mor.ker _), ← sup_inf_assoc_of_le _ (base_le A v h f a), le_inf_iff,
    and_iff_left inf_le_left]


lemma prefix_end (f a : Profile F.G) :
    prefixAt A X P v s t t f a = A.sp v s t X (P (f+a)) := by
  simpa [prefixAt] using (base_le (s := s) (t := t) A v h f a)

omit h in
lemma prefix_mono (f a : Profile F.G) (hs : s ≤ mid) {n : ℝ} (hm : mid ≤ n) (ht : n ≤ t) :
    prefixAt A X P v s t mid f a ≤ prefixAt A X P v s t n f a := by
  unfold prefixAt Palette.sp
  rw [(A.spec v).slide_prefix_push_sp hs (hm.trans ht),
    (A.spec v).slide_prefix_push_sp (hs.trans hm) ht]
  refine sup_le_sup le_rfl (inf_le_inf le_rfl ?_)
  rw [← (A.place v).slide_seq_slide (le_refl s) hm le_rfl ht]
  exact Mor.range_seq_le ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Arith

/-- Project interval data to any finer sector:
* Prefix and meets-and-joins comparisons carry over literally.
* A bound for length of a subquotient at all evaluations carries over to
  one for all evaluations in the finer sector.
-/
lemma subsector_dictionary [HaveCanSpec] [HaveGroupingKit]
    {R : Arith} [R.Full] {u v : R.Place} (h : v.SectorOf u)
    (X : R.Bundle) :
    ∃ proj : ∀ a b, BoundedLatticeHom (Sb (u.reduce a b X.obj)) (Sb (v.reduce a b X.obj)),
      (∀ d : v.Eval, ∀ a b S, d.len (proj a b S).obj = (d.expand u).len S.obj) ∧
      (∀ a b c d S, proj c d ((u.slide a b c d X.obj).push S) =
        (v.slide a b c d X.obj).push (proj a b S)) ∧
      (∀ a b s, proj a b (u.canSpec.sp a b X s) = v.canSpec.sp a b X s) := by
  refine ⟨fun a b => h.partOutHom a b X.obj, fun d =>
    fun _ _ S => h.len_expand_partOut d S, ?_, fun a b s => h.canSpec a b X s⟩
  intro a b c d S
  rw [h.partOutHom_apply, h.partOutHom_apply, ← Mor.seq_push, ← Mor.seq_push,
    h.api.slide_out]

open _root_.MeasureTheory in
/-- For differences of endpoint lengths, recover ordinary bounds
from bounds at all evaluations (swap arguments for lower bounds). -/
lemma ordinary_bound {R : Arith} {v : R.Place} {a b : ℝ} {X : R.Bundle}
    (S T : Sb (v.reduce a b X.obj)) {C : ℝ}
    (h : ∀ d : v.Eval, d.len S.obj - d.len T.obj ≤ C) :
    v.len S.obj - v.len T.obj ≤ C := by
  have loc (U : Sb (v.reduce a b X.obj)) : v.IsLocal U.obj :=
    (v.isLocal_reduce ..).of_monic U.incl_monic
  rw [← v.integral_len (loc S), ← v.integral_len (loc T),
    ← integral_sub (v.integrable_len _) (v.integrable_len _)]
  simpa using integral_mono_ae
    ((v.integrable_len S.obj).sub (v.integrable_len T.obj)) (integrable_const C)
    (Filter.Eventually.of_forall h)

/-- To read any of these calculations on the prime window with a chosen
evaluation, project to a single sector. The projection preserves evaluated
length, lattice operations, slide (so prefix pieces), specializations.
Thus e.g. interval length is preserved; likewise any evaluated comparison
(inclusion modulo length zero, i.e. length of meet equals length of left
side). -/
lemma sector_dictionary [HaveCanSpec] [HaveGroupingKit]
    (B : Base) [B.Regular] [B.R.Full]
    (F : GField) (X : B.R.Bundle) (p : Nat.Primes) (e : (B.prime p).Eval) :
    let v := B.sector p e F.toLField
    let u := B.prime p
    let t := (B.pal F).place v
    v.p = p ∧
    ∃ proj : ∀ a b, BoundedLatticeHom (Sb (u.reduce a b X.obj)) (Sb (t.reduce a b X.obj)),
      (∀ a b S, e.len S.obj = (e.part t).len (proj a b S).obj) ∧
      (∀ a b c d S, proj c d ((u.slide a b c d X.obj).push S) =
        (t.slide a b c d X.obj).push (proj a b S)) ∧
      (∀ a b s, proj a b (u.canSpec.sp a b X s) = (B.pal F).sp v a b X s) := by
  intro v u t
  have hp := B.p_sector p e F.toLField
  have h : t.SectorOf u := B.subsector_prime hp
  obtain ⟨proj, len, rest⟩ := subsector_dictionary h X
  refine ⟨hp, proj, fun a b S => ?_, rest⟩
  rw [len, h.part_expand (B.picks_sector ..)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
