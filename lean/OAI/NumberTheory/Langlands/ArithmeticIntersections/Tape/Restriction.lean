module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Joint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-! The period rule and joint surjectivity. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable (ht : t.Valid) {p : Nat.Primes} {x y h w : ℝ} {s : Finset (FBand L)}
include ht

private lemma period_rank (hh : 0 < h) (ps : FBand.Partition s x y)
    (pe : y - x = logPrime p) :
    ∑ I ∈ s, (t.S ⟨I,h,hh⟩ (h * logPrime p)).rank = (t.T (h * logPrime p)).rank := by
  simp only [ht.rankS, Box.mass, ← Finset.mul_sum, ps.sum_len, pe,
    ht.rank (mul_nonneg hh.le (logPrime_pos _).le)]

lemma periodR_joint (hp : p ∈ t.uses) (hh : 0 < h)
    (ps : FBand.Partition s x y) (pe : y - x = logPrime p)
    (hw : h * logPrime p ≤ w) (a b) :
    Joint s (fun I => t.evR p ⟨I,h,hh⟩ w a b) := by
  rcases le_total b a with le|le
  · intro I _
    refine ⟨⊥, ?_, fun _ _ _ => bot_le⟩
    have z := (P.place p).reduce_isZero le (t.S ⟨I,h,hh⟩ w).obj
    apply top_unique
    intro r _
    rw [IsZeroA.iff_elements.mp z r]
    exact Sb.zero_mem _
  obtain ⟨q,hq,ne⟩ := ht.exists_other p
  let u := h * logPrime p
  have j : Joint s (fun I => t.evR p ⟨I,h,hh⟩ u a b) :=
    (Joint.reduced_square _ (t.T u) (fun I => t.S ⟨I,h,hh⟩ u)
      (fun I => t.ev ⟨I,h,hh⟩ u) (P.place p) a b (ht.period_rank hh ps pe)).mpr
        (ht.period hh hp ps pe rfl le)
  have hu : 0 ≤ u := mul_nonneg hh.le (logPrime_pos _).le
  exact j.transport (t.radTR p q u w a b)
    (fun I => t.radSR p q ⟨I,h,hh⟩ u w a b)
    (fun _ _ => (ht.radSR_iso hp hq ne _ hw _ _).epic)
    (fun _ _ => ht.radT_evR p hq _ hu hw a b)

lemma periodG_joint (hp : p ∈ t.uses) (hh : 0 < h)
    (ps : FBand.Partition s x y) (pe : y - x = logPrime p)
    (hw : h * logPrime p ≤ w) :
    Joint s (fun I => t.evG ⟨I,h,hh⟩ w) :=
  Joint.reflect _ _ _ _ _ _ (ht.places.spec hp) zero_lt_one (ht.periodR_joint hp hh ps pe hw 0 1)

lemma periodG (hp : p ∈ t.uses) (hh : 0 < h)
    (ps : FBand.Partition s x y) (pe : y - x = logPrime p)
    (hw : w = h * logPrime p) :
    s.inf (fun I => (t.evG ⟨I,h,hh⟩ w).ker) = ⊥ := by
  subst w
  exact (Joint.generic_square _ _ (ht.period_rank hh ps pe)).mp
    (ht.periodG_joint hp hh ps pe le_rfl)

lemma exists_partition_period (I : FBand L) (p : Nat.Primes) :
    ∃ s : Finset (FBand L), FBand.Partition s I.lo (I.lo + logPrime p) ∧ I ∈ s :=
  I.exists_partition_mem le_rfl
    (sub_le_iff_le_add'.mp (I.short.trans (ht.lt_logPrime p).le))

lemma evR_epic (hp : p ∈ t.uses) {B : Box L} (hw : B.age * logPrime p ≤ w) (a b) :
    (t.evR p B w a b).Epic := by
  obtain ⟨s,ps,h⟩ := ht.exists_partition_period B.band p
  exact (ht.periodR_joint hp B.pos ps (by simp) hw a b).epic h

lemma evG_epic (hp : p ∈ t.uses) {B : Box L} (hw : B.age * logPrime p ≤ w) :
    (t.evG B w).Epic := by
  obtain ⟨s,ps,h⟩ := ht.exists_partition_period B.band p
  exact (ht.periodG_joint hp B.pos ps (by simp) hw).epic h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

end

/-! Slot restrictions: subdivision in frequency. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} (ht : t.Valid)
variable {B C D : Box L} {p : Nat.Primes}
variable {s : Finset (FBand L)} {h : ℝ}
include ht

lemma resR_joint (hp : p ∈ t.uses)
    (dis : (s : Set (FBand L)).PairwiseDisjoint FBand.region)
    (bd : ∀ I ∈ s, I ≤ B.band) (hh : 0 < h) (le : h ≤ B.age) (u a b) :
    Joint s (fun I => t.resR p B ⟨I,h,hh⟩ u a b) := by
  have hi : B.band.hi ≤ B.band.lo + logPrime p :=
    sub_le_iff_le_add'.mp (B.band.short.trans (ht.lt_logPrime p).le)
  obtain ⟨s',ps,sub⟩ := FBand.exists_partition_superset (B.band.lt.le.trans hi) ht.pos dis
    (fun I hI => (bd I hI).1) (fun I hI => (bd I hI).2.trans hi)
  let w := max u (h * logPrime p)
  have uw : u ≤ w := le_max_left ..
  have hw : h * logPrime p ≤ w := le_max_right ..
  have zero := (mul_nonneg hh.le (logPrime_pos p).le).trans hw
  obtain ⟨q,hq,hne⟩ := ht.exists_other p
  let e (C) := (ht.radSR_iso hp hq hne C uw a b).iso
  refine ((ht.periodR_joint hp hh ps (by simp) hw a b).subset sub).transport
    (t.evR p B w a b ≫ₐ (e B).inv) (fun I => (e ⟨I,h,hh⟩).inv)
    (fun _ _ => (e _).inv_epic) ?_
  intro I hI
  let C : Box L := ⟨I,h,hh⟩
  have l : C ≤ B := ⟨bd I hI,le⟩
  have sq : t.resR p B C u a b ≫ₐ (e C).hom = (e B).hom ≫ₐ t.resR p B C w a b :=
    (ht.radS_resR p hq l uw a b).symm
  refine (e C).seq_hom_eq_iff.mp ?_
  rw [Mor.seq_assoc, sq, Mor.seq_assoc, IsoA.inv_hom_seq, ht.ev_resR p l zero]

lemma resG_joint
    (dis : (s : Set (FBand L)).PairwiseDisjoint FBand.region)
    (bd : ∀ I ∈ s, I ≤ B.band) (hh : 0 < h) (le : h ≤ B.age) (w) :
    Joint s (fun I => t.resG B ⟨I,h,hh⟩ w) := by
  obtain ⟨p,hp⟩ := ht.uses_nonempty
  exact Joint.reflect _ _ _ _ _ _ (ht.places.spec hp) zero_lt_one
    (ht.resR_joint hp dis bd hh le w 0 1)

lemma resR_epic (hp : p ∈ t.uses) (le : C ≤ B) (w a b) :
    (t.resR p B C w a b).Epic :=
  (ht.resR_joint hp (FBand.Partition.singleton C.band).disjoint
    (by simpa using le.1) C.pos le.2 w a b).epic (Finset.mem_singleton_self C.band)

lemma resG_epic (le : C ≤ B) (w) : (t.resG B C w).Epic :=
  (ht.resG_joint (FBand.Partition.singleton C.band).disjoint
    (by simpa using le.1) C.pos le.2 w).epic (Finset.mem_singleton_self C.band)

private lemma subdivision_rank (ps : FBand.Partition s B.band.lo B.band.hi) (w) :
    ∑ I ∈ s, (t.S (B.withBand I) w).rank = (t.S B w).rank := by
  simp only [ht.rankS, Box.mass, Box.withBand_band, Box.withBand_age, ← Finset.mul_sum,
    ps.sum_len]
  rfl

lemma resR_subdivide (hp : p ∈ t.uses) (ps : FBand.Partition s B.band.lo B.band.hi)
    (w a b) :
    s.inf (fun I => (t.resR p B (B.withBand I) w a b).ker) = ⊥ :=
  (Joint.reduced_square _ _ _ _ _ a b (ht.subdivision_rank ps w)).mp
    (ht.resR_joint hp ps.disjoint (fun _ => ps.bound) B.pos le_rfl w a b)

lemma resG_subdivide (ps : FBand.Partition s B.band.lo B.band.hi) (w) :
    s.inf (fun I => (t.resG B (B.withBand I) w).ker) = ⊥ :=
  (Joint.generic_square _ _ (ht.subdivision_rank ps w)).mp
    (ht.resG_joint ps.disjoint (fun _ => ps.bound) B.pos le_rfl w)

omit ht in
private lemma pair (cl : C ≤ B) (dl : D ≤ B)
    (dis : Disjoint C.band.region D.band.region) :
    ∃ s : Finset (FBand L), (s : Set (FBand L)).PairwiseDisjoint FBand.region ∧
      (∀ I ∈ s, I ≤ B.band) ∧ C.band ∈ s ∧ D.band ∈ s ∧ C.band ≠ D.band := by
  classical
  refine ⟨{C.band, D.band}, ?_, by simp [cl.1,dl.1], by simp, by simp,
    fun e => C.band.not_disjoint_region (by rwa [← e] at dis)⟩
  simp only [Finset.coe_insert, Finset.coe_singleton]
  intro i hi j hj ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · contradiction
  · exact dis
  · exact dis.symm
  · contradiction

lemma resR_ker_sup (hp : p ∈ t.uses) (cl : C ≤ B) (dl : D ≤ B)
    (dis : Disjoint C.band.region D.band.region) (w a b) :
    (t.resR p B C w a b).ker ⊔ (t.resR p B D w a b).ker = ⊤ := by
  have inc (C) (l : C ≤ B) :
      (t.resR p B (B.withBand C.band) w a b).ker ≤ (t.resR p B C w a b).ker := by
    have e := ht.res_resR p w (show B.withBand C.band ≤ B from ⟨l.1,le_rfl⟩)
      (show C ≤ _ from ⟨le_rfl,l.2⟩) a b
    rw [← e]
    exact Mor.ker_le_seq ..
  obtain ⟨_,dp,bd,c,d,ne⟩ := pair cl dl dis
  exact top_unique (((ht.resR_joint hp dp bd B.pos le_rfl w a b).ker_sup c d ne).ge.trans
    (sup_le_sup (inc C cl) (inc D dl)))

lemma resG_ker_sup (cl : C ≤ B) (dl : D ≤ B)
    (dis : Disjoint C.band.region D.band.region) (w) :
    (t.resG B C w).ker ⊔ (t.resG B D w).ker = ⊤ := by
  have inc (C) (l : C ≤ B) :
      (t.resG B (B.withBand C.band) w).ker ≤ (t.resG B C w).ker := by
    have e := ht.res_resG w (show B.withBand C.band ≤ B from ⟨l.1,le_rfl⟩)
      (show C ≤ _ from ⟨le_rfl,l.2⟩)
    rw [← e]
    exact Mor.ker_le_seq ..
  obtain ⟨_,dp,bd,c,d,ne⟩ := pair cl dl dis
  exact top_unique (((ht.resG_joint dp bd B.pos le_rfl w).ker_sup c d ne).ge.trans
    (sup_le_sup (inc C cl) (inc D dl)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

end

/-!
# Paths and compatibility of slot comparisons

A comparison commutes with evaluation and radices.
These two properties imply uniqueness and surjectivity.
Moreover `comparison_nat` gives compatibility with other reduction windows.
Take the functor `F` there to be the identity and the transformation between
reductions to be a slide: this gives compatibility with window subdivision.
Take `F` to be shift and the transformation the translation isomorphism:
this gives translation compatibility.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

abbrev ComparisonType (t : Tape P L) (p : Nat.Primes) (a b : ℝ) (B C : Box L) :=
  ∀ w, Mor (P.reduce p a b (t.S B w).obj) (P.reduce p a b (t.S C w).obj)

structure Comparison (t : Tape P L) (p : Nat.Primes) (a b : ℝ) (B C : Box L)
    (f : t.ComparisonType p a b B C) : Prop where
  ev {w} : 0 ≤ w → t.evR p B w a b ≫ₐ f w = t.evR p C w a b
  rad {q u w} : q ∈ t.uses → u ≤ w →
    t.radSR p q B u w a b ≫ₐ f w = f u ≫ₐ t.radSR p q C u w a b

variable {t : Tape P L} {B C D : Box L} {p : Nat.Primes} {a b a' b' : ℝ}
variable {f : t.ComparisonType p a b B C}

lemma Comparison.seq {g : t.ComparisonType p a b C D}
    (hf : t.Comparison p a b B C f) (hg : t.Comparison p a b C D g) :
    t.Comparison p a b B D (fun w => f w ≫ₐ g w) where
  ev hw := by rw [← Mor.seq_assoc, hf.ev hw, hg.ev hw]
  rad hq h := by rw [← Mor.seq_assoc, hf.rad hq h, Mor.seq_assoc, hg.rad hq h, Mor.seq_assoc]

namespace Valid

variable (ht : t.Valid)
include ht

lemma res_comparison (p a b) (le : C ≤ B) :
    t.Comparison p a b B C (fun w => t.resR p B C w a b) where
  ev h := ht.ev_resR _ le h _ _
  rad hq h := ht.radS_resR _ hq le h _ _

lemma cross_comparison (hp : p ∈ t.uses) {j} (c : Cross p j B C a b) :
    t.Comparison p a b B C (fun w => t.cross p B C w a b) where
  ev h := ht.ev_cross hp c h
  rad hq h := ht.radS_cross hp hq c h

omit ht in
private lemma large_width (B : Box L) (p) (u : ℝ) :
    ∃ w, u ≤ w ∧ 0 ≤ w ∧ B.age * logPrime p ≤ w :=
  ⟨max (max u 0) _,le_max_of_le_left (le_max_left ..),le_max_of_le_left (le_max_right ..),
    le_max_right ..⟩

lemma comparison_epi (hp : p ∈ t.uses) (hf : t.Comparison p a b B C f) (u) :
    (f u).Epic := by
  obtain ⟨w,h,hw,le⟩ := large_width C p u
  have ew : (f w).Epic :=
    Mor.Epic.of_seq (by rw [hf.ev hw]; exact ht.evR_epic hp le a b)
  obtain ⟨q,hq,n⟩ := ht.exists_other p
  let i := (ht.radSR_iso hp hq n C h a b).iso
  have e : (f u ≫ₐ i.hom).Epic := by
    change (f u ≫ₐ t.radSR p q C u w a b).Epic
    rw [← hf.rad hq h]
    exact (ht.radSR_iso hp hq n B h a b).epic.seq ew
  simpa using e.seq i.inv_epic

lemma cross_epi (hp : p ∈ t.uses) {j} (c : Cross p j B C a b) (w) :
    (t.cross p B C w a b).Epic :=
  ht.comparison_epi hp (ht.cross_comparison hp c) w

lemma comparison_nat (hp : p ∈ t.uses)
    {g : t.ComparisonType p a' b' B C}
    (hf : t.Comparison p a b B C f) (hg : t.Comparison p a' b' B C g)
    (F : AF R.C R.C)
    (i : ∀ X, Mor (P.reduce p a b X) (F (P.reduce p a' b' X)))
    (nat : ∀ {X Y} (k : Mor X Y),
      (P.reduce p a b).map k ≫ₐ i Y = i X ≫ₐ F.map ((P.reduce p a' b').map k))
    (u) : f u ≫ₐ i _ = i _ ≫ₐ F.map (g u) := by
  obtain ⟨w,h,hw,le⟩ := large_width B p u
  have eq : f w ≫ₐ i _ = i _ ≫ₐ F.map (g w) := by
    have ev (C : Box L) : t.evR p C w a b ≫ₐ i _ = i _ ≫ₐ F.map (t.evR p C w a' b') :=
      nat _
    apply (ht.evR_epic hp le a b).cancel.mp
    rw [← Mor.seq_assoc, hf.ev hw, ← Mor.seq_assoc, ev B, ev C, Mor.seq_assoc, ← F.map_seq, hg.ev hw]
  obtain ⟨q,hq,n⟩ := ht.exists_other p
  have rad (C : Box L) : t.radSR p q C u w a b ≫ₐ i _ =
      i _ ≫ₐ F.map (t.radSR p q C u w a' b') := nat _
  apply (F.map_isIso (ht.radSR_iso hp hq n C h a' b')).monic.cancel.mp
  rw [Mor.seq_assoc, ← rad, ← Mor.seq_assoc, ← hf.rad hq h, Mor.seq_assoc, eq,
    ← Mor.seq_assoc, rad, Mor.seq_assoc, ← F.map_seq, hg.rad hq h, F.map_seq, Mor.seq_assoc]

lemma comparison_unique (hp : p ∈ t.uses)
    {g : t.ComparisonType p a b B C}
    (hf : t.Comparison p a b B C f) (hg : t.Comparison p a b B C g)
    (w) : f w = g w := by
  simpa using ht.comparison_nat hp hf hg (AF.id _) (fun _ => aid _) (by simp) w

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

end
