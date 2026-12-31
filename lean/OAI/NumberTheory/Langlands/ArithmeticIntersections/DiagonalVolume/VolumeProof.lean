module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume.Volume
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
import OAI.NumberTheory.Langlands.SectionContext
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws

/-!
# Many-factor volume theorem (`transfer:volume`) assuming KernelAPI

Applies the one-factor removal law repeatedly via Γ decomposition.
The private import supplies convenience lemmas about sections and cylinders under
the local hypotheses `FundamentalCurve.VTape.Valid`, which here are proved from Good via KernelAPI.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume

open FundamentalCurve

open Ctx Classical Finset
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
variable {x y : Ctx R.Bundle} {ι : Type}
variable {A B : ι → Slot s m} {f : ι → ι → Profile G} {g : ι → Profile G}

section
variable (i : ι) (r : Rest i → Seat s m x) (a : Slot s m)

/-- Place i on right and the rest on left. -/
def snoc (j : ι) : Seat s m (x.pair a.leaf) :=
  if h : j = i then ⟨a,.inr ..⟩ else (r ⟨j,h⟩).map (.inl ..)

lemma snoc_same : snoc i r a i = ⟨a,.inr ..⟩ := dite_eq_left rfl

lemma snoc_rest (j : Rest i) : snoc i r a j = (r j).map (.inl ..) := dite_eq_right j.2

lemma all_iff (p : ι → Prop) :
    (∀ j, p j) ↔ p i ∧ ∀ j : Rest i, p j := by
  refine ⟨fun h => ⟨h i,fun _ => h _⟩, fun ⟨h₁,h₂⟩ j => ?_⟩
  by_cases h : j = i
  · exact h ▸ h₁
  · exact h₂ ⟨j,h⟩

variable {i r}

lemma Whole.snoc_ok (hr : Whole r (fun j => A j)) :
    Whole (snoc i r (A i)) A where
  slot := by
    rw [all_iff i]
    exact ⟨by rw [snoc_same],fun j => by rw [snoc_rest]; exact hr.slot j⟩
  bij := by
    constructor
    · suffices ∀ j k, (snoc i r (A i) j).pos = (snoc i r (A i) k).pos → j = k from
        fun _ _ => this _ _
      rw [all_iff i]
      constructor
      · rw [all_iff i]
        refine ⟨fun _ => rfl,fun k => ?_⟩
        rw [snoc_same,snoc_rest]
        intro h
        cases h
      · intro j
        rw [all_iff i]
        constructor
        · rw [snoc_rest,snoc_same]
          intro h
          cases h
        · intro k
          rw [snoc_rest,snoc_rest]
          intro h
          exact congrArg Subtype.val (hr.bij.1 (Sum.inl.inj h))
    · rintro (j|_)
      · obtain ⟨k,rfl⟩ := hr.bij.2 j
        exact ⟨k,by dsimp only; rw [snoc_rest]; rfl⟩
      · exact ⟨i,by dsimp only; rw [snoc_same]; rfl⟩

end

lemma mult_split [Fintype ι] (A : ι → Slot s m) (i : ι) :
    mult A = (A i).k.mult * mult (fun j : Rest i => A j) := by
  unfold mult
  rw [Fintype.prod_eq_mul_prod_compl i]
  exact congrArg _ (Finset.prod_subtype (p := fun j => j ≠ i) _ (by simp) (fun j => (A j).k.mult))

lemma split_inf [Fintype ι] {α : Type*} [SemilatticeInf α] [OrderTop α] (i : ι) (v : ι → α) :
    univ.inf v = v i ⊓ univ.inf (fun j : Rest i => v j) := by
  refine eq_of_forall_le_iff fun a => ?_
  simp only [Finset.le_inf_iff, mem_univ, forall_const, le_inf_iff]
  exact all_iff i _

lemma tests_snoc [Fintype ι] (i : ι) (r : Rest i → Seat s m x)
    (a : Slot s m) (g : ι → Profile G) :
    tests (snoc i r a) g = (tLeft _).sub (a.k.ker a.w (g i)) ⊓
      (tRight _).sub (tests r (fun j => g j)) := by
  unfold tests
  erw [split_inf i, snoc_same, test, Emb.insertA_inr,
      ← Emb.insertA_inl (fun B => B) (y := a.leaf)]
  simp only [snoc_rest, Emb.insertA_finset_inf,insert_test]

lemma split_pair [Fintype ι] {α : Type*} [SemilatticeInf α] [OrderTop α]
    (i : ι) (v : ι → ι → α) (hs : ∀ j : Rest i, v i j = v j i) (h : v i i = ⊤) :
    (univ.inf fun j => univ.inf (v j)) =
      (univ.inf fun j : Rest i => v i j) ⊓
        (univ.inf fun j : Rest i => univ.inf fun k : Rest i => v j k) := by
  refine eq_of_forall_le_iff fun a => ?_
  simp only [Finset.le_inf_iff, mem_univ, forall_const, le_inf_iff]
  rw [all_iff i,all_iff i,h]
  constructor
  · exact fun ⟨⟨_,h₁⟩,h₂⟩ => ⟨h₁,fun j k => h₂ j k⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨le_top,h₁⟩,fun j => (all_iff i _).mpr ⟨(hs j) ▸ h₁ j,h₂ j⟩⟩

abbrev Slot.tape (a : Slot s m) : VTape R G := ⟨a.k,s⟩

variable [Arith.Ambient R] [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma Slot.valid (a : Slot s m) : a.tape.Valid :=
  VTape.valid a.good

lemma Whole.neutral {p : ι → Seat s m x} (hp : Whole p A) : x.Neutral := by
  intro j
  obtain ⟨i,rfl⟩ := hp.bij.2 j
  rw [Seat.lab,hp.slot]
  exact (A i).valid.neutral (A i).nonneg

section
variable (p q : Seat s m x) (u : Profile G) (hx : x.Neutral)

lemma edge_dual (hu : LowerSemicontinuous u) : edge p q u = edge q p u.dual := by
  unfold edge
  split
  next h =>
    have he : p.e.join q.e h.symm = (Iso.braid ..).symm.emb.trans (q.e.join p.e h) :=
      Emb.ext (by rintro (_|_) <;> rfl)
    rw [dite_eq_left h.symm, he, Emb.insertA_trans, Emb.insertA_iso, IsoA.push_eq_pull,
      Iso.cohGen_symm, Iso.cohGen_braid,
      (q.a.good.pair p.a.good).diagonal_dual q.a.nonneg p.a.nonneg hu]
    rfl
  next h => rw [dite_eq_right (fun h' => h h'.symm)]

include hx

lemma clear_edge : x.space.Clear (edge p q u) := by
  unfold edge
  split
  · have hk := q.a.good.sectionLaws.core_ker q.a.nonneg u
    exact p.a.valid.clear_insert _ hx
      (p.a.good.sectionLaws.clear_sections p.a.nonneg hk)
  · exact p.a.valid.clear_top hx.space

lemma core_test : s.Core x.space (test p u) :=
  p.a.valid.core_insert p.e hx (p.a.good.sectionLaws.core_ker p.a.nonneg u)

lemma sections_test (a : Slot s m) :
    a.k.sections s a.w x.space (test p u) =
    edge ⟨a, .inr x a.leaf⟩ (p.map (.inl ..)) u := by
  simp only [Seat.map,test,edge]
  have hd : (p.e.trans (.inl ..)).Disjoint (.inr x a.leaf) := by
    intro i j h
    cases h
  have he : (p.e.trans (.inl ..)).join (.inr ..) hd = p.e.pair (.refl _) :=
    Emb.ext (by rintro (_|_) <;> rfl)
  erw [dite_eq_left hd,he]
  exact a.valid.sections_insert p.e hx (p.a.good.sectionLaws.core_ker p.a.nonneg u) a.nonneg

end

variable [Fintype ι]

section
variable (hs : s.Valid m) (hx : x.Neutral) (p : ι → Seat s m x)
include hs hx

lemma clear_diag : x.space.Clear (diag p f) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    simp only [diag,univ_eq_empty,inf_empty]
    exact hs.action.clear_of_fixed (hs.action.core_top hx.space) (hs.action.act_top hx.space)
  | inr h =>
    have v := (p h.some).a.valid
    exact v.clear_finset_inf hx.space fun i _ =>
      v.clear_finset_inf hx.space fun j _ => clear_edge _ _ _ hx

lemma core_tests : s.Core x.space (tests p g) := by
  rw [tests,Finset.inf_eq_iInf]
  exact hs.action.core_iInf hx.space fun _ => hs.action.core_iInf hx.space fun _ =>
    core_test _ _ hx

end

variable {i : ι} {r : Rest i → Seat s m x}

lemma core_rowCut (hs : s.Valid m) (hx : x.Neutral) : s.Core x.space (rowCut f i r) :=
  hs.action.core_inf (core_tests hs hx _) (hs.action.core_clear hx.space (clear_diag hs hx _))

lemma diag_snoc (hf : Paired f) (hx : x.Neutral) (a : Slot s m) :
    diag (snoc i r a) f = a.k.sections s a.w x.space (rowCut f i r) := by
  have hs := a.good.sample
  have sc := a.good.sectionLaws
  have hd := clear_diag (f := fun j l : Rest i => f j l) hs hx r
  rw [rowCut, sc.sections_inf a.nonneg (core_tests hs hx _) (hs.action.core_clear hx.space hd),
    sc.sections_clear a.nonneg hx.space hd, tests, diag, split_pair i _ _ (edge_self ..)]
  · refine congrArg₂ (· ⊓ ·) ?_ ?_
    · refine Eq.trans ?_ (a.valid.sections_finset_inf hx.space
        (fun _ _ => core_test _ _ hx) a.nonneg).symm
      exact inf_congr rfl fun j _ => by
        rw [snoc_same,snoc_rest]
        exact (sections_test _ _ hx a).symm
    · erw [← Emb.insertA_inl (fun B => B) (y := a.leaf)]
      simp only [diag,snoc_rest,Emb.insertA_finset_inf,insert_edge]
  · intro j
    rw [edge_dual _ _ _ (hf.lower i j j.2.symm), hf.symm i j j.2.symm]

lemma vol_split (hf : Paired f) (hr : Whole r (fun j => A j)) (g : ι → Profile G) :
    vol A f g =
      rk ((A i).k.prior s (A i).w x.space (rowCut f i r) (g i) ⊓
        (tRight _).sub (tests r (fun j => g j))) / (A i).k.mult /
      mult (fun j : Rest i => A j) := by
  erw [hr.snoc_ok.vol_eq, mult_split A i, div_mul_eq_div_div, tests_snoc,
    diag_snoc hf hr.neutral, ← inf_assoc]
  rfl

lemma Slot.prior_zero (a : Slot s m) (X : x.space.Cut) :
    a.k.prior s a.w x.space X 0 = a.k.sections s a.w x.space X := by
  have : a.k.ker a.w 0 = ⊤ := a.valid.ranks.ker_zero a.nonneg
  simp [KernelSource.prior,this]

lemma tests_zero (p : ι → Seat s m x) : tests p 0 = ⊤ := by
  unfold tests
  refine top_unique (Finset.le_inf fun j _ => ?_)
  have : (p j).a.k.ker (p j).a.w 0 = ⊤ := (p j).a.valid.ranks.ker_zero (p j).a.nonneg
  simp [test,this]
  exact Emb.insertA_top ..

lemma cap (hf : Paired f) (hr : Whole r (fun j => A j)) :
    vol A f 0 = x.space.degree.capacity (rowCut f i r) (A i).w /
      mult (fun j : Rest i => A j) := by
  have hp : 0 < (A i).k.mult := (A i).valid.mult_pos
  have hc := core_rowCut (r := r) (f := f) (A i).good.sample hr.neutral
  rw [vol_split hf hr,Pi.zero_apply,Slot.prior_zero]
  erw [tests_zero]
  simp [(A i).good.sectionLaws.rk_sections (A i).nonneg hc, hp.ne']

lemma vol_zero (hw : (A i).w - (g i).mass ≤ 0) : vol A f g = 0 := by
  obtain ⟨_,p,hp⟩ := place A
  have ht : tests p g = ⊥ := by
    refine bot_unique ((Finset.inf_le (mem_univ i)).trans ?_)
    have h : (p i).a.w ≤ (g i).mass := by rw [hp.slot]; exact sub_nonpos.mp hw
    have hk : (p i).a.k.ker (p i).a.w (g i) = ⊥ :=
      (p i).a.valid.ranks.ker_bot (p i).a.nonneg h
    erw [test,hk,Emb.insertA_bot]
  rw [hp.vol_eq,ht,inf_bot_eq,rk_bot,zero_div]

lemma step (hf : Paired f) {g' : ι → Profile G}
    (hAB : (fun j : Rest i => A j) = (fun j : Rest i => B j))
    (hg : (fun j : Rest i => g j) = (fun j : Rest i => g' j))
    (hg' : g' i = 0) (hw : (A i).w - (g i).mass = (B i).w) :
    vol A f g = vol B f g' := by
  obtain ⟨_,r,hr⟩ := place (fun j : Rest i => A j)
  have hs := (A i).good.sample
  have hc := core_rowCut (r := r) (f := f) hs hr.neutral
  rw [vol_split hf hr,vol_split hf (A := B) (r := r) (hAB ▸ hr),hg',Slot.prior_zero,hAB,hg,
    ((A i).good.pair (B i).good).remove (B i).nonneg hc (core_tests hs hr.neutral _) hw]

lemma prior (hf : Paired f) (hw : ∀ i, (A i).w - (g i).mass = (B i).w) :
    vol A f g = vol B f 0 := by
  suffices h : ∀ S : Finset ι,
      vol A f g = vol (fun i => if i ∈ S then B i else A i) f
        (fun i => if i ∈ S then 0 else g i) by
    simpa using! h univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    rw [ih]
    apply step (i := i) hf
    · exact funext fun j => by simp [j.2]
    · exact funext fun j => by simp [j.2]
    · simp
    · simpa [hi] using hw i

omit [Arith.Ambient R] [KernelAPI] in
lemma rank_space (x : Ctx R.Bundle) : x.space.rank = ∏ i, (x.lab i).rank := by
  induction x using Ctx.induction with
  | one =>
    refine R.rank_unit.trans ?_
    change 1 = ∏ _i : Empty, _
    simp
  | leaf b => exact (Fintype.prod_unique (fun _ : Unit => b.rank)).symm
  | pair x y ih ik =>
    have h : (x.pair y).space.rank = x.space.rank * y.space.rank := R.rank_tensor ..
    rw [h,ih,ik]
    exact (Fintype.prod_sum_type (fun i : x.pos ⊕ y.pos => ((x.pair y).lab i).rank)).symm

lemma Whole.rank {p : ι → Seat s m x} (hp : Whole p A) :
    x.space.rank = mult A * ∏ j, (A j).w := by
  rw [rank_space,mult,← prod_mul_distrib]
  refine (Fintype.prod_bijective _ hp.bij _ _ ?_).symm
  intro j
  rw [Seat.lab,hp.slot]
  exact ((A j).valid.ranks.source.rank (A j).nonneg).symm

lemma lip (hf : Paired f) (hw : ∀ j, j ≠ i → (A j).w = (B j).w) :
    |vol A f 0 - vol B f 0| ≤ (∏ j : Rest i, (A j).w) * |(A i).w - (B i).w| := by
  let C j := if j = i then B j else A j
  have he : vol B f 0 = vol C f 0 := by
    apply prior hf
    intro j
    rw [Pi.zero_apply, show (0 : Profile G).mass = 0 from MeasureTheory.integral_zero _ _, sub_zero]
    by_cases h : j = i
    · simp [C,h]
    · simp [C,h,hw j h]
  obtain ⟨x,r,hr⟩ := place (fun j : Rest i => A j)
  have hc : (fun j : Rest i => C j) = (fun j : Rest i => A j) := funext fun j => ite_eq_right j.2
  have hr' : Whole r (fun j => C j) := hc.symm ▸ hr
  have hp : 0 < mult (fun j : Rest i => A j) :=
    prod_pos fun j _ => (A j).valid.mult_pos
  rw [he,cap hf hr,cap hf hr',hc, show C i = B i from ite_eq_left rfl, ← sub_div,abs_div,
    abs_of_pos hp,div_le_iff₀ hp]
  have h : rk (rowCut f i r) ≤ x.space.rank := (rk_mono le_top).trans (Sb.rk_top _).le
  refine (Degree.abs_capacity_sub_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [hr.rank]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume

public theorem volumeTheorem_of_kernelAPI [KernelAPI] : VolumeTheorem := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ A _ hf
  exact
    { clear := fun hp => clear_diag hs hp.neutral _
      unrestricted := fun hp => by rw [hp.vol_eq,tests_zero,inf_top_eq]
      capacity := fun _ => fun hr => cap hf hr
      prior := fun _ _ => prior hf
      zero := fun _ _ => vol_zero
      lip := fun _ _ => lip hf }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.DiagonalVolume
