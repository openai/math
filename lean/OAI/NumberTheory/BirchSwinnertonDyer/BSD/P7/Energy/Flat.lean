module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Session
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Studio.Fuse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cov
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Event

/-!
# Simultaneous coordinates from opposite scores

A single pair of opposite scores gives a full event apartment for the law,
using the pair-grid event calculus. Fuse these to realize independent
Gaussian coordinates jointly, and all mask observations as their sums.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
open P2 H SharedCat Obs MeasureTheory Set

section

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    (f g : Score L)

open Filter in
private theorem opposite (hz : f + g = 0) :
    ∃ A : Studio L f.law, A.flag id = f := by
  have line : ∀ᵐ z ∂f.pair g, z.1 + z.2 = 0 := by
    apply (ae_map_iff (p := fun x => x = 0) (f := fun z : ℝ × ℝ => z.1 + z.2) (by fun_prop)
      (measurableSet_singleton (0 : ℝ))).mp
    rw [← Score.law_add, hz, Score.zero_eq, Score.law_const]
    rw [ae_iff]; simp
  have ex (s) (hs : MeasurableSet s) : ∃ x, f.Event g x (Prod.fst ⁻¹' s) := by
    let u : Set (ℝ × ℝ) := {z | 0 < z.1 + z.2 ∨ (z.1 + z.2 = 0 ∧ z.1 ∈ s)}
    have e : u =ᵐ[f.pair g] Prod.fst ⁻¹' s := by
      filter_upwards [line] with z hz
      exact propext (show z ∈ u ↔ z.1 ∈ s by simp [u, hz])
    have up : IsUpperSet u := by
      rintro a b ⟨h, k⟩ (hp | ⟨hz, hs⟩)
      · exact Or.inl (by linarith)
      · rcases h.eq_or_lt with h | h
        · rcases k.eq_or_lt with k | k
          · exact Or.inr ⟨by rw [← h, ← k, hz], h ▸ hs⟩
          · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
    obtain ⟨x, hx⟩ := Score.Event.exists_of_upper
      ((measurable_fst hs).nullMeasurableSet.congr e.symm) up
    exact ⟨x, hx.congr e⟩
  choose! x hx using ex
  have uniq {s y} (hs : MeasurableSet s) (hy : f.Event g y (Prod.fst ⁻¹' s)) :
      x s = y := ((hx s hs).eq_iff hy).mpr .rfl
  let A : Studio L f.law := {
    event := x
    total := uniq .univ .univ
    mass := by
      intro s hs
      rw [← (hx s hs).measure, ← f.pair_fst g]
      simp only [Measure.real, Measure.map_apply measurable_fst hs]
    inter := fun hs ht => uniq (hs.inter ht) ((hx _ hs).inter (hx _ ht))
    union := fun hs ht => uniq (hs.union ht) ((hx _ hs).union (hx _ ht)) }
  use A
  ext t
  rw [A.level measurable_id]
  exact uniq measurableSet_Ici (.fst _)

omit [CompleteSpace L] in
private theorem singleton_studio {Ω : Type} [MeasurableSpace Ω] [Unique Ω]
    (m : size (⊤ : L) = 1) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Nonempty (Studio L μ) := by
  classical
  refine ⟨⟨fun s => if default ∈ s then ⊤ else ⊥, by simp, ?_, ?_, ?_⟩⟩
  · intro s hs
    rcases s.eq_empty_or_nonempty with rfl | h
    · simp
    · simp [h.eq_univ, m]
  · intro s t _ _; by_cases default ∈ s <;> simp_all
  · intro s t _ _; by_cases default ∈ s <;> simp_all

end

open _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped Score

variable {A : Arith}

private theorem slide {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : A.C} (S : Studio (Cut X) μ) (e : X ≅ Y) :
    ∃ S' : Studio (Cut Y) μ, ∀ {f}, Measurable f → S'.flag f = e ▶ₛ S.flag f := by
  let b : BoundedLatticeHom (Cut X) (Cut Y) :=
    { toFun := pushCut e.hom
      map_bot' := pushCut_bot _
      map_top' := pushCut_top_of_epi _
      map_inf' := pushCut_inf _
      map_sup' := pushCut_sup _ }
  refine ⟨S.across b (size_pushCut_mono _), fun hf =>
    Score.ext fun t => S.level_across _ _ hf t⟩

variable (D : BitDeck A)
variable {q : ℕ} [NeZero q] {c v : ℝ} (hc : 0 ≤ c) (hv : c ^ 2 * Real.log q = v)
include hc hv

attribute [local instance] FinAlphabet.of

private theorem letter :
    ∃ S : Studio (Cut (D.obj (Fin q))) (Gaussian.law v),
      S.flag id = (D.read full).scale c := by
  have he : ((D.read (full (α := Fin q))).scale c).law = Gaussian.law v := by
    rw [Score.law_scale _ hc, D.read_law, entropy_full, Nat.card_fin, ← hv]
    exact Gaussian.scale _
  obtain ⟨S, h⟩ := opposite ((D.read (full (α := Fin q))).scale c)
    ((D.minus _).scale c) (by rw [← Score.scale_add, D.full_add_minus]; simp)
  have hp : MeasurePreserving id _ _ := ⟨measurable_id, (Measure.map_id).trans he⟩
  exact ⟨S.via hp, (S.flag_via hp measurable_id).trans h⟩

variable {β : Type} [FinAlphabet β]

private theorem serial (k : ℕ) :
    ∀ {α : Type} [FinAlphabet α] (e : DigitCode α (Fin k) q),
    ∃ S : Studio (Cut (D.obj (α × β))) (iid (Fin k) v),
      ∀ s, S.flag (part s) = (D.read (ofCode e s).fst).scale c := by
  induction k with
  | zero =>
    intro α _ e
    obtain ⟨S⟩ := singleton_studio (L := Cut (D.obj (α × β))) (by simp) (iid (Fin 0) v)
    refine ⟨S, fun s => ?_⟩
    rw [show part s = fun _ => 0 by ext; exact Finset.sum_eq_zero fun i => Fin.elim0 i,
      show ((ofCode e s).fst : Obs (α × β)) = blank by ext; simp]
    simp [← Score.zero_eq]
  | succ k ih =>
    intro α _ e
    let γ := Fin k → Fin q
    let idc : DigitCode γ (Fin k) q := Equiv.refl _
    obtain ⟨S, h⟩ := letter D hc hv
    obtain ⟨T, ih⟩ := ih idc
    obtain ⟨F, fuse⟩ := S.fuse_flag T
    let i : Fin (k + 1) := 0
    let π := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    have mp : MeasurePreserving π.symm ((Gaussian.law v).prod (iid (Fin k) v))
        (iid (Fin (k + 1)) v) :=
      (measurePreserving_piFinSuccAbove (fun _ => Gaussian.law v) i).symm
    let d := e.trans (Fin.insertNthEquiv (fun _ => Fin q) i).symm
    let u : α × β ≃ Fin q × γ × β :=
      (d.prodCongr (Equiv.refl β)).trans (Equiv.prodAssoc ..)
    obtain ⟨A', ha⟩ := slide (F.via mp) (D.pair _ _ ≪≫ D.move u.symm)
    refine ⟨A', fun s => ?_⟩
    let t := Finset.univ.filter fun j => i.succAbove j ∈ s
    let f : ℝ → ℝ := if i ∈ s then id else fun _ => 0
    let o : Obs (Fin q) := if i ∈ s then full else blank
    have hf : Measurable f := by unfold f; split <;> fun_prop
    have sig : S.flag f = (D.read o).scale c := by
      unfold f o
      split
      · exact h
      · simp [← Score.zero_eq]
    have sum : (fun x => part s (π.symm x)) = fun x => f x.1 + part t x.2 := by
      funext x
      obtain ⟨y, rfl⟩ := π.surjective x
      rw [π.symm_apply_apply]
      have z := Fin.sum_univ_succAbove (fun j => if j ∈ s then y j else 0) i
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_filter] at z
      change (∑ j ∈ s, y j) = f (y i) + ∑ j ∈ t, y (i.succAbove j)
      rw [z]
      unfold f
      split <;> rfl
    rw [ha (part_meas s), F.flag_via mp (part_meas s), sum, fuse hf (part_meas t),
      sig, ih, Score.boxtimes, Score.leftCy_scale, Score.rightCy_scale, ← Score.scale_add,
      ← Score.boxtimes, Score.slideIso_scale, Score.slideIso_trans, D.pair_read, D.move_read,
      Equiv.symm_symm]
    congr 2
    ext a b
    simp [u, d, t, idc, i.forall_iff_succAbove]
    refine and_congr ?_ Iff.rfl
    by_cases hi : i ∈ s <;> simp [o, hi]
    rfl

theorem flat {ι α : Type} [Fintype ι] [FinAlphabet α] (e : DigitCode α ι q) :
    ∃ S : Studio (Cut (D.obj (α × β))) (iid ι v),
      ∀ s, S.flag (part s) = (D.read (ofCode e s).fst).scale c := by
  let d := Fintype.equivFin ι
  let e' := e.trans (Equiv.arrowCongr d (Equiv.refl _))
  obtain ⟨S, h⟩ := serial (β := β) D hc hv _ e'
  have mp : MeasurePreserving (fun y i => y (d i))
      (iid (Fin (Fintype.card ι)) v) (iid ι v) := by
    exact (measurePreserving_piCongrLeft (fun _ => Gaussian.law v) d).symm
  refine ⟨S.via mp, fun s => ?_⟩
  rw [S.flag_via mp (part_meas s), show (fun y => part s (fun i => y (d i))) =
    part (s.map d.toEmbedding) by ext; simp [part], h]
  congr 2
  ext a b
  simp [e', d.surjective.forall]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
