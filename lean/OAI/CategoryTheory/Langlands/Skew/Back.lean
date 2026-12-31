module

public import OAI.CategoryTheory.Langlands.Skew.Pointwise

/-!
# The compatible integral retractions

The idempotent R for a cut has range this cut amplified and
interacts particularly well with the corresponding projection p:
projecting and then applying R is R, while applying R and then
projecting is p. Thus projection identifies the range of R with
the slice and R is given by the inverse and projection. These are
identities of integral arrows.

For two nested cuts we need the corresponding projections nested
and then the R's are too.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {M : Model} {X C : Bundle M}

namespace Glance

variable (G : Glance M)

theorem fixes {p : Mor X X} (h : p ≫ₐ p = p)
    {Y : Bundle M} {f : Mor Y X} (hf : (G.F.map f).range ≤ (G.F.map p).range) :
    f ≫ₐ p = f := by
  apply G.behavior.faithful
  rw [AF.map_seq]
  apply Mor.ext
  intro y
  obtain ⟨x, hx⟩ := hf (show G.F.map f y ∈ (G.F.map f).range from ⟨_, rfl⟩)
  rw [Mor.seq_apply, ← hx, ← Mor.seq_apply, ← AF.map_seq, h]

/-- Any idempotent actually splits; one can use any saturated presentation of its image. -/
theorem splits {p : Mor X X} (h : p ≫ₐ p = p)
    {Y : Bundle M} {i : Mor Y X} (hi : StrictIn i)
    (e : (G.F.map i).range = (G.F.map p).range) :
    ∃ b, i ≫ₐ b = aid Y ∧ b ≫ₐ i = p := by
  obtain ⟨b, k⟩ := (hi.factor p).mp ((G.sub_range hi p).mp e.ge)
  exact ⟨b, hi.cancel (by rw [Mor.seq_assoc, k, Mor.aid_seq]; exact G.fixes h e.le), k⟩

/-- R is a retraction onto the amplified cut through projection p. -/
structure Retracts (U : Sb (G.F X)) (p R : Mor (X ⊗ₒ C) (X ⊗ₒ C)) : Prop where
  range : (G.F.map R).range = G.amp C U
  project : R ≫ₐ p = p
  retract : p ≫ₐ R = R

namespace Retracts
variable {G} {U V : Sb (G.F X)} {p q R S : Mor (X ⊗ₒ C) (X ⊗ₒ C)}
    (h : G.Retracts U p R)
include h

theorem idem : R ≫ₐ R = R :=
  calc
    _ = (R ≫ₐ p) ≫ₐ R := by rw [Mor.seq_assoc, h.retract]
    _ = _ := by rw [h.project, h.retract]

theorem nested (k : G.Retracts V q S) (e : U ≤ V) (f : q ≫ₐ p = p) :
    R ≫ₐ S = R ∧ S ≫ₐ R = R := by
  refine ⟨G.fixes k.idem ?_, ?_⟩
  · rw [h.range, k.range]
    exact G.amp_mono C e
  · have g : q ≫ₐ R = R := by
      rw [← h.retract, ← Mor.seq_assoc, f]
    rw [← g, ← Mor.seq_assoc, k.project]

/-- R actually comes from a retraction onto the indicated saturated bundle. -/
theorem splits {Y : Bundle M} {i : Mor Y X} (hi : StrictIn i)
    (e : (G.F.map i).range = U) :
    ∃ b, (i ▷ₐ C) ≫ₐ b = aid _ ∧ b ≫ₐ (i ▷ₐ C) = R :=
  G.splits h.idem (hi.passive C) (by rw [← G.amp_range, e, h.range])

end Retracts
end Glance

theorem Works.retracts [LengthComplete M.C] (G : Glance M) (U : Sb (G.F X))
    (aux : ∀ e, size e C = 1)
    {p : Mor (X ⊗ₒ C) (X ⊗ₒ C)} (h : Works p (fun e => (G.ev e).sb U)) :
    ∃ R, G.Retracts U p R := by
  obtain ⟨Y, i, hi, ei⟩ := G.lift (G.amp C U)
  have ep : G.shot p U = (G.F.map p).range := by
    apply (len_faithful G.cat).sb_eq
    · unfold Glance.shot
      exact Mor.push_le_range ..
    · unfold Length.sb
      rw [← G.mean, ← G.mean]
      exact integral_congr_ae (Filter.Eventually.of_forall fun e =>
        (h.eval_shot G U e).trans ((min_self _).trans (h.rank G e).symm))
  have same : (len G.cat).sb (G.shot p U) = (len G.cat).sb (G.amp C U) := by
    unfold Length.sb
    rw [← G.mean, ← G.mean]
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    change (G.ev e).sb _ = (G.ev e).sb _
    rw [h.eval_shot, min_self, G.eval_amp, aux, mul_one]
  have hi' : StrictIn (i ≫ₐ p) := by
    intro d
    rw [(len_faithful M.C).monic_iff, ← (len M.C).rk_monic (hi d), AF.map_seq,
      Length.rk, Length.rk, Mor.range_seq, ← G.red_range hi, ei,
      ← h.red_shot, G.rank_red, G.rank_red, same]
  have q : (G.F.map (i ≫ₐ p)).range = (G.F.map p).range := by
    rw [AF.map_seq, Mor.range_seq, ei]
    exact ep
  obtain ⟨b, g, k⟩ := G.splits h.idem hi' q
  refine ⟨b ≫ₐ i, ?_, (Mor.seq_assoc ..).trans k, ?_⟩
  · have he : (G.F.map b).Epic := by
      apply Mor.Epic.of_seq (f := G.F.map (i ≫ₐ p))
      rw [← AF.map_seq, g, AF.map_aid]
      exact (Mor.IsIso.aid _).epic
    rw [AF.map_seq, he.range_seq, ei]
  · have pb : p ≫ₐ b = b := calc
      _ = (b ≫ₐ i ≫ₐ p) ≫ₐ b := by rw [k]
      _ = _ := by rw [Mor.seq_assoc, g, Mor.seq_aid]
    rw [← Mor.seq_assoc, pb]

namespace Light

variable (G : Glance M) {r : ℝ} (l : Light X r)

theorem empty : l.slice ∅ = 0 := by
  rw [← Set.compl_univ, l.compl _ MeasurableSet.univ, l.univ, sub_self]

theorem disjoint {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    l.slice s ≫ₐ l.slice t = 0 ∧ l.slice (s ∪ t) = l.slice s + l.slice t := by
  have z : l.slice s ≫ₐ l.slice t = 0 := by
    rw [← l.inter _ _ hs ht, h.inter_eq, l.empty]
  refine ⟨z, sub_right_inj.mp (show aid _ - _ = _ from ?_)⟩
  rw [← l.compl _ (hs.union ht), Set.compl_union, l.inter _ _ hs.compl ht.compl,
    l.compl _ hs, l.compl _ ht, Mor.seq_sub, Mor.seq_aid, Mor.sub_seq,
    Mor.aid_seq, z, sub_zero, sub_add_eq_sub_sub]

/-- Slice splitting, uniform law, pointwise maximal generic projection. -/
theorem meter [LengthComplete M.C] (s : Set ℝ) (hs : MeasurableSet s) :
    (∃ (Y : Bundle M) (i : Mor Y (X ⊗ₒ l.aux)) (b : Mor (X ⊗ₒ l.aux) Y),
      i ≫ₐ b = aid Y ∧ b ≫ₐ i = l.slice s ∧
      (∀ e, size e Y = part s * r) ∧ bulk Y = part s * r) ∧
    ∀ (U : Sb (G.F X)) (e : M.w.Ω),
      (G.ev e).sb (G.shot (l.slice s) U) = min ((G.ev e).sb U) (part s * r) := by
  have h := l.works s hs
  obtain ⟨Y, i, hi, he⟩ := G.lift (G.F.map (l.slice s)).range
  obtain ⟨b, f, g⟩ := G.splits h.idem hi he
  have a e : size e Y = part s * r := by
    have z := h.rank G e
    rw [Length.rk, ← he, ← Length.rk, Length.rk_monic _ (G.behavior.mono hi)] at z
    exact z
  exact ⟨⟨Y, i, b, f, g, a, by rw [← size_mean, funext a, integral_const, probReal_univ, one_smul]⟩,
    fun U e => h.eval_shot G U e⟩

/-- Here constant means constant evaluated rank (equal to ordinary rank). -/
def Constant (U : Sb (G.F X)) : Prop :=
  ∀ e, (G.ev e).sb U = (len G.cat).sb U

theorem constant_of (U : Sb (G.F X)) {a : ℝ} (h : ∀ e, (G.ev e).sb U = a) :
    Constant G U := by
  intro e
  rw [h, Length.sb, ← G.mean]
  rw [show (fun t => G.ev t U.obj) = fun _ => a from funext h,
    integral_const, probReal_univ, one_smul]

def initial (U : Sb (G.F X)) : Mor (X ⊗ₒ l.aux) (X ⊗ₒ l.aux) :=
  l.slice (Set.Iic ((len G.cat).sb U / r))

theorem initial_works {U : Sb (G.F X)} (h : Constant G U) :
    Works (l.initial G U) (fun e => (G.ev e).sb U) := by
  have full : len G.cat (G.F X) = r := by
    rw [G.behavior.bulk_eq, ← size_mean, funext l.size_X, integral_const, probReal_univ, one_smul]
  let a := (len G.cat).sb U
  let x := a / r
  have hx : x ≤ 1 := (div_le_one l.pos).mpr (((len G.cat).sb_le U).trans_eq full)
  have nn : 0 ≤ x := div_nonneg ((len G.cat).sb_nonneg U) l.pos.le
  have he : part (Set.Iic x) = x := by
    have hc : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 x :=
      Set.ext fun _ => ⟨fun e => ⟨e.2.1, e.1⟩, fun e => ⟨e.2, e.1, e.2.trans hx⟩⟩
    rw [part, Measure.real, Measure.restrict_apply measurableSet_Iic,
      hc, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal nn]
  rw [show (fun e => (G.ev e).sb U) = fun _ => part (Set.Iic x) * r from
    funext fun e => by rw [h e, he]; exact (div_mul_cancel₀ a l.pos.ne').symm]
  exact l.works _ measurableSet_Iic

theorem return_constant [LengthComplete M.C] :
    ∃ R : {U // Constant (X := X) G U} → Mor (X ⊗ₒ l.aux) (X ⊗ₒ l.aux),
      (∀ U, G.Retracts U.val (l.initial G U.val) (R U)) ∧
      ∀ U V, U.val ≤ V.val → R U ≫ₐ R V = R U ∧ R V ≫ₐ R U = R U := by
  choose R h using fun U : {U // Constant (X := X) G U} =>
    (l.initial_works G U.prop).retracts G U.val l.size_aux
  refine ⟨R, h, fun U V e => (h U).nested (h V) e ?_⟩
  unfold initial
  rw [← l.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_eq_right.mpr]
  exact Set.Iic_subset_Iic.mpr
    (div_le_div_of_nonneg_right ((len G.cat).sb_mono e) l.pos.le)

end Light

namespace Tracks

variable [LengthComplete M.C] {r : ℝ} {l : Light X r} (t : Tracks l) (G : Glance M)

/-- The selector at the width-one reduction; one might think of this
as cutting according to the rank threshold appropriate to each evaluation. -/
def readout (U : Sb (G.F X)) := t.select (G.red U 1)

theorem correct (U : Sb (G.F X)) : Works (t.readout G U) (fun e => (G.ev e).sb U) := by
  have h := t.works (G.red U 1)
  simp only [G.eval_red, NNReal.coe_one, one_mul] at h
  exact h

theorem initial_eq {U : Sb (G.F X)} (h : Light.Constant G U) :
    t.readout G U = l.initial G U :=
  t.initial fun e => by rw [G.eval_red, NNReal.coe_one, one_mul]; exact h e

theorem readout_nested {U V : Sb (G.F X)} (h : U ≤ V) :
    t.readout G U ≫ₐ t.readout G V = t.readout G U ∧
    t.readout G V ≫ₐ t.readout G U = t.readout G U :=
  t.nested fun e => (M.w.ev e).sb_mono ((G.le_iff U V).mp h 1)

theorem return_all :
    ∃ R : Sb (G.F X) → Mor (X ⊗ₒ l.aux) (X ⊗ₒ l.aux),
      (∀ U, G.Retracts U (t.readout G U) (R U)) ∧
      ∀ U V, U ≤ V → R U ≫ₐ R V = R U ∧ R V ≫ₐ R U = R U := by
  choose R h using fun U => (t.correct G U).retracts G U l.size_aux
  exact ⟨R, h, fun U V e => (h U).nested (h V) e (t.readout_nested G e).2⟩

end Tracks
end OAI.CategoryTheory.Langlands.Skew
