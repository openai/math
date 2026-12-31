module

public import OAI.NumberTheory.Langlands.External
public import OAI.NumberTheory.Langlands.AG.Op.Calibrated
import OAI.NumberTheory.Langlands.AG.CalibrationHomotopy
import OAI.NumberTheory.Langlands.AG.Op.CalibratedCompose

/-! # Putting together calibrations -/

@[expose] public section

open CategoryTheory hiding pi prod

namespace OAI.NumberTheory.Langlands.AG.Op
open Space
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {B : Space k}

section
variable {L X X' : Space k} {f : X' ⟶ X}

/-- Kernel that is calibrated after base change. -/
structure Calibrates (α : Op f) (s : B ×ₛ L ⟶ X) (d : ℤ) : Prop where
  rep : BRep f
  base {N} {a : N ⟶ X'} {j : N ⟶ B ×ₛ L} (h : IsPullback a j f s) :
    (α.base h).Calibrated d

lemma Calibrated.calibrates {A} {j : X' ⟶ A ×ₛ L} {α : Op j} {d}
    (H : α.Calibrated d) (i : B ⟶ A) :
    α.Calibrates (prod.map i (𝟙 _)) d :=
  ⟨H.rep, H.base i⟩

variable {α : Op f} {s : B ×ₛ L ⟶ X} {d}

lemma Calibrates.factor (H : α.Calibrates s d)
    {Y Y'} {g : Y' ⟶ Y} {a : Y' ⟶ X'} {b : Y ⟶ X}
    (h : IsPullback a g f b) {t : B ×ₛ L ⟶ Y} (e : t ≫ b = s) :
    (α.base h).Calibrates t d := by
  subst s
  refine ⟨H.rep.base h, fun h' => ?_⟩
  rw [base_base]
  exact H.base _

lemma Calibrates.outer (H : α.Calibrates s d)
    {M Y Y'} {g : Y' ⟶ Y} {β : Op g} {t : B ×ₛ M ⟶ Y} {d'}
    (K : β.Calibrates t d')
    {T} {u : T ⟶ L} {v : T ⟶ M} (h : IsPullback u v L.toPt M.toPt) :
    (α.outer β).Calibrates
      (prod.lift (prod.map (𝟙 _) u ≫ s) (prod.map (𝟙 _) v ≫ t)) (d + d') := by
  refine ⟨H.rep.prod_map K.rep, ?_⟩
  let st := prod.lift (prod.map (𝟙 _) u ≫ s) (prod.map (𝟙 _) v ≫ t)
  intro W a j h₀
  obtain ⟨N,i,p,r⟩ := obtain_pb f s
  obtain ⟨O,k₀,q,z⟩ := obtain_pb g t
  obtain ⟨A,b,r₁,r₁pb⟩ := obtain_pb (prod.map f (𝟙 Y)) st
  obtain ⟨m,r₂,e⟩ := split_pb (g := prod.map (𝟙 _) g) h₀ r₁pb
  have hu := r₁pb.paste_horiz (prod.map_fst_pb _ _)
  have hv := r₂.paste_horiz (prod.map_snd_pb _ _)
  obtain ⟨c,hc,ec⟩ := map_pb hu r (show prod.map (𝟙 _) u ≫ s = st ≫ prod.fst from rfl)
  let w := prod.lift (c ≫ p ≫ prod.fst) (r₁ ≫ prod.snd ≫ v)
  have ew : w = r₁ ≫ prod.map (𝟙 _) v := by
    apply prod.hom_ext
    · have hh := congrArg (· ≫ prod.fst) hc.w; exact hh
    · rfl
  have ew' : w ≫ t = b ≫ prod.snd := by
    rw [ew]
    exact congrArg (· ≫ prod.snd) r₁pb.w.symm
  obtain ⟨n,hn,en⟩ := map_pb hv z ew'
  have comb := (H.base r).combine (K.base z) h hc (p ≫ prod.fst) hn e
  erw [Op.outer, thenAs_base _ _ (H.rep.prod_map (.id _))
      (BRep.prod_map (.id _) K.rep) r₁pb r₂ e,
      base_base, base_base]
  rw [base_base, base_base] at comb
  unfold w at ew'
  simp only [ec, en, ew'] at comb
  exact comb

end

variable [GradeLaw (Space k)]
  {ι : Type} [fi : Fintype ι]
  {L X X' : ι → Space k} {d : ι → ℤ}

lemma Calibrates.family {f : ∀ i, X' i ⟶ X i} {α : ∀ i, Op (f i)}
    {s : ∀ i, B ×ₛ L i ⟶ X i}
    (H : ∀ i, (α i).Calibrates (s i) (d i)) :
    (family α).Calibrates
      (pi.lift fun i => prod.map (𝟙 _) (pi.π L i) ≫ s i) (∑ i, d i) := by
  classical
  induction ι, fi using wide.inductionF with
  | empty =>
    have := pi.map_iso f isEmptyElim
    have : IsIso (pi L).toPt := by
      apply (Space.isIso_iff_bijective _).2
      intro A
      exact ⟨fun _ _ _ => funext isEmptyElim, fun _ => ⟨isEmptyElim,rfl⟩⟩
    rw [family_empty, Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨.iso _, fun h => ((BEquiv.homotopy_iso _).base h).calibrated (.iso _)⟩
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [family_step _ i rfl, Fintype.sum_eq_add_sum_subtype_ne d i]
    have pb : IsPullback (pi.π L i) (pi.omitAt L i) (toPt _) (toPt _) := by
      have h : IsPullback (pi.separate L i) (pi.omitAt L i) prod.snd (𝟙 _) :=
        .of_horiz_isIso ⟨rfl⟩
      exact h.paste_horiz (prod.isPullback ..)
    exact ((H i).outer (ih i fun j => H j) pb).factor _ rfl

/-- Induced calibration over the product-context. -/
lemma Calibrated.family {f : ∀ i, X' i ⟶ X i ×ₛ L i} {α : ∀ i, Op (f i)}
    (H : ∀ i, (α i).Calibrated (d i))
    (r : ∀ i, B ⟶ X i)
    {N} {a : N ⟶ pi X'} {j : N ⟶ B ×ₛ pi L}
    (h : IsPullback a j (pi.map f) (pi.lift fun i => prod.map (r i) (pi.π L i))) :
    ((family α).base h).Calibrated (∑ i, d i) :=
  (Calibrates.family fun i => (H i).calibrates (r i)).base h

end OAI.NumberTheory.Langlands.AG.Op
