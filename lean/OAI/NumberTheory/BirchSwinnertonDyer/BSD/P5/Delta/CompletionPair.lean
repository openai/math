module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RowFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair.QuasiIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich

/-!
# Comparing with formal completion via contracting tails

A prefix of the lanes gives a common quotient of the two recurrences,
when the blocks preserve tails. A pivot iso criterion gives a contraction
on the kernels. Thus comparison is a quasi-isomorphism.

We verify these properties in case of perturbation doubling depths
on the tail.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P5.Delta

open P3.Paired

variable {D : Type*} [Category D] [Abelian D]
  {I : Type*} [AddCommGroup I] [One I]

namespace PrefixSystem

variable {C : Type*} [Category C] [Preadditive C]
    (s : PrefixSystem C) (P : Pair C I) (n : ℕ)

/-- A prefix quotient can be taken and the tails contracted. -/
structure Hood : Prop where
  protect (t i) :
    s.p _ n ≫ P.blocks.get t i ≫ s.p _ n = P.blocks.get t i ≫ s.p _ n
  iso (i) :
    IsIso (P.blocks.p i + s.p _ n ≫ (𝟙 _ - P.blocks.p i))

/-- The given pair map is quotient by tails. -/
def IsCap (F : C ⥤ D) [F.Additive] {Q : Pair D I} (f : P.map F ⟶ Q) : Prop :=
  ∀ i, ∃ σ, σ ≫ f.f i = 𝟙 _ ∧ f.f i ≫ σ = F.map (s.p _ n)

variable {s P n} (h : Hood s P n)
include h
variable {F : C ⥤ D} [F.Additive] {Q : Pair D I} {f : P.map F ⟶ Q}

lemma Hood.tailPivot (hf : IsCap s P n F f) (i : I) :
    IsIso (Pair.kernelPivot f i) := by
  obtain ⟨σ, σf, fσ⟩ := hf i
  let b := F.map (P.blocks.p i)
  have fb : b ≫ f.f i = f.f i ≫ Q.blocks.p i := (f.comm.p i).symm
  let d := P.blocks.p i + s.p _ n ≫ (𝟙 _ - P.blocks.p i)
  have : IsIso d := h.iso i
  have ed : F.map d = b + f.f i ≫ σ ≫ (𝟙 _ - b) := by
    unfold b d
    rw [Functor.map_add, Functor.map_comp, Functor.map_sub,
      F.map_id, ← fσ, Category.assoc]
  have fd : f.f i ≫ 𝟙 _ = F.map d ≫ f.f i := by
    erw [ed, Preadditive.add_comp, fb, Category.assoc, Category.assoc,
      Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub σ, σf,
      fb, ← Category.assoc σ, σf, Category.id_comp, ← Preadditive.comp_add]
    rw [add_sub_cancel]
  have ek : Pair.kernelPivot f i = kernel.map _ _ _ _ fd := by
    rw [← cancel_mono (kernel.ι _),Pair.kernelPivot,kernel.lift_ι,kernel.lift_ι,ed,
      Preadditive.comp_add,kernel.condition_assoc,zero_comp,add_zero]
    rfl
  rw [ek]
  exact (kernel.mapIso _ _ (asIso (F.map d)) (Iso.refl _) fd).isIso_hom

/-- Contraction of the tails (lane kernel). -/
def Hood.contract (hf : IsCap s P n F f) :
    Homotopy (𝟙 (kernel f).complex) 0 :=
  haveI := fun i => (Pair.isIso_kernelPivot_iff ..).mp (h.tailPivot hf i)
  (kernel f).contraction (std _)

lemma Hood.quasiIso (hf : IsCap s P n F f) :
    QuasiIso ((Pair.complexFunctor D I).map f) := by
  refine Pair.quasiIso_complexFunctor _ (h.tailPivot hf) (fun i => ?_)
  obtain ⟨σ, σf, _⟩ := hf i
  have : IsSplitEpi (f.f i) := ⟨⟨σ, σf⟩⟩
  exact Pair.isIso_cokernelPivot_of_epi _ _

variable (F)

lemma Hood.exists_cap : ∃ (Q : Pair D I) (q : P.map F ⟶ Q), IsCap s P n F q := by
  let w i := F.map (s.p (P.R i) n)
  let q i := factorThruImage (w i)
  let σ i := image.ι (w i)
  have qr (i) : q i ≫ σ i = w i := image.fac _
  have pw (i) : w i ≫ w i = w i := (F.map_comp ..).symm.trans (congrArg F.map (s.step' ..))
  have qq (i) : w i ≫ q i = q i := by
    rw [← cancel_mono (σ i), Category.assoc, qr, pw]
  have rq (i) : σ i ≫ q i = 𝟙 _ := by
    rw [← cancel_epi (q i), ← Category.assoc, qr, qq, Category.comp_id]
  let blocks := Blocks.of (fun t i => σ i ≫ F.map (P.blocks.get t i) ≫ q _)
  have e : Inter (P.map F).blocks blocks q := by
    refine Inter.of_get fun t i => ?_
    rw [← cancel_mono (σ _), Blocks.of_apply, ← Category.assoc (q i), qr,
      Category.assoc, Category.assoc, Category.assoc, qr, Pair.map_blocks, Blocks.map_get]
    unfold w
    rw [← F.map_comp, ← F.map_comp, h.protect]
  exact ⟨⟨_, blocks, (P.map F).isDiff.of_epi e⟩, ⟨q,e⟩, fun i => ⟨σ i, rq i, qr i⟩⟩

variable [HasLimitsOfShape ℕᵒᵖ D]

variable (s P) in
abbrev across : P.map F ⟶ P.map (s.completion F) :=
  (Pair.mapNatTrans I (s.comparison F)).app P

omit h in
lemma IsCap.across {g : P.map (s.completion F) ⟶ Q}
    (hg : IsCap s P n (s.completion F) g) :
    IsCap s P n F (s.across P F ≫ g) := by
  intro i
  obtain ⟨σ, σg, gσ⟩ := hg i
  set π := s.π F (P.R i) n
  set j := s.ι F (P.R i)
  have eq : π ≫ j = g.f i ≫ σ := (s.map_p F _ _).symm.trans gσ.symm
  refine ⟨σ ≫ π, ?_, ?_⟩
  · change _ ≫ j ≫ _ = _
    rw [← Category.assoc, Category.assoc σ, eq, ← Category.assoc, σg, Category.id_comp, σg]
  · change (j ≫ _) ≫ _ = _
    rw [Category.assoc, ← Category.assoc _ σ, ← eq, Category.assoc π]
    dsimp only [j,π]
    rw [ι_π, π_p _ _ _ le_rfl, ι_π]

lemma Hood.quasiIso_across :
    QuasiIso ((Pair.complexFunctor D I).map (s.across P F)) := by
  obtain ⟨Q,g,hg⟩ := h.exists_cap (s.completion F)
  have := h.quasiIso hg
  rw [← quasiIso_iff_comp_right _ ((Pair.complexFunctor D I).map g), ← Functor.map_comp]
  exact h.quasiIso (hg.across F)

end PrefixSystem

open Depth

variable {C O : Type*} [Category C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)]
    (S : MatSystem C O)

/-- A matrix doubles past the given prefix. -/
def TailDouble {X Y : DSeq C} (n : ℕ) (A : Mat X Y) : Prop :=
  ∀ i j, A i j ≠ 0 → n < X.d j → 2 * X.d j ≤ Y.d i

/-- Geometric sums of doubling matrices are admissible. -/
def HasDoubleGeom : Prop :=
  ∀ (X : O) (A : Mat (S.seq X) (S.seq X)), (S.seq X).Nonneg → S.good A →
    (∀ i j, A i j ≠ 0 → 1 ≤ (S.seq X).d j ∧ 2 * (S.seq X).d j ≤ (S.seq X).d i) →
      S.good A.geom

variable [S.Law] (hp : ∀ (X : O) n, S.good (Mat.preMask (S.seq X) n))
    (hg : HasDoubleGeom S)
include hg

lemma tailDouble_isIso {X : S.rf.Cat} (hX : X.seq.Nonneg) (f : X ⟶ X)
    (n : ℕ) (h : TailDouble n (𝟙 X - f).mat) :
    IsIso (f + (S.prefixRF hp).p X n ≫ (𝟙 _ - f)) := by
  let g := 𝟙 X - f
  let c := (S.prefixRF hp).p X n ≫ g
  let t := g - c
  have ht (i j) (he : t.mat i j ≠ 0) : 1 ≤ X.seq.d j ∧ 2 * X.seq.d j ≤ X.seq.d i := by
    change g.mat i j - (Mat.preMask X.seq n).comp g.mat i j ≠ 0 at he
    rw [Mat.preMask_comp_apply] at he
    split at he
    · exact (he (sub_self _)).elim
    · rename_i hj
      rw [sub_zero] at he
      have := hX j
      exact ⟨by omega, h i j he (by omega)⟩
  have := MatSystem.Law.isTop S
  have hr := t.mat.raises_of_double ht
  have e : f + c = 𝟙 X - t := by unfold t g; abel
  change IsIso (f + c)
  rw [e]
  exact MatSystem.isIso_sub_of_geom t hr
    ⟨hg _ _ hX t.good.1 ht, hr.nondec_geom.rowFinite hX⟩

omit hg in
lemma tailDouble_protect {X Y : S.rf.Cat} (hX : X.seq.Nonneg)
    (f : X ⟶ Y) (n) (h : TailDouble n f.mat) :
    (S.prefixRF hp).p _ n ≫ f ≫ (S.prefixRF hp).p _ n =
      f ≫ (S.prefixRF hp).p _ n := by
  apply MatSystem.hom_ext
  ext i j : 1
  change ((Mat.preMask X.seq n).comp (f.mat.comp (Mat.preMask Y.seq n))) i j = _
  rw [Mat.preMask_comp_apply]
  split
  · rfl
  rename_i hj
  change 0 = (f.mat.comp (Mat.preMask Y.seq n)) i j
  rw [Mat.comp_preMask_apply]
  split
  · symm; by_contra e
    have := hX j
    have := h i j e (by omega)
    omega
  · rfl

lemma tailDouble_hood (P : Pair S.rf.Cat I) (hX : ∀ i, (P.R i).seq.Nonneg)
    (n) (h : ∀ t i, TailDouble n ((Blocks.basic _ - P.blocks).get t i).mat) :
    (S.prefixRF hp).Hood P n where
  protect t i := by
    have e := tailDouble_protect S hp (hX i) _ n (h t i)
    have a := (Blocks.basic_inter (fun i => (S.prefixRF hp).p (P.R i) n)).get t i
    rw [Blocks.sub_get, Preadditive.sub_comp, Preadditive.comp_sub, ← Category.assoc, a,
      Category.assoc, (S.prefixRF hp).step'] at e
    simpa only [sub_eq_add_neg, add_right_inj, neg_inj] using e
  iso i := tailDouble_isIso S hp hg (hX i) _ n (h .p i)

end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
