module
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.SheetBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Subdivision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACSections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.PairRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Drops

/-! Arithmetic sections dictionary. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]

instance : Length C where
  len := SharedCat.len
  nonneg X := by exact SharedCat.len_nonneg X
  faithful _ := by exact SharedCat.len_eq_zero
  invariant e := (SharedCat.Length.std C).iso' e
  additive _ h := (SharedCat.Length.std C).exact' h
  unit := SharedCat.Length.Multiplicative.len_unit
  multiplicative := SharedCat.Length.Multiplicative.len_tensor
  tensorLeft _ := ⟨inferInstance, inferInstance⟩
  tensorRight _ := ⟨inferInstance, inferInstance⟩
  complete _ := ⟨inferInstance, fun _ _ => rfl, inferInstance⟩
  joins s := ⟨_, isLUB_sSup s⟩
  meets s := ⟨_, isGLB_sInf s⟩


lemma tensorPi_eq
    {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
    [SharedCat.TensorExact C] [SharedCat.Length C]
    [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    {I : Type} [Finite I] (X : I → C) :
    tensorPi X = SharedCat.tensorPi X := by rfl'

lemma tensorMap_eq
    {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
    [SharedCat.TensorExact C] [SharedCat.Length C]
    [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    {I : Type} [Finite I] {X Y : I → C} (f : ∀ i, X i ⟶ Y i) :
    HEq (tensorMap f) (SharedCat.tensorPi.map f) := by rfl'

lemma poles_mono : Monotone poles := fun _ _ => (poles_le ..).mpr

variable (W : P2.Wire C)

def wire : Pole ⥤ C := poles_mono.functor ⋙ W.toFunctor

lemma lower_eq
    {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
    [SharedCat.TensorExact C] [SharedCat.Length C]
    [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    (W : P2.Wire C) (B d : Pole) (hd : 0 ≤ d) :
    lower (wire W) B hd = W.cut (sub_le_self (poles B) ((poles_nonneg _).mpr hd)) := rfl


lemma ker_coker
    {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
    [SharedCat.TensorExact C] [SharedCat.Length C]
    [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    {X Y : C} (f : X ⟶ Y) :
    kernelSubobject (cokernel.π f) = imageSubobject f :=
  ((ShortComplex.exact_iff_image_eq_kernel _).mp (ShortComplex.exact_cokernel f)).symm

lemma poles_apart (p q : Pole) :
    P2.apart (poles p) (poles q) ↔ ∀ l, p.val l * q.val l = 0 := by
  simp_rw [mul_eq_zero]
  exact (labels.surjective.forall (p := fun l => p.val l = 0 ∨ q.val l = 0)).symm

lemma auxiliary (p : Pole) (x : Drop) : Nonempty (Auxiliary weights p x) := by
  obtain ⟨⟨b,hb,hf,hw⟩⟩ := P2.Wire.slotLift_exists (poles p)
    ⟨poles x.pole,(poles_nonneg _).mpr x.nonneg⟩
  obtain ⟨b,rfl⟩ := poles_surjective b
  rw [P2.Pole.width_sub] at hw
  exact ⟨⟨b,(poles_nonneg _).mp hb,(poles_apart ..).mp hf,sub_nonneg.mp hw⟩⟩


lemma kernel_evaluate {p : Pole} {x : Drop} (a : Auxiliary weights p x) :
    kernelSubobject (evaluate weights (wire W) a) = lower (wire W) p x.nonneg := by
  have hx := (poles_nonneg _).mpr x.nonneg
  have he := (poles_nonneg _).mpr a.nonneg
  have hi := (P2.Pole.apart_iff hx he).mp ((poles_apart ..).mpr a.disjoint)
  rw [evaluate, Subobject.kernel_comp, ker_coker]
  let b := poles p
  let d := poles x.pole
  let e := poles a.e
  change Subobject.pull (W.incl (le_add_of_nonneg_right he))
    (W.cut (sub_le_self (b + e) hx)) = W.cut (sub_le_self b hx)
  rw [W.pull_cut]
  apply W.cut_congr
  change (b+e-d) ⊓ b = b-d
  rw [show b+e-d = b-d+e by abel,
    show b = b-d+d by abel, add_sub_cancel_right, ←add_inf, inf_comm e d, hi, add_zero]

lemma drop_disjoint {x y : Drop} (h : Disjoint x.cell.set y.cell.set) :
    P2.apart (poles x.pole) (poles y.pole) := by
  refine (poles_apart ..).mpr fun l => ?_
  change x.depth * x.cell.set.indicator 1 l * (y.depth * y.cell.set.indicator 1 l) = 0
  by_cases hx : l ∈ x.cell.set
  · rw [Set.indicator_of_notMem (Set.disjoint_left.mp h hx),mul_zero,mul_zero]
  · simp [hx]

theorem sections_mk (h : W.Standard) : Sections weights (wire W) where
  mono _ := W.mono _
  length p := h _
  minimum p q := by
    obtain ⟨d,e⟩ := poles_surjective (poles p ⊓ poles q)
    have hd : d ≤ p := (poles_le ..).mp (e.le.trans inf_le_left)
    refine ⟨d,hd,funext fun l => ?_,fun _ ha hb => ?_⟩
    · obtain ⟨l,rfl⟩ := labels.surjective l
      exact congrArg (fun a : P2.Pole => a l) e
    exact (W.meet (poles_mono ha) (poles_mono hb)).trans
      (W.cut_congr _ (poles_mono (hd.trans ha)) e.symm)
  auxiliary := auxiliary
  full {p x} a := by
    have hx := (poles_nonneg _).mpr x.nonneg
    let b := poles (p + a.e)
    have hxb : (poles x.pole).width ≤ b.width := a.ample
    change SharedCat.len (cokernel (W.incl (sub_le_self b hx))) = (poles x.pole).width
    rw [SharedCat.len_cokernel, SharedCat.rk_of_mono, h, h, P2.Pole.width_sub,
      posPart_eq_self.mpr (sub_nonneg.mpr hxb),
      posPart_eq_self.mpr ((P2.Pole.width_nonneg hx).trans hxb)]
    abel
  kernel := kernel_evaluate W
  common_kernel p _ x hx a := by
    rw [ENNReal.tsum_eq_iSup_sum]
    rw [funext (fun i => kernel_evaluate W (a i))]
    exact h.len_localKernel_quot (poles p)
      (fun i => ⟨poles (x i).pole,(poles_nonneg _).mpr (x i).nonneg⟩)
      (fun _ _ e => drop_disjoint (hx e))

/-! ## Joint vanishing -/

open P2.Synthetic

def ticks : Test ≃ P2.Tick where
  toFun x := ⟨bands x.band,x.depth,x.pos⟩
  invFun x := ⟨bands.symm x.cell,x.depth,x.pos⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma ticks_pole (x : Test) : poles x.drop.pole = (ticks x).pole := by
  rw [Drop.pole,map_smul,poles_cell]
  rfl

lemma margin_ticks (s : Seam) (x y : Test) :
    margin s x y ↔ P2.Synthetic.margin (seams s) (ticks x) (ticks y) := by
  rw [margin,P2.Synthetic.margin]
  simp_rw [clock.surjective.forall,Real.exp_neg,← div_eq_mul_inv]
  rfl

lemma kernel_proj (p : Pole) (x : Test) :
    kernelSubobject (proj (wire W) p x) = tickCut W (poles p) (ticks x) := by
  rw [proj, ker_coker]
  exact W.cut_congr (poles_mono (sub_le_self p x.drop.nonneg)) _
    (by rw [map_sub,ticks_pole])

lemma kernel_projs (p q : Pole) (x y : Test) :
    kernelSubobject (proj (wire W) p x ⊗ₘ proj (wire W) q y) =
      quotTest W (poles p,poles q) (ticks x) (ticks y) := by
  rw [quotTest,Subobject.kernel_tensor,Subobject.kernel_tensor,kernel_proj,kernel_proj,
    Subobject.kernel_proj,Subobject.kernel_proj]


lemma jointKernel_eq (s : Seam) (p q : Pole) :
    jointKernel (wire W) s p q =
      W.square.vanish (poles p,poles q) (seams s) := by
  rw [jointKernel]
  apply le_antisymm
  · refine (P2.PairSheet.le_vanish (W := W.square) (D := (poles p,poles q))).mpr ?_
    intro a b h
    obtain ⟨x,rfl⟩ := ticks.surjective a
    obtain ⟨y,rfl⟩ := ticks.surjective b
    rw [← quotTest_eq, ← kernel_projs]
    exact iInf_le_of_le x (iInf_le_of_le y (iInf_le _ ((margin_ticks ..).mpr
      ((P2.Profile.qual_raw_iff (seams s).continuous).mp h))))
  · refine le_iInf (fun x => le_iInf (fun y => le_iInf (fun h => ?_)))
    rw [kernel_projs,quotTest_eq]
    exact W.square.vanish_le_test _ ((P2.Profile.qual_raw_iff (seams s).continuous).mpr
      ((margin_ticks ..).mp h))


theorem vanishing (hw : PairRules W.square) : Vanishing weights (wire W) where
  restriction s hs _ _ _ _ a b := by
    rw [jointKernel_eq,jointKernel_eq]
    exact hw.restrict ((seams_nonneg s).mpr hs)
      (Prod.mk_le_mk.mpr ⟨poles_mono a,poles_mono b⟩)
  null_length s hs h _ _ := by
    rw [jointKernel_eq]
    exact hw.nullLength ((seams_nonneg s).mpr hs) h _
  tests s p q F _ hp := by
    apply le_antisymm
    · rw [jointKernel]
      exact le_iInf (fun x => le_iInf (fun y => le_iInf (fun h =>
        iInf_le_of_le x (iInf_le_of_le y (iInf_le _ h.1)))))
    rw [jointKernel_eq,vanish_fixed_level _ _ _ (seams s).continuous _ hp.atLevel]
    refine le_iInf (fun a => le_iInf (fun b => le_iInf (fun h => ?_)))
    obtain ⟨x,rfl⟩ := ticks.surjective a
    obtain ⟨y,rfl⟩ := ticks.surjective b
    rw [← kernel_projs]
    exact iInf_le_of_le x (iInf_le_of_le y (iInf_le _
      ⟨(margin_ticks ..).mpr h.2.2, level.injective h.1, level.injective h.2.1⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
