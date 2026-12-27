module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.ClosingParts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Laurent
open Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}


namespace Model

section

variable {X : Wide V C} {c : X.Coords} {s t : Finset V} {a b z : Pole V}
  (M : Model c s a) (N : Model c t b) {U : C}

variable (F : X.Frame) {k : V → ℤ} (e : Closing s t a b k)

@[reassoc] lemma enlarge_headsOut :
    M.enlarge N e.enlarge ≫ N.incl ≫ headsOut X s t k = 0 :=
  σπ_ext fun v => by
    simp only [Category.assoc,headsOut_σπ,N.incl_σπ_assoc,M.enlarge_exp_assoc,Limits.zero_comp]
    apply DSeq.hom_ext'
    intro y x
    rw [comp_proj_apply]
    exact (M.exp_allows v.notMem (e.edge v).le (M.Γ.d x)).eq_zero le_rfl y.2

@[reassoc] lemma factor_headsOut {D : DSeq C} (f : D ⟶ N.Γ)
    (hf : f ≫ N.incl ≫ headsOut X s t k = 0) :
    f ≫ M.shrink N e.sub ≫ M.enlarge N e.enlarge = f :=
  ιCore_ext fun x => by
    rw [← Category.assoc]
    apply M.factor_enlarge
    intro v hv
    by_cases h : v ∈ t
    · let w : Closings s t := ⟨v,h,hv⟩
      have q := (D.ιCore x ≫= hf) =≫ σπ _ w
      simp only [Category.assoc,headsOut_σπ,N.incl_σπ_assoc,Limits.comp_zero,Limits.zero_comp] at q
      rw [show v = w from rfl,← e.edge w,← Band.Coords.col_allows (c.band w),N.col_global]
      rw [allows_iff_zero,Category.assoc, Category.assoc]
      rw [q,Limits.comp_zero]
    · rw [e.eq v h]
      exact N.global_depth _ h

open scoped Classical in
def thresholds (t : Finset V) (k : V → ℤ) (v : t) : ℤ :=
  if v.val ∈ s then -M.H else k v

lemma thresholds_new (v : Closings s t) :
    M.thresholds t k v.place = k v :=
  _root_.ite_eq_right v.notMem

include e in
lemma closeEdge :
    N.Edge (fill s a M.H) (M.thresholds t k) where
  high := M.high
  closed v h := (fill_notMem _ _ _ (fun x => h (e.sub x))).trans (e.eq v h)
  edge v := by
    by_cases h : v.val ∈ s
    · simp [thresholds,h]
    · rw [thresholds,_root_.ite_eq_right h,fill_notMem _ _ _ h]
      exact e.edge ⟨_,v.2,h⟩

@[reassoc] lemma mask_headsOut :
    (X.LA t).mask (N.before (M.thresholds t k)) ≫ headsOut X s t k =
    headsOut X s t k := by
  apply σπ_ext
  intro v
  rw [Category.assoc,headsOut_σπ]
  apply πCore_ext
  intro y
  rw [Category.assoc,Category.assoc,proj_πCore,σπ_πCore]
  apply mask_πCore
  change _ < M.thresholds t k v.place
  rw [M.thresholds_new]
  exact y.2

def closeΓLift : headSum X s t k ⟶ N.Γ :=
  headsIn X s t k ≫ (X.LA t).proj _ ≫ (N.frontSplit F (M.closeEdge N e)).s

@[reassoc] lemma closeΓLift_headsOut :
    M.closeΓLift N F e ≫ N.incl ≫ headsOut X s t k = 𝟙 _ := by
  rw [closeΓLift,← M.mask_headsOut N,mask,Category.assoc _ ((X.LA t).incl _),
    ← Category.assoc N.incl, ← principal,
    Category.assoc,Category.assoc, (N.frontSplit F (M.closeEdge N e)).s_p_assoc,
    proj_incl_assoc,M.mask_headsOut,headsIn_headsOut]

/-- Partial closing SES on meromorphic sections. -/
def closeΓSES :
    Splitting (M.enlarge N e.enlarge) (N.incl ≫ headsOut X s t k) :=
  Splitting.adjust (M.shrink N e.sub) (M.closeΓLift N F e)
    (M.enlarge_shrink ..) (M.closeΓLift_headsOut ..) (M.enlarge_headsOut N e)
    fun f h => ⟨f ≫ M.shrink N e.sub, by rw [Category.assoc,M.factor_headsOut N e f h]⟩

/-- Natural bound on the losses. -/
def closeCost (k : V → ℤ) : ℤ :=
  max M.H (N.cost (M.thresholds t k))

lemma closeCost_le {d : ℤ} (hM : M.H ≤ d) (hN : N.H ≤ d)
    (hk : ∀ v : Closings s t, |k v| ≤ d) :
    M.closeCost N k ≤ d :=
  max_le hM <| N.cost_le hN fun v => by
    rw [thresholds]
    split
    · simpa [abs_of_pos M.pos]
    · exact hk ⟨_,v.2,by assumption⟩

lemma left_closeCost : M.H ≤ M.closeCost N k := le_max_left ..

lemma right_closeCost : N.H ≤ M.closeCost N k :=
  N.H_le_cost.trans (le_max_right ..)

lemma depth_closeCost (v : Closings s t) : |k v| ≤ M.closeCost N k := by
  rw [← M.thresholds_new (k:=k) v]
  exact (N.abs_le_cost _).trans (le_max_right ..)

lemma close_enlarge_fringe :
    (M.enlarge N e.enlarge).Fringe (M.closeCost N k) := by
  refine M.enlarge_fringe N _ (M.left_closeCost N) (fun v hv g => ?_)
  let w : Closings s t := ⟨v,hv,g⟩
  rw [show v=w from rfl, ← neg_neg (a w), ← e.edge w,← Int.cast_neg]
  exact Int.cast_le.mpr (neg_le.mpr (abs_le.mp (M.depth_closeCost N w)).1)


lemma closeΓSES_s :
    (M.closeΓSES N F e).s = M.closeΓLift N F e := by rfl

lemma closeΓSES_r :
    (M.closeΓSES N F e).r =
    (𝟙 _ - (N.incl ≫ headsOut X s t k) ≫ (M.closeΓSES N F e).s) ≫ M.shrink N e.sub := by rfl

lemma closeΓSES_s_fringe :
    (M.closeΓSES N F e).s.Fringe (M.closeCost N k) := by
  rw [M.closeΓSES_s]
  exact (headsIn_drop X s t k).fringe.comp <|
    (proj_drop ..).fringe.comp <|
      (N.frontSplit_s_fringe F (M.closeEdge N e)).mono (le_max_right M.H _)

lemma closeΓSES_r_fringe :
    (M.closeΓSES N F e).r.Fringe (M.closeCost N k) := by
  rw [M.closeΓSES_r]
  have h := M.right_closeCost (k:=k) N
  have i := (N.incl_fringe.mono h).comp (headsOut_drop X s t k).fringe
  exact (DSeq.Hom.Fringe.id.sub (i.comp (M.closeΓSES_s_fringe N F e))).comp
    ((M.shrink_fringe N e.sub).mono h)
end

namespace Tame
variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s t : I → Finset V} {a b : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)}
  {N : ∀ i, Model (c i) (t i) (b i)}
  (hM : Tame T h u M) (hN : Tame T h u N)
  {F : ∀ i, (X i).Frame} (hF : Frame.Tame T h u F)
  {k : I → V → ℤ}
  (e : ∀ i, Closing (s i) (t i) (a i) (b i) (k i))
include hM hN

include e in
lemma closeCost :
    Moderate u (fun i => (M i).closeCost (N i) (k i)) :=
  hM.mH.int_max (hN.cost (hM.fill hM.mH)
    (fun i => (M i).closeEdge (N i) (e i)))

include hF

lemma closeΓLift :
    DSeq.Tame T u (fun i => (M i).closeΓLift (N i) (F i) (e i)) :=
  (hN.headsIn s k).comp <|
    (DSeq.Tame.proj hN.LA _).comp
      (hN.frontSplit hF (hM.fill hM.mH)
        (fun i => (M i).closeEdge (N i) (e i))).s

lemma closeΓSES :
    Splitting.LiteralTame T u (fun i => (M i).closeΓSES (N i) (F i) (e i)) := by
  have p := hN.incl.comp (hN.headsOut s k)
  have q : DSeq.Tame T u (fun i => ((M i).closeΓSES (N i) (F i) (e i)).s) := by
    simp only [Model.closeΓSES_s]
    exact hM.closeΓLift hN hF e
  refine ⟨hM.enlarge hN _,p,?_,q⟩
  simp only [Model.closeΓSES_r]
  exact ((DSeq.Tame.id hN.Γ).sub (p.comp q)).comp (hM.shrink hN _)

end Tame
end Model
end BSD.P4.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
