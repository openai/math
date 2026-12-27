module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Cofinal changes of scale in ray charts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap

open P2 CategoryTheory Limits Filter

variable {I T U V : Type*} {W W' W'' : Type}
variable [AddCommGroup T] [Preorder T] [AddCommGroup U] [Preorder U]
variable [AddCommGroup V] [Preorder V]
variable [AddCommGroup W] [PartialOrder W]
variable [AddCommGroup W'] [PartialOrder W']
variable [AddCommGroup W''] [PartialOrder W'']
variable {τ : TMap T U} {σ : TMap U V}
variable {r : RayData I W T} {s : RayData I W' U} {t : RayData I W'' V}

/-- No change of axes or of the specified pair of chart places for each axis;
only a cofinal change of scale for width. -/
def Aligned (τ : TMap T U) (r : RayData I W T) (s : RayData I W' U) : Prop :=
  ∃ f : W →+o W', (∀ w', ∃ w, w' ≤ f w) ∧
    ∀ i b w, τ.lin (r.ray i b w) = s.ray i b (f w)

namespace Aligned

lemma trans (hτ : τ.Aligned r s) (hσ : σ.Aligned s t) : (τ.trans σ).Aligned r t := by
  obtain ⟨f,hf,ef⟩ := hτ
  obtain ⟨g,hg,eg⟩ := hσ
  refine ⟨g.comp f, ?_, by simp [ef,eg]⟩
  intro w
  obtain ⟨v,hv⟩ := hg w
  obtain ⟨u,hu⟩ := hf v
  exact ⟨u,hv.trans (g.monotone' hu)⟩

lemma shift (hτ : τ.Aligned r s) (d : U) : (τ.shift d).Aligned r s := hτ

lemma id (r : RayData I W T) : (TMap.id T).Aligned r r :=
  ⟨OrderAddMonoidHom.id W,fun _ => ⟨_,le_rfl⟩,fun _ _ _ => rfl⟩

private def fw (f : W →+o W') (w : Cut W) : Cut W' := ⟨f w,map_nonneg f w.2⟩

variable [IsOrderedAddMonoid T] [IsOrderedAddMonoid U]

lemma rays (h : τ.Aligned r s) : τ.Rays r s := by
  obtain ⟨f,_,e⟩ := h
  exact fun i x y =>
    ⟨i,fw f x,fw f y,Subtype.ext (e ..),Subtype.ext (e ..)⟩

variable {C : Type*} [Category* C] {X : Sh I U C}

lemma weak (h : τ.Aligned r s) (hX : s.IsWeak X) : r.IsWeak (τ.functor ⋙ X) := by
  obtain ⟨f,_,e⟩ := h
  constructor
  intro d c i b hb w
  have eq : τ (d + (r.rayCut i b w).1) = τ d + (s.rayCut i b (fw f w)).1 :=
    (τ.add ..).trans (congrArg _ (e i b w.1))
  have h {a : U} (ha : τ d ≤ a) (ea : a = τ d + (s.rayCut i b (fw f w)).1) :
      IsIso ((X.map (homOfLE ha)).app c) := by
    cases ea; exact hX.invert _ _ i b hb (fw f w)
  exact h (τ.monotone (le_add_of_nonneg_right (r.rayCut i b w).2)) eq

variable [Finite I]

lemma bump (f : W →+o W')
    (e : ∀ i b w, τ.lin (r.ray i b w) = s.ray i b (f w))
    (c : Chart I) (w : W) :
    τ.lin (r.bump c w) = s.bump c (f w) := by
  let := Fintype.ofFinite I
  simp [r.bump_eq,s.bump_eq,e]

lemma high (h : τ.Aligned r s) : Tendsto τ r.high s.high := by
  obtain ⟨f,cof,e⟩ := h
  have hf : Tendsto f atTop atTop :=
    f.monotone'.tendsto_atTop_atTop cof
  rw [tendsto_iff_forall_eventually_mem]
  intro p hp
  rw [r.eventually_high]
  intro d c
  simp only [τ.add,bump f e]
  exact hf.eventually (s.eventually_high.mp hp (τ d) c)

private lemma fw_mono (f : W →+o W') : Monotone (fw f) :=
  fun _ _ h => f.monotone' h

private lemma fw_path (f : W →+o W')
    (e : ∀ i b w, τ.lin (r.ray i b w) = s.ray i b (f w))
    (d : T) (c : Chart I) :
    r.path d c ⋙ τ.functor = (fw_mono f).functor ⋙ s.path (τ d) c := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro w
    change τ (d + r.bump c w.1) = τ d + s.bump c (f w.1)
    rw [τ.add,bump f e]
  intros
  exact Subsingleton.elim ..

variable [IsDirectedOrder W]

private lemma fw_final (f : W →+o W') (cof : ∀ w', ∃ w, w' ≤ f w) :
    (fw_mono f).functor.Final := by
  let : IsDirectedOrder (Cut W) := by
    constructor
    intro x y
    obtain ⟨z,hx,hy⟩ := exists_ge_ge x.1 y.1
    exact ⟨⟨z,x.2.trans hx⟩,hx,hy⟩
  rw [Monotone.final_functor_iff]
  intro x
  obtain ⟨y,hy⟩ := cof x.1
  obtain ⟨z,hz,hy'⟩ := exists_ge_ge 0 y
  exact ⟨⟨z,hz⟩,hy.trans (f.monotone' hy')⟩

lemma sheaf [HasColimitsOfShape (Cut W) C] [HasColimitsOfShape (Cut W') C]
    (h : τ.Aligned r s) (hX : s.IsSheaf X) : r.IsSheaf (τ.functor ⋙ X) := by
  refine ⟨h.weak hX.toIsWeak, fun d c => ?_⟩
  obtain ⟨f,cof,e⟩ := h
  let := fw_final f cof
  unfold RayData.locChart
  rw [← Functor.assoc,fw_path f e]
  intro x y g hg
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerLeft (s.path (τ d) c ⋙ X).flip
      (Functor.Final.colimIso (fw_mono f).functor)) g).mpr (hX.localizes (τ d) c g hg)

lemma pMat {P : Type*} [Category* P] [Preadditive P] [LinearOrder I]
    {X : Sh I U (Obj P)}
    (h : τ.Aligned r s) (hX : IsPMat s X) : IsPMat r (τ.functor ⋙ X) :=
  ⟨h.sheaf hX.toIsSheaf,h.high.eventually hX.conc_high, h.high.eventually hX.repr_high⟩

end Aligned
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap
