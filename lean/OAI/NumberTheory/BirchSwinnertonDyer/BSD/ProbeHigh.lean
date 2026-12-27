module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JumpProbe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

/-! # Measuring sections

* Rank convergence on sections is controlled at highs.
* The measurements detect arrows between matrix sheaves, and the measured
  arrows are closed as a subset of the product over twists.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open scoped ENNReal

namespace BSD

open P2 SharedCat
open scoped ERankMetric


namespace SharedCat.ERankMetric

variable {A : Type*} [Category* A] [Abelian A] [LengthInf A] {X Y Z : A}
variable {ι : Type*} {l : Filter ι} {f : ι → (X ⟶ Y)} {g : X ⟶ Y}

lemma tendsto_pre (h : Tendsto f l (𝓝 g)) (u : Z ⟶ X) :
    Tendsto (fun i => u ≫ f i) l (𝓝 (u ≫ g)) :=
  ((lipschitzWith_pre u).continuous.tendsto g).comp h

lemma tendsto_post (h : Tendsto f l (𝓝 g)) (u : Y ⟶ Z) :
    Tendsto (fun i => f i ≫ u) l (𝓝 (g ≫ u)) :=
  ((lipschitzWith_post u).continuous.tendsto g).comp h

lemma tendsto_pre_iff (u : Z ⟶ X) [Epi u] :
    Tendsto (fun i => u ≫ f i) l (𝓝 (u ≫ g)) ↔ Tendsto f l (𝓝 g) := by
  simp_rw [tendsto_iff_erk, ← Preadditive.comp_sub, erk_epi_comp]

lemma tendsto_post_iff (u : Y ⟶ Z) [Mono u] :
    Tendsto (fun i => f i ≫ u) l (𝓝 (g ≫ u)) ↔ Tendsto f l (𝓝 g) := by
  simp_rw [tendsto_iff_erk, ← Preadditive.sub_comp, erk_comp_mono]


lemma tendsto_joint {J : Type} [Finite J] {Z : J → A}
    (u : ∀ j, Y ⟶ Z j) (hm : Mono (biproduct.lift u))
    (h : ∀ j, Tendsto (fun i => f i ≫ u j) l (𝓝 (g ≫ u j))) :
    Tendsto f l (𝓝 g) := by
  let := Fintype.ofFinite J
  rw [← tendsto_post_iff (biproduct.lift u)]
  have e (x : X ⟶ Y) : x ≫ biproduct.lift u = ∑ j, (x ≫ u j) ≫ biproduct.ι Z j := by
    calc
      _ = (x ≫ biproduct.lift u) ≫ 𝟙 _ := by simp
      _ = _ := by rw [← biproduct.total, Preadditive.comp_sum]; simp
  simp_rw [e]
  exact tendsto_finsetSum _ fun j _ => tendsto_post (h j) _

end SharedCat.ERankMetric


variable {I : Type} [Finite I]
  {W : Type} [AddCommGroup W] [PartialOrder W]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {A : Type*} [Category* A] [Abelian A]
  {r : RayData I W T}

namespace P2.RayData.IsWeak

variable {C : Type*} [Category* C] [Abelian C] {X Y : Sh I T C}

private def good (X : Sh I T C) (c : Chart I) : AddSubmonoid T where
  carrier := {u | ∃ h : 0 ≤ u, ∀ d, IsIso
    ((X.map (homOfLE (show d ≤ d + u from le_add_of_nonneg_right h))).app c)}
  zero_mem' := ⟨le_rfl, fun d => by generalize_proofs h; revert h; rw [add_zero]; intro; change IsIso ((X.map (𝟙 d)).app c); rw [X.map_id]; infer_instance⟩
  add_mem' := by
    rintro u v ⟨hu,iu⟩ ⟨hv,iv⟩
    refine ⟨add_nonneg hu hv, fun d => ?_⟩
    generalize_proofs h
    revert h
    rw [← add_assoc]
    intro h
    let f : d ⟶ d + u := homOfLE (le_add_of_nonneg_right hu)
    let g : d + u ⟶ d + u + v := homOfLE (le_add_of_nonneg_right hv)
    rw [show homOfLE h = f ≫ g by rfl, X.map_comp, NatTrans.comp_app]
    have : IsIso ((X.map f).app c) := iu d
    have : IsIso ((X.map g).app c) := iv _
    infer_instance


variable [IsDirectedOrder W]

/-- Increases to highs detect sections jointly, also after an exact functor. -/
theorem detect_high (hX : r.IsWeak X) (P : C ⥤ A) [PreservesFiniteLimits P]
    {p : T → Prop} (hp : ∀ᶠ d in r.high, p d) (d : T) :
    ∃ (ds : Chart I → T) (le : ∀ c, d ≤ ds c), (∀ c, p (ds c)) ∧
      Mono (biproduct.lift (fun c => P.map ((Γ X).map (homOfLE (le c))))) := by
  let := Fintype.ofFinite I
  have (c : Chart I) :
      ∃ e, ∃ le : d ≤ e, p e ∧ IsIso ((X.map (homOfLE le)).app c) := by
    obtain ⟨w,hw,hpw⟩ := ((eventually_ge_atTop 0).and (r.eventually_high.mp hp d c)).exists
    obtain ⟨h,hi⟩ : r.bump c w ∈ good X c := by
      rw [r.bump_eq]
      refine AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.sum_mem _ fun b hb => ?_
      exact ⟨_root_.map_nonneg _ hw, fun d => hX.invert d c i b (by simpa using hb) ⟨w,hw⟩⟩
    exact ⟨_,le_add_of_nonneg_right h,hpw,hi d⟩

  choose ds le hpd hd using this
  refine ⟨ds,le,hpd,⟨fun {Z} f g e => ?_⟩⟩
  apply (isLimitOfPreserves P (limit.isLimit (X.obj d))).hom_ext
  intro c
  let a := X.map (homOfLE (le c))
  change f ≫ P.map (limit.π _ c) = g ≫ P.map (limit.π _ c)
  have : IsIso (a.app c) := hd c
  have eq : f ≫ P.map (limMap a) = g ≫ P.map (limMap a) := by
    simpa using! e =≫ biproduct.π _ c
  rw [← cancel_mono (P.map (a.app c))]
  simp only [Category.assoc, ← P.map_comp]
  erw [← limMap_π a]
  simpa only [Category.assoc, ← P.map_comp] using!
    eq =≫ P.map (limit.π _ c)

variable {P : C ⥤ A} [PreservesFiniteLimits P] [LengthInf A]

theorem tendsto_high (hY : r.IsWeak Y)
    {ι : Type*} {l : Filter ι} {f : ι → (Γ X ⟶ Γ Y)} {g : Γ X ⟶ Γ Y}
    (h : ∀ᶠ d in r.high,
      Tendsto (fun i => P.map ((f i).app d)) l (𝓝 (P.map (g.app d)))) (d : T) :
    Tendsto (fun i => P.map ((f i).app d)) l (𝓝 (P.map (g.app d))) := by
  obtain ⟨ds,le,H,m⟩ := hY.detect_high P h d
  apply ERankMetric.tendsto_joint _ m
  intro c
  simpa only [← P.map_comp, NatTrans.naturality] using
    ERankMetric.tendsto_pre (H c) (P.map ((Γ X).map (homOfLE (le c))))

end P2.RayData.IsWeak


namespace P2.RayData

lemma high_add {p : T → Prop} (h : ∀ᶠ d in r.high, p d) (a : T) :
    ∀ᶠ d in r.high, p (d + a) := by
  rw [r.eventually_high] at *
  intro d c
  filter_upwards [h (d+a) c] with w hw
  rwa [add_right_comm]

end P2.RayData

variable [LinearOrder I] [IsDirectedOrder W]

namespace P2.PMatProbe

variable {M : Type*} [Category* M] [Preadditive M] [LengthInf A]
  {P : Obj M ⥤ A} {X Y : Sh I T (Obj M)}
  (H : PMatProbe P)
include H

lemma finite_Γ [PreservesFiniteLimits P] (hX : IsPMat r X) (d : T) :
    elen (P.obj ((Γ X).obj d)) ≠ ⊤ := by
  let := Fintype.ofFinite (Chart I)
  obtain ⟨ds,le,hr,hm⟩ := hX.toIsWeak.detect_high P hX.repr_high d
  apply ne_top_of_le_ne_top _ (@elen_le_of_mono _ _ _ _ _ _ _ hm)
  rw [elen_biproduct]
  exact ENNReal.sum_ne_top.mpr fun c _ => H.finite_essImage (hr c)

variable [IsOrderedAddMonoid W] [(reps M).Full]


lemma sat_ext (hX : IsPMat r X) (hY : IsPMat r Y) {d : T} {f g : Sat X Y d}
    (h : ∀ᶠ t in r.high, P.map (f.Γ.app t _ le_rfl) = P.map (g.Γ.app t _ le_rfl)) :
    f = g := by
  apply Sat.ext_Γ_high hX.toIsSheaf hY.toIsSheaf
  filter_upwards [h, hX.repr_high, RayData.high_add hY.repr_high d] with t ht hx hy
  exact H.injective_essImage hx hy ht

lemma hom_ext (hX : IsPMat r X) (hY : IsPMat r Y) {f g : X ⟶ Y}
    (h : ∀ᶠ t in r.high, P.map ((Γmap f).app t) = P.map ((Γmap g).app t)) :
    f = g := by
  rw [← Sat.nat_ofNat f, ← Sat.nat_ofNat g]
  apply congrArg Sat.nat
  apply H.sat_ext hX hY
  filter_upwards [h] with t ht
  simp only [Sat.Γ_ofNat, Sat.ofNat_app, P.map_comp, ht]

omit H [(reps M).Full] in
private lemma lift_high (hX : IsPMat r X) (hY : IsPMat r Y)
    {p : T → Prop} (hp : ∀ᶠ t in r.high, p t)
    (a : ∀ t, p t → ((Γ X).obj t ⟶ (Γ Y).obj t))
    (ha : ∀ x y hx hy (e : x ⟶ y), (Γ X).map e ≫ a y hy = a x hx ≫ (Γ Y).map e) :
    ∃ f : X ⟶ Y, ∀ t ht, (Γmap f).app t = a t ht := by

  let up (t : T) : t ⟶ t + 0 := homOfLE (by simp)
  obtain ⟨f,hf⟩ := hX.toIsSheaf.sat_lift_high (d := 0) hY.toIsSheaf hp
    (fun t ht => a t ht ≫ (Γ Y).map (up t)) (by
      intro x y hx hy e
      rw [← Category.assoc, ha x y hx hy, Category.assoc, Category.assoc,
        ← (Γ Y).map_comp, ← (Γ Y).map_comp]; rfl)
  refine ⟨f.nat, fun t ht => ?_⟩
  change f.Γ.app t t (by simp) = _
  rw [← f.Γ.post le_rfl (homOfLE (show t + 0 ≤ t by simp)), hf t ht,
    Category.assoc, ← (Γ Y).map_comp]
  rw [show up t ≫ _ = 𝟙 _ by rfl, (Γ Y).map_id, Category.comp_id]

lemma exists_of_tendsto [PreservesFiniteLimits P] (hX : IsPMat r X) (hY : IsPMat r Y)
    {ι : Type*} (l : Filter ι) [l.NeBot] (f : ι → (X ⟶ Y))
    (a : ∀ t, P.obj ((Γ X).obj t) ⟶ P.obj ((Γ Y).obj t))
    (ha : ∀ t, Tendsto (fun i => P.map ((Γmap (f i)).app t)) l (𝓝 (a t))) :
    ∃ g : X ⟶ Y, ∀ t, P.map ((Γmap g).app t) = a t := by
  let p t := (reps M).essImage ((Γ X).obj t) ∧ (reps M).essImage ((Γ Y).obj t)
  have hp : ∀ᶠ t in r.high, p t := hX.repr_high.and hY.repr_high

  have (t) (ht : p t) : ∃ b, P.map b = a t :=
    (H.closed_essImage ht.1 ht.2).mem_of_tendsto (ha t) (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  choose b hb using this
  obtain ⟨g,hg⟩ := lift_high hX hY hp b (by
    intro x y hx hy e
    apply H.injective_essImage hx.1 hy.2
    rw [P.map_comp, P.map_comp, hb, hb]
    refine tendsto_nhds_unique_of_eventuallyEq (ERankMetric.tendsto_pre (ha y) _)
      (ERankMetric.tendsto_post (ha x) _) ?_
    filter_upwards with i
    rw [← P.map_comp, ← P.map_comp, NatTrans.naturality])
  refine ⟨g, fun t => tendsto_nhds_unique (hY.toIsWeak.tendsto_high ?_ t) (ha t)⟩
  filter_upwards [hp] with t ht
  rw [hg t ht, hb]
  exact ha t

end P2.PMatProbe
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
