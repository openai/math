module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pro

/-!
# Probes of b
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)}


namespace Scene

open Formal
open scoped NNReal

variable {v : Place ℚ} {N : FAb}

local notation "Φ" => castOut C
local notation "P" => QL S M v
local notation "X" => Post.X P
local notation "K" => Laur D B.J M v
local notation "tag" => Station.complexTag X D B.J

local notation "Lb" => Station.limitC X Child.b D
local notation "Kb" => Station.complexC X Child.b D B.J

local notation "Inc" => incl C
local notation "Ψ" => (Pro.const ⋙ Φ)

open Filter

private abbrev stage (D : Sheet C) (M : FRep (GalS ℚ S)) (e : Wheel C (.laur v)) :=
  (((QL S M v).X.systemTag D).app e)

private abbrev elevate (D : Sheet C) (M : FRep (GalS ℚ S)) (e : Wheel C (.laur v)) :=
  ((stage D M e).outer («E»:=Inc)).ba

private lemma stage_eq (e : Wheel C (.laur v)) :
    (stage D M e).ba = (D.tag e M.ab).ba := by
  have h : 𝟙 _ ≫ (D.tag e M.ab).ba = (stage D M e).ba ≫ (Inc).map (𝟙 _) :=
    ((X).split_ι_relates D e).ba
  erw [Category.id_comp, (Inc).map_id, Category.comp_id] at h
  exact h.symm

private abbrev film (D : Sheet C) (M : FRep (GalS ℚ S)) (e : Wheel C (.laur v)) :=
  (D.wide e.val M.ab).band v

variable {U : Book C} {e : Wheel C (.laur v)}

abbrev probe (U : Book C) := Pro.const.obj (Ind.yoneda.obj U)

private lemma stage_char (x : Ind.yoneda.obj U ⟶ (Inc).obj (film D M e).L) :
    Feeds (stage D M e).ba x ↔ ∃ d, Feeds ((Inc).map ((film D M e).jetι d)) x := by
  erw [stage_eq]
  exact ((desk C).per (D.wide ..)).laur_b v x

private lemma elevated (d : ℝ) (y) (h : DeepCast D M.ab e d y) :
    ∃ z, ap (elevate D M e) z = y := by
  change y ∈ (imageSubobject ((film D M e).jetι d)).fmap Ψ at h
  rw [Subobject.fmap_image, mem_imageSubobject] at h
  obtain ⟨x,rfl⟩ := h
  obtain ⟨i,hi⟩ := (stage_char ((Inc).map ((film D M e).jetι d))).mpr
    ⟨d,𝟙 _,Category.id_comp _⟩
  refine ⟨ap ((Pro.mapConstIso Inc _).hom ≫ Pro.const.map i) x,?_⟩
  rw [← ap_comp]
  change ap (_ ≫ Pro.const.map (stage D M e).ba ≫ _) x = _
  erw [Category.assoc, ← Pro.const.map_comp_assoc, hi,
    Pro.mapConstIso_inv_naturality, Iso.hom_inv_id_assoc]
  rfl

private lemma event
    (x : probe U ⟶ Pro.const.obj (stage D M e).b) (u) :
    ∀ᶠ t : ℝ≥0 in atTop, DeepCast D M.ab e (-t)
      (ap (elevate D M e) (ap x u)) := by
  obtain ⟨y,rfl⟩ := Pro.const.map_surjective x
  obtain ⟨d,z,hz⟩ := (stage_char (y ≫ (stage D M e).ba)).mp ⟨y,rfl⟩
  filter_upwards [eventually_ge_atTop (-d).toNNReal] with t h
  apply mem_of_le (Subobject.fmap_mono _ (D.depth_antitone e M.ab
    (neg_le.mp (Real.toNNReal_le_iff_le_coe.mp h))))
  change _ ∈ (imageSubobject ((film D M e).jetι d)).fmap Ψ
  rw [Subobject.fmap_image,mem_imageSubobject]
  refine ⟨ap (Pro.const.map z ≫ (Pro.mapConstIso Inc _).inv) u,?_⟩
  erw [← ap_comp, ← ap_comp, Category.assoc, Functor.comp_map]
  erw [← Pro.mapConstIso_inv_naturality, ← Pro.const.map_comp_assoc,hz,
    Pro.const.map_comp,Category.assoc]
  rfl

-- Leg relation.
private lemma leg_relates (n : ℤ) (s : Faces B.J) (e : Wheel C (.laur v)) (h) :
    ((tag).term n).Relates ((stage D M e).outer («E»:=Inc))
      ((Φ).map (((X).limit D).leg n s e h))
      (fun c => ((X).limitC c D).leg n s e h) := by
  erw [FaceLimit.leg, Functor.map_comp]
  exact ((X).complex_π_relates D B.J n s).comp ((X).proj_relates D e h)

private lemma side_relates (e : Wheel C (.laur v)) (i j : B.J) (hi hj) :
    ((tag).term 1).Relates ((stage D M e).outer («E»:=Inc))
      ((Φ).map (((X).limit D).side e i j hi hj))
      (fun c => ((X).limitC c D).side e i j hi hj) := by
  unfold FaceLimit.side
  split_ifs
  · exact leg_relates ..
  · erw [Functor.map_neg]; exact (leg_relates ..).neg
  · erw [Functor.map_zero]; exact .zero ..

private abbrev listen (i j : B.J) (γ : F.G) (w : Window) :=
  (Lb).side (B.localArc i j γ w) i j (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private lemma echo (i j : B.J) (γ : F.G) (w : Window) (x) :
    ap ((Φ).map (arcLeg D M v i j γ w)) (ap ((tag).ba.f 1) x) =
      ap (elevate D M _) (ap (listen i j γ w) x) :=
  (ap_comp ..).symm.trans ((ap_congr (side_relates ..).ba.symm _).trans (ap_comp ..))

lemma grounds (x : probe U ⟶ (Kb).X 1) (u) (w : Window) :
    ∀ᶠ t in atTop, PaidCast (B:=B) F (ap ((tag).ba.f 1) (ap x u)) w t := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr
    fun j => eventually_all.mpr fun γ : F.G =>
      event (x ≫ listen i j γ w) u)] with t h i j _ γ
  erw [echo,← ap_comp x]
  exact h i j γ

lemma silenced {w : Window} (b : Beat B D F w) {x} (hx : IsCycle Kb 1 x)
    (s : Silent (B:=B) F w (ap ((tag).ba.f 1) x)) :
    IsBoundary Kb 1 x := by
  refine b.detect (U:=Lb) sees_local ((X).stablePro_fullC _ D rfl) hx ?_
  intro i j ij γ
  have z := s i j ij.ne' γ
  erw [echo] at z
  have : Mono (elevate D M (B.localArc (v:=v) i j γ w)) := FTag.mono _
  have hz : ap (listen i j γ w) x = 0 :=
    (injective_ap (elevate D M (B.localArc (v:=v) i j γ w))) (z.trans (map_zero _).symm)
  exact ⟨_,_,hz⟩

lemma fromVert {d z} (h : VertDeep (B:=B) z d) :
    ∃ y, ap ((tag).ba.f 0) y = z := by
  choose u hu using fun i => elevated _ _ (h i)
  let ok (i : B.J) := (B.vertex (n:=.laur v) i).prop
  let p := (((X).limit D).vertParts B.J ok).map Φ
  let q := (Lb).vertParts B.J ok
  refine ⟨q.coord.symm u, p.coord_ext fun i => ?_⟩
  have e : q.π i ≫ elevate D M (B.vertex (n:=.laur v) i) =
      (tag).ba.f 0 ≫ p.π i :=
    (leg_relates 0 (FaceLimit.tip i) (B.vertex i) le_rfl).ba
  erw [← ap_comp, ← e, ap_comp, q.ap_π_symm]
  exact hu i

local notation "Wb" => FTag.b (Sheet.cwTag D (RoomAt M v))
local notation "evalB" => Station.evalC X Child.b D B.J

private lemma reprise_b (c : N.obj ⟶ (RoomAt M v).cycles 1) (a) :
    ∃ y, IsCycle Wb 1 y ∧
      ap ((tag).ba.f 1) (ap ((evalB).f 1) y) =
        ap ((Φ).map (reprise D B c)) a := by
  have := D.pwTag_ba N.obj
  obtain ⟨b,rfl⟩ := surjective_ap (D.pwTag.ba.app _) a
  let f := c ≫ (RoomAt M v).iCycles 1
  let t := D.pwTag
  refine ⟨ap (t.b.map f) b, fun i => ?_, ?_⟩
  · change ap (t.b.map ((RoomAt M v).d 1 i)) _ = 0
    rw [← ap_comp, ← t.b.map_comp]
    unfold f
    erw [Category.assoc, iCycles_d, Limits.comp_zero, t.b.map_zero, ap_zero]
  unfold reprise
  erw [← ap_comp ((evalB).f 1), (((X).eval_relates D B.J).term 1).ba,
    (Φ).map_comp, ap_comp ((Φ).map (sound D c)), ap_comp, ← ap_comp (t.b.map f),
    t.ba.naturality f, ap_comp]
  rfl

private lemma performed {c : N.obj ⟶ (RoomAt M v).cycles 1} {w d x r}
    (b : Beat B D F w)
    (hx : IsClass Kb 1 x r)
    (h : HitCast (B:=B) F c w d (ap ((tag).ba.f 1) x)) :
    ∃ s, ap (homologyMap evalB 1) s = r := by
  obtain ⟨a,z,dep,j⟩ := h
  obtain ⟨u,rfl⟩ := fromVert dep
  obtain ⟨y,hy,k⟩ := reprise_b (B:=B) c a
  obtain ⟨s,t⟩ := hy.exists_class
  have g := hx.isCycle.sub (hy.map evalB)
  have z := silenced b (g.sub (isCycle_d _ 0 1 u)) (by
    erw [map_sub, map_sub, k, ← ap_comm]
    exact j)
  have z' := z.add (isBoundary_d _ 0 1 u)
  rw [sub_add_cancel] at z'
  exact ⟨s, ((hx.eq_iff (t.map evalB)).mpr z').symm⟩

private lemma probes {A H L : PIP C} (f : A ⟶ H) (p : L ⟶ H) [Epi p] (s : Pro.const.essImage L)
    (k : ∀ (U) (x : probe U ⟶ L) u, ∃ y, ap f y = ap p (ap x u)) : Epi f := by
  constructor
  intro Z a b e
  have van (U) (x : probe U ⟶ L) : x ≫ p ≫ a = x ≫ p ≫ b := by
    refine ap_ext (fun u => ?_)
    obtain ⟨y,h⟩ := k U x u
    simp only [ap_comp, ← h]
    rw [← ap_comp, ← ap_comp, e]
  obtain ⟨V,⟨i⟩⟩ := s
  rw [← cancel_epi p, ← cancel_epi i.hom]
  exact (isColimitOfPreserves Pro.const V.presentationIsColimit).hom_ext
    fun _ => by erw [← Category.assoc _ i.hom,← Category.assoc _ i.hom]; exact van _ _

theorem epi_b (size : 4 ≤ B.J.card) (hv : v ∈ Splaces ℚ S) (corr : OpenBar D B M ⟨v,hv⟩) :
    Epi (homologyMap evalB 1) := by
  refine probes _ ((Kb).homologyπ 1)
    ((Lb).constant_cycles_one ((X).stableProC .b D) B.live size) ?_
  obtain ⟨F,h⟩ := through_exists M
  obtain ⟨N,c,p⟩ := roster M v
  intro U f u
  have hx := isClass_iCycles Kb 1 (ap f u)
  obtain ⟨w,d,b,k⟩ := stakesCast size ⟨v,hv⟩ h corr c p _
    ((hx.isCycle.map (tag).ba) 2)
    (fun i => by erw [← ap_comp f]; exact grounds ..)
  exact performed b hx k

end Scene

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
