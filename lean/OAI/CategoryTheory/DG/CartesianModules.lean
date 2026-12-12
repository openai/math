import OAI.CategoryTheory.DG.DiagramRecursion
import OAI.CategoryTheory.DG.ExternalTensor

/-!
The projection from DG modules to their base admits cartesian restriction maps compatible with
external tensor products.
-/

/-! ## `TotalRep` as a fibration -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace RepLift

universe v w u t
variable {D : Type u} [Category.{v} D] {B : Type t} [Category.{w} B]
  {π : D ⥤ B} {x y z : D}

lemma Cartesian.comp {f : x ⟶ y} {g : y ⟶ z} (hf : Cartesian π f) (hg : Cartesian π g) :
    Cartesian π (f ≫ g) := by
  intro d h k e
  rw [map_comp, ← assoc] at e
  obtain ⟨a, ha, rfl⟩ := (hg h _ e).exists
  obtain ⟨b, hb, rfl⟩ := (hf a _ ha.symm).exists
  refine ⟨b, ⟨hb, (assoc ..).symm⟩, fun b' w => hf.ext (w.1.trans hb.symm)
    (hg.ext (by rw [map_comp,w.1,ha]) ?_)⟩
  rw [assoc, w.2]

lemma Cartesian.cancel {f : x ⟶ y} {g : y ⟶ z} (hg : Cartesian π g)
    (hfg : Cartesian π (f ≫ g)) : Cartesian π f := by
  intro d h k e
  obtain ⟨a, ha, h⟩ := (hfg (h ≫ g) k (by rw [map_comp, map_comp, ← assoc, e])).exists
  refine ⟨a, ⟨ha, hg.ext (by rw [map_comp, ha, e]) (by rw [assoc, h])⟩,
    fun a' w => hfg.ext (w.1.trans ha.symm) ?_⟩
  rw [h, ← assoc, w.2]

lemma Cartesian.isIso {f : x ⟶ y} (hf : Cartesian π f) (h : IsIso (π.map f)) :
    IsIso f := by
  obtain ⟨g, hg, e⟩ := (hf (𝟙 y) (inv (π.map f)) (by simp)).exists
  exact ⟨g, hf.ext (by simp [hg]) (by simp [e]), e⟩

lemma Cocartesian.comp {f : x ⟶ y} {g : y ⟶ z} (hf : Cocartesian π f) (hg : Cocartesian π g) :
    Cocartesian π (f ≫ g) := by
  intro d h k e
  rw [map_comp, assoc] at e
  obtain ⟨a, ha, rfl⟩ := (hf h _ e).exists
  obtain ⟨b, hb, rfl⟩ := (hg a _ ha.symm).exists
  refine ⟨b, ⟨hb, assoc ..⟩, fun b' w => hg.ext (w.1.trans hb.symm)
    (hf.ext (by rw [map_comp,w.1,ha]) ?_)⟩
  rw [← assoc, w.2]

lemma Cocartesian.cancel {f : x ⟶ y} {g : y ⟶ z} (hf : Cocartesian π f)
    (hfg : Cocartesian π (f ≫ g)) : Cocartesian π g := by
  intro d h k e
  obtain ⟨a, ha, h⟩ := (hfg (f ≫ h) k (by rw [map_comp, map_comp, assoc, e])).exists
  refine ⟨a, ⟨ha, hf.ext (by rw [map_comp, ha, e]) (by rw [← assoc, h])⟩,
    fun a' w => hfg.ext (w.1.trans ha.symm) ?_⟩
  rw [h, assoc, w.2]

lemma Cocartesian.isIso {f : x ⟶ y} (hf : Cocartesian π f) (h : IsIso (π.map f)) :
    IsIso f := by
  obtain ⟨g, hg, e⟩ := (hf (𝟙 x) (inv (π.map f)) (by simp)).exists
  exact ⟨g, e, hf.ext (by simp [hg]) (by rw [← assoc, e, id_comp, comp_id])⟩

lemma Cartesian.square {x' y' : D} {f : x ⟶ y} {g : x' ⟶ y'} (hg : Cartesian π g)
    (a : x ⟶ x') (b : y ⟶ y') [IsIso a] [IsIso b] (w : f ≫ b = a ≫ g) :
    Cartesian π f := by
  apply (Cartesian.ofIso b).cancel
  rw [w]
  exact (Cartesian.ofIso a).comp hg

end RepLift

open RepLift DGModule
universe v u
variable {D : Type u} [Category.{v} D]

namespace TotalRepOver
variable {Q : D ⥤ DG.DGCat} {X Y : TotalRepOver Q}

abbrev forgetRep := π (𝟭 DG.DGCat)

lemma cartesian_of_total {f : X ⟶ Y}
    (hf : Cartesian forgetRep ((total Q).map f)) : Cartesian (π Q) f := by
  intro Z h k e
  obtain ⟨g, hg, eg⟩ := (hf ((total Q).map h) (Q.map k) (by
    change k ≫ f.base = h.base at e
    change _ ≫ Q.map _ = Q.map _
    rw [← map_comp, e])).exists
  refine ⟨lift k g hg.symm, ⟨rfl, hom_ext_of_total e ?_⟩, fun g' w => hom_ext_of_total w.1 ?_⟩
  · rw [map_comp, total_lift, eg]
  rw [total_lift]
  refine hf.ext ((congrArg Q.map w.1).trans hg.symm) ?_
  rw [eg, ← map_comp, w.2]

lemma cocartesian_of_total {f : X ⟶ Y}
    (hf : Cocartesian forgetRep ((total Q).map f)) : Cocartesian (π Q) f := by
  intro Z h k e
  obtain ⟨g, hg, eg⟩ := (hf ((total Q).map h) (Q.map k) (by
    change f.base ≫ k = h.base at e
    change Q.map _ ≫ _ = Q.map _
    rw [← map_comp, e])).exists
  refine ⟨lift k g hg.symm, ⟨rfl, hom_ext_of_total e ?_⟩, fun g' w => hom_ext_of_total w.1 ?_⟩
  · rw [map_comp, total_lift, eg]
  rw [total_lift]
  refine hf.ext ((congrArg Q.map w.1).trans hg.symm) ?_
  rw [eg, ← map_comp, w.2]

section Fiber
variable {d : D} {M N : DGModule (Q.obj d)}

lemma total_fiber_map (f : M ⟶ N) :
    (total Q).map ((TotalRepOver.fiber Q d).map f) =
      (TotalRep.fiber _).map f :=
  by unfold TotalRepOver.fiber; exact total_lift (X := ⟨d,M⟩) (Y := ⟨d,N⟩) (Q := Q) (𝟙 d) _ (Q.map_id d)

lemma fiber_injective :
    Function.Injective (fun f : M ⟶ N => (TotalRepOver.fiber Q d).map f) := by
  intro f g e
  have := congrArg (total Q).map e
  rw [total_fiber_map, total_fiber_map] at this
  exact (TotalRepOver.Hom.mk.inj this).2 |> eq_of_heq

lemma fiber_exists
    (f : (TotalRepOver.fiber Q d).obj M ⟶ (TotalRepOver.fiber Q d).obj N) (e : f.base = 𝟙 _) :
    ∃ g : M ⟶ N, (TotalRepOver.fiber Q d).map g = f := by
  have k : Q.map f.base = 𝟙 _ := by rw [e, Q.map_id]
  refine ⟨overCast k f.hom, hom_ext_of_total e.symm ?_⟩
  rw [total_fiber_map]
  exact TotalRepOver.Hom.ext k.symm (overCast_heq _ _)

lemma fiber_isIso_iff (f : M ⟶ N) : IsIso ((TotalRepOver.fiber Q d).map f) ↔ IsIso f := by
  constructor
  · rintro ⟨g, fg, gf⟩
    obtain ⟨g', rfl⟩ := fiber_exists g (by
      have := congrArg Hom.base fg
      change (𝟙 _ ≫ g.base) = 𝟙 _ at this
      rwa [id_comp] at this)
    exact ⟨g', fiber_injective (by simp [fg]), fiber_injective (by simp [gf])⟩
  · intro h; infer_instance

end Fiber

variable {d d' : D}

/-- Chosen cartesian lift. -/
abbrev pullArrow (Q : D ⥤ DG.DGCat) (u : d ⟶ d') (N : DGModule (Q.obj d')) :
    (TotalRepOver.fiber Q d).obj (restrict (Q.map u) N) ⟶ (TotalRepOver.fiber Q d').obj N :=
  ⟨u, 𝟙 _⟩

private lemma cartesian_show {A B : DG.DGCat} (u : A ⟶ B) (N : DGModule B) :
    Cartesian forgetRep (pullArrow (𝟭 DG.DGCat) u N) := by
  intro Z h k e
  rcases h with ⟨l, h⟩
  change k ≫ u = l at e
  subst l
  refine ⟨⟨k, h⟩, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨l, g⟩ ⟨lk, w⟩
  change l = k at lk
  subst l
  have gh := (Hom.mk.inj w).2
  exact TotalRepOver.Hom.ext rfl gh

lemma cartesian_pullArrow (u : d ⟶ d') (N : DGModule (Q.obj d')) :
    Cartesian (π Q) (pullArrow Q u N) :=
  cartesian_of_total (cartesian_show _ _)

lemma pull_factor (f : X ⟶ Y) :
    (TotalRepOver.fiber Q X.base).map f.hom ≫ pullArrow Q f.base Y.rep = f := by
  apply hom_ext_of_total (id_comp _)
  rw [map_comp, total_fiber_map]
  rfl

lemma cartesian_iff (f : X ⟶ Y) : Cartesian (π Q) f ↔ IsIso f.hom := by
  rw [← fiber_isIso_iff (Q := Q)]
  constructor
  · intro h
    rw [← pull_factor f] at h
    exact ((cartesian_pullArrow _ _).cancel h).isIso (inferInstanceAs (IsIso (𝟙 X.base)))
  · intro h
    rw [← pull_factor f]
    exact (Cartesian.ofIso _).comp (cartesian_pullArrow _ _)

lemma isIso_iff (f : X ⟶ Y) : IsIso f ↔ IsIso f.base ∧ IsIso f.hom :=
  ⟨fun _ => ⟨inferInstanceAs (IsIso ((π Q).map f)), (cartesian_iff _).mp (Cartesian.ofIso _)⟩,
    fun h => ((cartesian_iff _).mpr h.2).isIso h.1⟩

lemma cartesian_total_iff (f : X ⟶ Y) :
    Cartesian forgetRep ((total Q).map f) ↔ Cartesian (π Q) f := by
  rw [cartesian_iff, cartesian_iff]
  rfl

open MonoidalCategory Functor.OplaxMonoidal
variable [MonoidalCategory D] [Q.Monoidal]

/-- Tensor comparison for totalization. -/
def totalTensor (X Y : TotalRepOver Q) :
    (total Q).obj (X ⊗ Y) ⟶ (total Q).obj X ⊗ (total Q).obj Y :=
  ⟨δ Q _ _, 𝟙 _⟩

instance (X Y : TotalRepOver Q) : IsIso (totalTensor X Y) :=
  (isIso_iff _).mpr
    ⟨inferInstanceAs (IsIso (δ Q _ _)), inferInstanceAs (IsIso (𝟙 _))⟩

lemma totalTensor_nat {W Z : TotalRepOver Q} (f : X ⟶ W) (g : Y ⟶ Z) :
    (total Q).map (f ⊗ₘ g) ≫ totalTensor W Z =
      totalTensor X Y ≫ ((total Q).map f ⊗ₘ (total Q).map g) := by
  apply TotalRepOver.hom_ext (δ_natural Q f.base g.base).symm
  intro a
  show HEq (((f ⊗ₘ g).app a)) _
  exact Reindexing.transport_app (tensorView X Y) (tensorView W Z)
    (externalMapOver f.hom g.hom) (δ_natural Q f.base g.base).symm a

end TotalRepOver

lemma DGModule.isIso_iff_ev_all {A : DG.DGCat} {M N : DGModule A} (f : M ⟶ N) :
    IsIso f ↔ ∀ a, IsIso ((ev a).map f) := by
  constructor
  · intro h a; infer_instance
  · intro h
    let g a := inv ((ev a).map f)
    have fg (a : A.Obj) : (ev a).map f ≫ g a = 𝟙 _ := IsIso.hom_inv_id _
    have gf (a : A.Obj) : g a ≫ (ev a).map f = 𝟙 _ := IsIso.inv_hom_id _
    refine ⟨⟨g, ?_⟩, Hom.ext fg, Hom.ext gf⟩
    intro a b x n
    let i (a) : BigradedDG.Hom (N.C a) (M.C a) := g a
    have s (c : A.Obj) (z : N.C c) : f.app c (i c z) = z :=
      congrArg (fun u : BigradedDG.Hom (N.C c) (N.C c) => u z) (gf c)
    have inj : Function.Injective (f.app b) :=
      Function.LeftInverse.injective (g := i b) (fun m => congrArg (fun u : BigradedDG.Hom (M.C b) (M.C b) => u m) (fg b))
    apply inj
    erw [f.linear, s, s]

namespace TotalRepOver
open MonoidalCategory

private lemma cartesian_tensor_show {X Y W Z : TotalRep} {f : X ⟶ W} {g : Y ⟶ Z}
    (hf : Cartesian forgetRep f) (hg : Cartesian forgetRep g) :
    Cartesian forgetRep (f ⊗ₘ g) := by
  rw [cartesian_iff, isIso_iff_ev_all] at *
  rintro ⟨a, b⟩
  exact inferInstanceAs (IsIso ((ev a).map f.hom ⊗ₘ (ev b).map g.hom))

lemma cartesian_tensor [MonoidalCategory D] {Q : D ⥤ DG.DGCat} [Q.Monoidal]
    {X Y W Z : TotalRepOver Q} {f : X ⟶ W} {g : Y ⟶ Z}
    (hf : Cartesian (π Q) f) (hg : Cartesian (π Q) g) :
    Cartesian (π Q) (f ⊗ₘ g) := by
  apply cartesian_of_total
  exact (cartesian_tensor_show ((cartesian_total_iff _).mpr hf)
      ((cartesian_total_iff _).mpr hg)).square
    _ _ (totalTensor_nat f g)

end TotalRepOver

namespace TotalRepOver
open MonoidalCategory

variable {Q : D ⥤ DG.DGCat} {X Y W Z : TotalRepOver Q}

/-- Modulewise weak equivalence. -/
def FiberQuasi (f : X ⟶ Y) : Prop := WeakEq f.hom

lemma fiberQuasi_comp_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    FiberQuasi (f ≫ g) ↔ WeakEq (f.hom ≫ (pull (Q.map f.base)).map g.hom) :=
  overCast_weakEq (Q.map_comp _ _).symm (overComp f.hom g.hom)

lemma fiberQuasi_total_iff (f : X ⟶ Y) :
    FiberQuasi ((total Q).map f) ↔ FiberQuasi f := Iff.rfl

namespace FiberQuasi

lemma ofCartesian {f : X ⟶ Y} (h : Cartesian (π Q) f) : FiberQuasi f :=
  have := (cartesian_iff f).mp h
  WeakEq.iso _

lemma ofIso (f : X ⟶ Y) [IsIso f] : FiberQuasi f :=
  ofCartesian (Cartesian.ofIso f)

lemma left {f : X ⟶ Y} {g : Y ⟶ Z} (hg : FiberQuasi g) :
    FiberQuasi (f ≫ g) ↔ FiberQuasi f :=
  (fiberQuasi_comp_iff ..).trans (WeakEq.left (homotopical_pull _ (by exact hg)))

lemma comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : FiberQuasi f) (hg : FiberQuasi g) :
    FiberQuasi (f ≫ g) := hg.left.mpr hf

lemma cancel {f : X ⟶ Y} {g : Y ⟶ Z} (hg : FiberQuasi g) (h : FiberQuasi (f ≫ g)) :
    FiberQuasi f := hg.left.mp h

private lemma tensorShow {A B C E : TotalRep} {f : A ⟶ B} {g : C ⟶ E}
    (hf : FiberQuasi f) (hg : FiberQuasi g) : FiberQuasi (f ⊗ₘ g) := by
  rintro ⟨a, c⟩
  exact WeakEq.tensor (f := (ev a).map f.hom) (g := (ev c).map g.hom)
    (hf a) (hg c)

lemma tensor [MonoidalCategory D] [Q.Monoidal] {f : X ⟶ Y} {g : W ⟶ Z}
    (hf : FiberQuasi f) (hg : FiberQuasi g) :
    FiberQuasi (f ⊗ₘ g) := by
  rw [← fiberQuasi_total_iff, ← (ofIso (totalTensor Y Z)).left, totalTensor_nat]
  exact (ofIso _).comp (tensorShow hf hg)

end FiberQuasi
end TotalRepOver

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.TotalRepOver

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

open Functor.OplaxMonoidal

universe v u
variable {D : Type u} [Category.{v} D]

variable (Q : D ⥤ DG.DGCat) {X Y : TotalRepOver Q}

abbrev totalFiberPoint (x : X.FiberPoint) : ((total Q).obj X).FiberPoint := x

variable {Q}

lemma Sends.total_map {f : X ⟶ Y} {x y g} (h : Sends f x y g) :
    Sends ((total Q).map f) (totalFiberPoint Q x) (totalFiberPoint Q y) g := h

section

variable [MonoidalCategory D] [Q.Monoidal]

variable (Q) in
def totalOne : (total Q).obj (𝟙_ (TotalRepOver Q)) ⟶ 𝟙_ TotalRep :=
  ⟨η Q, 𝟙 _⟩

instance : IsIso (totalOne Q) :=
  (isIso_iff _).mpr ⟨inferInstanceAs (IsIso (η Q)), inferInstanceAs (IsIso (𝟙 _))⟩

lemma sends_totalOne : Sends (totalOne Q) (totalFiberPoint Q (unitPoint Q))
    (unitPoint (𝟭 DG.DGCat)) (𝟙 _) :=
  DGModule.mapsFiber_fiber (totalOne Q).hom _

private lemma sends_totalTensor_of_point (z : (X ⊗ Y).FiberPoint) :
    Sends (totalTensor X Y) (totalFiberPoint Q z) ((tensorView X Y).push z) (𝟙 _) := by
  obtain ⟨i, c, e⟩ := z
  subst c
  exact DGModule.mapsFiber_fiber (totalTensor X Y).hom _

lemma sends_totalTensor (x : X.FiberPoint) (y : Y.FiberPoint) :
    Sends (totalTensor X Y) (totalFiberPoint Q (pair x y))
      (pair (totalFiberPoint Q x) (totalFiberPoint Q y)) (𝟙 _) := by
  exact DGModule.MapsFiber.congr (sends_totalTensor_of_point (pair x y)) rfl
    (tensor_push x y) HEq.rfl

private abbrev totalOplax : (total Q).OplaxMonoidal where
  η := totalOne Q
  δ := totalTensor
  δ_natural_left f x := by simpa only [CategoryTheory.Functor.map_id, tensorHom_id, id_tensorHom] using (totalTensor_nat f (𝟙 x)).symm
  δ_natural_right x f := by simpa only [CategoryTheory.Functor.map_id, tensorHom_id, id_tensorHom] using (totalTensor_nat (𝟙 x) f).symm
  oplax_associativity X Y Z := by
    apply fiberPoint_ext (associativity Q X.base Y.base Z.base)
    intro d
    change ((X ⊗ Y) ⊗ Z).FiberPoint at d
    obtain ⟨xy, z, rfl⟩ := pair_surj d
    obtain ⟨x, y, rfl⟩ := pair_surj xy
    refine agree
      ((sends_totalTensor (pair x y) z).comp
        (((sends_totalTensor x y).right (totalFiberPoint Q z)).comp
          (sends_reassoc (totalFiberPoint Q x) (totalFiberPoint Q y) (totalFiberPoint Q z))))
      ((sends_reassoc x y z).total_map.comp
        ((sends_totalTensor x (pair y z)).comp ((sends_totalTensor y z).left (totalFiberPoint Q x))))
      ?_
    simp

  oplax_left_unitality X := by
    apply fiberPoint_ext (left_unitality Q X.base)
    intro d
    change X.FiberPoint at d
    refine agree
      (sends_leftUnitInv (totalFiberPoint Q d))
      ((sends_leftUnitInv d).total_map.comp
        ((sends_totalTensor (unitPoint Q) d).comp ((sends_totalOne (Q := Q)).right (totalFiberPoint Q d))))
      ?_
    simp
  oplax_right_unitality X := by
    apply fiberPoint_ext (right_unitality Q X.base)
    intro d
    change X.FiberPoint at d
    refine agree
      (sends_rightUnitInv (totalFiberPoint Q d))
      ((sends_rightUnitInv d).total_map.comp
        ((sends_totalTensor d (unitPoint Q)).comp ((sends_totalOne (Q := Q)).left (totalFiberPoint Q d))))
      ?_
    simp

instance : (total Q).Monoidal :=
  letI : (total Q).OplaxMonoidal := totalOplax
  have : IsIso (η (total Q)) := inferInstanceAs (IsIso (totalOne Q))
  have : ∀ X Y, IsIso (δ (total Q) X Y) := fun X Y => inferInstanceAs (IsIso (totalTensor X Y))
  Functor.Monoidal.ofOplaxMonoidal _

lemma δ_total : δ (total Q) X Y = totalTensor X Y := rfl

end

variable [MonoidalCategory D] [SymmetricCategory D] [Q.Braided]

open Functor.Monoidal

private lemma swapTensor :
    (total Q).map (β_ X Y).hom ≫ δ (total Q) Y X =
      δ (total Q) X Y ≫ (β_ _ _).hom := by
  rw [δ_total, δ_total]
  have base : Q.map (β_ X.base Y.base).hom ≫ δ Q Y.base X.base =
      δ Q X.base Y.base ≫ (β_ _ _).hom := by
    rw [Q.map_braiding, assoc, assoc, μ_δ, comp_id]
  apply fiberPoint_ext base
  intro d
  change (X ⊗ Y).FiberPoint at d
  obtain ⟨x, y, rfl⟩ := pair_surj d
  exact agree
    ((sends_swap x y).total_map.comp (sends_totalTensor y x))
    ((sends_totalTensor x y).comp (sends_swap (totalFiberPoint Q x) (totalFiberPoint Q y)))
    (by simp)

instance : (total Q).Braided where
  braided X Y := by
    rw [← cancel_mono (δ (total Q) Y X), assoc, assoc, swapTensor, μ_δ, comp_id, μ_δ_assoc]

end

end OAI.CategoryTheory.DG.TotalRepOver
