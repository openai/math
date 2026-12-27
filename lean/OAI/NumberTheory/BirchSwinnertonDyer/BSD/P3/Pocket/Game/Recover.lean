module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Toll
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology

/-!
# Pocket: recovery in low degrees

Three towers Z (depth), N (narrow), W (wide). Z recovers its depth-∞
object at limit, which is also the first narrow stage. In low degrees:

* projection from the limit computes cohomology both for Z and for N;
* W→N at limits computes cohomology;
* by the two collars, so does measurement (E → narrow limit).

Thus measurement into even the base stage computes these degrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Game

open Solver Opposite

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {V : Finset ℝ}

section Towers

variable {D H : Type*} [Category* D] [Category* H]

private abbrev succ (n : ℕ) := (homOfLE (Nat.le_succ n)).op

private lemma projection (F : ℕᵒᵖ ⥤ H) [HasLimit F] (s : ∀ n, IsIso (F.map (succ n))) :
    IsIso (limit.π F (op 0)) := by
  have all i j (f : i ⟶ j) : IsIso (F.map f) := by
    suffices ∀ n m : ℕ, ∀ l : n ≤ m, IsIso (F.map (homOfLE l).op) from
      this _ _ f.unop.le
    intro n m l
    induction l with
    | refl => change IsIso (F.map (𝟙 _)); rw [F.map_id]; infer_instance
    | @step m l ih =>
      rw [show (homOfLE _).op = succ m ≫ (homOfLE l).op from rfl,F.map_comp]
      infer_instance
  exact isIso_π_of_isTerminal (.ofUniqueHom (fun _ => (homOfLE (Nat.zero_le _)).op)
    (by intros; rfl)) F

private lemma map_π (F : ℕᵒᵖ ⥤ D) (h : D ⥤ H)
    [HasLimit F] [HasLimit (F ⋙ h)] [PreservesLimit F h]
    (s : ∀ n, IsIso (h.map (F.map (succ n)))) :
    IsIso (h.map (limit.π F (op 0))) := by
  rw [← limit.post_π]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ _ (projection _ s)

private lemma map_lim {F G : ℕᵒᵖ ⥤ D} (t : F ⟶ G) (h : D ⥤ H)
    [HasLimitsOfShape ℕᵒᵖ D] [HasLimitsOfShape ℕᵒᵖ H] [PreservesLimitsOfShape ℕᵒᵖ h]
    (s : ∀ n, IsIso (h.map (t.app n))) :
    IsIso (h.map (limMap t)) := by
  have : IsIso (Functor.whiskerRight t h) := (NatTrans.isIso_iff_isIso_app _).mpr s
  have : IsIso (h.map (limMap t) ≫ limit.post G h) := by
    rw [limit.map_post]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (limit.post G h)

end Towers

section

open SharedCat.FM

variable [HasLimitsOfShape ℕᵒᵖ C]
  (F : ℕᵒᵖ ⥤ Faces V ⥤ C) (s : Faces V)

private abbrev reads (y : El ((limit F).obj s)) (n : ℕ) :=
  ap ((limit.π F (op n)).app s) y

private lemma reads_compatible (y : El ((limit F).obj s)) (n m : ℕ) (l : n ≤ m) :
    ap ((F.map (homOfLE l).op).app s) (reads F s y m) = reads F s y n := by
  rw [reads,← ap_comp,← NatTrans.comp_app,limit.w]

private lemma reads_leg {Z : Faces V ⥤ C} {f : Z ⟶ limit F} (n : ℕ) (x : El (Z.obj s))
    {p : Z ⟶ F.obj (op n)} (e : f ≫ limit.π F (op n) = p) :
    reads F s (ap (f.app s) x) n = ap (p.app s) x := by
  rw [reads,← ap_comp,← NatTrans.comp_app,e]

private lemma reads_ext [PreservesLimitsOfSize.{0,0} (embedding C)]
    {x y} (e : ∀ n, reads F s x n = reads F s y n) : x = y :=
  limit_ext (isLimitOfPreserves ((evaluation _ C).obj s) (limit.isLimit F))
    (fun n => e n.unop)

end

variable [PartialLength C]
  {I P : Type*} [Fintype I] [Preorder P] {k : Kit I P}
  {E : Faces V ⥤ C} {price : Finset ℝ → P → I → ℝ} {g : k.Legal}
  (G : Game E k price g) {budget : ℝ} (course : k.Course V price budget)

variable (B : Block V) (i : ℤ) (hi : i ≤ B.val.card - 4)

open SharedCat.FM

private def routeTower (p : ℕ → k.Stage ∅) (hp : Monotone p) : ℕᵒᵖ ⥤ Faces V ⥤ C where
  obj n := G.D (p n.unop)
  map f := G.drop (hp f.unop.le)
  map_id _ := G.drop_self _
  map_comp f g := G.drop_trans (hp g.unop.le) (hp f.unop.le)

private def Z := routeTower G (fun n => g.depth n)
  (fun _ _ l => g.depth_mono (by exact_mod_cast l))
private def N := routeTower G g.narrow (fun _ _ l => g.narrow_mono l)
private def W := routeTower G g.wide (fun _ _ l => g.wide_mono l)

private def shrink : W G ⟶ N G where
  app n := G.drop (g.widen n.unop)
  naturality _ _ _ :=
    (G.drop_trans _ _).symm.trans (G.drop_trans _ _)

variable [HasLimitsOfSize.{0,0} C] [PreservesLimitsOfSize.{0,0} (embedding C)]

private lemma depth_limit :
    ∃ t : G.D (g.depth ⊤) ⟶ limit (Z G), IsIso t ∧
      ∀ n, t ≫ limit.π (Z G) (op n) = G.drop (g.depth_mono le_top) := by
  let c : Cone (Z G) := {
    pt := G.D (g.depth ⊤)
    π := {
      app _ := G.drop (g.depth_mono le_top)
      naturality _ _ _ := (Category.id_comp _).trans (G.drop_trans _ _)
    }
  }
  let t := limit.lift _ c
  have leg (n : ℕ) :
      t ≫ limit.π (Z G) (op n) = G.drop (g.depth_mono le_top) :=
    limit.lift_π c (op n)
  refine ⟨t,(NatTrans.isIso_iff_isIso_app t).mpr fun s => ?_, leg⟩
  rw [FM.isIso_iff_bijective,Function.Bijective,injective_iff_map_eq_zero]
  constructor
  · intro x hx
    apply (G.complete s).detect
    intro n
    refine (reads_leg _ s n x (leg n)).symm.trans ?_
    rw [hx,reads,map_zero]
  · intro y
    obtain ⟨x,hx⟩ := (G.complete s).fill (reads _ s y) (reads_compatible _ s y)
    exact ⟨x,reads_ext _ s fun n => (reads_leg _ s n x (leg n)).trans (hx n)⟩

omit [PreservesLimitsOfSize.{0,0} (embedding C)] in
private lemma measure_limit (p : ℕ → k.Stage ∅) (hp : Monotone p) :
    ∃ j : E ⟶ limit (routeTower G p hp), ∀ n, j ≫ limit.π _ (op n) = G.measure (p n) := by
  let c : Cone (routeTower G p hp) := {
    pt := E
    π := {
      app _ := G.measure _
      naturality _ _ _ := (Category.id_comp _).trans (G.measure_drop _).symm
    }
  }
  exact ⟨limit.lift _ c,fun n => limit.lift_π c (op n)⟩

/-- The two collars. -/
private lemma collars :
    ∃ (j : E ⟶ limit (N G)) (p : limit (W G) ⟶ E) (j' : E ⟶ limit (W G)),
      (∀ n, j ≫ limit.π _ (op n) = G.measure (g.narrow n)) ∧
      p ≫ j = limMap (shrink G) ∧ j' ≫ p = 𝟙 E := by
  obtain ⟨j,hj⟩ : ∃ _ : E ⟶ limit (N G), _ := measure_limit G g.narrow _
  obtain ⟨j',hj'⟩ : ∃ _ : E ⟶ limit (W G), _ := measure_limit G g.wide _

  change ∀ n, j ≫ limit.π (N G) (op n) = G.measure (g.narrow n) at hj
  change ∀ n, j' ≫ limit.π (W G) (op n) = G.measure (g.wide n) at hj'
  have mono : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro s
    rw [FM.mono_iff_injective,injective_iff_map_eq_zero]
    intro x hx
    refine G.detect s x fun n => (reads_leg _ s n x (hj n)).symm.trans ?_
    rw [hx,reads,map_zero]
  have k : limMap (shrink G) ≫ cokernel.π j = 0 := by
    ext s
    apply ap_ext
    intro y
    obtain ⟨x,hx⟩ := G.collar s _ (reads_compatible _ s y)
    have eq : ap ((limMap (shrink G)).app s) y = ap (j.app s) x := by
      refine reads_ext _ s fun n => ?_
      rw [reads_leg _ s n y (limMap_π _ (op n)),reads_leg _ s n x (hj n),NatTrans.comp_app,ap_comp]
      exact (hx n).symm
    rw [NatTrans.comp_app,ap_comp,eq,← ap_comp,← NatTrans.comp_app,cokernel.condition]
    simp
  refine ⟨j,(IsSES.cokernel j).lift _ k,j',hj,(IsSES.cokernel j).lift_f ..,?_⟩
  rw [← cancel_mono j,Category.assoc,IsSES.lift_f,Category.id_comp]
  apply limit.hom_ext
  rintro ⟨n⟩
  rw [hj,Category.assoc,limMap_π,← Category.assoc,hj']
  exact G.measure_drop _

include hi course

/-- Recovery on any block. -/
theorem recover [AB5StarOfSize.{0,0} C] :
    IsIso ((co B i).map (G.measure (g.depth 0))) := by
  have : PreservesLimitsOfShape ℕᵒᵖ (co (C := C) B i) := by
    have := HomologyLimit.preserves_of_exact (C := C) (J := ℕᵒᵖ) (c := .up ℤ) i
    have : PreservesLimitsOfShape ℕᵒᵖ (block (C := C) B) := comp_preservesLimitsOfShape _ _
    exact comp_preservesLimitsOfShape _ _
  have narrow : IsIso ((co B i).map (G.measure (g.narrow 0))) := by
    obtain ⟨j,p,j',leg,r,s⟩ := collars G
    let H := co (C := C) B i
    have res : IsIso (H.map p ≫ H.map j) := by
      rw [← H.map_comp,r]
      exact map_lim _ (co B i) fun n => G.iso_route B i hi _ (course.widen_trip n.unop)
    have : Mono (H.map p) := mono_of_mono _ (H.map j)
    have : Epi (H.map j' ≫ H.map p) := by rw [← H.map_comp,s,H.map_id]; infer_instance
    have : Epi (H.map p) := epi_of_epi (H.map j') _
    have := isIso_of_mono_of_epi (H.map p)
    have : IsIso (H.map j) := IsIso.of_isIso_comp_left (H.map p) _
    have via : IsIso (H.map (limit.π (N G) (op 0))) :=
      map_π _ (co B i) fun n => G.iso_route B i hi _ (course.narrow_trip n)
    change IsIso (H.map _)
    rw [← leg]
    change IsIso (H.map (j ≫ limit.π (N G) (op 0)))
    rw [H.map_comp]
    infer_instance
  rw [show g.narrow 0 = g.depth ⊤ from Subtype.ext course.narrow_zero] at narrow
  have depth : IsIso ((co B i).map (G.drop
      (show g.depth 0 ≤ g.depth ⊤ from g.depth_mono le_top))) := by
    obtain ⟨t,iso,leg⟩ := depth_limit G
    have : IsIso ((co B i).map (limit.π (Z G) (op 0))) :=
      map_π _ _ fun n => G.iso_route B i hi _ (course.depth_trip n)
    suffices IsIso ((co B i).map (t ≫ limit.π _ (op 0))) by rwa [leg] at this
    rw [Functor.map_comp]
    infer_instance
  rw [← G.measure_drop (show g.depth 0 ≤ g.depth ⊤ from g.depth_mono le_top),Functor.map_comp]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Game
