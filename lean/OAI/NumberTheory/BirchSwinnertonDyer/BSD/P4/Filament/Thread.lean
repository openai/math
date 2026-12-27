module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filament
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Maps


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Filament
open SharedCat Wide Opposite

variable {C : Type*} [Category* C] [Abelian C]
    {X : Filament C} {B : Band C}

structure Thread (X : Filament C) (B : Band C) where
  read (k l : ℤ) : X.V ⟶ B.B k l
  lift (k l : ℤ) : B.B k l ⟶ X.V
  lift_read (k l) : lift k l ≫ read k l = 𝟙 _
  trim_read (k l) : X.trim k ≫ read k l = read k l
  read_tr {k l i j} (h : i ≤ k) (t : j ≤ l) :
    read k l ≫ B.tr (Int.cast_le.mpr h) (Int.cast_le.mpr t) = X.trim k ≫ read i j
  read_lift {k l} (h : k ≤ l) :
    read k l ≫ lift k l = X.trim k - X.trim l

namespace Thread
variable (r : X.Thread B)

attribute [reassoc] read_tr trim_read lift_read read_lift
attribute [local instance] IsFiltered.isConnected

set_option backward.isDefEq.respectTransparency false

private lemma lift_epi {D J : Type*} [Category* D] [Abelian D]
    [Category* J] [IsConnected J]
    [HasLimitsOfShape J D] [HasExactLimitsOfShape J D]
    {F : J ⥤ D} {c : Cone F} (hc : IsLimit c) (s : Cone F)
    (h : ∀ j, Epi (s.π.app j)) :
    Epi (hc.lift s) := by
  have : Epi s.π := NatTrans.epi_of_epi_app _
  let e : lim.obj F ≅ c.pt := (limit.isLimit _).conePointUniqueUpToIso hc
  let A := (Functor.const J).obj s.pt
  let g : lim.obj A ⟶ s.pt := (isLimitConstCone J _).lift (limit.cone _)
  have w : g ≫ hc.lift s = lim.map s.π ≫ e.hom := by
    apply hc.hom_ext
    intro j
    rw [Category.assoc, Category.assoc, hc.fac]
    change _ = lim.map _ ≫ hc.lift _ ≫ _
    rw [hc.fac]
    have hg : g = limit.π A j := by
      exact (Category.comp_id _).symm.trans ((isLimitConstCone J s.pt).fac (limit.cone _) j)
    rw [hg]
    exact (limMap_π s.π j).symm
  exact epi_of_epi_fac w

abbrev levels : ℤᵒᵖ ⥤ ℝᵒᵖ := (Int.cast_mono (R := ℝ)).functor.op

instance : levels.Initial := Band.initial_depth _ fun l => ⟨op ⌈l⌉, Int.le_ceil _⟩
instance : levels.Final := Band.final_depth _ fun k => ⟨op ⌊k⌋, Int.floor_le _⟩

abbrev tower (B : Band C) (k : ℤ) := B.tailDiagram k ⋙ Pro.const

def rays (k) : Cone (levels ⋙ tower B k) where
  pt := Pro.const.obj X.V
  π := {
    app l := Pro.const.map (r.read k l.unop)
    naturality i j f := by
      change 𝟙 _ ≫ _ = _ ≫ Pro.const.map _
      rw [Category.id_comp, ← Pro.const.map_comp]
      exact congrArg Pro.const.map ((r.read_tr (le_refl k) (leOfHom f.unop)).trans (r.trim_read ..)).symm
  }

abbrev rayLimit (B : Band C) (k : ℤ) :=
  (Functor.Initial.isLimitWhiskerEquiv levels _).symm (limit.isLimit (tower B k))

def gleam (k : ℤ) : Pro.const.obj X.V ⟶ B.tailPro k :=
  (rayLimit B k).lift (r.rays k)

@[reassoc]
lemma gleam_π (k l : ℤ) :
    r.gleam k ≫ B.tailπPro k l = Pro.const.map (r.read k l) :=
  (rayLimit B k).fac (r.rays k) (op l)

instance (k l) : Epi (r.read k l) := epi_of_epi_fac (r.lift_read k l)

instance (k) : Epi (r.gleam k) :=
  lift_epi (rayLimit B k) (r.rays k) (fun j =>
    inferInstanceAs (Epi (Pro.const.map (r.read k j.unop))))

def shine (k : ℤ) : IP.const.obj (X.tail k) ⟶ B.tail k :=
  IP.const.map (X.incl k) ≫ Ind.yoneda.map (r.gleam k)

@[reassoc]
lemma shine_π (k l : ℤ) :
    r.shine k ≫ B.tailπ k l = IP.const.map (X.incl k ≫ r.read k l) := by
  unfold shine
  rw [Category.assoc, IP.const.map_comp]
  congr 1
  exact (Ind.yoneda.map_comp ..).symm.trans (congrArg Ind.yoneda.map (r.gleam_π k l))

lemma int_ext (k : ℤ) {A : IP C} {f g : A ⟶ B.tail k}
    (h : ∀ l : ℤ, f ≫ B.tailπ k l = g ≫ B.tailπ k l) :
    f = g :=
  ((Functor.Initial.isLimitWhiskerEquiv levels _).symm (B.isLimitTail k)).hom_ext (fun _ => h _)

instance (k) : Epi (r.shine k) := by
  have w : IP.const.map (X.proj k) ≫ r.shine k = Ind.yoneda.map (r.gleam k) := by
    apply int_ext k
    intro l
    rw [Category.assoc, shine_π, ← IP.const.map_comp, X.proj_incl_assoc, trim_read]
    exact ((Ind.yoneda.map_comp ..).symm.trans (congrArg Ind.yoneda.map (r.gleam_π k l))).symm
  exact epi_of_epi_fac w

lemma shine_zero {A : IP C} (k : ℤ) (f : A ⟶ IP.const.obj (X.tail k)) :
    f ≫ r.shine k = 0 ↔
      ∀ l, f ≫ IP.const.map (X.incl k) ≫ IP.const.map (X.trim l) =
        f ≫ IP.const.map (X.incl k) := by
  constructor
  · intro h l
    rw [← IP.const.map_comp]
    rcases le_total l k with hl|hl
    · rw [X.incl_trim hl]
    · symm
      have w : X.incl k - X.incl k ≫ X.trim l = X.incl k ≫ r.read k l ≫ r.lift k l := by
        rw [read_lift _ hl, Preadditive.comp_sub, X.incl_trim le_rfl]
      rw [← sub_eq_zero, ← Preadditive.comp_sub, ← IP.const.map_sub, w, ← Category.assoc, IP.const.map_comp,
        ← shine_π, Category.assoc, ← Category.assoc, h, zero_comp]
  · intro h
    apply int_ext k
    intro l
    rw [zero_comp, Category.assoc, shine_π]
    rcases le_total l k with hl|hl
    · exact (IP.const.map_isZero (B.empty (Int.cast_le.mpr hl))).eq_of_tgt ..
    · rw [← Category.comp_id (r.read k l), ← r.lift_read, read_lift_assoc _ hl,
        ← Category.assoc, IP.const.map_comp, ← Category.assoc, IP.const.map_comp, IP.const.map_sub,
        Preadditive.comp_sub, Preadditive.comp_sub,
        h, h, sub_self, zero_comp]

lemma ses_shine (k) : IsSES (X.peak k) (r.shine k) := by
  have z := (r.shine_zero k (X.peak k)).mpr (fun l => by rw [X.peak_incl_assoc, X.peak_incl, X.dim_trim])
  have e {A : IP C} (f : A ⟶ IP.const.obj (X.tail k)) (h : f ≫ r.shine k = 0) :
      ∃ g, g ≫ X.peak k = f := by
    obtain ⟨g, hg⟩ := X.k_lift (f ≫ IP.const.map (X.incl k))
      (fun l => (Category.assoc ..).trans ((r.shine_zero _ _).mp h l))
    exact ⟨g, (cancel_mono (IP.const.map (X.incl k))).mp
      (by rw [Category.assoc, X.peak_incl, hg])⟩
  refine ⟨.of_isKernel z (KernelFork.IsLimit.ofι _ _ (fun f h => (e f h).choose)
    (fun f h => (e f h).choose_spec)
    (fun f h _ hi => (cancel_mono _).mp (hi.trans (e f h).choose_spec.symm))),
    inferInstance, inferInstance⟩

def lamp : X.strands ⟶ levels ⋙ B.tails where
  app k := r.shine k.unop
  naturality := by
    rintro ⟨k⟩ ⟨i⟩ a
    have h : i ≤ k := leOfHom a.unop
    change IP.const.map (X.incl k ≫ X.proj i) ≫ r.shine i =
      r.shine k ≫ B.tailTr (Int.cast_le.mpr h)
    apply int_ext i
    intro l
    rw [Category.assoc, Category.assoc, shine_π, B.tailTr_π, r.shine_π_assoc,
      ← IP.const.map_comp, ← IP.const.map_comp, Category.assoc, Category.assoc, r.read_tr h le_rfl,
      X.proj_incl_assoc, X.incl_trim_assoc h, X.incl_trim_assoc le_rfl]

def pool : X.S ⟶ B.laur :=
  colimit.desc X.strands ⟨_, r.lamp ≫ (B.ipLaurCocone.whisker levels).ι⟩

@[reassoc]
lemma feed_pool (k) : X.feed k ≫ r.pool = r.shine k ≫ B.tailι k :=
  colimit.ι_desc (F := X.strands) ⟨_, r.lamp ≫ (B.ipLaurCocone.whisker levels).ι⟩ (op k)

/-- Exact sequence K → S → Laurent. -/
theorem ses : IsSES X.fade r.pool :=
  IsSES.of_isColimit
    (isColimitConstCocone ℤᵒᵖ X.K)
    (colimit.isColimit X.strands)
    ((Functor.Final.isColimitWhiskerEquiv levels _).symm B.isColimitLaur)
    (limit.cone X.strands).π r.lamp
    (fun k => r.ses_shine k.unop)
    (fun k => (Category.id_comp _).trans (X.peak_feed k.unop).symm)
    (fun k => r.feed_pool k.unop)

lemma trim_feed {A : IP C} (f : A ⟶ X.S) (k : ℤ)
    (h : f ≫ X.see ≫ IP.const.map (X.trim k) = f ≫ X.see) :
    f ≫ X.see ≫ X.tap k = f := by
  rw [← cancel_mono X.see, Category.assoc, Category.assoc, X.tap_see, h]

@[reassoc]
lemma tap_pool_head (k l : ℤ) :
    X.tap k ≫ r.pool ≫ B.headπ l = IP.const.map (r.read k l) ≫ B.headι k l := by
  rw [tap, Category.assoc, feed_pool_assoc, B.tailι_headπ,
    shine_π_assoc, ← IP.const.map_comp_assoc, X.proj_incl_assoc, trim_read]

lemma pool_head {A : IP C} (f : A ⟶ X.S) (k l : ℤ)
    (h : f ≫ X.see ≫ IP.const.map (X.trim k) = f ≫ X.see) :
    f ≫ r.pool ≫ B.headπ l =
      f ≫ X.see ≫ IP.const.map (r.read k l) ≫ B.headι k l := by
  rw [← r.tap_pool_head, ← Category.assoc X.see, ← Category.assoc f (X.see ≫ _), trim_feed f k h]

lemma grid_ext {f g : X.S ⟶ B.laur}
    (h : ∀ k : ℤ, ∀ l : ℤ, X.tap k ≫ f ≫ B.headπ l = X.tap k ≫ g ≫ B.headπ l) :
    f = g := by
  apply B.into_laur_ext
  intro l
  apply X.s_ext
  intro k
  have epi : Epi (X.proj k) := epi_of_epi_fac (X.incl_proj k)
  obtain ⟨j, hj⟩ := exists_int_gt l
  rw [← cancel_epi (IP.const.map (X.proj k)), ← Category.assoc, ← Category.assoc _ (X.feed k)]
  change X.tap k ≫ _ = X.tap k ≫ _
  rw [← B.headπ_tr hj.le]
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) (by simpa only [Category.assoc] using h k j)

variable {Y : Filament C} {D : Band C} (s : Y.Thread D)

lemma pool_nat (f : X.V ⟶ Y.V) (g : X.S ⟶ Y.S) (b : B ⟶ D)
    (hf : g ≫ Y.see = X.see ≫ IP.const.map f)
    (h : ∀ k j : ℤ, ∃ i l : ℤ, ∃ a : b.Allows k i, ∃ c : b.Allows l j,
      X.carries Y f k i ∧ r.read k l ≫ b.app a c = X.trim k ≫ f ≫ s.read i j) :
    r.pool ≫ b.laurMap = g ≫ s.pool := by
  apply grid_ext
  intro k j
  obtain ⟨i, l, a, c, carry, act⟩ := h k j
  have tap : (X.tap k ≫ g) ≫ Y.see = IP.const.map (X.trim k ≫ f) := by
    rw [Category.assoc, hf, X.tap_see_assoc, IP.const.map_comp]
  have t : (X.tap k ≫ g) ≫ Y.see ≫ IP.const.map (Y.trim i) = (X.tap k ≫ g) ≫ Y.see := by
    rw [← Category.assoc, tap, ← IP.const.map_comp, Category.assoc, carry]
  rw [Category.assoc, Category.assoc g, ← Category.assoc _ g, s.pool_head _ i j t,
    b.map_headπ c, r.tap_pool_head_assoc, b.headι_map a c,
    ← IP.const.map_comp_assoc, act, ← Category.assoc _ Y.see, tap, ← Category.assoc,
    IP.const.map_comp_assoc]

end BSD.P4.Filament.Thread

end OAI.NumberTheory.BirchSwinnertonDyer
