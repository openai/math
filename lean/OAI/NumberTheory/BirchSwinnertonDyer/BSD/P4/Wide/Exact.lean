module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Milnor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Inc
import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Short exact sequences of wide systems

A morphism is strict here in the sense of preserving the filtration
(no fee). Two composable strict morphisms form a short exact sequence
if short exact on bands and on high sections. This condition passes to
jets and Laurent objects; on meromorphic sections we use nonempty S
to ensure coverage by high sections.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite BSD.SharedCat

namespace BSD.P4.Wide
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Band

variable {X Y Z : Band C}

/-- Short exact on bands. -/
structure BSES (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  left : f.Fits 1
  right : g.Fits 1
  app (k l : ℝ) : IsSES
    (f.app (left.refl k) (left.refl l))
    (g.app (right.refl k) (right.refl l))

namespace BSES

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma zero (h : BSES f g) : f ≫ g = 0 := by
  apply Hom.ext_strict (h.left.trans h.right) (Hom.Fits.zero _ _ _)
  intro k l
  rw [← Hom.app_app (h.left.refl k) (h.left.refl l) (h.right.refl k) (h.right.refl l),
    (h.app k l).zero, Hom.app_zero]

private def nat (k : ℝ) (p : ℕᵒᵖ ⥤ ℝᵒᵖ) (hf : f.Fits 1) :
    p ⋙ X.jetSystem k ⟶ p ⋙ Y.jetSystem k where
  app _ := f.app (hf.refl k) (hf.refl _)
  naturality _ _ _ := (Hom.tr_app ..).trans (Hom.app_tr ..).symm

variable [HasLimitsOfSize.{0,0} C] [Replete C] [CountableAB4Star C]

lemma mapJ (h : BSES f g) (k : ℝ) :
    IsSES (f.mapJ (h.left.refl k)) (g.mapJ (h.right.refl k)) := by
  let : HasCountableLimits C := {}
  have hm : Monotone (fun n : ℕ => (n : ℝ)) := fun _ _ e => Nat.cast_le.mpr e
  let p := hm.functor.op
  have hh : IsSES (nat k p h.left) (nat k p h.right) :=
    IsSES.of_app fun _ => h.app k _
  have hx : Tower.Acyclic (p ⋙ X.jetSystem k) :=
    Tower.acyclic_of_epi fun n => X.epi_tr k (hm n.le_succ)
  exact IsSES.of_limMap
    (X.jetTowerLimit k hm exists_nat_ge)
    (Y.jetTowerLimit k hm exists_nat_ge)
    (Z.jetTowerLimit k hm exists_nat_ge)
    _ _ (Tower.shortExact_lim hh.shortExact hx).ses
    (fun _ => f.mapJ_π _ (h.left.refl _))
    (fun _ => g.mapJ_π _ (h.right.refl _))

private def laur (hf : f.Fits 1) : X.laurSystem ⟶ Y.laurSystem where
  app _ := f.mapJ (hf.refl _)
  naturality _ _ _ := (Hom.jetInc_mapJ ..).trans (Hom.mapJ_inc ..).symm

variable [HasColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

lemma mapL (h : BSES f g) : IsSES f.mapL g.mapL :=
  IsSES.of_isColimit X.laurIsColimit Y.laurIsColimit Z.laurIsColimit
    (laur h.left) (laur h.right) (fun _ => h.mapJ _)
    (fun _ => f.jetι_mapL (h.left.refl _))
    (fun _ => g.jetι_mapL (h.right.refl _))

end BSES
end Band

variable {V : Type} {X Y Z : Wide V C}

/-- A strict short exact sequence. -/
structure WSES (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  left : f.Fits 1
  right : g.Fits 1
  band (v : V) (k l : ℝ) : IsSES
    ((f.localMap v).app ((left v).refl k) ((left v).refl l))
    ((g.localMap v).app ((right v).refl k) ((right v).refl l))
  sections {a : Pole V} (hx : X.High a) (hy : Y.High a) (hz : Z.High a) : IsSES
    (f.onE hx hy (left.refl a)) (g.onE hy hz (right.refl a))

namespace WSES

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma bands (h : WSES f g) (v : V) : Band.BSES (f.localMap v) (g.localMap v) :=
  ⟨h.left v, h.right v, h.band v⟩

variable [Nonempty V]

lemma zero (h : WSES f g) : f ≫ g = 0 :=
  Hom.ext _ _ fun v => (h.bands v).zero

section
variable (hl : f.Fits 1) (hr : g.Fits 1)
    (hband : ∀ (v : V) (k l : ℝ), IsSES
      ((f.localMap v).app ((hl v).refl k) ((hl v).refl l))
      ((g.localMap v).app ((hr v).refl k) ((hr v).refl l)))

private def good {a : Pole V} (hx : X.High a) (hy : Y.High a) (hz : Z.High a) :=
  IsSES (f.onE hx hy (hl.refl _)) (g.onE hy hz (hr.refl _))

include hband

private lemma good_bump {a b : Pole V} (hx : X.High a) (hy : Y.High a) (hz : Z.High a)
    {v : V} (e : Bump v a b) :
    good hl hr hx hy hz ↔ good hl hr (hx.mono e.le) (hy.mono e.le) (hz.mono e.le) := by
  have eq : f ≫ g = 0 :=
    Hom.ext _ _ fun v => Band.BSES.zero ⟨hl v, hr v, hband v⟩
  have sx := (X.exact.bump hx e).isSES
  have sy := (Y.exact.bump hy e).isSES
  have sz := (Z.exact.bump hz e).isSES
  have wa := (f.inc_onE hx e.le (hy.mono e.le) (hl.refl b)).trans
    (f.onE_inc hx hy (hl.refl a) e.le).symm
  have wa' := (g.inc_onE hy e.le (hz.mono e.le) (hr.refl b)).trans
    (g.onE_inc hy hz (hr.refl a) e.le).symm
  have wp := f.read_app (hx.mono e.le) (hy.mono e.le) (hl.refl b) v
    ((hl v).refl (-a v))
  have wp' := g.read_app (hy.mono e.le) (hz.mono e.le) (hr.refl b) v
    ((hr v).refl (-a v))
  exact ⟨fun t => IsSES.nine_mid sx sy sz t (hband v _ _) (by
      rw [Hom.onE_onE, Hom.congr_onE eq, Hom.onE_zero]) wa wp wa' wp',
    fun t => IsSES.nine_left sx sy sz t (hband v _ _) wa wp wa' wp'⟩

private lemma good_le {a b : Pole V} (hx : X.High a) (hy : Y.High a) (hz : Z.High a)
    (e : a ≤ b) :
    good hl hr hx hy hz ↔ good hl hr (hx.mono e) (hy.mono e) (hz.mono e) :=
  bump_induction (P := fun b => ∀ e : a ≤ b, good hl hr hx hy hz ↔
      good hl hr (hx.mono e) (hy.mono e) (hz.mono e))
    (fun _ => Iff.rfl)
    (fun ac cb ih _ => (ih ac).trans (good_bump hl hr hband _ _ _ cb)) e e

theorem of_one {a : Pole V} (hx : X.High a) (hy : Y.High a) (hz : Z.High a)
    (hs : IsSES (f.onE hx hy (hl.refl _)) (g.onE hy hz (hr.refl _))) :
    WSES f g where
  left := hl
  right := hr
  band := hband
  sections {b} kx ky kz :=
    (good_le hl hr hband kx ky kz (show b ≤ a ⊔ b from le_sup_right)).mpr
      ((good_le hl hr hband hx hy hz le_sup_left).mp hs)
end

variable {S : Set V} {d : Pole V}

private abbrev Idx (S : Set V) (d : Pole V) :=
  {a : Pole V // d ≤ a ∧ Supported S a}

omit [Nonempty V] in
private instance : IsDirectedOrder (Idx S d) where
  directed a b := ⟨⟨a.val ⊔ b.val, a.property.1.trans le_sup_left,
    a.property.2.sup b.property.2⟩,
    show a.val ≤ a.val ⊔ b.val from le_sup_left,
    show b.val ≤ a.val ⊔ b.val from le_sup_right⟩

omit [Nonempty V] in
private lemma idx_mono (S : Set V) (hx : X.High d) :
    Monotone (fun a : Idx S d =>
      (⟨a.val, hx.mono a.property.1, a.property.2⟩ : X.OpenPole S)) :=
  fun _ _ h => h

private def trans (S : Set V) (hf : f.Fits 1) (hx : X.High d) (hy : Y.High d) :
    (idx_mono S hx).functor ⋙ X.openSystem S ⟶
      (idx_mono S hy).functor ⋙ Y.openSystem S where
  app a := f.onE (hx.mono a.property.1) (hy.mono a.property.1) (hf.refl _)
  naturality a b α :=
    (f.inc_onE (hx.mono a.property.1) (leOfHom α) (hy.mono b.property.1) (hf.refl _)).trans
      (f.onE_inc (hx.mono a.property.1) (hy.mono a.property.1)
        (hf.refl _) (leOfHom α)).symm

omit [Nonempty V] in
private lemma common (X Y Z : Wide V C) (S : Set V) [Nonempty S] :
    ∃ d, Supported S d ∧ X.High d ∧ Y.High d ∧ Z.High d := by
  let a := Classical.arbitrary (X.OpenPole S)
  let b := Classical.arbitrary (Y.OpenPole S)
  let c := Classical.arbitrary (Z.OpenPole S)
  exact ⟨_, a.property.2.sup (b.property.2.sup c.property.2),
    a.property.1.mono le_sup_left,
    b.property.1.mono (le_sup_left.trans le_sup_right),
    c.property.1.mono (le_sup_right.trans le_sup_right)⟩

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

section
variable [SubobjectComplete C]

private def isColimit [Nonempty S] (hs : Supported S d) (hx : X.High d) :
    IsColimit ((X.openCocone S).whisker (idx_mono S hx).functor) := by
  have := (idx_mono S hx).final_functor_iff.mpr
    (fun b => ⟨⟨d ⊔ b.val, le_sup_left, hs.sup b.property.2⟩,
      show b.val ≤ d ⊔ b.val from le_sup_right⟩)
  exact (Functor.Final.isColimitWhiskerEquiv _ _).symm (X.openIsColimit S)

lemma mapM (h : WSES f g) (S : Set V) [Nonempty S] :
    IsSES (f.mapM (h.left.integral S)) (g.mapM (h.right.integral S)) := by
  obtain ⟨d,hs,hx,hy,hz⟩ := common X Y Z S
  let : Nonempty (Idx S d) := ⟨⟨d, le_rfl, hs⟩⟩
  exact IsSES.of_isColimit (isColimit hs hx) (isColimit hs hy) (isColimit hs hz)
    (trans S h.left hx hy) (trans S h.right hy hz)
    (fun a => h.sections (hx.mono a.property.1) (hy.mono a.property.1)
      (hz.mono a.property.1))
    (fun a => f.ofE_mapM (h.left.integral S) (hx.mono a.property.1) (hy.mono a.property.1)
      a.property.2.allowed a.property.2.allowed (h.left.refl _))
    (fun a => g.ofE_mapM (h.right.integral S) (hy.mono a.property.1) (hz.mono a.property.1)
      a.property.2.allowed a.property.2.allowed (h.right.refl _))

end

variable [Replete C] [CountableAB4Star C]

omit [Nonempty V] [HasColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C] in
lemma mapJ (h : WSES f g) (v : V) (k : ℝ) :
    IsSES ((f.localMap v).mapJ ((h.left v).refl k))
      ((g.localMap v).mapJ ((h.right v).refl k)) :=
  (h.bands v).mapJ k

omit [Nonempty V] in
lemma mapL (h : WSES f g) (v : V) :
    IsSES (f.localMap v).mapL (g.localMap v).mapL :=
  (h.bands v).mapL

omit [Nonempty V] in
lemma mapA (h : WSES f g) (S : Set V) [Countable S] : IsSES (f.mapA S) (g.mapA S) :=
  IsSES.of_pi _ _ (fun v => h.mapL v.val) (f.mapA_π S) (g.mapA_π S)

lemma mapY [SubobjectComplete C] (h : WSES f g) (S : Set V) [Nonempty S] [Countable S] :
    IsSES (f.mapY (h.left.integral S)) (g.mapY (h.right.integral S)) :=
  IsSES.nine_right (.cokernel (X.diag S)) (.cokernel (Y.diag S)) (.cokernel (Z.diag S))
    (h.mapM S) (h.mapA S)
    (f.mapM_diag _).symm (f.π_mapY _)
    (g.mapM_diag _).symm (g.π_mapY _)

end WSES
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
