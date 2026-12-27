module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameRecover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
import Mathlib.Algebra.Category.ModuleCat.AB
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Recovery

/-!
# High tests

Ray recovery propagates lower bounds without loss, upper bounds with
loss n (number of axes), and acyclicity. For fields concentrated high
we can also test guards on degree zero high.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : T → Prop} {r : RayData I W T} {R S : ChDiagram T C}
variable {V V' : Subtype p ⥤ C}
variable {ps : List (Cut T)} {n : ℤ}

namespace RayData

omit [Finite I] in
lemma Recovers.slot [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {r : RayData I W T} {R : ChDiagram T C}
    (h : r.Recovers R) (ps : List (Cut T)) : r.Recovers (KSlot R ps) := by
  intro i x y d
  let qs := [r.rayCut i false x,r.rayCut i true y]
  have ha : SlotAcyclic R (qs ++ ps) :=
    SlotAcyclic.subperm (h i x y) (List.sublist_append_left ..).subperm
  exact (QRel.iso ((KSlot.append R qs ps).app d)).acyclic.mp (ha d)

lemma ConcentratedHigh.slot (h : r.ConcentratedHigh R) (hn : SlotNonneg R ps) :
    r.ConcentratedHigh (KSlot R ps) :=
  (corners_high ps h).mono (fun d hd => ⟨hn d,KSlot.upperCorners (hd.mono fun _ => And.right)⟩)

lemma Sound.slot (h : r.Sound R) (hn : SlotNonneg R ps) : r.Sound (KSlot R ps) :=
  ⟨h.recovers.slot ps,h.high.slot hn⟩

namespace Recovers

variable (h : r.Recovers R)
include h

lemma ge (d : T) (w : Cut W) (hb : ∀ c, (R.obj (d + r.bump c w.val)).IsGE n) :
    (R.obj d).IsGE n := by
  exact Recovery.ge h d w hb

lemma le (d : T) (w : Cut W) (hb : ∀ c, (R.obj (d + r.bump c w.val)).IsLE n) :
    (R.obj d).IsLE (n + Nat.card I) := by
  exact Recovery.le h d w hb

lemma acyclic (d : T) (w : Cut W) (hb : ∀ c, (R.obj (d + r.bump c w.val)).Acyclic) :
    (R.obj d).Acyclic := by
  intro i
  exact (CochainComplex.isGE_iff _ (i+1)).mp
    (h.ge d w (fun c => (CochainComplex.isGE_iff _ _).mpr (fun j _ => hb c j))) _ (by omega)

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

lemma ge_of_high (hb : ∀ᶠ x in r.high, (R.obj x).IsGE n) (d : T) : (R.obj d).IsGE n :=
  let ⟨w,hw⟩ := (r.bump_eventually hb d).exists
  h.ge d w hw

lemma le_of_high (hb : ∀ᶠ x in r.high, (R.obj x).IsLE n) (d : T) :
    (R.obj d).IsLE (n + Nat.card I) :=
  let ⟨w,hw⟩ := (r.bump_eventually hb d).exists
  h.le d w hw


lemma acyclic_of_high (hb : ∀ᶠ x in r.high, (R.obj x).Acyclic) (d : T) :
    (R.obj d).Acyclic :=
  let ⟨w,hw⟩ := (r.bump_eventually hb d).exists
  h.acyclic d w hw

lemma nonneg (hb : ∀ᶠ x in r.high, ((KSlot R ps).obj x).IsGE 0) :
    SlotNonneg R ps :=
  (h.slot ps).ge_of_high hb

lemma slotAcyclic (hb : ∀ᶠ x in r.high, ((KSlot R ps).obj x).Acyclic) :
    SlotAcyclic R ps :=
  (h.slot ps).acyclic_of_high hb

end Recovers

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]

namespace Sound

lemma ge (h : r.Sound R) (d : T) : (R.obj d).IsGE 0 :=
  h.recovers.ge_of_high (h.high.mono fun _ => And.left) d

lemma le (h : r.Sound R) (d : T) : (R.obj d).IsLE (Nat.card I) := by
  simpa using h.recovers.le_of_high (h.high.mono fun _ => And.right) d

variable {g : Cut T}

open QSlot

private lemma aux [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C] (h : r.Sound R)
    (hz : ∀ᶠ d in r.high, inc (H0 R) g d = 0) (n : ℤ) :
    Killed (cohom R n) g := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let X := r.loc (H0 R)
  let e : H0 R ≅ Γ X := h.loc_rel.homologyIso 0 ≪≫ ΓzeroIso _
  have hx : Killed X g :=
    (r.isSheaf_loc _).killed_of_high (hz.mono fun _ => (zero_of_iso e _).mp)
  intro d
  apply (zero_of_iso (h.loc_rel.homologyIso n) _).mpr
  change ((cech I).cochainFunctor ⋙ HomologicalComplex.homologyFunctor C _ n).map
    (inc X g d) = _
  rw [hx d, Functor.map_zero]


universe u

private local instance fm_ab5 (R : Type u) [Ring R] : AB5OfSize.{0,0} (ModuleCat.{u} R) :=
  AB5OfSize_shrink.{0,0,u,u} _

private lemma kill (h : r.Sound R)
    (hz : ∀ᶠ d in r.high, inc (H0 R) g d = 0) (n : ℤ) :
    Killed (cohom R n) g := by
  let F := FM.embedding C
  have k : Killed (cohom (cpost F R) n) g := (h.post F).aux (hz.mono fun d hd => by
    apply (zero_of_iso (cohomPost F R 0) _).mpr
    change F.map (inc (H0 R) g d) = 0
    rw [hd,F.map_zero]) n
  exact fun d => F.map_eq_zero_iff.mp ((zero_of_iso (cohomPost F R n) _).mp (k d))

theorem zero (h : r.Sound R)
    (hz : ∀ᶠ d in r.high, (H0 R).map (homOfLE
      (show d ≤ d + g.val from le_add_of_nonneg_right g.2)) = 0)
    (d : T) (n : ℤ) :
    (cohom R n).map (homOfLE (show d ≤ d + g.val from le_add_of_nonneg_right g.2)) = 0 := by
  have hz' : ∀ᶠ x in r.high, inc (H0 R) g x = 0 := by
    have t : Tendsto (· - g.val) r.high r.high := by simp only [sub_eq_add_neg]; exact r.high_shift _
    filter_upwards [t.eventually hz] with x hx
    have m (a b : T) (e : a + g.val = b) (u : a ⟶ b) (v : a ⟶ a + g.val)
        (hv : (H0 R).map v = 0) : (H0 R).map u = 0 := by subst b; rwa [Subsingleton.elim u v]
    exact m _ _ (sub_add_cancel ..) _ _ hx
  suffices ∀ (a : T) (_ : a = d + g.val - g.val) (u : a ⟶ d + g.val), (cohom R n).map u = 0 from
    this d (by simp) _
  rintro _ rfl _
  exact h.kill hz' n _

theorem guard (h : r.Sound R) (hn : SlotNonneg R ps)
    (hz : ∀ᶠ d in r.high, (H0 (KSlot R ps)).map (homOfLE
      (show d ≤ d + g.val from le_add_of_nonneg_right g.2)) = 0) : IsGuard R ps g :=
  (h.slot hn).zero hz

end Sound
end RayData
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
