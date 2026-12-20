module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Full
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Spans

/-!
# Rich pages

Given X names, work also on X ⊕ X, keeping X as the left block.
A rich page R on X is such that from any enlarged page S passing
tests from R on the left block, tests across S pass back along
adaptive renamings f : X ⊕ X → X. These are indexed by small sets of
pins; on the left, names are eventually fixed.

Richness follows because R realizes a saturated diagram.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet Filter
open Cardinal hiding mk

structure Pins (X : Type 1) where
  val : Set X
  small : Small.{0} val

variable {X : Type 1}

namespace Pins

instance : Preorder (Pins X) := Preorder.lift val
attribute [instance] Pins.small

instance : Nonempty (Pins X) := ⟨⟨∅,inferInstance⟩⟩

theorem bound {ι : Type*} [Small.{0} ι] (a : ι → Pins X) :
    ∃ b, ∀ i, a i ≤ b := by
  exact ⟨⟨⋃ i, (a i).1, inferInstance⟩,fun i => Set.subset_iUnion (fun i => (a i).1) i⟩

instance : IsDirectedOrder (Pins X) where
  directed a b := by
    exact ⟨⟨a.1 ∪ b.1, inferInstance⟩, Set.subset_union_left, Set.subset_union_right⟩

theorem eventually_forall {ι : Type*} [Small.{0} ι] {P : Pins X → ι → Prop}
    (h : ∀ i, ∀ᶠ s in atTop, P s i) :
    ∀ᶠ s in atTop, ∀ i, P s i := by
  choose a ha using fun i => eventually_atTop.mp (h i)
  obtain ⟨b,hb⟩ := bound a
  exact eventually_atTop.mpr ⟨b,fun s hs i => ha i _ ((hb i).trans hs)⟩

end Pins

variable {W V : Coh}

structure Back (R : Page W X) (S : Page V (X ⊕ X)) where
  f : Pins X → X ⊕ X → X
  pass (i) : Pass S (R.pull (f i))
  fixes (s) : Set.EqOn (f s ∘ Sum.inl) id s.val

structure Page.Rich (R : Page W X) : Prop extends SaturationCard #X where
  back {V : Coh} [V.Core] (S : Page V (X ⊕ X)) :
    Pass R (S.pull Sum.inl) → Nonempty (Back R S)

abbrev threshold := Cardinal.univ.{0,1}

theorem threshold_large (T : Type 1) [Small.{0} T] : #T ≤ threshold := by
  obtain ⟨I,⟨e⟩⟩ := Small.equiv_small.{0} (α := T)
  have h := mk_congr (e.trans Equiv.ulift.{1}.symm)
  simpa [h] using (Cardinal.lift_lt_univ (#I)).le

theorem Page.rich [PageCompactness] (R : Page W X) {D : Diagram X}
    (sat : theory.Saturated D threshold) (h : D ⊆ R.diagram) :
    R.Rich where
  infinite := sat.infinite
  big I := (Cardinal.lift_lt_univ _).le.trans sat.big
  pow I := (power_le_power_left (aleph0_pos.trans_le sat.infinite).ne'
    (Cardinal.lift_lt_univ (#I)).le).trans sat.power
  back S p := by
    have step (s : Pins X) : ∃ f : X ⊕ X → X, Pass S (R.pull f) ∧ Set.EqOn (f ∘ Sum.inl) id s.val := by
      let j : X ⊕ X → X := Sum.elim id id
      obtain ⟨f,m,e⟩ := sat.realize S.diagram (Sum.inl '' s.val) j
        (by rw [mk_sum,lift_id,add_eq_self sat.infinite]) (threshold_large _) (by
          refine ⟨_,S.diagram,Sum.inl,id,S.consistent,
            fun d hd => (S.pull_holds _ _).mp (p (h hd)),?_,?_⟩
          · intro d hd; rw [language.map_id]; exact hd
          · rintro _ ⟨_,_,rfl⟩; rfl)
      exact ⟨f,fun d hd => (R.pull_holds f _).mpr (h (m hd)),
        fun _ hx => e (Set.mem_image_of_mem _ hx)⟩
    choose f q e using step
    exact ⟨⟨f,q,e⟩⟩

theorem Page.Rich.nonempty {R : Page W X} (h : R.Rich) : Nonempty X := by
  have := aleph0_le_mk_iff.mp h.infinite
  infer_instance

theorem Page.Rich.weight {R : Page W X} (h : R.Rich) (f : R.Full) :
    W.Weight #X := by
  have prod (I : Type) : #(X × I) ≤ #X := by
    rw [mk_prod,lift_uzero]
    exact mul_le_of_le h.infinite le_rfl (h.big I)
  have tag : #(Label X) ≤ #X := by
    let g : ULift.{1} Bool ⊕ (X × Rate) → Label X
      | .inl ⟨true⟩ => .top
      | .inl ⟨false⟩ => .bot
      | .inr (x,b) => .slot x b
    have surj : Function.Surjective g
      | .top => ⟨.inl ⟨true⟩,rfl⟩
      | .bot => ⟨.inl ⟨false⟩,rfl⟩
      | .slot x b => ⟨.inr (x,b),rfl⟩
    refine (mk_le_of_surjective surj).trans ?_
    rw [mk_sum,lift_id,lift_id]
    exact add_le_of_le h.infinite (mk_le_aleph0.trans h.infinite) (prod Rate)
  refine W.weight_of_iso R.A.bun (Log.card_expr h.infinite (prod SLaw)) R.A.bundle ?_
    (fun _ b => f.covers b)
  intro x
  exact (mk_subtype_mono (show Set.Iic (R.A.top x) ⊆ R.colors x from fun _ l => f.mark l)).trans
    (mk_range_le.trans tag)

namespace Back
variable {R : Page W X} {S : Page V (X ⊕ X)} (B : Back R S)

private theorem fixes_fin (s : Finset X) :
    ∀ᶠ i in atTop, Set.EqOn (B.f i ∘ Sum.inl) id s := by
  filter_upwards [eventually_ge_atTop (⟨s,inferInstance⟩ : Pins X)] with i hi
  exact (B.fixes i).mono hi

theorem fixes_host (x) :
    ∀ᶠ i in atTop, rename (B.f i) (rename Sum.inl x) = x := by
  obtain ⟨s,h⟩ := (rename_fin x).exists
  filter_upwards [B.fixes_fin s] with i hi
  rw [rename_rename,h hi,rename_id]

theorem fixes_label (a) :
    ∀ᶠ i in atTop, label (B.f i) (label Sum.inl a) = a := by
  obtain ⟨s,h⟩ := (label_fin a).exists
  filter_upwards [B.fixes_fin s] with i hi
  rw [label_label,h hi,label_id]

abbrev tgt (i) := R.pull (B.f i)

theorem bun (x) :
    ∀ᶠ i in atTop, (B.tgt i).A.bun (rename Sum.inl x) = R.A.bun x := by
  filter_upwards [B.fixes_host x] with i hi
  rw [tgt,Page.pull_bun,hi]

theorem top (x) :
    ∀ᶠ i in atTop, (B.tgt i).A.top (rename Sum.inl x) = R.A.top x := by
  filter_upwards [B.fixes_host x] with i hi
  rw [tgt,Page.pull_top,hi]

theorem mark (x a) :
    ∀ᶠ i in atTop, (B.tgt i).mark (rename Sum.inl x) (label Sum.inl a) = R.mark x a := by
  filter_upwards [B.fixes_host x,B.fixes_label a] with i hi hj
  rw [tgt,Page.pull_mark,hi,hj]

theorem mem (x a) :
    ∀ᶠ i in atTop, (B.tgt i).mark (rename Sum.inl x) a ∈ R.colors x := by
  filter_upwards [B.fixes_host x] with i hi
  rw [tgt,Page.pull_mark,hi]
  exact Set.mem_range_self _

theorem arr (w : Cord X) :
    ∀ᶠ i in atTop, (B.tgt i).A.arr (cord Sum.inl w).hom = R.A.arr w.hom := by
  obtain ⟨s,h⟩ := (cord_fin w).exists
  filter_upwards [B.fixes_fin s] with i hi
  rw [tgt,Page.pull_arr,cord_cord,h hi,cord_id]

end Back
end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
