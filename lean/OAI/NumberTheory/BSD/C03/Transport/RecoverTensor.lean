module
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Recovering cuts in a tensor

We show that tensor and cross of recovering cuts are recovering,
by showing a stronger stability result for cuts that will also be used
to prove the tensor grid rule in the construction of limits.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*} (u : Ultrafilter ι) {A : ι → AC}

/-- A family of rational cuts with UI pieces. -/
structure BalancedCut (X : ∀ i, (A i).Bundle) (U : ∀ i, (X i).Cut) : Prop where
  good : ∀ i, (X i).Good (U i)
  ui_sub : UI u (fun i => (X i).sub (U i) (good i))
  ui_quot : UI u (fun i => (X i).quot (U i) (good i))

namespace BalancedCut

variable {u} [∀ i, (A i).Tensor]
variable {X Y Z : ∀ i, (A i).Bundle}
variable {U : ∀ i, (X i).Cut} {V : ∀ i, (Y i).Cut}

theorem ui (S : UIStable u A) (h : BalancedCut u X U) : UI u X :=
  S.extn h.ui_sub h.ui_quot (fun i => ((X i).incl (U i) (h.good i)).obj)
    (fun i => ((X i).proj (U i) (h.good i)).obj) fun i => ((X i).sat (U i)).short

/-- Test for balance: a generic presentation with UI bundles
on both sides. No strictness required. -/
theorem of_maps (S : UIStable u A) (hx : UI u X) (hy : UI u Y) (hz : UI u Z)
    (f : ∀ i, X i ⟶ᵦ Y i) (g : ∀ i, Y i ⟶ᵦ Z i)
    (hf : ∀ i, (f i).fiber.range = V i) (hg : ∀ i, (g i).fiber.ker = V i) :
    BalancedCut u Y V := by
  have h (i) : (Y i).Good (V i) := by rw [← hf]; exact (f i).good_range
  refine ⟨h, ?_, ?_⟩
  · refine S.sandwich hx hy (fun i => (f i).restrict (h i) (hf i).le)
      (fun i => (Y i).incl _ (h i)) ?_ (fun i => (V i).incl_injective)
    intro i y
    obtain ⟨x,hx⟩ := Hom.mem_range.mp ((hf i).ge y.property)
    exact ⟨x,(V i).incl_injective hx⟩
  · refine S.sandwich hy hz (fun i => (Y i).proj _ (h i))
      (fun i => (g i).descend (h i) (hg i).ge) (fun i => (V i).proj_surjective) ?_
    intro i
    rw [Bundle.Hom.descend_fiber]
    refine (injective_iff_map_eq_zero _).mpr fun y => ?_
    obtain ⟨y,rfl⟩ := (V i).proj_surjective y
    rw [Cut.proj_eq_zero, Hom.descend_proj]
    exact fun e => (hg i).le (Hom.mem_ker.mpr e)

theorem top (S : UIStable u A) (hx : UI u X) : BalancedCut u X (fun _ => ⊤) :=
  of_maps S hx hx hx (fun i => (X i).id) (fun _ => 0) (fun _ => Hom.range_id)
    (fun _ => Hom.ker_zero)

theorem graph (S : UIStable u A) (hx : UI u X) (hy : UI u Y)
    (f : ∀ i, X i ⟶ᵦ Y i) :
    BalancedCut u (fun i => X i ×ᵦ Y i) (fun i => (f i).fiber.graph) := by
  refine of_maps S hx (S.prod hx hy) hy (fun i => (X i).id.prod (f i))
    (fun i => f i ∘ᵦ (X i).fst (Y i) - (X i).snd (Y i)) (fun i => ?_) (fun i => ?_)
  · ext y
    rw [Hom.mem_range, Hom.mem_graph]
    exact ⟨by rintro ⟨x,rfl⟩; rfl, fun h => ⟨y.1,Prod.ext rfl h⟩⟩
  · ext y
    rw [Hom.mem_ker, Hom.mem_graph]
    exact sub_eq_zero

section

variable {D : Stage} {a b c d : D.Obj}

private theorem ker_pair (f : a ⟶ₒ b) (g : a ⟶ₒ c) :
    (f.prod g).ker = f.ker ⊓ g.ker := by
  ext
  exact Prod.ext_iff

private theorem range_copair (f : a ⟶ₒ c) (g : b ⟶ₒ c) :
    (f ∘ₒ a.fst b + g ∘ₒ a.snd b).range = f.range ⊔ g.range := by
  ext
  simp only [Hom.mem_range, Cut.mem_sup]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,⟨p.1,rfl⟩,_,⟨p.2,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,h⟩
    exact ⟨(x,y),h⟩

end

theorem prod (S : UIStable u A) (h : BalancedCut u X U) (k : BalancedCut u Y V) :
    BalancedCut u (fun i => X i ×ᵦ Y i) (fun i => (U i).prod (V i)) := by
  refine of_maps S (S.prod h.ui_sub k.ui_sub) (S.prod (h.ui S) (k.ui S))
    (S.prod h.ui_quot k.ui_quot)
    (fun i => ((X i).incl _ (h.good i)).prodMap ((Y i).incl _ (k.good i)))
    (fun i => ((X i).proj _ (h.good i)).prodMap ((Y i).proj _ (k.good i)))
    (fun i => ?_) (fun i => ?_)
  · ext p
    rw [Hom.mem_range, Cut.mem_prod]
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x.1.property, x.2.property⟩,
      fun h => ⟨(⟨p.1,h.1⟩,⟨p.2,h.2⟩),rfl⟩⟩
  · ext p
    rw [Hom.mem_ker, Cut.mem_prod]
    exact Prod.ext_iff.trans (and_congr ((U i).proj_eq_zero _) ((V i).proj_eq_zero _))

theorem tens (S : UIStable u A) (h : BalancedCut u X U) (k : BalancedCut u Y V) :
    BalancedCut u (fun i => X i ⊗ᵦ Y i) (fun i => U i ⊗ₛ V i) := by
  refine of_maps S (S.tens h.ui_sub k.ui_sub) (S.tens (h.ui S) (k.ui S))
    (S.prod (S.tens h.ui_quot (k.ui S)) (S.tens (h.ui S) k.ui_quot))
    (fun i => ((X i).incl _ (h.good i)).tens ((Y i).incl _ (k.good i)))
    (fun i => (((X i).proj _ (h.good i)).tens (Y i).id).prod
      ((X i).id.tens ((Y i).proj _ (k.good i))))
    (fun _ => rfl) (fun i => ?_)
  simp only [Bundle.Hom.prod_fiber, ker_pair]
  rw [Cut.tens_eq_inf]
  exact congrArg₂ _ (Cut.ker_proj_tens_id _ _) (Cut.ker_id_tens_proj _ _)

private def copair {D : AC} {a b c : D.Bundle} (f : a ⟶ᵦ c) (g : b ⟶ᵦ c) :
    a ×ᵦ b ⟶ᵦ c :=
  f ∘ᵦ a.fst b + g ∘ᵦ a.snd b

private theorem range_copair_fiber {D : AC} {a b c : D.Bundle} (f : a ⟶ᵦ c) (g : b ⟶ᵦ c) :
    (copair f g).fiber.range = f.fiber.range ⊔ g.fiber.range :=
  range_copair _ _

theorem cross (S : UIStable u A) (h : BalancedCut u X U) (k : BalancedCut u Y V) :
    BalancedCut u (fun i => X i ⊗ᵦ Y i) (fun i => (U i).cross (V i)) := by
  refine of_maps S (S.prod (S.tens h.ui_sub (k.ui S)) (S.tens (h.ui S) k.ui_sub))
    (S.tens (h.ui S) (k.ui S)) (S.tens h.ui_quot k.ui_quot)
    (fun i => copair (((X i).incl _ (h.good i)).tens (Y i).id)
      ((X i).id.tens ((Y i).incl _ (k.good i))))
    (fun i => ((X i).proj _ (h.good i)).tens ((Y i).proj _ (k.good i)))
    (fun i => ?_) (fun i => Cut.ker_proj_tens_proj _ _)
  simp only [range_copair_fiber, Bundle.Hom.tens_fiber, Hom.range_tens,
    Bundle.id_fiber, Bundle.incl_fiber, Hom.range_id, Cut.range_incl]
  rfl

end BalancedCut

namespace Transport.Link

variable {u} {B : AC} [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}
variable {X Y : ∀ i, (A i).Bundle} {x y : B.Bundle}
variable {U : ∀ i, (X i).Cut} {V : ∀ i, (Y i).Cut} {u₀ : x.Cut} {v : y.Cut}
variable {l : P.Link X x} {m : P.Link Y y}

theorem Recover.balancedCut (h : l.Recover U u₀) : BalancedCut u X U :=
  ⟨h.all, h.ui_sub, h.ui_quot⟩

theorem recover_iff_balancedCut :
    l.Recover U u₀ ↔ BalancedCut u X U ∧ l.fiber.relCut U u₀ :=
  ⟨fun h => ⟨h.balancedCut, h.rel⟩,
    fun ⟨b,r⟩ => l.recover_rel_iff.mpr
      ⟨(l.recover_iff _ b.good).mpr ⟨b.ui_sub, b.ui_quot⟩, r⟩⟩

@[xfer]
theorem Recover.tens (h : l.Recover U u₀) (k : m.Recover V v) :
    (l.tens m).Recover (fun i => U i ⊗ₛ V i) (u₀ ⊗ₛ v) :=
  recover_iff_balancedCut.mpr ⟨h.balancedCut.tens P.stable k.balancedCut, h.rel.tens k.rel⟩

@[xfer]
theorem Recover.cross (h : l.Recover U u₀) (k : m.Recover V v) :
    (l.tens m).Recover (fun i => (U i).cross (V i)) (u₀.cross v) :=
  recover_iff_balancedCut.mpr ⟨h.balancedCut.cross P.stable k.balancedCut, h.rel.cross k.rel⟩

end Transport.Link
end OAI.NumberTheory.BSD.AC
