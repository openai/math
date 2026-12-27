module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Compatibility
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cancel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

/-!
# Criterion to install a unary shift

If an ordinary shift respects the new wide decreases then it acts on
high sections and hence extends by recovery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P3.Track
open P2 SharedCat

attribute [local instance 2000] Preorder.smallCategory
open scoped Cut

variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {T U : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {X : Sh I T C} {Y : Sh J U D}
  {F : C ⥤ D} {τ : TMap T U} (S : Txn F τ X Y) {d : T} {e : U}

def float {y : U} {x : T} (l : y ≤ τ x) :
    (Γ Y).obj y ⟶ F.obj ((Γ X).obj x) :=
  (Γ Y).map (homOfLE l) ≫ (S.app x).inv

theorem float_mono (r : Rigid Y) {y x} (l : y ≤ τ x) : Mono (float S l) := by
  have := r (homOfLE l)
  unfold float
  infer_instance

@[reassoc]
theorem float_pre {y z x} (h : y ≤ z) (l : z ≤ τ x) :
    (Γ Y).map (homOfLE h) ≫ float S l = float S (h.trans l) := by
  rw [float,float, ← Functor.map_comp_assoc]
  rfl

theorem float_post {y x x'} (l : y ≤ τ x) (h : x ≤ x') :
    float S l ≫ F.map ((Γ X).map (homOfLE h)) = float S (l.trans (τ.monotone h)) := by
  rw [float, float, Category.assoc, ← S.inv_naturality, ← Functor.map_comp_assoc]
  rfl

theorem float_self (x) : float S (le_refl (τ x)) = (S.app x).inv := by simp [float]

theorem float_iso {y x} (q : y = τ x) : IsIso (float S q.le) := by
  subst y
  rw [float_self]
  infer_instance

variable (f : Sat X X d) (q : τ.lin d = e)

omit [IsOrderedAddMonoid T] in
theorem tie {y x} (q : τ.lin d = e) (l : y ≤ τ x) :
    y+e ≤ τ (x+d) := by rw [τ.add,q]; gcongr

def Interface {y} (a : (Γ Y).obj y ⟶ (Γ Y).obj (y+e)) : Prop :=
  ∀ {x} (l : y ≤ τ x),
    a ≫ float S (tie q l) =
      float S l ≫ F.map (f.Γ.app x (x+d) le_rfl)

def CanFit (y) := ∃ a, Interface S f q (y := y) a

namespace CanFit
variable {S f q} {y : U}

/-- Check interface equation at any one ordinary twist above `y`. -/
theorem at_one [IsDirectedOrder T] (r : Rigid Y)
    {x} (l : y ≤ τ x)
    (h : ∃ a,
      a ≫ float S (tie q l) = float S l ≫ F.map (f.Γ.app x (x+d) le_rfl)) :
    CanFit S f q y := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,?_⟩
  let goal (x) (l : y ≤ τ x) :=
    a ≫ float S (tie q l) = float S l ≫ F.map (f.Γ.app x (x+d) le_rfl)
  have iff {x x'} (l : y ≤ τ x) (i : x ≤ x') :
      goal x l ↔ goal x' (l.trans (τ.monotone i)) := by
    have j := add_le_add_left i d
    have : Mono (F.map ((Γ X).map (homOfLE j))) := by
      have := r (homOfLE (τ.monotone j))
      apply mono_of_mono_fac (S.naturality j)
    unfold goal
    rw [← cancel_mono (F.map ((Γ X).map (homOfLE j))),
      Category.assoc, float_post, Category.assoc, ← Functor.map_comp, Sat.post,
      ← f.Γ.pre (homOfLE i) le_rfl, Functor.map_comp, ← Category.assoc (float S l),float_post]
  intro x' l'
  obtain ⟨_,i,j⟩ := directed_of (· ≤ ·) x x'
  exact (iff l' j).mpr ((iff l i).mp h)

theorem at_image [IsDirectedOrder T] (r : Rigid Y) (x) :
    CanFit S f q (τ x) := by
  refine at_one r (le_refl (τ x)) ?_
  let z := float S (tie q (le_refl (τ x)))
  have : IsIso z := float_iso S (by rw [τ.add,q])
  exact ⟨_ ≫ inv z, by rw [Category.assoc, IsIso.inv_hom_id,Category.comp_id]⟩

theorem lift [IsDirectedOrder T]
    {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
    [HasFilteredColimitsOfSize.{0,0} D] [AB5OfSize.{0,0} D]
    [HasColimitsOfShape (Cut A) D]
    {r : RayData J A U}
    (sheaf : r.IsSheaf Y) (rigid : Rigid Y) (high : ∀ y, ∃ x, y ≤ τ x)
    (often : ∀ᶠ y in r.high, CanFit S f q y) :
    ∃ g : Sat Y Y e, S.Rel S f g := by
  have hex := sheaf.sat_lift_high (d := e) sheaf often (fun _ h => h.choose)
  obtain ⟨g,hg⟩ := hex (by
    intro x y hx hy i
    obtain ⟨z,l⟩ := high y
    have := float_mono S rigid (tie q l)
    apply (cancel_mono (float S (tie q l))).mp
    rw [Category.assoc,Category.assoc,hy.choose_spec l,float_pre_assoc,
      float_pre,hx.choose_spec (i.trans l)])
  refine ⟨g,.mk' (Txn.fee_iff.mpr q.ge) (fun x => ?_)⟩
  have k : CanFit S f q (τ x) := at_image rigid x
  have t := k.choose_spec (le_refl (τ x))
  rw [← hg, float_self,float, ← Category.assoc,Sat.post] at t
  rw [← cancel_mono (S.app (x+d)).inv,Category.assoc,Category.assoc,t,
    Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]

end CanFit
end BSD.P3.Track

namespace BSD.P3.Refinement
open P2 SharedCat Track
attribute [local instance 2000] Preorder.smallCategory

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
    (M : Refinement R z c p) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I]
    (B : AxBlock (Axis z) I)
    {i : I} {d : Pole}
    (f : Sat ((R.framem (c.val ^ n)).mat B.ord)
      ((R.framem (c.val ^ n)).mat B.ord) (.unary i d))

local notation "S" => (M.agreeTxn n B)
local notation "e" => (Twist.unary («S» := Seam) i (ordinary (RefinedPole p) d))

/-- Check respect for the new decreases at wide twists. -/
def WideTest : Prop :=
  ∀ (D : Fine p I), D.Wide → (D+e).Wide →
    CanFit S f (ordTw_unary ..) D

theorem install (h : M.WideTest n B f) :
    ∃ g : Sat ((M.fplus n).mat B) ((M.fplus n).mat B) e, (S).Rel S f g := by
  apply CanFit.lift (q := ordTw_unary ..) ((M.fplus n).isSheaf B)
    (M.controls n B).rigid (M.controls n B).high
  have w := (atlas (RefinedPole p)).wide_high (I := I) («S» := Seam)
  have w' := (((atlas (RefinedPole p)).rays I Seam).high_shift e).eventually w
  filter_upwards [w,w'] with D d d' using h D d d'

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
