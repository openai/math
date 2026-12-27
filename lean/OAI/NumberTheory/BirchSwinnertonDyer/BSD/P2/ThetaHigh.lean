module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh

/-!
# Edge action by high sections

Natural actions on sufficiently high sections of a PMat extend uniquely.
To test commutation with a Sat map, suffice also sufficiently high sections.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter

universe v
variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {W : Type} [AddCommGroup W] [PartialOrder W]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {R : RayData I W T}

variable {P : Type*} [Category.{v} P] [Preadditive P]
variable {X Y : Sh I T (Obj P)} {d : T}
variable {B : Bimod.{v} P}

namespace Theta
open scoped SharedCat.Cut

lemma respects_high (hx : IsPMat R X) (hy : IsPMat R Y)
    {θ : Theta B X} {φ : Theta B Y} {f : Sat X Y d}
    (h : ∀ᶠ t in R.high, ∃ (x y : P) (r : RepAt X t x) (s : RepAt Y (t+d) y),
      B.Equivar (r.send s (f.Γ.app t _ le_rfl)) (θ.act r) (φ.act s)) :
    θ.Respects φ f := by
  apply Sat.ext_Γ_high (hx.change B.inc).toIsSheaf (hy.change B.inc).toIsSheaf
  filter_upwards [h] with _ ⟨_,_,r,s,e⟩ using (equivar_sat_iff ..).mp e

lemma natural_high (hx : IsPMat R X) (hy : IsPMat R Y)
    {θ : Theta B X} {φ : Theta B Y} {f : X ⟶ Y}
    (h : ∀ᶠ t in R.high, ∃ (x y : P) (r : RepAt X t x) (s : RepAt Y t y),
      B.Equivar (r.send s ((Γmap f).app t)) (θ.act r) (φ.act s)) :
    θ.Natural φ f := by
  apply (hx.change B.inc).toIsSheaf.ext_high (hy.change B.inc).toIsSheaf
  filter_upwards [h] with _ ⟨_,_,r,s,e⟩ using (equivar_nat_iff ..).mp e

lemma ext_high (hx : IsPMat R X) {θ φ : Theta B X}
    (h : ∀ᶠ t in R.high, ∃ (x : P) (r : RepAt X t x), θ.act r = φ.act r) : θ = φ := by
  apply Theta.ext
  apply (hx.change B.inc).toIsSheaf.ext_high (hx.change B.inc).toIsSheaf
  filter_upwards [h] with t ⟨_,r,e⟩
  rw [← (r.viaPush B.inc).send_inj (r.viaPush B.inc), send, send, e]

lemma comp_zero (hx : IsPMat R X) (θ φ : Theta B X) :
    θ.hom ≫ φ.hom = 0 := by
  apply (hx.change B.inc).toIsSheaf.zero_of_high (hx.change B.inc).toIsSheaf
  filter_upwards [hx.repr_high] with t ht
  obtain ⟨x,⟨r⟩⟩ := RepBy.exists_repBy ht
  rw [← (r.viaPush B.inc).send_inj (r.viaPush B.inc)]
  simp [RepBy.send_comp (s := r.viaPush B.inc), send]

end Theta

lemma nat_lift_high (hx : IsPMat R X) (hy : IsPMat R Y)
    {p : T → Prop} (hp : ∀ᶠ t in R.high, p t)
    (a : ∀ t, p t → ((Γ X).obj t ⟶ (Γ Y).obj t))
    (nat : ∀ {t u} (ht : p t) (hu : p u) (h : t ≤ u),
      (Γ X).map (homOfLE h) ≫ a u hu = a t ht ≫ (Γ Y).map (homOfLE h)) :
    ∃ f : X ⟶ Y, ∀ t (h : p t), (Γmap f).app t = a t h := by
  obtain ⟨f,hf⟩ := hx.toIsSheaf.sat_lift_high hy.toIsSheaf (d := 0) hp
    (fun t h => a t h ≫ (Γ Y).map (homOfLE (add_zero t).ge)) (by
      intro t u ht hu h
      rw [← Category.assoc, nat ht, Category.assoc, Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl)
  refine ⟨f.nat, fun t h => ?_⟩
  change f.Γ.app t t (add_zero t).le = _
  rw [← Sat.post (z := t) (y := t+0) _ le_rfl (homOfLE (add_zero t).le), hf t h,
    Category.assoc, ← Functor.map_comp]
  simp

namespace Theta
open scoped SharedCat.Cut

lemma mk_high (hx : IsPMat R X)
    (f : (Sh.push (Obj.change B.inc)).obj X ⟶ (Sh.push (Obj.change B.inc)).obj X)
    (h : ∀ᶠ t in R.high, ∃ (x : P) (r : RepAt X t x) (a : B.Hom x x),
      (r.viaPush B.inc).send (r.viaPush B.inc) ((Γmap f).app t) = B.edge a) :
    ∃ θ : Theta B X, θ.hom = f := by
  refine ⟨⟨f,?_⟩,rfl⟩
  have hs := ((hx.change B.inc).change B.proj).toIsSheaf
  apply hs.zero_of_high hs
  filter_upwards [h] with t ⟨_,r,a,e⟩
  rw [← ((r.viaPush B.inc).viaPush B.proj).send_inj ((r.viaPush B.inc).viaPush B.proj),
    RepBy.viaPush_nat, e, RepBy.send_zero]
  rfl

/-- Construct an action from natural actions at a high family of twists. -/
lemma extend (hx : IsPMat R X) {p : T → Prop} (hp : ∀ᶠ t in R.high, p t)
    {x : ∀ t, p t → P}
    (r : ∀ t (ht : p t), RepAt X t (x t ht))
    (a : ∀ t (ht : p t), B.Hom (x t ht) (x t ht))
    (nat : ∀ {t u} (ht : p t) (hu : p u) (h : t ≤ u),
      B.Equivar ((r t ht).send (r u hu) ((Γ _).map (homOfLE h))) (a t ht) (a u hu)) :
    ∃ θ : Theta B X, ∀ t ht, θ.act (r t ht) = a t ht := by
  obtain ⟨f,hf⟩ := nat_lift_high (hx.change B.inc) (hx.change B.inc) hp
    (fun t ht => ((r t ht).viaPush B.inc).back ((r t ht).viaPush B.inc) (B.edge (a t ht)))
    (by
      intro t u ht hu h
      rw [← ((r t ht).viaPush B.inc).send_inj ((r u hu).viaPush B.inc),
        RepBy.send_comp (s := (r u hu).viaPush B.inc),
        RepBy.send_comp (s := (r t ht).viaPush B.inc),
        RepBy.viaPush_le, RepBy.send_back, RepBy.send_back]
      exact ((B.square_iff ..).mp (nat ht hu h)).symm)
  obtain ⟨θ,rfl⟩ := mk_high hx f (hp.mono fun t ht =>
    ⟨_,r t ht,a t ht, by rw [hf t ht, RepBy.send_back]⟩)
  refine ⟨θ, fun t ht => B.edge_injective ?_⟩
  rw [← send, hf t ht, RepBy.send_back]

end Theta
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
