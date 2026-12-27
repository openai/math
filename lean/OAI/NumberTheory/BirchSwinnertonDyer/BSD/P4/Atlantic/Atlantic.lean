module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticDescent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
open Filter
namespace BSD.P4.Atlantic

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}


open Wide Laurent

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P} {s : Finset V} {a b c : Pole V}


namespace Hom
variable [T.AllObj] [T.AllMap]
    {f : A ⟶ B}

@[reassoc] lemma actΓ_exp (hs : o ∈ s) (hf : f.AllowsOff s a b) (v : V) :
    f.actΓ s a b hs ≫ B.exp s b hs v = A.exp s a hs v ≫ f.localMap v := by
  exact descended_exp hs hf v

variable (hs : o ∈ s) (hf : f.AllowsOff s a b)
include hf

@[reassoc] lemma actΓ_incl :
    f.actΓ s a b hs ≫ B.incl s b hs = A.incl s a hs ≫ f.locals s :=
  RCat.σπ_ext fun v => by
    rw [Category.assoc,Category.assoc, incl_σπ, locals_σπ, incl_σπ_assoc,actΓ_exp hs hf]

@[reassoc] lemma incl_locals_proj :
    A.incl s a hs ≫ f.locals s ≫ B.proj s b hs = 0 := by
  rw [← actΓ_incl_assoc hs hf]; simp

lemma preserves : Preserves f.localMap s a b hs :=
  incl_locals_proj hs hf

@[reassoc] lemma proj_actY :
    A.proj s a hs ≫ f.actY s a b hs = f.locals s ≫ B.proj s b hs :=
  proj_actY_of hs (preserves hs hf)

@[reassoc] lemma actΓ_read {v : V} (hv : v ∉ s) {p : v ≠ o}
    {k k' l l' : ℝ} (hk : k ≤ -a v) (hk' : k' ≤ -b v)
    (u : (f.finiteMap v p).Allows k k') (w : (f.finiteMap v p).Allows l l') :
    f.actΓ s a b hs ≫ B.read s b hs hv l' hk' =
      A.read s a hs hv l hk ≫ (RCat.core T .L).map ((f.finiteMap v p).app u w) :=
  read_of_exp hs hs hv hv p (actΓ_exp hs hf v) hk hk' u w

variable (c)

@[reassoc] lemma actΓ_comp (g : B ⟶ D) :
    f.actΓ s a b hs ≫ g.actΓ s b c hs = (f ≫ g).actΓ s a c hs := by
  nth_rw 2 [actΓ]
  rw [actΓ_incl_assoc hs hf,locals_comp_assoc]; rfl

@[reassoc] lemma actY_comp (g : D ⟶ A) :
    g.actY s c a hs ≫ f.actY s a b hs = (g ≫ f).actY s c b hs := by
  rw [actY,Category.assoc,Category.assoc,proj_actY hs hf,locals_comp_assoc]; rfl

end Hom

variable [T.AllObj] [T.AllMap]
    (hs : o ∈ s) (e : A ≅ B)
    (h₁ : e.hom.AllowsOff s a b) (h₂ : e.inv.AllowsOff s b a)

abbrev isoΓ : A.Γ s a hs ≅ B.Γ s b hs where
  hom := e.hom.actΓ s a b hs
  inv := e.inv.actΓ s b a hs
  hom_inv_id := by rw [Hom.actΓ_comp _ hs h₁, e.hom_inv_id, Hom.actΓ_id]
  inv_hom_id := by rw [Hom.actΓ_comp _ hs h₂, e.inv_hom_id, Hom.actΓ_id]

abbrev isoY : A.Y s a hs ≅ B.Y s b hs where
  hom := e.hom.actY s a b hs
  inv := e.inv.actY s b a hs
  hom_inv_id := by rw [Hom.actY_comp _ hs h₂, e.hom_inv_id, Hom.actY_id]
  inv_hom_id := by rw [Hom.actY_comp _ hs h₁, e.inv_hom_id, Hom.actY_id]

end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
