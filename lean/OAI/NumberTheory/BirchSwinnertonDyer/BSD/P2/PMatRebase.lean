module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.HighProof.HighProof

/-!
# Changing the coefficients of comparisons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}


variable {C' D' E' : Type*} [Category* C'] [Category* D'] [Category* E']
variable [Abelian C'] [Abelian D'] [Abelian E']
variable {X' : Sh I T C'} {Y' : Sh J U D'} {Z' : Sh K V E'}
variable {i : C ⥤ C'} {j : D ⥤ D'} {k : E ⥤ E'}

namespace Txn

variable {F : C ⥤ D} {G : C' ⥤ D'} {τ : TMap T U}
variable (S : Txn F τ X Y)
variable (p : Txn i (TMap.id T) X X') (q : Txn j (TMap.id U) Y Y')
variable (sq : i ⋙ G ≅ F ⋙ j)


def rebaseApp (x : T) :
    G.obj ((Γ X').obj x) ≅ (Γ Y').obj (τ x) :=
  G.mapIso (p.app x).symm ≪≫ sq.app _ ≪≫ j.mapIso (S.app x) ≪≫ q.app (τ x)

set_option backward.isDefEq.respectTransparency false in
theorem rebaseApp_naturality {x x' : T} (f : x ≤ x') :
    G.map ((Γ X').map (homOfLE f)) ≫ (S.rebaseApp p q sq x').hom =
      (S.rebaseApp p q sq x).hom ≫ (Γ Y').map (homOfLE (τ.monotone f)) := by
  simp only [rebaseApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    Category.assoc]
  rw [← G.map_comp_assoc, p.inv_naturality f, G.map_comp_assoc,
    ← Functor.comp_map, sq.hom.naturality_assoc, Functor.comp_map,
    ← j.map_comp_assoc, S.naturality, j.map_comp_assoc, q.naturality]

/-- Concentration transfer property needed in order to rebase. -/
def Transfers (τ : TMap T U) (X : Sh I T C) (Y : Sh J U D) : Prop :=
  ∀ ⦃x⦄, Concentrated X x → Concentrated Y (τ x)

def rebase (h : Transfers τ X' Y') : Txn G τ X' Y' where
  app := S.rebaseApp p q sq
  naturality := S.rebaseApp_naturality p q sq
  conc hx := h hx

theorem transfers [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (e : Γ X ⋙ F ≅ τ.functor ⋙ Γ Y)
    (rays : τ.Rays r s)
    (hX : r.IsWeak X) (hY : s.IsWeak Y)
    (cx : r.ConcentratedHigh (RΓ X))
    (cy : ∀ᶠ x in r.high, Concentrated Y (τ x)) :
    Transfers τ X Y := by
  exact HighProof.transfer e rays hX hY cx cy

include S p q sq in
theorem transfers_rebase [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (rays : τ.Rays r s)
    (hX : r.IsWeak X') (hY : s.IsWeak Y')
    (cx : r.ConcentratedHigh (RΓ X)) :
    Transfers τ X' Y' :=
  transfers
    (NatIso.ofComponents (S.rebaseApp p q sq) fun f => S.rebaseApp_naturality p q sq f.le)
    rays hX hY (Eventually.mono cx fun _ => p.conc)
    (Eventually.mono cx fun _ h => q.conc (S.conc h))


set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem rebase_app (h : Transfers τ X' Y') (x : T) :
    G.map (p.app x).hom ≫ ((S.rebase p q sq h).app x).hom =
      sq.hom.app _ ≫ j.map (S.app x).hom ≫ (q.app (τ x)).hom := by
  simp [rebase, rebaseApp, ← G.map_comp_assoc]

section
variable {S p q sq}

set_option backward.isDefEq.respectTransparency false in
theorem Rel.rebase {X₁ : Sh I T C} {Y₁ : Sh J U D}
    {X₁' : Sh I T C'} {Y₁' : Sh J U D'}
    {p₁ : Txn i (TMap.id T) X₁ X₁'} {q₁ : Txn j (TMap.id U) Y₁ Y₁'}
    {τ₁ : TMap T U} {S₁ : Txn F τ₁ X₁ Y₁}
    {h : Transfers τ X' Y'} {h₁ : Transfers τ₁ X₁' Y₁'}
    {d : T} {e : U} {f : Sat X X₁ d} {g : Sat Y Y₁ e}
    {f' : Sat X' X₁' d} {g' : Sat Y' Y₁' e}
    (a : S.Rel S₁ f g) (b : p.Rel p₁ f f') (c : q.Rel q₁ g g') :
    (S.rebase p q sq h).Rel (S₁.rebase p₁ q₁ sq h₁) f' g' := by
  refine ⟨a.fee, fun x y xy => ?_⟩
  erw [← cancel_epi (G.map (p.app x).hom), rebase_app_assoc,
    ← G.map_comp_assoc, ← b.comm x y xy, G.map_comp_assoc, rebase_app,
    ← Functor.comp_map, sq.hom.naturality_assoc, Functor.comp_map,
    ← j.map_comp_assoc, a.comm, j.map_comp_assoc, c.comm]
  rfl
end

variable [HasVectors C] [HasVectors D] [HasVectors C'] [HasVectors D']
variable [Vec.Push F] [Vec.Push G] [Vec.Push i] [Vec.Push j]

set_option backward.isDefEq.respectTransparency false in
theorem rebase_pt (h : Transfers τ X' Y')
    (unit : (Vec.push G (Vec.push i Vec.one)).ap (sq.hom.app _) =
      Vec.push j (Vec.push F Vec.one)) (x : Pt X) :
    (S.rebase p q sq h).pt (p.pt x) = q.pt (S.pt x) := by
  cases x with | mk d v =>
  have unit' : (Vec.push G (Vec.push i v)).ap (sq.hom.app _) =
      Vec.push j (Vec.push F v) := by
    rw [show v = Vec.one.ap v.hom by simp [Vec.ap_one]]
    erw [← Vec.push_ap i, ← Vec.push_ap G, ← Vec.ap_comp, ← Functor.comp_map,
      sq.hom.naturality, Functor.comp_map, Vec.ap_comp, unit, Vec.push_ap, Vec.push_ap]
  apply Pt.mk_eq_mk.mpr
  change (Vec.push G ((Vec.push i v).ap (p.app d).hom)).ap
      (((S.rebase p q sq h).app d).hom) =
    (Vec.push j ((Vec.push F v).ap (S.app d).hom)).ap (q.app _).hom
  erw [← Vec.push_ap G, ← Vec.ap_comp, rebase_app, Vec.ap_comp, unit', Vec.ap_comp, Vec.push_ap]

end Txn

namespace Stack

variable {μ : BiAdd C D E} {ν : BiAdd C' D' E'} {τ : TMap₂ T U V}
variable (S : Stack μ τ X Y Z)
variable (p : Txn i (TMap.id T) X X') (q : Txn j (TMap.id U) Y Y') (w : Txn k (TMap.id V) Z Z')
variable (sq : μ.Compare ν i j k)

def rebaseApp (x : T) (y : U) :
    ν.obj ((Γ X').obj x) ((Γ Y').obj y) ≅ (Γ Z').obj (τ x y) :=
  ν.iso (p.app x).symm (q.app y).symm ≪≫ sq.app _ _ ≪≫ k.mapIso (S.app x y) ≪≫ w.app (τ x y)

set_option backward.isDefEq.respectTransparency false in
theorem rebaseApp_naturality {x x' : T} {y y' : U} (f : x ≤ x') (g : y ≤ y') :
    ν.map ((Γ X').map (homOfLE f)) ((Γ Y').map (homOfLE g)) ≫
      (S.rebaseApp p q w sq x' y').hom =
    (S.rebaseApp p q w sq x y).hom ≫ (Γ Z').map (homOfLE (τ.monotone f g)) := by
  simp only [rebaseApp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    BiAdd.iso_hom, Category.assoc]
  erw [ν.comp_map_assoc, p.inv_naturality f, q.inv_naturality g, ← ν.comp_map_assoc,
    sq.naturality_assoc, ← k.map_comp_assoc, S.naturality, k.map_comp_assoc, w.naturality]

def Transfers (τ : TMap₂ T U V)
    (X : Sh I T C) (Y : Sh J U D) (Z : Sh K V E) : Prop :=
  ∀ ⦃x y⦄, Concentrated X x → Concentrated Y y → Concentrated Z (τ x y)

def rebase (h : Transfers τ X' Y' Z') : Stack ν τ X' Y' Z' where
  app := S.rebaseApp p q w sq
  naturality := S.rebaseApp_naturality p q w sq
  conc hx hy := h hx hy

include S p q w sq in
theorem transfers_rebase
    (rl : ∀ x, (τ.left x).Rays s t)
    (rr : ∀ y, (τ.right y).Rays r t)
    (hX : r.IsWeak X') (hY : s.IsWeak Y') (hZ : t.IsWeak Z')
    (cx : r.ConcentratedHigh (RΓ X)) (cy : s.ConcentratedHigh (RΓ Y))
    (ex₁ : ∀ᶠ x in r.high,
      let G := ν.left ((Γ X').obj x)
      PreservesFiniteLimits G ∧ PreservesFiniteColimits G)
    (ex₂ : ∀ b, PreservesFiniteLimits (ν.right b) ∧ PreservesFiniteColimits (ν.right b)) :
    Transfers τ X' Y' Z' := by
  intro x y hx hy
  let e₁ : Γ X' ⋙ ν.right ((Γ Y').obj y) ≅ (τ.right y).functor ⋙ Γ Z' :=
    NatIso.ofComponents (fun x => S.rebaseApp p q w sq x y) fun f => by
      simpa using! S.rebaseApp_naturality p q w sq f.le (le_refl y)
  obtain ⟨_,_⟩ := ex₂ ((Γ Y').obj y)
  refine Txn.transfers e₁ (rr y) hX hZ (Eventually.mono cx fun _ => p.conc) ?_ hx
  filter_upwards [ex₁, cx] with x ex hx
  obtain ⟨_,_⟩ := ex
  let e₂ : Γ Y' ⋙ ν.left ((Γ X').obj x) ≅ (τ.left x).functor ⋙ Γ Z' :=
    NatIso.ofComponents (fun y => S.rebaseApp p q w sq x y) fun g => by
      simpa using! S.rebaseApp_naturality p q w sq (le_refl x) g.le
  exact Txn.transfers e₂ (rl x) hY hZ (Eventually.mono cy fun _ => q.conc)
    (Eventually.mono cy fun _ hy => w.conc (S.conc hx hy)) hy

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem rebase_app (h : Transfers τ X' Y' Z') (x : T) (y : U) :
    ν.map (p.app x).hom (q.app y).hom ≫ ((S.rebase p q w sq h).app x y).hom =
      (sq.app _ _).hom ≫ k.map (S.app x y).hom ≫ (w.app (τ x y)).hom := by
  simp [rebase, rebaseApp, ν.comp_map_assoc]

variable [HasVectors C] [HasVectors D] [HasVectors E]
variable [HasVectors C'] [HasVectors D'] [HasVectors E']
variable [Vec.Prod μ] [Vec.Prod ν] [Vec.Push i] [Vec.Push j] [Vec.Push k]

set_option backward.isDefEq.respectTransparency false in
theorem rebase_pt (h : Transfers τ X' Y' Z')
    (unit : (Vec.prod ν (Vec.push i Vec.one) (Vec.push j Vec.one)).ap (sq.app _ _).hom =
      Vec.push k (Vec.prod μ Vec.one Vec.one)) (x : Pt X) (y : Pt Y) :
    (S.rebase p q w sq h).pt (p.pt x) (q.pt y) = w.pt (S.pt x y) := by
  cases x with | mk d u =>
  cases y with | mk e v =>
  have unit' : (Vec.prod ν (Vec.push i u) (Vec.push j v)).ap (sq.app _ _).hom =
      Vec.push k (Vec.prod μ u v) := by
    rw [show u = Vec.one.ap u.hom by simp [Vec.ap_one],
        show v = Vec.one.ap v.hom by simp [Vec.ap_one]]
    erw [← Vec.push_ap i, ← Vec.push_ap j, ← Vec.prod_ap, ← Vec.ap_comp, sq.naturality,
      Vec.ap_comp, unit, Vec.push_ap, Vec.prod_ap]
  apply Pt.mk_eq_mk.mpr
  change (Vec.prod ν ((Vec.push i u).ap (p.app d).hom) ((Vec.push j v).ap (q.app e).hom)).ap
      (((S.rebase p q w sq h).app d e).hom) =
    (Vec.push k ((Vec.prod μ u v).ap (S.app d e).hom)).ap (w.app _).hom
  erw [← Vec.prod_ap, ← Vec.ap_comp, rebase_app, Vec.ap_comp, unit', Vec.ap_comp, Vec.push_ap]

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
