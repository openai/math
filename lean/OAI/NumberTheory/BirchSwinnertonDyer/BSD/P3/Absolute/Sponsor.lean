module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OrdTw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

/-!
# Sponsor

A priced refined frame together with comparison with the integral studio.
This also gives induced comparisons on all folios.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut ENNReal


section

variable {I T U C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* C] [Abelian C]
variable {τ : TMap T U} {X : Sh I T C} {Y : Sh I U C}
    (e : X ≅ τ.functor ⋙ Y) {x y : Folio T}

namespace Bridge
set_option backward.isDefEq.respectTransparency false

def page (x : Folio T) : x.page X ≅ (x.image τ).page Y :=
  (QSlot.mapIso x.ps e).app _ ≪≫ (QSlot.reindex Y x.ps τ).app _

@[reassoc] lemma drop (x : Folio T) :
    x.drop X ≫ (page e x).hom = e.hom.app x.d ≫ (x.image τ).drop Y := by
  simp only [page,Iso.trans_hom,Iso.app_hom,QSlot.mapIso]
  rw [QSlot.π_map_app_assoc,QSlot.π_reindex_hom_app]
  rfl

private lemma factor (h : Folio.Sends X x y) :
    (x.image τ).drop Y ≫ (page e x).inv ≫ h.fwd ≫ (page e y).hom =
      Y.map (homOfLE (τ.monotone h.le)) ≫ (y.image τ).drop Y := by
  rw [← cancel_epi (e.hom.app x.d), ← drop_assoc, Iso.hom_inv_id_assoc,
    h.fac_assoc,drop,e.hom.naturality_assoc]
  rfl

include e in
lemma lift (h : Folio.Sends X x y) :
    Folio.Sends Y (x.image τ) (y.image τ) :=
  ⟨_, _, factor e h⟩

variable [Finite I]

def read (x : Folio T) : (x.image τ).val Y ≅ x.val X :=
  (sections I C).mapIso (page e x).symm

@[reassoc] lemma lift_read (h : Folio.Sends X x y) :
    (lift e h).res ≫ (read e y).hom = (read e x).hom ≫ h.res := by
  simp only [read,Functor.mapIso_hom,Iso.symm_hom,Folio.Sends.res,
    ← Functor.map_comp]
  rw [(lift e h).fwd_eq _ (factor e h)]
  simp

@[reassoc] lemma read_map (x : Folio T) (f : X ⟶ X) (g : Y ⟶ Y)
    (w : e.hom ≫ Functor.whiskerLeft τ.functor g = f ≫ e.hom) :
    (x.image τ).map g ≫ (read e x).hom = (read e x).hom ≫ x.map f := by
  have t : (x.image τ).pageMap g ≫ (page e x).inv = (page e x).inv ≫ x.pageMap f := by
    rw [← cancel_epi (page e x).hom, Iso.hom_inv_id_assoc, ← cancel_mono (page e x).hom,
      Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [← cancel_epi (x.drop X), drop_assoc,QSlot.π_map_app,QSlot.π_map_app_assoc, drop,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (x.image τ).drop Y) (NatTrans.congr_app w _)
  have s := congrArg (sections I C).map t
  rw [Functor.map_comp,Functor.map_comp] at s
  exact s

end Bridge
end

variable {I : Type} [Fintype I] [LinearOrder I]
variable {R : Realization} [R.World] {p : Nat.Primes}

abbrev embed (p : Nat.Primes) : TMap (Twist I Pole Seam) (T I p) :=
  TMap.ofHom (ordTw (RefinedPole p))

structure Sponsor (R : Realization) [R.World] (p : Nat.Primes)
    (B : AxBlock ℝ I) (M : ModuleCat.{0} ℤ) where
  X : Sh I (T I p) R.sat.RAb
  c : ℝ
  eco : Eco X c
  turn : (M ⟶ M) → (X ⟶ X)
  turn_id : turn (𝟙 M) = 𝟙 X
  turn_add (f g) : turn (f+g) = turn f + turn g
  turn_comp (f g) : turn (f ≫ g) = turn f ≫ turn g
  iso : R.studio M B ≅ (embed p).functor ⋙ X
  comm (f : M ⟶ M) :
    iso.hom ≫ Functor.whiskerLeft (embed p).functor (turn f) = R.studioMap B f ≫ iso.hom

namespace Sponsor
variable {B : AxBlock ℝ I} {M : ModuleCat.{0} ℤ} (S : Sponsor R p B M)
variable {x y : Folio (Twist I Pole Seam)}

def read (x : Folio (Twist I Pole Seam)) :
    (x.image (embed p)).val S.X ≅ x.val (R.studio M B) :=
  Bridge.read S.iso x

lemma lift (h : Folio.Sends (R.studio M B) x y) :
    Folio.Sends S.X (x.image (embed p)) (y.image (embed p)) :=
  Bridge.lift S.iso h

@[reassoc] lemma lift_read (h : Folio.Sends (R.studio M B) x y) :
    (S.lift h).res ≫ (S.read y).hom = (S.read x).hom ≫ h.res :=
  Bridge.lift_read S.iso h

@[reassoc] lemma turn_read (x : Folio (Twist I Pole Seam)) (f : M ⟶ M) :
    (x.image (embed p)).map (S.turn f) ≫ (S.read x).hom =
      (S.read x).hom ≫ x.map (R.studioMap B f) :=
  Bridge.read_map S.iso x _ _ (S.comm f)

end Sponsor
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
