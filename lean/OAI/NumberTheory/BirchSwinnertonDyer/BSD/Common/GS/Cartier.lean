module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bichar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree

/-!
# Cartier duality for finite-free commutative group schemes

Nonfunctorial choices of schemes, functorial maps.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module

namespace BSD.Common.GS

variable {R S : Type} [CommRing R] [CommRing S]
variable {G H : GS R}

namespace Bichar

lemma Perfect.finiteFree [G.Aff] {P : Bichar G H} (h : P.Perfect) : G.FiniteFree := by
  obtain ⟨_,_,b,_⟩ := h
  exact ⟨.of_basis b, .of_basis b⟩

lemma Perfect.finOrder {P : Bichar G H} (h : P.Perfect) : G.finOrder = H.finOrder := by
  obtain ⟨ι,_,b,c,_⟩ := h
  exact (b.equiv c (Equiv.refl ι)).finrank_eq

lemma Represents.perfect [H.FiniteFree] {P : Bichar G H} (h : P.Represents) :
    P.Perfect :=
  h.perfect_of_basis (Module.Free.chooseBasis R H.Func)

lemma perfect_iff_represents [G.Aff] [H.FiniteFree] {P : Bichar G H} :
    P.Perfect ↔ P.Represents :=
  ⟨Perfect.represents, Represents.perfect⟩

end Bichar

section

variable (G : GS R) [G.FiniteFree]

private lemma cartier_exists :
    ∃ (H : GS R) (P : Bichar H G), H.FiniteFree ∧ P.Perfect := by
  obtain ⟨H,P,_,_,h⟩ := Bichar.exists_perfect G (Module.Free.chooseBasis R G.Func)
  exact ⟨H,P,h.finiteFree,h⟩

def cartier : GS R := (cartier_exists G).choose

def evalPair : Bichar G.cartier G :=
  (cartier_exists G).choose_spec.choose

instance : G.cartier.FiniteFree :=
  (cartier_exists G).choose_spec.choose_spec.1

lemma perfect_evalPair : G.evalPair.Perfect :=
  (cartier_exists G).choose_spec.choose_spec.2

@[simp] lemma finOrder_cartier : G.cartier.finOrder = G.finOrder :=
  G.perfect_evalPair.finOrder

lemma represents_evalPair : G.evalPair.Represents :=
  G.perfect_evalPair.represents

@[expose] def charEquiv (a : R →+* S) :
    G.cartier.pt a ≃+ (G.bc a ⟶ (Gm R).bc a) :=
  G.represents_evalPair.equiv a

end

namespace Bichar

variable [H.FiniteFree]

def toCartier (P : Bichar G H) : G ⟶ H.cartier :=
  (H.represents_evalPair.existsUnique_related P (𝟙 H)).exists.choose

lemma related_toCartier (P : Bichar G H) :
    P.Related H.evalPair P.toCartier (𝟙 H) :=
  (H.represents_evalPair.existsUnique_related P (𝟙 H)).exists.choose_spec

lemma app_toCartier (P : Bichar G H) (a : R →+* S) (x y) :
    H.evalPair.app a (P.toCartier.app a x) y = P.app a x y :=
  (P.related_toCartier a x y).symm

lemma isIso_toCartier_iff (P : Bichar G H) :
    IsIso P.toCartier ↔ P.Represents :=
  P.related_toCartier.id_iso_iff H.represents_evalPair

/-- Injectivity on test points together with the order bound implies perfectness.
Perfectness gives character representability on either side via
`Perfect.represents` and `Perfect.flip`. -/
lemma perfect_of_injective [G.FiniteFree] {P : Bichar G H}
    (h : ∀ {S} [CommRing S] (a : R →+* S), Function.Injective (P.char a))
    (hle : H.finOrder ≤ G.finOrder) : P.Perfect := by
  have : Mono P.toCartier := by
    refine (mono_iff_app _).mpr fun a => ?_
    have := h a
    rw [P.related_toCartier.id_char] at this
    exact this.of_comp
  rw [perfect_iff_represents, ← isIso_toCartier_iff]
  exact isIso_of_finOrder_le _ (H.finOrder_cartier.trans_le hle)

end Bichar

variable [G.FiniteFree] [H.FiniteFree] {K : GS R} [K.FiniteFree]

-- Essential surjectivity on objects (up to isomorphism).
def bidualIso (G : GS R) [G.FiniteFree] : G ≅ G.cartier.cartier :=
  have := G.evalPair.flip.isIso_toCartier_iff.mpr G.perfect_evalPair.flip.represents
  asIso G.evalPair.flip.toCartier

lemma eval_bidual (a : R →+* S) (x y) :
    G.cartier.evalPair.app a (G.bidualIso.hom.app a x) y = G.evalPair.app a y x :=
  G.evalPair.flip.app_toCartier a x y

-- Functoriality on morphisms
def cartierMap (f : G ⟶ H) : H.cartier ⟶ G.cartier :=
  (G.represents_evalPair.existsUnique_related H.evalPair f).exists.choose

lemma related_cartierMap (f : G ⟶ H) :
    H.evalPair.Related G.evalPair (cartierMap f) f :=
  (G.represents_evalPair.existsUnique_related H.evalPair f).exists.choose_spec

lemma eval_cartierMap (a : R →+* S) (f : G ⟶ H) (x y) :
    G.evalPair.app a ((cartierMap f).app a x) y = H.evalPair.app a x (f.app a y) :=
  (related_cartierMap f a x y).symm

omit [H.FiniteFree] in
lemma ext_cartier {f g : H ⟶ G.cartier}
    (h : ∀ {S} [CommRing S] (a : R →+* S) (x y),
      G.evalPair.app a (f.app a x) y = G.evalPair.app a (g.app a x) y) :
    f = g := by
  ext S _ a x
  apply (G.represents_evalPair a).injective
  ext T _ i y
  change G.evalPair.app (i.comp a) (G.cartier.map _ _ _) _ =
    G.evalPair.app _ (G.cartier.map _ _ _) _
  rw [← f.naturality, ← g.naturality, h]

@[simp] lemma cartierMap_id : cartierMap (𝟙 G) = 𝟙 _ :=
  ext_cartier fun _ _ _ => eval_cartierMap _ _ _ _

lemma cartierMap_comp (f : G ⟶ H) (g : H ⟶ K) :
    cartierMap (f ≫ g) = cartierMap g ≫ cartierMap f := by
  apply ext_cartier
  intro S _ a x y
  simp only [comp_app, eval_cartierMap]

@[simp] lemma cartierMap_zero : cartierMap (0 : G ⟶ H) = 0 := by
  apply ext_cartier
  intro S _ a x y
  simp [eval_cartierMap]

lemma bidualIso_naturality (f : G ⟶ H) :
    G.bidualIso.hom ≫ cartierMap (cartierMap f) = f ≫ H.bidualIso.hom := by
  apply ext_cartier
  intro S _ a x y
  simp [eval_cartierMap, eval_bidual]

lemma cartier_pullFun_injective_of_mono (f : G ⟶ H) [Mono f] :
    Function.Injective (cartierMap f).pullFun := by
  obtain ⟨e,e',h⟩ := (related_cartierMap f).flip.transpose
    G.perfect_evalPair.flip H.perfect_evalPair.flip
  have h : (cartierMap f).pullFun ∘ e = e' ∘ f.pullFun.toLinearMap.dualMap :=
    funext h
  rw [← Function.Injective.of_comp_iff' _ e.bijective, h]
  exact e'.injective.comp (LinearMap.dualMap_injective_of_surjective
    (pullFun_surjective_of_mono f))

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
