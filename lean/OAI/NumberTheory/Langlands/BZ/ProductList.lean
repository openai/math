module

public import OAI.NumberTheory.Langlands.BZ.LowerAssociation
public import OAI.NumberTheory.Langlands.BZ.Heterogeneous
import OAI.NumberTheory.Langlands.ProductMap
import OAI.NumberTheory.Langlands.ProductAdjunction
import OAI.NumberTheory.Langlands.BZ.ProductTwist
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.SmRep.Conjugate
import OAI.NumberTheory.Langlands.SmRep.TwistBasic

/-!
# Associativity and lists of products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {a b c d e n n' a' b' : ℕ}

section

variable {π : SmRep (MGL a K)} {π' : SmRep (MGL a' K)}
variable {τ : SmRep (MGL b K)} {τ' : SmRep (MGL b' K)}

lemma HIso.prodAt (h : a + b = n) (h' : a' + b' = n')
    (hp : HIso π π') (ht : HIso τ τ') :
    HIso (prodAt h π τ) (prodAt h' π' τ') := by
  have ha := hp.rank
  have hb := ht.rank
  subst n n' a' b'
  exact .of_isIso (hp.same.prodAt rfl ht.same)

lemma HIso.prod (hp : HIso π π') (ht : HIso τ τ') :
    HIso (prod π τ) (prod π' τ') :=
  hp.prodAt rfl rfl ht

lemma HEmbeds.prodAt (h : a + b = n) (h' : a' + b' = n')
    (hp : HEmbeds π π') (ht : HEmbeds τ τ') :
    HEmbeds (prodAt h π τ) (prodAt h' π' τ') := by
  have ha := hp.rank
  have hb := ht.rank
  subst n n' a' b'
  obtain ⟨f, hf⟩ := hp.same
  obtain ⟨k, hk⟩ := ht.same
  exact .mk _ (prodMap_injective rfl hf hk)

lemma HEmbeds.prod (hp : HEmbeds π π') (ht : HEmbeds τ τ') :
    HEmbeds (prod π τ) (prod π' τ') :=
  hp.prodAt rfl rfl ht

end

lemma prod_prodAt (h : a + b = n) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) :
    HIso (prod π τ) (prodAt h π τ) :=
  (HIso.refl π).prodAt _ _ (.refl τ)

local notation "𝟭₀" => SmRep.trivial (MGL 0 K) ℂ

lemma prod_unit_left (π : SmRep (MGL a K)) : HIso (prod 𝟭₀ π) π :=
  (prod_prodAt (Nat.zero_add a) _ _).trans (.of_isIso (prodAt_unit_left π))

lemma prod_unit_right (π : SmRep (MGL a K)) : HIso (prod π 𝟭₀) π :=
  .of_isIso (prodAt_unit_right π)

lemma prod_one_left (π : SmRep (MGL a K)) : HIso (prod (1 : Irr K).rep π) π :=
  ((HIso.of_isIso Irr.rep_one).prod (.refl π)).trans (prod_unit_left π)

lemma prod_one_right (π : SmRep (MGL a K)) : HIso (prod π (1 : Irr K).rep) π :=
  ((HIso.refl π).prod (.of_isIso Irr.rep_one)).trans (prod_unit_right π)

lemma nontrivial_induce (l : List (Irr K)) : Nontrivial (induce l) := by
  induction l with
  | nil => exact inferInstanceAs (Nontrivial ℂ)
  | cons x l ih => exact (nontrivial_prodAt rfl x.rep (induce l)).mpr ⟨inferInstance, ih⟩

lemma induce_singleton (x : Irr K) : HIso (induce [x]) x.rep :=
  prod_unit_right x.rep

lemma induce_pair (x y : Irr K) : HIso (induce [x, y]) (prod x.rep y.rep) :=
  (HIso.refl x.rep).prod (induce_singleton y)

section Assoc

variable [LowerAssociation K]

lemma prodAt_assoc
    (hab : a + b = d) (hdc : d + c = n) (hbc : b + c = e) (hae : a + e = n)
    (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) (σ : SmRep (MGL c K)) :
    (prodAt hdc (prodAt hab π τ) σ).IsIso (prodAt hae π (prodAt hbc τ σ)) :=
  ⟨(lowerAssoc ((Nat.add_comm ..).trans hbc) ((Nat.add_comm ..).trans hae)
    ((Nat.add_comm ..).trans hab) ((Nat.add_comm ..).trans hdc) σ τ π).symm⟩

lemma prod_assoc (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) (σ : SmRep (MGL c K)) :
    HIso (prod (prod π τ) σ) (prod π (prod τ σ)) :=
  (prod_prodAt (Nat.add_assoc ..) _ _).trans (.of_isIso (prodAt_assoc _ _ _ _ π τ σ))

lemma induce_append (l l' : List (Irr K)) :
    HIso (induce (l ++ l')) (prod (induce l) (induce l')) := by
  induction l with
  | nil => exact (prod_unit_left (induce l')).symm
  | cons x l ih =>
    exact ((HIso.refl x.rep).prod ih).trans (prod_assoc ..).symm

lemma induce_snoc (l : List (Irr K)) (x : Irr K) :
    HIso (induce (l ++ [x])) (prod (induce l) x.rep) :=
  (induce_append ..).trans ((HIso.refl _).prod (induce_singleton x))

end Assoc

section Twists

omit [LocalFld K] [IsUltrametricDist K] in
lemma iso_unit {π : SmRep (MGL 0 K)} (hp : π.Irred) : HIso π 𝟭₀ :=
  (HIso.iff_of_irred hp (SmRep.irred_trivial _)).mpr
    ((Irr.eq_one_of_rank_zero rfl).trans (Irr.eq_one_of_rank_zero rfl).symm)

lemma twist_induce (l : List (Irr K)) (χ : LocalChar K) :
    HIso ((induce l).detTwist χ) (induce (l.map fun x => x.twist χ)) := by
  induction l with
  | nil => exact iso_unit ((SmRep.irred_trivial _).detTwist χ)
  | cons x l ih =>
    exact (HIso.of_isIso (twist_prodAt rfl x.rep (induce l) χ)).trans
      ((HIso.of_isIso (x.rep_twist χ).symm).prod ih)

lemma conjugate_induce (l : List (Irr K)) :
    HIso (induce l).conjugate (induce (l.map Irr.conjugate)) := by
  induction l with
  | nil => exact iso_unit (SmRep.irred_trivial _).conjugate
  | cons x l ih =>
    exact (HIso.of_isIso (conjugate_prodAt rfl x.rep (induce l))).trans
      ((HIso.of_isIso x.rep_conjugate.symm).prod ih)

variable {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} {x : Irr K}

lemma HEmbeds.detTwist (hp : HEmbeds π τ) (χ : LocalChar K) :
    HEmbeds (π.detTwist χ) (τ.detTwist χ) := by
  have hab := hp.rank
  subst b
  obtain ⟨f, hf⟩ := hp.same
  exact .mk (f.twist (detChar χ)) hf

lemma Irr.Embeds.twist (hp : x.Embeds π) (χ : LocalChar K) :
    (x.twist χ).Embeds (π.detTwist χ) :=
  (HIso.of_isIso (x.rep_twist χ)).embeds.trans (hp.hEmbeds.detTwist χ)

lemma Irr.Embeds.twist_induce {l : List (Irr K)} (hp : x.Embeds (induce l))
    (χ : LocalChar K) :
    (x.twist χ).Embeds (induce (l.map fun y => y.twist χ)) :=
  (hp.twist χ).htrans (_root_.OAI.NumberTheory.Langlands.BZ.twist_induce l χ).embeds

omit [LocalFld K] [IsUltrametricDist K] in
lemma HEmbeds.conjugate (hp : HEmbeds π τ) :
    HEmbeds π.conjugate τ.conjugate := by
  have hab := hp.rank
  subst b
  obtain ⟨f, hf⟩ := hp.same
  exact .mk f.conjugate (τ.bar.injective.comp (hf.comp π.unbar.injective))

omit [LocalFld K] [IsUltrametricDist K] in
lemma Irr.Embeds.conjugate (hp : x.Embeds π) : x.conjugate.Embeds π.conjugate :=
  (HIso.of_isIso x.rep_conjugate).embeds.trans hp.hEmbeds.conjugate

lemma Irr.Embeds.conjugate_induce {l : List (Irr K)} (hp : x.Embeds (induce l)) :
    x.conjugate.Embeds (induce (l.map Irr.conjugate)) :=
  hp.conjugate.htrans (_root_.OAI.NumberTheory.Langlands.BZ.conjugate_induce l).embeds

end Twists

end OAI.NumberTheory.Langlands.BZ
