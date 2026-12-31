module

public import OAI.NumberTheory.Langlands.ED.Section.Deck
public import OAI.NumberTheory.Langlands.AG.QC.BShortScheme
public import OAI.NumberTheory.Langlands.AG.QC.Linear
public import OAI.NumberTheory.Langlands.Ac.OfCat

import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic

/-!
# Setup for QC geometry

Bridge between bundled abelian category, mathlib and QC.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

namespace Geo

open scoped Ac
open AG CategoryTheory

variable {k : Type} [CommRing k] {X : Space k} [IsScheme X]

abbrev Cat (X : Space k) [IsScheme X] := Ac.ofAbelian (QC X)

variable {M N P : Cat X}

@[instance_reducible] def q (M : Cat X) : QC X := M

@[instance_reducible] def m (f : Mor M N) : q M ⟶ q N := f

def vb (M : Cat X) : Prop := (q M).IsBundle

def iso (e : q M ≅ q N) : IsoA M N :=
  ⟨e.hom,e.inv,e.hom_inv_id,e.inv_hom_id⟩

variable {i : Mor M N} {p : Mor N P}

lemma short (h : QC.BShort (m i) (m p)) : ShortExactA i p :=
  (Ac.shortExact_iff (C := Cat X) _).mp h.sePair.shortExact

lemma bshort (hm : vb M) (hp : vb P) (h : ShortExactA i p) : QC.BShort (m i) (m p) :=
  .of_sePair (.of (S := .mk _ _ h.exact.seq_eq_zero)
    ((Ac.shortExact_iff (C := Cat X) _).mpr h)) hm hp

lemma closed (X : Space k) [IsScheme X] : Closed (vb (X := X)) where
  retract h i p e := by
    intro A x
    apply (h x).retract ((m i).appL x) ((m p).appL x)
    exact congrArg (fun f => (m f).appL x) e
  extension hm hp _ _ s := (bshort hm hp s).mid

def ten (M : Cat X) : AF (Cat X) (Cat X) where
  obj N := (q M).tensor (q N)
  map f := QC.tensorHom (𝟙 (q M)) (m f)
  map_aid _ := QC.tensorHom_id ..
  map_seq f g := by
    have h := QC.tensorHom_comp (𝟙 (q M)) (m f) (𝟙 _) (m g)
    rw [Category.id_comp] at h
    exact h
  map_add f g := by
    change QC.tensorHom _ (m f + m g) = QC.tensorHom _ _ + QC.tensorHom _ _
    apply QC.tensor_hom_ext
    intro A x a b
    simp [TensorProduct.tmul_add]
    rfl

lemma preserves (hm : vb M) : Preserves vb (ten M) where
  obj hn := QC.IsBundle.tensor hm hn
  short ha hb _ _ s := short ((bshort ha hb s).tensor_left hm)

def base (f : X ⟶ X) : AF (Cat X) (Cat X) := Ac.ofAbelian.af (QC.pull f)

lemma base_preserves (f : X ⟶ X) : Preserves vb (base f) where
  obj hn := QC.IsBundle.pull hn f
  short ha hb _ _ s := short ((bshort ha hb s).pull f)

open QC

def swap (M N P : QC X) : N.tensor (M.tensor P) ≅ M.tensor (N.tensor P) :=
  (tensorAssoc ..).symm ≪≫
    tensorIso (tensorComm ..) (Iso.refl _) ≪≫ tensorAssoc ..

omit [IsScheme X] in
lemma swap_natural (M N : QC X) {P Q : QC X} (f : P ⟶ Q) :
    tensorHom (𝟙 _) (tensorHom (𝟙 _) f) ≫ (swap M N Q).hom =
      (swap M N P).hom ≫ tensorHom (𝟙 _) (tensorHom (𝟙 _) f) := by
  rw [← cancel_epi (tensorAssoc N M P).hom]
  exact tensor_hom_ext₃ (fun _ _ _ _ _ => rfl)

def exchange (M N : Cat X) : AI ((ten M).seq (ten N)) ((ten N).seq (ten M)) where
  app P := iso (swap (q M) (q N) (q P))
  natural f := swap_natural _ _ (m f)

def scalar (X : Space k) [IsScheme X] (a : k) :
    AT (AF.id (Cat X)) (AF.id (Cat X)) where
  app M := a • 𝟙 (q M)
  natural f := by
    change m f ≫ (a • 𝟙 _) = (a • 𝟙 _) ≫ m f
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

/-- If there is a witness BShort oriented transversely, verify short
exactness on this fiber. -/
lemma fiber {U V : Cat X} {j : Mor U N} {r : Mor N V}
    (h : QC.BShort (m j) (m r)) (z : i ≫ₐ p = 0)
    {A} (x : X A)
    (hi : Function.Bijective ((m (i ≫ₐ r)).app x))
    (hp : Function.Bijective ((m (j ≫ₐ p)).app x)) :
    SEPair ((ev x).map (m i)) ((ev x).map (m p)) := by
  let s := (m i).appL x
  let t := (m p).appL x
  let a := (m j).appL x
  let b := (m r).appL x
  have eq v : t (s v) = 0 := congrArg (fun f => (m f).app x v) z
  have ex : Function.Exact a b := h.appSEPair.exact x
  change Function.Bijective (b ∘ s) at hi
  change Function.Bijective (t ∘ a) at hp
  rw [sePair_module_iff]
  refine ⟨hi.1.of_comp, ?_, hp.2.of_comp⟩
  change Function.Exact s t
  intro v
  constructor
  · intro hv
    obtain ⟨w,hw⟩ := hi.2 (b v)
    change b (s w) = _ at hw
    obtain ⟨u,hu⟩ := (ex (s w - v)).mp (by rw [map_sub, hw, sub_self])
    have : u = 0 := hp.1 (by simp [hu, hv, eq])
    exact ⟨w,by rw [← sub_eq_zero, ← hu, this, map_zero]⟩
  · rintro ⟨u,rfl⟩; exact eq u

open bip

lemma bijective_negative {A} (x : X A)
    (hi : Function.Bijective ((m i).app x)) :
    Function.Bijective ((m (-i)).app x) :=
  show Function.Bijective (Neg.neg ∘ (m i).app x) from
    Function.Bijective.comp (Function.Involutive.bijective neg_neg) hi

lemma pair_short (hm : vb M) (hn : vb N) (hp : vb P)
    {a b : Mor M N} {c e : Mor N P} (z : a ≫ₐ e = b ≫ₐ c)
    (h : ∀ {K : Type} [Field K] [Algebra k K] (x : X (CommAlgCat.of k K)),
      Function.Bijective ((m a).app x) ∧ Function.Bijective ((m c).app x) ∨
        Function.Bijective ((m b).app x) ∧ Function.Bijective ((m e).app x)) :
    ShortExactA (lift a b) (desc (-e) c) := by
  have hb := (closed X).bip hn hn
  have zero : lift a b ≫ₐ desc (-e) c = 0 := by simp [lift, Mor.add_seq, z]
  apply short
  refine .of_field hm hb hp zero ?_
  intro K _ _ x
  rcases h x with ⟨ha,hc⟩ | ⟨hb,he⟩
  · exact fiber (bshort hn hn (bip.short_inr N N)) zero x (by simpa) (by simpa)
  · exact fiber (bshort hn hn (bip.short_inl N N)) zero x
      (by simpa) (by simpa using bijective_negative x he)

end Geo

end OAI.NumberTheory.Langlands.ED.Section
