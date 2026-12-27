module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Tuning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Formal.Formal

/-!
# The formal action from interpolation and jets

One auxiliary prime suffices for descent to the arithmetic bead.
Then compare again with jets at every prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaImpl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log Common.Hodge P5.Lie
local notation "Ω" => AlgebraicClosure ℚ

variable {C : Context} (B : Bead C) (p : Nat.Primes) (τ : ℕ)

abbrev J (τ) := End ((B.S τ).finite p)
def jet : GJet p τ →ₙₐ[ℚ] J B p τ :=
  let t : GJet p τ →ₐ[ℚ] J B p τ := (B.jet p τ).toRingHom.toRatAlgHom
  t

def push : End (B.S τ).rational →ₙₐ[ℚ] J B p τ :=
  let Φ := (Raw.baseChange (C.R.af p)).mapEndRingHom (B.S τ).rational
  Φ.toRatAlgHom

lemma push_inj : Function.Injective (push B p τ) :=
  fun _ _ => Proj.Hom.toFinite_inj p

abbrev L (τ) (x : Ω) : J B p τ := (B.lifted x τ).toFinite p

lemma comm (ht : Small τ) (x y) : Commute (L B p τ x) (jet B p τ y) :=
  (B.lifted_jet p ht x y).symm

def gap (x : Ω) : J B p τ := L B p τ x - jet B p τ (GJet.embed p τ x)

lemma gap_one (x : Ω) : gap B p 1 x = 0 :=
  sub_eq_zero.mpr (B.lifted_simple p x)


lemma layers : Bipro (B.incH.finite p) (B.liftS.finite p)
    (B.projH.finite p) (B.shortS.finite p) :=
  B.layers.map ((Raw.baseChange _) ⋙ Raw.baseChange _)

variable {B p}

/-- Vanishes on the short, hence also on the t-layer, assuming commutation. -/
lemma inc_zero (x : J B p 2)
    (h : x.coeHom ≫ B.shortS.finite p = 0)
    (hc : Commute x (jet B p 2 (GJet.t p 2))) :
    B.incH.finite p ≫ x.coeHom = 0 := by
  have hh : (B.jet p 2 (GJet.t p 2)).coeHom ≫ x.coeHom =
      x.coeHom ≫ (B.jet p 2 (GJet.t p 2)).coeHom := hc
  rw [B.jet_t, ← Category.assoc x.coeHom, h, Limits.zero_comp,
    Category.assoc, Category.assoc] at hh
  apply (cancel_epi (B.layerT p).hom).mp
  rw [Limits.comp_zero, ← Category.id_comp ((B.layerT p).hom ≫ _),
    ← (layers B p).jp, Category.assoc, hh, Limits.comp_zero]

lemma mixed_zero (x y : J B p 2)
    (hx : x.coeHom ≫ B.shortS.finite p = 0)
    (hy : y.coeHom ≫ B.shortS.finite p = 0)
    (hc : Commute x (jet B p 2 (GJet.t p 2))) :
    x * y = 0 := by
  change y.coeHom ≫ x.coeHom = 0
  rw [← Category.id_comp x.coeHom, ← (layers B p).sum,
    Preadditive.add_comp, Category.assoc, inc_zero x hx hc,
    Limits.comp_zero, zero_add, Category.assoc, ← Category.assoc, hy, Limits.zero_comp]


variable (B p)

lemma gap_short (x : Ω) : (gap B p 2 x).coeHom ≫ B.shortS.finite p = 0 := by
  show ((B.lifted x 2).toFinite p - (B.jet p 2 (GJet.embed p 2 x)).coeHom) ≫ B.shortS.finite p = 0
  rw [Preadditive.sub_comp, jet_shortS, GJet.trunc_embed, ← lifted_simple,
    ← Proj.Hom.rational_toFinite, ← Proj.Hom.toFinite_comp, ← Proj.Hom.toFinite_comp,
    lifted_short, sub_self]

lemma jet_short (y : GJet p 2) (hy : GJet.res p 2 y = 0) :
    (jet B p 2 y).coeHom ≫ B.shortS.finite p = 0 := by
  have h : GJet.trunc (by decide : 1 ≤ 2) y = 0 :=
    GJet.res_injective_one p (by rw [GJet.res_trunc, hy, map_zero])
  change (B.jet p 2 y).coeHom ≫ _ = _
  rw [jet_shortS, h, map_zero]
  exact Limits.comp_zero

abbrev res [NeZero τ] := (GJet.res p τ).toRingHom.toRatAlgHom

lemma first_order [NeZero τ] (ht : Small τ) :
    FormalPhase.FirstOrder (res p τ) (GJet.embed p τ) (jet B p τ) (L B p τ) where
  unital x := by change B.jet p τ 1 * _ = _; rw [map_one, one_mul]
  commute := comm B p τ ht
  mixed x y hy := by
    change _ * gap B p τ x = _
    rcases ht with rfl|rfl
    · rw [gap_one, mul_zero]
    · exact mixed_zero _ _ (jet_short _ _ _ hy) (gap_short ..) ((Commute.all _ _).map _)
  square x y := by
    change gap B p τ x * gap B p τ y = _
    rcases ht with rfl|rfl
    · rw [gap_one, zero_mul]
    · exact mixed_zero _ _ (gap_short ..) (gap_short ..)
        ((comm B p 2 (.inr rfl) x _).sub_left ((Commute.all _ _).map _))

variable {τ}

lemma realize [NeZero τ] (ht : Small τ) :
    ∃ (f : Formal →ₙₐ[ℚ] J B p τ) (P : FormalPhase (res p τ) (GJet.embed p τ)),
      P.Compatible f (jet B p τ) ∧
      (∀ x, f (Formal.canon x) = jet B p τ (GJet.embed p τ x)) ∧
      (∀ x, f (Formal.lift x) = L B p τ x) :=
  FormalPhase.realize (GJet.square_zero (by rcases ht with rfl|rfl <;> decide))
    (first_order B p τ ht)

lemma descended (ht : Small τ) :
    ∃ f : Formal →ₙₐ[ℚ] End (B.S τ).rational, f 1 = 1 ∧
      ∀ x, (f (Formal.lift x)).coeHom = B.lifted x τ := by
  have : NeZero τ := ⟨by rcases ht with rfl|rfl <;> decide⟩
  let p : Nat.Primes := ⟨2, by decide⟩
  obtain ⟨g,_,_,hg,hL⟩ := realize B p ht
  obtain ⟨f,h,f_eq⟩ := Formal.descend g _ (push_inj B p τ)
    (fun x => B.lifted x τ) (fun x => (hL x).symm)
  refine ⟨f, push_inj B p τ ?_, h⟩
  rw [← map_one Formal.canon, f_eq, hg, map_one]
  change B.jet p τ 1 = _
  rw [map_one]
  exact (Proj.Hom.toFinite_id ..).symm

open Classical in
def formalMap (τ : ℕ) : Formal →ₙₐ[ℚ] End (B.S τ).rational :=
  if h : Small τ then (descended B h).choose else 0

lemma formalMap_one (ht : Small τ) : formalMap B τ 1 = 1 := by
  rw [formalMap, dite_eq_left ht]
  exact (descended B ht).choose_spec.1

lemma lift (ht : Small τ) (x) :
    (formalMap B τ (Formal.lift x)).coeHom = B.lifted x τ := by
  rw [formalMap, dite_eq_left ht]
  exact (descended B ht).choose_spec.2 x

lemma phase [NeZero τ] (ht : Small τ) :
    ∃ P : FormalPhase (res p τ) (GJet.embed p τ),
      P.Compatible ((push B p τ).comp (formalMap B τ)) (jet B p τ) := by
  obtain ⟨g,P,k,_,h⟩ := realize B p ht
  have e : (push B p τ).comp (formalMap B τ) = g :=
    Formal.ext fun x => by
      rw [h]
      exact congrArg (fun a => a.toFinite p) (lift B ht x)
  exact ⟨P,e ▸ k⟩

lemma formal_short (z) :
    (formalMap B 2 z).coeHom ≫ B.shortS.rational =
      B.shortS.rational ≫ (formalMap B 1 z).coeHom := by
  induction z using Formal.induction with
  | lift =>
    rw [lift _ (.inr rfl), lift _ (.inl rfl)]
    exact lifted_short ..
  | add _ _ h k =>
    rw [map_add, map_add, End.coeHom_add, End.coeHom_add,
      Preadditive.add_comp, Preadditive.comp_add, h, k]
  | smul _ _ h =>
    rw [map_smul, map_smul, End.coeHom_smul, End.coeHom_smul,
      Linear.smul_comp, Linear.comp_smul, h]
  | mul _ _ h k =>
    rw [map_mul, map_mul, End.coeHom_mul, End.coeHom_mul, Category.assoc, h,
      ← Category.assoc, k, Category.assoc]

lemma simple (z) : push B p 1 (formalMap B 1 z) =
    jet B p 1 (GJet.embed p 1 (Formal.res z)) := by
  let j : Formal →ₙₐ[ℚ] GJet p 1 := (GJet.embed p 1).comp Formal.res
  have h : (push B p 1).comp (formalMap B 1) = (jet B p 1).comp j := by
    refine Formal.ext fun x => ?_
    change (formalMap B 1 (Formal.lift x)).coeHom.toFinite p =
      (B.jet p 1 (GJet.embed p 1 (Formal.res (Formal.lift x)))).coeHom
    rw [lift _ (.inl rfl), Formal.res_lift]
    exact lifted_simple ..
  exact DFunLike.congr_fun h z

lemma formal_nil {z} (hz : Formal.res z = 0) :
    (formalMap B 1 z).coeHom = 0 := by
  change formalMap B 1 z = 0
  apply push_inj B ⟨2, by decide⟩
  rw [simple, hz, map_zero, map_zero, map_zero]

lemma incH_formal_nil {z} (hz : Formal.res z = 0) :
    B.incH.rational ≫ (formalMap B 2 z).coeHom = 0 := by
  let p : Nat.Primes := ⟨2, by decide⟩
  apply Proj.Hom.toFinite_inj p
  rw [Proj.Hom.toFinite_comp, Proj.Hom.toFinite_zero]
  refine inc_zero (((push B p 2).comp (formalMap B 2)) z) ?_ ?_
  · change (formalMap B 2 z).coeHom.toFinite p ≫ B.shortS.rational.toFinite p = _
    rw [← Proj.Hom.toFinite_comp, formal_short, formal_nil B hz, Limits.comp_zero,
      Proj.Hom.toFinite_zero]
  · obtain ⟨P,r,h,k⟩ := phase B p (.inr rfl)
    rw [← h, ← k]
    exact (Commute.all _ _).map _

open P3

lemma shows_formal (s : Spec) (C : Context) (z) (ht : Small τ) :
    Spec.viewed (C := C) id (fun x => (formalMap (s.on C x) τ z).coeHom) := by
  induction z using Formal.induction with
  | lift z =>
    exact (s.shows_lifted id ht (.const z)).congr fun _ => (lift _ ht _).symm
  | add _ _ h k =>
    simp only [map_add, End.coeHom_add]
    exact h.add k
  | smul _ _ h =>
    simp only [map_smul, End.coeHom_smul]
    exact Plot.Shows.qsmul h _
  | mul _ _ h k =>
    simp only [map_mul, End.coeHom_mul]
    exact k.comp h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaImpl
