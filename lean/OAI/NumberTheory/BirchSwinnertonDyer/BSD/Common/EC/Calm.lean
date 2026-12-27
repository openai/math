module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Notches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn.GeomConn

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Punctured
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity

/-! # Constant elliptic configurations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.EC

open CategoryTheory

open Plate QP AlgebraicGeometry
open scoped Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]
variable (E : EC ℚ)

/- Rechoose an equal presentation of E for which
points over an algebra are definitionally independent
of the structure map from ℚ. This lets us move between
fibers with strict formulas even for nonloops. -/

abbrev Rechoose := ∀ {R : Type} [CommRing R], (ℚ →+* R) → (ℚ →+* R)
abbrev same : Rechoose := fun a => a
abbrev pick : Rechoose := fun a => Classical.choice ⟨a⟩

section
variable (f : Rechoose)

@[instance_reducible]
def recoGS : GS ℚ where
  pt a := E.pt (f a)
  map i _ := E.map i (Subsingleton.elim _ _)
  representable := by
    have : @f = @same := Subsingleton.elim _ _
    subst f
    exact E.representable

@[instance_reducible]
def reco : EC ℚ where
  toGS := E.recoGS @f
  isAV := by
    have : @f = @same := Subsingleton.elim _ _
    subst f
    exact E.isAV
  dim_eq_one := by
    have : @f = @same := Subsingleton.elim _ _
    subst f
    exact E.dim_eq_one

lemma reco_eq : E.reco @f = E := by
  have : @f = @same := Subsingleton.elim _ _
  subst f
  rfl

end

abbrev calm := E.reco @pick
lemma calm_eq : E.calm = E := E.reco_eq _

abbrev still (a : ℚ →+* R) := E.calm.qp.bc a

lemma still_swap (a b : ℚ →+* R) : E.still a = E.still b := rfl

variable (a : ℚ →+* R)

lemma still_proj : (E.still a).Proj := E.calm.qp_proj.bc _
lemma still_dim : (E.still a).Dim 1 := E.calm.qp_dim.bc _

-- Work via GS for the group operations.
abbrev block := E.calm.toGS.bc a

abbrev zero_pin : QP.trivial R ⟶ E.still a :=
  ⟨⟨fun b _ => (0 : (E.block a).pt b), fun i h _ => (map_zero ((E.block a).map i h)).symm⟩⟩

instance : IsClosedImmersion (E.zero_pin a).hom.scheme.left :=
  (point_codim (E.still_dim a) _).closed

/-- The reference gap: puncture at zero. -/
abbrev key : Bead R where
  X := E.still a
  dim := E.still_dim a
  pt := E.zero_pin a
  U := (E.zero_pin a).outside
  j := (E.zero_pin a).outsideι
  away := (E.zero_pin a).outside_spec

abbrev read_pt (x : QP.trivial R ⟶ E.still a) (b : R →+* S) : (E.block a).pt b :=
  x.sign b

lemma read_nat (x : QP.trivial R ⟶ E.still a)
    {T} [CommRing T] {b : R →+* S} {c : R →+* T} (i : S →+* T) (h : i.comp b = c) :
    E.read_pt a x c = (E.block a).map i h (E.read_pt a x b) :=
  x.hom.naturality i h ()

@[instance_reducible]
def slide (x : QP.trivial R ⟶ E.still a) : (E.block a).space ≅ (E.block a).space where
  hom := ⟨fun b (y : (E.block a).pt b) => y - E.read_pt a x b, by
    intro S T _ _ b c i h y
    change _ - _ = (E.block a).map i h (_ - _)
    rw [map_sub, E.read_nat a x i h]
    rfl⟩
  inv := ⟨fun b (y : (E.block a).pt b) => y + E.read_pt a x b, by
    intro S T _ _ b c i h y
    change _ + _ = (E.block a).map i h (_ + _)
    rw [map_add, E.read_nat a x i h]
    rfl⟩
  hom_inv_id := Sch.hom_ext (fun b y => sub_add_cancel (G := (E.block a).pt b) y _)
  inv_hom_id := Sch.hom_ext (fun b y => add_sub_cancel_right (G := (E.block a).pt b) y _)

abbrev slideMap (x : QP.trivial R ⟶ E.still a) : E.still a ⟶ E.still a :=
  ⟨(E.slide a x).hom⟩

instance (x) : IsIso (E.slideMap a x).hom.scheme.left :=
  (Sch.isIso_scheme_iff (E.slide a x).hom).mpr inferInstance

variable {I : Type} [Finite I] (N : Notches (E.still a) I)

@[instance_reducible]
def turn (i : I) : N.gap Set.univ ⟶ (E.key a).U := by
  let f := (N.into Set.univ) ≫ E.slideMap a (N.pin i)
  refine ⟨(E.zero_pin a).outsideOpen.lift f.hom ?_⟩
  rintro S _ b y K _ c ⟨⟨⟩,e⟩
  let z := (N.gap Set.univ).space.map c rfl y
  let w : (E.block a).pt (c.comp b) := z.val
  have h : w - E.read_pt a (N.pin i) _ = (0 : (E.block a).pt (c.comp b)) :=
    (f.hom.naturality c rfl y).trans e.symm
  have k := sub_eq_zero.mp h
  exact N.apart z i (Set.mem_univ _) k

lemma turn_aff (i) : IsAffineHom (E.turn a N i).hom.scheme.left := by
  let j := (E.key a).j
  have : IsAffineHom ((E.turn a N i).hom.scheme.left ≫ j.hom.scheme.left) := by
    rw [Notches.sch_comp]
    change IsAffineHom (Notches.sch (N.into Set.univ ≫ E.slideMap a (N.pin i)))
    rw [← Notches.sch_comp]
    unfold Notches.sch
    infer_instance
  exact IsAffineHom.of_comp _ j.hom.scheme.left


private lemma key_aff_rat :
    IsAffineHom (E.key (.id ℚ)).U.space.scheme.hom := by
  obtain ⟨X,j,h,jop,hj⟩ := E.calm.exists_punctured
  let X' := QP.ofAffine X (isAffine_of_isAffineHom X.scheme.hom) inferInstance
  let j' : X' ⟶ E.still (.id ℚ) := ⟨j⟩
  have comp : Complement (E.zero_pin (.id ℚ)) j' := by
    refine ⟨inferInstance,jop,?_⟩
    intro K _ b x
    have z := hj b
    have eq : x ∈ Set.range (j'.hom.app b) ↔ x ≠ (0 : E.calm.pt b) := Set.ext_iff.mp z x
    rw [eq]
    exact ⟨fun hx ⟨_,e⟩ => hx e.symm, fun hx e => hx ⟨(),e.symm⟩⟩
  let e := (E.key (.id ℚ)).away.iso comp
  rw [← Over.w e.hom.hom.scheme]
  have : IsIso e.hom.hom.scheme.left := (Sch.isIso_scheme_iff _).mpr (by infer_instance)
  infer_instance

lemma key_aff : IsAffineHom (E.key a).U.space.scheme.hom :=
  MorphismProperty.of_isPullback ((E.key (.id ℚ)).U.space.isPullback_bc a) E.key_aff_rat

lemma gap_aff [Nonempty I] : IsAffineHom (N.gap Set.univ).space.scheme.hom := by
  let i : I := Classical.ofNonempty
  rw [← Over.w (E.turn a N i).hom.scheme]
  have := E.turn_aff a N i
  have := E.key_aff a
  infer_instance


variable {k : Type} [Field k] (e : ℚ →+* k)

lemma still_gi : GeometricallyIntegral (E.still e).space.scheme.hom :=
  MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
    (E.calm.space.isPullback_bc e) (by infer_instance)

lemma still_integral : AlgebraicGeometry.IsIntegral (E.still e).space.scheme.left :=
  have := E.still_gi e
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (E.still e).space.scheme.hom

lemma gap_curve [Nonempty I] (N : Notches (E.still e) I) :
    (N.gap Set.univ).space.IsAffineCurve := by
  have := E.still_integral e
  let X := (N.gap Set.univ).space
  let x : X.pt (.id k) := (N.center Set.univ).sign _
  have : Nonempty X.scheme.left := ⟨X.support x⟩
  have := isIntegral_of_isOpenImmersion (N.into Set.univ).hom.scheme.left
  exact ⟨E.gap_aff e N, N.dim.of_etale (N.into _),
    GeomConn.of_section _ _ ((X.probe_over x).trans spMap_id)⟩


end BSD.Common.EC

namespace BSD.Common.EC

open CategoryTheory

open AlgebraicGeometry Function Plate QP
open scoped Common.Analytic

variable (E : EC ℚ) {I : Type} [Finite I]

local notation "K" => Qbar
local notation "a" => algebraMap ℚ K
local notation "X" => E.still a

abbrev Dot := E.calm.pt a

@[instance_reducible]
def place (x : Option I → E.Dot) (hx : Injective x) : Notches X I where
  pins i := (X).seat (x i)
  distinct b _ _ e :=
    hx ((X).space.map_injective_ff (ff_field b) rfl e)
  dim := E.still_dim _

omit [Finite I] in
lemma placed (x : Option I → E.Dot) (hx : Injective x) (i) :
    ((E.place x hx).pins i).sign (.id K) = x i :=
  (X).space.map_id _

lemma size (n : ℕ) [NeZero n] : Nat.card (ntors E.Dot n) = n ^ 2 := by
  have h := E.calm.card_ntors a n
  rw [E.calm.dim_eq_one] at h
  exact h

instance : Infinite E.Dot := by
  refine not_finite_iff_infinite.mp fun h => ?_
  let n := Nat.card E.Dot
  have c := Nat.card_le_card_of_injective _
    (Subtype.val_injective (p := fun z => z ∈ ntors E.Dot (n+1)))
  change Nat.card (ntors E.Dot (n+1)) ≤ n at c
  rw [size] at c
  nlinarith

variable (N : Notches (E.still a) I)
abbrev spot (s : Option I) : E.Dot := (N.pins s).sign (.id K)


lemma extra {U V W : Type} [Finite U] [Finite V] [Infinite W]
    (i : U → V) (hi : Injective i) (f : U → W) (hf : Injective f) :
    ∃ g : V → W, Injective g ∧ ∀ u, g (i u) = f u := by
  have := (Set.finite_range f).infinite_compl.to_subtype
  obtain ⟨h,hh⟩ := Countable.exists_injective_nat V
  let k := Infinite.natEmbedding ((Set.range f)ᶜ : Set W)
  let t : V → W := fun v => k (h v)
  have ne u v : f u ≠ t v := fun e => (k (h v)).property ⟨u,e⟩
  refine ⟨extend i f t, ?_, hi.extend_apply f t⟩
  intro x y e
  unfold Function.extend at e
  split_ifs at e with p q q
  · exact p.choose_spec.symm.trans ((congrArg i (hf e)).trans q.choose_spec)
  · exact (ne _ _ e).elim
  · exact (ne _ _ e.symm).elim
  exact hh (k.injective (Subtype.ext e))

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
