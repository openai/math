module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorCompare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot.DGQI

/-!
# Symmetry and unit in the derived tensor

The symmetry and unit maps are natural in derived arrows, reducing
by roofs to the naturality for raw arrows. The unit map is an
isomorphism precisely with primary cohomology.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate

variable {X Y : Land} {p : Nat.Primes}
variable {A A' B B' : Box X}

namespace boxdot

@[reassoc (attr := simp)] theorem flip_cancel :
    dcl (flip p A B) ≫ dcl (flip p B A) = 𝟙 _ := by
  rw [← closed_flip.dcl_comp closed_flip, flip_flip, dcl_rid]

instance : IsIso (dcl (flip p A B)) :=
  ⟨_, flip_cancel, flip_cancel⟩

@[reassoc] theorem flip_qR (a : A'.IsDivisible) (s : A ⟶ A') :
    qR p B s ≫ dcl (flip p A' B) = dcl (flip p A B) ≫ qL p B s := by
  have step {C : Box X} {u : C.raw A'.resolve} (hu : (C.raw _).Cycle u) :
      qR p B (dcl u) ≫ dcl (flip p A'.resolve B) = dcl (flip p C B) ≫ qL p B (dcl u) := by
    rw [qR_dcl A'.divisible_resolve hu,qL_dcl A'.divisible_resolve hu,
      ← dcl_comp closed_flip.cyc ((whiskerRight ..).cycle hu),
      ← dcl_comp ((whiskerLeft ..).cycle hu) closed_flip.cyc,flip_whiskerRight]
  obtain ⟨u,hu,e⟩ := exists_rep s
  have := isIso_qL p B a A'.divisible_resolve (dcl A'.embed)

  rw [← cancel_mono (qL p B (dcl A'.embed)), Category.assoc, Category.assoc,
    ← step A'.closed_embed.cyc, ← qR_comp_assoc a A'.divisible_resolve,
    ← qL_comp a A'.divisible_resolve, ← e]
  exact step hu

@[reassoc] theorem flip_qL (b : B'.IsDivisible) (t : B ⟶ B') :
    qL p A t ≫ dcl (flip p A B') = dcl (flip p A B) ≫ qR p A t := by
  rw [← cancel_epi (dcl (flip p B A)), ← flip_qR_assoc b]
  simp

@[reassoc] theorem unit_q (a : A'.IsDivisible) (s : A ⟶ A') :
    qL p (U p X) s ≫ dcl (unit p A') = dcl (unit p A) ≫ s := by
  have step {C : Box X} {u : C.raw A'.resolve} (hu : (C.raw _).Cycle u) :
      qL p (U p X) (dcl u) ≫ dcl (unit p A'.resolve) = dcl (unit p C) ≫ dcl u := by
    rw [qL_dcl A'.divisible_resolve hu, ← dcl_comp closed_unit.cyc ((whiskerLeft ..).cycle hu),
      ← dcl_comp hu closed_unit.cyc,unit_natural]
  obtain ⟨u,hu,e⟩ := exists_rep s
  rw [← cancel_mono (dcl A'.embed),Category.assoc, Category.assoc,
    ← step A'.closed_embed.cyc, ← qL_comp_assoc a A'.divisible_resolve, ← e]
  exact step hu

theorem qi_unit (a : A.IsDivMod p) (h : Primary p A) :
    (unit p A).QI 0 := by
  refine ⟨closed_unit, fun x => ?_⟩
  have : closed_unit.hom x = dgCot.unit p (A.stalk x) := by
    simp [RawMap.Closed.hom,unit_apply]
  rw [this]
  exact dgCot.qi_unit (a x) (h x)

end boxdot

theorem RawMap.QI.primary_iff {u : A.raw A'} {i} (hu : u.QI i) :
    Primary p A ↔ Primary p A' :=
  ⟨fun h x => (h x).of_surjective (hu.bij x).2, fun h x => (h x).of_injective (hu.bij x).1⟩

theorem primary_inflate : Primary p A.inflate ↔ Primary p A :=
  A.qi_infIn.primary_iff.symm

variable (p A B) in
/-- Koszul symmetry. -/
def commutor : A ⊙[p] B ⟶ B ⊙[p] A :=
  dcl (boxdot.flip p A.inflate B.inflate)

@[simp] theorem deg_commutor : Deg 0 (commutor p A B) :=
  boxdot.closed_flip.deg_dcl

@[reassoc (attr := simp)] theorem commutor_commutor :
    commutor p A B ≫ commutor p B A = 𝟙 _ :=
  boxdot.flip_cancel

instance : IsIso (commutor p A B) :=
  ⟨_, commutor_commutor, commutor_commutor⟩

@[simp] theorem inv_commutor :
    inv (commutor p A B) = commutor p B A := by
  rw [← cancel_epi (commutor p A B)]
  simp

@[simp] theorem pb_commutor (f : Y ⟶ X) :
    pb f (commutor p A B) = commutor p (pull f A) (pull f B) := by
  unfold commutor
  erw [pb_dcl _ boxdot.closed_flip.cyc,boxdot.rp_flip]
  rfl

@[reassoc] theorem commutor_natural_left (s : A ⟶ A') :
    s ▷[p] B ≫ commutor p A' B = commutor p A B ≫ B ◁[p] s := by
  erw [tensorR, tensorL]
  exact boxdot.flip_qR A'.divisible_inflate _

@[reassoc] theorem commutor_natural_right (t : B ⟶ B') :
    A ◁[p] t ≫ commutor p A B' = commutor p A B ≫ t ▷[p] A := by
  erw [tensorL, tensorR]
  exact boxdot.flip_qL B'.divisible_inflate _

@[reassoc] theorem fromRaw_commutor :
    fromRaw p A B ≫ commutor p A B =
      dcl (boxdot.flip p A B) ≫ fromRaw p B A := by
  erw [fromRaw_q_assoc, commutor, boxdot.flip_qR A.divisible_inflate,
    boxdot.flip_qL_assoc B.divisible_inflate, fromRaw_q']

open boxdot (unit qR qL)

variable (p A) in
/-- Left unit map. -/
def leftUnitor : U p X ⊙[p] A ⟶ A :=
  qR p A.inflate (inv (dcl (U p X).infIn)) ≫ dcl (unit p A.inflate) ≫ inv (dcl A.infIn)

@[simp] theorem deg_leftUnitor : Deg 0 (leftUnitor p A) :=
  (boxdot.deg_qR (deg_infIn _).inv₀).compR
    (boxdot.closed_unit.deg_dcl.compR (deg_infIn _).inv₀)

@[simp] theorem pb_leftUnitor (f : Y ⟶ X) :
    pb f (leftUnitor p A) = leftUnitor p (pull f A) := by
  unfold leftUnitor
  erw [pb_comp,pb_comp,boxdot.pb_qR _ (isDivisible_U _ _),
    pb_dcl _ boxdot.closed_unit.cyc,boxdot.rp_unit]
  simp
  rfl

theorem isIso_leftUnitor (h : Primary p A) : IsIso (leftUnitor p A) := by
  have := (boxdot.qi_unit A.divisible_inflate.divMod (primary_inflate.mpr h)).iso
  have := boxdot.isIso_qR p A.inflate (U p X).divisible_inflate (isDivisible_U p X)
    (inv (dcl (U p X).infIn))
  exact inferInstanceAs (IsIso (_ ≫ _ ≫ _))

@[reassoc] theorem fromRaw_leftUnitor :
    fromRaw p (U p X) A ≫ leftUnitor p A = dcl (unit p A) := by
  erw [fromRaw_q_assoc,leftUnitor,
    ← boxdot.qR_comp_assoc (U p X).divisible_inflate (isDivisible_U p X),
    IsIso.hom_inv_id, boxdot.qR_id (isDivisible_U p X), Category.id_comp,
    boxdot.unit_q_assoc A.divisible_inflate]
  simp

@[reassoc] theorem leftUnitor_natural (s : A ⟶ A') :
    U p X ◁[p] s ≫ leftUnitor p A' = leftUnitor p A ≫ s := by
  unfold leftUnitor
  erw [tensorL, ← boxdot.q_exchange_s_assoc (isDivisible_U p X) A'.divisible_inflate
      (deg_infIn (U p X)).inv₀,
    boxdot.unit_q_assoc A'.divisible_inflate]
  simp [infMap_apply]

variable (p A) in
/-- Right unit map. -/
@[expose] def rightUnitor : A ⊙[p] U p X ⟶ A :=
  commutor p A _ ≫ leftUnitor p A

@[simp] theorem deg_rightUnitor : Deg 0 (rightUnitor p A) :=
  deg_commutor.compR deg_leftUnitor

@[simp] theorem pb_rightUnitor (f : Y ⟶ X) :
    pb f (rightUnitor p A) = rightUnitor p (pull f A) := by
  simp [rightUnitor]
  rfl

theorem isIso_rightUnitor (h : Primary p A) : IsIso (rightUnitor p A) := by
  have := isIso_leftUnitor h
  unfold rightUnitor; infer_instance

@[reassoc] theorem fromRaw_rightUnitor :
    fromRaw p A (U p X) ≫ rightUnitor p A =
      dcl (boxdot.flip p A (U p X)) ≫ dcl (unit p A) := by
  rw [rightUnitor,fromRaw_commutor_assoc,fromRaw_leftUnitor]

@[reassoc] theorem rightUnitor_natural (s : A ⟶ A') :
    s ▷[p] U p X ≫ rightUnitor p A' = rightUnitor p A ≫ s := by
  simp [rightUnitor,commutor_natural_left_assoc,leftUnitor_natural]

@[reassoc (attr := simp)] theorem commutor_leftUnitor :
    commutor p A (U p X) ≫ leftUnitor p A = rightUnitor p A := rfl
@[reassoc (attr := simp)] theorem commutor_rightUnitor :
    commutor p (U p X) A ≫ rightUnitor p A = leftUnitor p A := by
  rw [rightUnitor, commutor_commutor_assoc]

instance : IsIso (leftUnitor p (U p X)) := isIso_leftUnitor (primary_U p X)
instance : IsIso (rightUnitor p (U p X)) := isIso_rightUnitor (primary_U p X)

open Modular.Auto in
private theorem flip_Udg (z : dgCot p (Udg p) (Udg p)) :
    dgCot.flip p _ _ z = z := by
  induction z using dgCot.induction_unit with
  | sym n i y h =>
    rw [dgCot.flip_sym (DG.single_deg _) (DG.single_deg _), zero_mul, tw_zero_apply]
    obtain ⟨k,rfl⟩ := PMod.nsmul_gen_of_killed h
    erw [Cot.sym_nsmul_left killed_gen, Cot.sym_nsmul_right killed_gen]
  | add => simp [*]

theorem boxdot.flip_U : boxdot.flip p (U p X) (U p X) = rid _ := by
  refine raw.ext' fun x z => ?_
  rw [boxdot.flip_apply]
  exact flip_Udg z

@[simp] theorem commutor_U : commutor p (U p X) (U p X) = 𝟙 _ := by
  have := isIso_fromRaw p (isDivisible_U p X) (isDivisible_U p X)
  rw [← cancel_epi (fromRaw p _ _), fromRaw_commutor, boxdot.flip_U, dcl_rid]
  simp

theorem leftUnitor_U :
    leftUnitor p (U p X) = rightUnitor p (U p X) := by
  rw [rightUnitor, commutor_U, Category.id_comp]

/-- Graded commutativity of unit endomorphisms. -/
theorem U_comm {a b : U p X ⟶ U p X} {i j : ℤ}
    (da : Deg i a) (db : Deg j b) :
    a ≫ b = tw (i*j) (b ≫ a) := by
  rw [← cancel_epi (rightUnitor p (U p X)), ← rightUnitor_natural_assoc,
    ← leftUnitor_U, ← leftUnitor_natural, exchange_assoc da db, tw_comp, Category.assoc,
    leftUnitor_U, rightUnitor_natural, ← leftUnitor_U,
    leftUnitor_natural_assoc, comp_tw]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
