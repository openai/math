module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Wake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Heart

/-! # The Lie object through a weight bound -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


open QP Adams CategoryTheory
open scoped Common.Analytic

/-- A pointed curve mapping into Y and seeing its first cohomology. -/
structure Strait (h : ℕ) (Y : QP Qbar) where
  two : 2 ≤ h
  X : QP Qbar
  [curve : X.AffCurve]
  x : X.Seat
  π : X ⟶ Y
  see : ∀ e, Injective (π.pullHOne e)

abbrev pointOf (v : meshAlg.V) := arch (placeAlg v)

namespace Strait
variable {h : ℕ} {Y : QP Qbar} (A B : Strait h Y)
variable {i j n : ℕ} {v : meshAlg.V}

attribute [instance] curve

include A in
lemma one : 1 ≤ h := by
  have := A.two
  omega

abbrev pt (v) := A.x.tip (pointOf v)

abbrev raw := A.X.path placeAlg h A.x A.x

abbrev head (v) : A.raw v →ₗ[ℚ] A.X.rudder v := Sing.head _ A.one

abbrev project (v) : A.X.rudder v →ₗ[ℚ] Y.rudder v := (A.π.pullHOne (pointOf v)).dualMap

abbrev bearing := QP.bearing A.π A.x A.one

lemma head_two (x : A.raw v) (xl : x ∈ lie) :
    A.head v x = 0 ↔ x ∈ length 2 :=
  (A.X.exact_head _ (A.pt v) A.one).2 x ((mem_length_one x).mp (lie_one xl))

lemma head_euler (x : A.raw v) : A.head v (euler x) = A.head v x := by
  have hp : x - aug x • 1 ∈ length 1 := by
    rw [mem_length_one,map_sub,map_smul]
    rw [← cls_refl, aug_cls, smul_eq_mul,mul_one,sub_self]
  have e := Sing.head_length (A.pt v) A.one _ (euler_short hp)
  rw [map_sub,map_sub,map_sub,map_smul,map_smul,euler_one,map_zero,smul_zero,sub_zero,
    map_sub,map_smul,Sing.head_one,
    smul_zero,sub_zero,sub_eq_zero] at e
  exact e

lemma bearing_euler (x : A.raw v) : A.bearing v (euler x) = A.bearing v x :=
  congrArg (A.project v) (A.head_euler _)

lemma project_onto (v) : Surjective (A.project v) :=
  LinearMap.dualMap_surjective_iff.mpr (A.see _)

lemma bearing_onto (v) : Surjective (A.bearing v) := by
  refine (A.project_onto v).comp (f := A.head v) ?_
  intro y
  obtain ⟨x,hx⟩ := (A.X.exact_head _ (A.pt v) A.one).1 (0,y)
  exact ⟨x,congrArg Prod.snd hx⟩

def tint (v) : Tint (A.pt v) h where
  second := lie ⊓ LinearMap.ker (A.bearing v)
  le_lie := inf_le_left
  contains {x y} hx hy := by
    refine ⟨br_lie hx hy,?_⟩
    change A.project v (A.head v (br x y)) = 0
    rw [(A.head_two _ (br_lie hx hy)).mpr (br_length (lie_one hx) (lie_one hy)),map_zero]

abbrev F (i : ℕ) (v) : Submodule ℚ (A.raw v) := (A.tint v).W i

lemma F_two (v) : A.F 2 v = lie ⊓ LinearMap.ker (A.bearing v) := (A.tint v).two

lemma stable_bilinear {G : Mesh} {X Y Z : Cord G} {f s t} (hf : X.Pair Y Z f)
    (hs : X.Stable s) (ht : Y.Stable t) :
    Z.Stable (fun v => Submodule.map₂ (f v) (s v) (t v)) := by
  let g v := TensorProduct.lift ((f v).compl₁₂ (s v).subtype (t v).subtype)
  have e v : Submodule.map₂ (f v) (s v) (t v) = LinearMap.range (g v) := by
    refine le_antisymm (Submodule.map₂_le.mpr (fun x hx y hy =>
      ⟨⟨x,hx⟩ ⊗ₜ ⟨y,hy⟩,TensorProduct.lift.tmul ..⟩)) ?_
    rintro _ ⟨z,rfl⟩
    induction z with
    | add _ _ i j => rw [map_add]; exact add_mem i j
    | tmul x y =>
      rw [show g v (x ⊗ₜ y) = f v x.val y.val from TensorProduct.lift.tmul ..]
      exact Submodule.map₂_le.mp le_rfl _ x.property _ y.property
  simp_rw [e]
  exact (hf.compl₁₂ hs.subtype ht.subtype).lift.range

lemma raw_bracket : A.raw.Pair A.raw A.raw (fun _ => br) := by
  have h := A.X.path_comp placeAlg h A.x A.x A.x
  exact (h.curry.sub h.flip.curry).uncurry


lemma stable_F (i) : A.raw.Stable (A.F i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i 1 with hi|hi
    · rw [show A.F i = fun _ => lie from funext (fun v => (A.tint v).low hi)]
      exact A.X.path_lie ..
    rcases (show 2 ≤ i from hi).eq_or_lt with rfl|hi
    · rw [funext (A.F_two)]
      exact (A.X.path_lie ..).inf (bearing_hom ..).ker
    rw [show A.F i = (fun v => ⨆ t : Fork i, Submodule.map₂ br (A.F t.i v) (A.F t.j v))
      from funext fun v => (A.tint v).split hi]
    exact stable_iSup fun t => stable_bilinear A.raw_bracket (ih _ t.lt.1) (ih _ t.lt.2)

def slip : Drop A.raw (fun v => (A.F (h+1) v).comap euler) :=
  drop ((A.stable_F _).comap (A.X.path_euler ..))

abbrev L := A.slip.obj

def p (v) : A.raw v →ₗ[ℚ] A.L v := A.slip.p v

lemma hom : A.raw.Hom A.L A.p := A.slip.hom

lemma onto (v) : Surjective (A.p v) := A.slip.onto _

lemma p_zero (x) : A.p v x = 0 ↔ euler x ∈ A.F (h+1) v := A.slip.zero _ _

lemma p_euler (x) : A.p v (euler x) = A.p v x := by
  rw [← sub_eq_zero,← map_sub,p_zero,map_sub,euler_eq (euler_lie _),sub_self]
  exact zero_mem _


def bracket (v) : A.L v →ₗ[ℚ] A.L v →ₗ[ℚ] A.L v :=
  dropThrough₂ (A.onto v) (A.onto v) ((br.compl₁₂ euler euler).compr₂ (A.p v))

lemma bracket_p (x y) :
    A.bracket v (A.p v x) (A.p v y) = A.p v (br (euler x) (euler y)) := by
  refine drop_apply₂ (A.onto v) (A.onto v)
    ((br.compl₁₂ euler euler).compr₂ (A.p v)) ?_ x y
  intro x y k
  change A.p v (br (euler x) (euler y)) = 0
  rw [p_zero,euler_eq (br_lie (euler_lie _) (euler_lie _))]
  rw [p_zero,p_zero] at k
  have low z : euler z ∈ (A.tint v).W 0 := by
    rw [(A.tint v).low (by decide)]
    exact euler_lie z
  rcases k with k|k
  · exact (A.tint v).bracket (i := h+1) (j := 0) k (low y)
  · exact zero_add (h+1) ▸ (A.tint v).bracket (low x) k

lemma p_br {x y : A.raw v} (hx : x ∈ lie) (hy : y ∈ lie) :
    A.p v (br x y) = A.bracket v (A.p v x) (A.p v y) := by
  rw [bracket_p,euler_eq hx,euler_eq hy]

def W (i) (v) := (A.F i v).map (A.p v)

lemma lift_iff {x : A.raw v} (hi : i ≤ h+1) (hx : x ∈ lie) :
    A.p v x ∈ A.W i v ↔ x ∈ A.F i v := by
  refine ⟨?_,fun k => ⟨_,k,rfl⟩⟩

  rintro ⟨y,hy,e⟩
  have k : A.p v (x-y) = 0 := by rw [map_sub,e,sub_self]
  rw [p_zero,euler_eq (sub_mem hx ((A.tint v).in_lie hy))] at k
  exact sub_add_cancel x y ▸ add_mem ((A.tint v).anti hi k) hy

lemma generate (hi : 3 ≤ i) (v) : A.W i v ≤
    ⨆ t : Fork i, Submodule.map₂ (A.bracket v) (A.W t.i v) (A.W t.j v) := by
  refine Submodule.map_le_iff_le_comap.mpr (((A.tint v).split_le hi _).mpr ?_)
  intro t x hx y hy
  rw [Submodule.mem_comap, A.p_br ((A.tint v).in_lie hx) ((A.tint v).in_lie hy)]
  exact Submodule.map₂_le.mp (le_iSup (fun (u : Fork i) =>
    Submodule.map₂ (A.bracket v) (A.W u.i v) (A.W u.j v)) t) _ ⟨_,hx,rfl⟩ _ ⟨_,hy,rfl⟩

@[instance_reducible]
def wake : Wake meshAlg h where
  L := A.L
  W := A.W
  stable i := (A.stable_F i).map A.hom
  anti := fun _ _ e v => Submodule.map_mono ((A.tint v).anti e)
  low v := by
    apply top_unique
    intro x _
    obtain ⟨x,rfl⟩ := A.onto v x
    refine ⟨_,?_,A.p_euler _⟩
    change euler x ∈ (A.tint v).W 1
    rw [Tint.one]
    exact euler_lie _
  high v := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    rw [Submodule.mem_bot,p_zero,euler_eq ((A.tint v).in_lie hx)]
    exact hx
  bracket := A.bracket
  pair := by
    have he := A.X.path_euler placeAlg h A.x
    apply A.hom.pair_of_surjective A.onto
    apply A.hom.pair_of_surjective₂ A.onto
    exact ((A.raw_bracket.compl₁₂ he he).compr₂ A.hom).congr_apply
      (fun _ x y => (A.bracket_p x y).symm)
  alt v x := by
    obtain ⟨x,rfl⟩ := A.onto v x
    rw [bracket_p,br_self,map_zero]
  respect := by
    rintro v i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,(A.tint v).bracket hx hy,A.p_br ((A.tint v).in_lie hx) ((A.tint v).in_lie hy)⟩
  gen _ hi := A.generate hi

abbrev Gr := A.wake.Gr

def symbol (i v) : A.F i v →ₗ[ℚ] A.Gr i v :=
  A.wake.gr i v ∘ₗ (A.p v).restrict (fun _ hx => ⟨_,hx,rfl⟩)

lemma symbol_onto (i v) : Surjective (A.symbol i v) := by
  intro x
  obtain ⟨⟨_,y,hy,rfl⟩,rfl⟩ := A.wake.onto _ _ x
  exact ⟨⟨y,hy⟩,rfl⟩

lemma symbol_zero (hi : i ≤ h) (x : A.F i v) :
    A.symbol i v x = 0 ↔ x.val ∈ A.F (i+1) v :=
  (A.wake.gr_zero _).trans (A.lift_iff (Nat.succ_le_succ hi) ((A.tint v).in_lie x.property))

lemma join_symbol (e : i+j=n) (x : A.F i v) (y : A.F j v) :
    A.wake.join e v (A.symbol i v x) (A.symbol j v y) =
      A.symbol n v ⟨br x.val y.val,e ▸ (A.tint v).bracket x.property y.property⟩ := by
  simp only [symbol,LinearMap.comp_apply,Wake.join_gr]
  exact congrArg _ (Subtype.ext (A.p_br ((A.tint v).in_lie x.property)
    ((A.tint v).in_lie y.property)).symm)


def stem (v) : A.raw v →ₗ[ℚ] A.Gr 1 v :=
  A.wake.gr 1 v ∘ₗ (A.p v).codRestrict _ (fun x => by rw [A.wake.low]; trivial)

lemma stem_zero (x) : A.stem v x = 0 ↔ A.bearing v x = 0 := by
  simp only [stem,LinearMap.comp_apply,A.wake.gr_zero,LinearMap.codRestrict_apply]
  have hi := A.one
  change A.p v x ∈ A.W 2 v ↔ _
  rw [← A.p_euler, A.lift_iff (by omega) (euler_lie _),F_two,
    Submodule.mem_inf, and_iff_right (euler_lie x), LinearMap.mem_ker,
    bearing_euler]
  rfl

def handle (v) : Y.rudder v →ₗ[ℚ] A.Gr 1 v :=
  dropThrough (A.bearing_onto v) (A.stem v)

lemma handle_stem (x) : A.handle v (A.bearing v x) = A.stem v x :=
  drop_apply (A.bearing_onto v) _ (fun _ => (A.stem_zero _).mpr) x

lemma handle_p (x) (hx) :
    A.handle v (A.bearing v x) = A.wake.gr 1 v ⟨A.p v x,hx⟩ :=
  drop_apply (A.bearing_onto v) _ (fun _ => (A.stem_zero _).mpr) x

lemma handle_symbol (x : A.F 1 v) :
    A.handle v (A.bearing v x.val) = A.symbol 1 v x :=
  A.handle_p _ _

lemma hom_handle : Y.rudder.Hom (A.Gr 1) A.handle := by
  apply (bearing_hom A.π A.x A.one).of_surjective A.bearing_onto
  have hs : A.raw.Hom (A.Gr 1) A.stem :=
    (A.wake.hom_gr 1).comp (A.hom.codRestrict (A.wake.stable 1)
      (fun _ _ => by rw [A.wake.low]; trivial))
  exact hs.congr_apply (fun _ x => (A.handle_stem x).symm)

lemma onto_handle (v) : Surjective (A.handle v) := by
  intro y
  obtain ⟨x,rfl⟩ := A.symbol_onto _ _ y
  exact ⟨_,A.handle_symbol x⟩

lemma injective_handle (v) : Injective (A.handle v) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := A.bearing_onto v x
  rw [handle_stem,stem_zero]
  exact id


def omegaForm (v) : Y.rudder v →ₗ[ℚ] Y.rudder v →ₗ[ℚ] A.Gr 2 v :=
  (A.wake.join rfl v).compl₁₂ (A.handle v) (A.handle v)

lemma form_alt (x : Y.rudder v) : A.omegaForm v x x = 0 :=
  A.wake.join_self _ _

lemma pair_form : Y.rudder.Pair Y.rudder (A.Gr 2) A.omegaForm :=
  (A.wake.pair_join rfl).compl₁₂ A.hom_handle A.hom_handle

lemma form_br {x y : A.raw v} (hx : x ∈ lie) (hy : y ∈ lie) (k) :
    A.omegaForm v (A.bearing v x) (A.bearing v y) = A.symbol 2 v ⟨br x y,k⟩ := by
  have f : A.F 1 v = lie := (A.tint v).one
  change A.wake.join rfl v (A.handle v _) (A.handle v _) = _
  have s (z : A.raw v) (h : z ∈ lie) : A.handle v (A.bearing v z) = A.symbol 1 v ⟨z,f.symm ▸ h⟩ :=
    A.handle_symbol ⟨z,f.symm ▸ h⟩
  rw [s x hx,s y hy]
  exact A.join_symbol _ _ _

end Strait
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
