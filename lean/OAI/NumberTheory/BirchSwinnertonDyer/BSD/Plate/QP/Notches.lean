module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BaseEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Complement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ehresmann
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.CodimOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

/-! # Removing points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory


open AlgebraicGeometry Common Function
open scoped Common.Analytic

namespace QP
variable {R S : Type} [CommRing R] [CommRing S]

/-- A point gap. -/
structure Bead (R : Type) [CommRing R] where
  X : QP R
  dim : X.Dim 1
  pt : trivial R ⟶ X
  U : QP R
  j : U ⟶ X
  away : Complement pt j

namespace Bead
variable (B C : Bead R)

open Sing

abbrev line (s : R →+* ℂ) := (B.j.relB s ℚ).slice 2

abbrev δ (s : R →+* ℂ) : B.U.hOne s →ₗ[ℚ] B.line s :=
  (bRelIn (B.j.cont s) ℚ).sliceMapQ 1 2 rfl

variable (s : R →+* ℂ)

private lemma codim : ClosedCodim B.pt 1 := point_codim B.dim _

private lemma unit :
    Module.finrank ℚ (B.line s) = 1 ∧
      ∀ (z : (B.j.relB s ℚ)), (B.j.relB s ℚ).Deg 2 z := by
  let t (B : Bead R) : ℚ →ₗ[ℚ] B.j.relB s ℚ :=
    ((B.codim.purity B.away s ℚ).toAddMonoidHom.comp (bCnst _ _)).toRatLinearMap
  have tb B : Bijective (t B) :=
    letI : Unique ((trivial R).pt s) := inferInstanceAs (Unique Unit)
    (B.codim.purity_bijective B.away s ℚ).comp
      ⟨bCnst_injective _ _, bCnst_surjective _ _⟩
  have d (B : Bead R) (z : (B.j.relB s ℚ)) : (B.j.relB s ℚ).Deg 2 z := by
    obtain ⟨x,rfl⟩ := (tb B).surjective z
    exact (B.codim.purity B.away s ℚ).deg (deg_bCnst _ x)
  let u (B : Bead R) := (t B).codRestrict ((B.j.relB s ℚ).sliceSubmodule ℚ 2)
    (fun _ => d B _)
  have ub B : Bijective (u B) := by
    refine ⟨fun _ _ h => (tb B).1 (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨z,hz⟩ := (tb B).2 x.1
    exact ⟨z,Subtype.ext hz⟩
  exact ⟨(LinearEquiv.ofBijective _ (ub B)).symm.finrank_eq.trans (Module.finrank_self _), d B⟩

private lemma les : DG.LES (bRelOut (B.j.cont s) ℚ) (B.j.B s ℚ) (bRelIn (B.j.cont s) ℚ) :=
  (pull (B.j.cont s) ℚ).fiber_les

lemma pull_inj : Injective (B.j.pullHOne s) := by
  have v : (B.j.relB s ℚ).Vanishes (1-0) := by
    have d := (unit B s).2
    intro x dx
    exact dx.symm.trans ((d x).eq_zero (by decide))
  exact DG.injective_sliceMap_of_exact (B.les s).middle v 1 rfl

lemma exact_δ : Exact (B.j.pullHOne s) (B.δ s) :=
  DG.exact_sliceMap (B.les s).right 1 1 2 rfl rfl
abbrev project : B.line s →ₗ[ℚ] (B.X.B s ℚ).slice 2 :=
  (bRelOut (B.j.cont s) ℚ).sliceQ 2

lemma project_inj (p : B.X.Proj) : Injective (B.project s) := by
  have h : Injective (bRelOut (B.j.cont s) ℚ) := by
    let : Unique ((trivial R).pt s) := inferInstanceAs (Unique Unit)
    intro x y eq
    obtain ⟨u,rfl⟩ := (B.codim.purity_bijective B.away s ℚ).2 x
    obtain ⟨v,rfl⟩ := (B.codim.purity_bijective B.away s ℚ).2 y
    obtain ⟨a,rfl⟩ := bCnst_surjective _ _ u
    obtain ⟨b,rfl⟩ := bCnst_surjective _ _ v
    rw [ClosedCodim.out_purity, ClosedCodim.out_purity] at eq
    replace eq := congrArg (B.X.trace p s ℚ) eq
    rw [trace_gysin_point _ p B.dim, trace_gysin_point _ p B.dim] at eq
    rw [eq]
  intro _ _ e
  exact Subtype.ext (h (congrArg Subtype.val e))

lemma onto (p : B.X.Proj) : Surjective (B.j.pullHOne s) := by
  have h : Exact (B.δ s) (B.project s) :=
    DG.exact_sliceMap (B.les s).left 1 2 2 rfl rfl
  intro x
  exact ((B.exact_δ s x).mp ((B.project_inj s p)
    ((h.apply_apply_eq_zero x).trans (map_zero _).symm)))

lemma bound :
    Module.finrank ℚ (B.U.hOne s) ≤ Module.finrank ℚ (B.X.hOne s) + 1 := by
  by_cases h : 0 < Module.finrank ℚ (B.U.hOne s)
  case neg => omega
  have : FiniteDimensional ℚ (B.U.hOne s) := FiniteDimensional.of_finrank_pos h
  have : FiniteDimensional ℚ (B.X.hOne s) :=
    FiniteDimensional.of_injective _ (B.pull_inj s)
  rw [← (B.δ s).finrank_range_add_finrank_ker, (B.exact_δ s).linearMap_ker_eq]
  have : FiniteDimensional ℚ (B.line s) :=
    FiniteDimensional.of_finrank_pos (by rw [(B.unit s).1];decide)
  rw [add_comm]
  exact add_le_add (LinearMap.finrank_range_le _) (le_trans (Submodule.finrank_le _) (B.unit s).1.le)

end Bead

abbrev Hom.sign {X : QP R} (p : trivial R ⟶ X) (a : R →+* S) : X.space.pt a :=
  p.hom.app a ()

/-- Sections for punctures and a basepoint. -/
structure Notches (X : QP R) (I : Type) where
  pins : Option I → (trivial R ⟶ X)
  distinct {K : Type} [Field K] (a : R →+* K) :
    Injective (fun i => (pins i).sign a)
  dim : X.Dim 1

namespace Notches
variable {X : QP R} {I : Type} [Finite I] (N : Notches X I)

abbrev pin (i : I) := N.pins (some i)

abbrev bc (a : R →+* S) : Notches (X.bc a) I where
  pins i := (N.pins i).bc a
  distinct b := N.distinct (b.comp a)
  dim := N.dim.bc a

omit [Finite I] in
def Clear (s : Set I) {a : R →+* S} (x : X.space.pt a) : Prop :=
  ∀ i ∈ s, ∀ {K : Type} [Field K] (b : S →+* K),
    X.space.map b rfl x ≠ (N.pin i).sign (b.comp a)

private lemma boundary (s : Set I) :
    ∃ b : Boundary X, ∀ {K : Type} [Field K] {a : R →+* K} (x : X.space.pt a),
      b.openSub.contains x ↔ ∀ i ∈ s, x ≠ (N.pin i).sign a := by
  choose c reg cuts using fun i : s => (point_codim N.dim (N.pin i)).exists_cut
  have zero (i : s) {K} [Field K] {a : R →+* K} (x : X.space.pt a) :
      (c i).Zero x ↔ x = (N.pin i).sign a := by
    constructor
    · intro hz
      obtain ⟨⟨⟩,e⟩ := ((cuts i).range _).mpr (fun _ => hz)
      exact e.symm
    · rintro rfl
      exact ((cuts i).range _).mp ⟨(),rfl⟩ ()
  have cross : Cross c := by
    constructor
    intro K _ a x
    by_cases h : ∀ i, ¬(c i).Zero x
    · exact .trivial h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine CrossAt.of_select (fun _ : Unit => i) (fun j hj => ⟨(),?_⟩)
      ((Cut.single_at ..).mpr ((reg i).atPt x))
    exact Subtype.ext (Option.some.inj
      (N.distinct a (((zero i x).mp hi).symm.trans ((zero j x).mp hj))))
  refine ⟨{I := s, cut := c, cross := cross}, ?_⟩
  intro K _ a x
  change (∀ i : s, (c i).Good x) ↔ _
  simp only [Cut.field, zero, Subtype.forall, Ne]


private lemma via_boundary (s : Set I) :
    ∃ b : Boundary X, (∀ {T : Type} [CommRing T] {a : R →+* T} (x : X.space.pt a),
      N.Clear s x ↔ b.openSub.contains x) ∧
      (∀ {K : Type} [Field K] {a : R →+* K} (x : X.space.pt a),
      b.openSub.contains x ↔ ∀ i ∈ s, x ≠ (N.pin i).sign a) := by
  obtain ⟨b,h⟩ := N.boundary s
  refine ⟨b, ?_, h⟩
  intro T _ a x
  rw [b.openSub.contains_iff, ← GeoOps.probe_field]
  exact ⟨fun hx _ _ e => (b.openSub.contains_local _).mp ((h _).mpr fun i hi => hx i hi e),
    fun hx i hi _ _ e => (h _).mp ((b.openSub.contains_local _).mpr (hx e)) i hi⟩

@[instance_reducible]
def region (s : Set I) : X.space.OpenSub where
  contains := N.Clear s
  definesOpen := by
    obtain ⟨b,h,_⟩ := N.via_boundary s
    exact ⟨_,fun x => (h x).trans (b.openSub.contains_iff x)⟩

lemma clear_field {K} [Field K] {a : R →+* K} (x : X.space.pt a) (s : Set I) :
    N.Clear s x ↔ ∀ i ∈ s, x ≠ (N.pin i).sign a := by
  obtain ⟨_,h,g⟩ := N.via_boundary s
  exact (h x).trans (g x)

private lemma region_eq (s : Set I) : ∃ b : Boundary X, N.region s = b.openSub := by
  obtain ⟨b,h,_⟩ := N.via_boundary s
  exact ⟨b,Sch.OpenSub.ext h⟩

instance region_aff (s) : IsAffineHom (N.region s).ι.scheme.left := by
  obtain ⟨b,e⟩ := N.region_eq s
  rw [e]
  infer_instance

abbrev gap (s : Set I) := X.onOpen (N.region s) inferInstance

abbrev into (s : Set I) : N.gap s ⟶ X := X.incl _ _

instance op (s : Set I) : IsOpenImmersion (N.into s).hom.scheme.left :=
  (realizes_incl ..).isOpen

instance aff (s : Set I) : IsAffineHom (N.into s).hom.scheme.left := N.region_aff s

lemma woven (p : X.Proj) (s : Set I) : (N.gap s).Woven := by
  obtain ⟨b,e⟩ := N.region_eq s
  refine Boundary.Complement.woven (D := b) (j := N.into s) ?_ p
  unfold Boundary.Complement
  rw [← e]
  exact realizes_incl ..

/-- Lift testing on all field-valued points. -/
@[instance_reducible]
def lift {Z : QP R} {s} (f : Z ⟶ X)
    (h : ∀ {K} [Field K] {a : R →+* K} (x : Z.space.pt a), ∀ i ∈ s,
      f.hom.app a x ≠ (N.pin i).sign a) :
    Z ⟶ N.gap s :=
  ⟨(N.region s).lift f.hom (fun x i hi _ _ b =>
    ne_of_eq_of_ne (point_naturality f.hom (show Z.space.map b rfl x = _ from rfl))
      (h _ i hi))⟩

lemma apart {s} {K} [Field K] {a : R →+* K} (x : (N.gap s).space.pt a) :
    ∀ i ∈ s, x.val ≠ (N.pin i).sign a :=
  (N.clear_field _ _).mp x.property

abbrev center (s) : trivial R ⟶ N.gap s :=
  N.lift (N.pins none) (by
    rintro K _ a ⟨⟩ i _ e
    cases N.distinct a e)

abbrev fill {s t} (h : t ⊆ s) : N.gap s ⟶ N.gap t :=
  N.lift (N.into s) (fun x i hi => N.apart x i (h hi))

abbrev point {s} (i : I) (hi : i ∉ s) : trivial R ⟶ N.gap s :=
  N.lift (N.pin i) (by
    rintro K _ a ⟨⟩ j hj e
    exact hi ((Option.some.inj (N.distinct a e)) ▸ hj))

abbrev sch {Y Z : QP R} (f : Y ⟶ Z) := f.hom.scheme.left

lemma sch_comp {X Y Z : QP R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sch f ≫ sch g = sch (f ≫ g) := by
  rw [sch, sch, ← Over.comp_left, ← Sch.scheme_comp]
  rfl

instance fill_open {s t : Set I} (h : t ⊆ s) :
    IsOpenImmersion (N.fill h).hom.scheme.left := by
  have : IsOpenImmersion ((N.fill h).hom.scheme.left ≫ (N.into t).hom.scheme.left) := by
    rw [sch_comp]
    exact N.op s
  exact IsOpenImmersion.of_comp _ (N.into t).hom.scheme.left

abbrev bead (s : Set I) (i : I) (hi : i ∈ s) : Bead R where
  U := N.gap s
  X := N.gap (s \ {i})
  dim := N.dim.of_etale (N.into _)
  j := N.fill Set.sdiff_subset
  pt := N.point i (fun h => h.2 rfl)
  away := by
    refine ⟨(point_codim (N.dim.of_etale (N.into _)) _).closed, inferInstance, ?_⟩
    intro K _ a x
    constructor
    · rintro ⟨y,rfl⟩ ⟨⟨⟩,e⟩
      exact N.apart y i hi (congrArg Subtype.val e.symm)
    intro h
    refine ⟨⟨x.val,(N.clear_field _ _).mpr ?_⟩,rfl⟩
    intro k hk
    by_cases he : k = i
    · subst k
      exact fun e => h ⟨(),Subtype.ext e.symm⟩
    exact N.apart x k ⟨hk,he⟩

variable (a : R →+* ℂ)

lemma into_empty : Bijective ((N.into ∅).pullHOne a) := by
  let g : X ⟶ N.gap ∅ := N.lift (𝟙 X) (by rintro _ _ _ _ i ⟨⟩)
  have hg := Hom.pullHOne_comp (N.into ∅) g a
  have gh := Hom.pullHOne_comp g (N.into ∅) a
  rw [show N.into ∅ ≫ g = 𝟙 _ from rfl, Hom.pullHOne_id] at hg
  rw [show g ≫ N.into ∅ = 𝟙 _ from rfl, Hom.pullHOne_id] at gh
  have l : LeftInverse (g.pullHOne a) ((N.into ∅).pullHOne a) :=
    fun _ => DFunLike.congr_fun gh.symm _
  have r : RightInverse (g.pullHOne a) ((N.into ∅).pullHOne a) :=
    fun _ => DFunLike.congr_fun hg.symm _
  exact ⟨l.injective, r.surjective⟩


lemma bead_comp {s : Set I} (i : I) (hi : i ∈ s) :
    (N.into s).pullHOne a =
      (N.bead s i hi).j.pullHOne a ∘ₗ (N.into (s \ {i})).pullHOne a := by
  have eq : N.into s = (N.bead s i hi).j ≫ N.into _ := rfl
  rw [eq, Hom.pullHOne_comp]

lemma into_inj (s : Set I) : Injective ((N.into s).pullHOne a) := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact (N.into_empty a).1
    have lt : s \ {i} < s := ⟨Set.sdiff_subset, fun h => (h hi).2 rfl⟩
    rw [N.bead_comp a i hi]
    exact (Bead.pull_inj ..).comp (ih _ lt)

abbrev single (i : I) : Bead R where
  X := X
  U := N.gap {i}
  dim := N.dim
  pt := N.pin i
  j := N.into _
  away := by
    refine ⟨(point_codim N.dim _).closed, inferInstance, ?_⟩
    intro K _ a x
    constructor
    · rintro ⟨y,rfl⟩ ⟨⟨⟩,e⟩
      exact N.apart y i rfl e.symm
    intro h
    refine ⟨⟨x,(N.clear_field _ _).mpr ?_⟩,rfl⟩
    rintro _ rfl e
    exact h ⟨(),e.symm⟩

lemma bound (p : X.Proj) (s : Set I) (hs : s.Nonempty) :
    Module.finrank ℚ ((N.gap s).hOne a) + 1 ≤ Module.finrank ℚ (X.hOne a) + s.ncard := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    obtain ⟨i,hi⟩ := hs
    by_cases hs : s = {i}
    · subst s
      let e := LinearEquiv.ofBijective ((N.into {i}).pullHOne a)
        ⟨N.into_inj a _,(N.single i).onto a p⟩
      rw [e.finrank_eq, Set.ncard_singleton]
    have lt : s \ {i} < s := ⟨Set.sdiff_subset, fun h => (h hi).2 rfl⟩
    have ne : (s \ {i}).Nonempty := Set.sdiff_nonempty.mpr
      (fun h => hs (h.antisymm (Set.singleton_subset_iff.mpr hi)))
    have e := ih _ lt ne
    rw [Set.ncard_sdiff_singleton_of_mem hi] at e
    apply le_trans (Nat.add_le_add_right ((N.bead s i hi).bound a) _)
    exact le_trans (Nat.add_le_add_right e _) (by
      rw [add_assoc, Nat.sub_add_cancel ((show s.Nonempty from ⟨i,hi⟩).ncard_pos)])

end Notches
end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
