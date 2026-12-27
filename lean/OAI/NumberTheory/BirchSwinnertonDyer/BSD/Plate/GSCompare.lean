module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Flexible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Map.ClosedKer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.ClosedSES.RClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-!
# Comparison by derived sections

On good spaces (metrizable and strongly locally contractible) the
constant-sheaf derived theory and Sing compare via GS.

Also Mayer–Vietoris properties of CS and Sing.
-/

section

/-!
# Mayer–Vietoris for RΓ

The pre-resolution sheaves over a cover are identified on corresponding
stalks. The MV sequence is **short exact** on RΓ, not just a triangle.
-/

open Topology Filter

namespace Sheaf

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {p : CMap Y X} {q : CMap Z X} {i : CMap W Y} {j : CMap W Z}
  {A : Sheaf X} {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf W}
  {u : A.Map p B} {v : A.Map q C} {r : B.Map i D} {s : C.Map j D}

section Open

/-!
For an open cover, restrictions are stalk isos even after resolving.
This reduces to gluing of sections; we state a variant allowing
a square once surjectivity on sections holds.
-/

theorem ses_Γ_open (comm : ∀ a, r.Γ (u.Γ a) = s.Γ (v.Γ a))
    (cover : Set.range p ∪ Set.range q = Set.univ)
    (overlap : p ⁻¹' Set.range q ⊆ Set.range i)
    (hp : IsOpen (Set.range p)) (hq : IsOpen (Set.range q))
    (hu : u.Injective) (hv : v.Injective) (hr : r.Injective)
    (su : Function.Surjective u.Γ) (sv : Function.Surjective v.Γ)
    (sr : Function.Surjective r.Γ) :
    DG.SES (u.Γ.prod v.Γ) (r.Γ.coprod (-s.Γ)) := by
  classical
  have cov (x : X) : x ∈ Set.range p ∨ x ∈ Set.range q := by
    rw [← Set.mem_union, cover]; trivial
  refine DG.ses_square_iff.mpr ⟨?_,?_,?_⟩
  · intro a e f
    refine Γ.ext (fun x => ?_)
    rcases cov x with ⟨y,rfl⟩|⟨z,rfl⟩
    · apply hu y
      rw [Γ.zero_apply, map_zero]
      exact DFunLike.congr_fun e y
    · apply hv z
      rw [Γ.zero_apply, map_zero]
      exact DFunLike.congr_fun f z
  · intro b c
    refine ⟨?_, by rintro ⟨a,rfl,rfl⟩; exact comm a⟩
    obtain ⟨b,rfl⟩ := su b
    obtain ⟨c,rfl⟩ := sv c
    intro h
    rw [← comm] at h
    have agree (x) (xp : x ∈ Set.range p) (xq : x ∈ Set.range q) : b x = c x := by
      obtain ⟨y,rfl⟩ := xp
      obtain ⟨w,rfl⟩ := @overlap y xq
      exact hu (i w) (hr w (DFunLike.congr_fun h w))
    let a := fun x => if x ∈ Set.range p then b x else c x
    have ab (x) (hx : x ∈ Set.range p) : a x = b x := _root_.ite_eq_left hx
    have ac (x) (hx : x ∈ Set.range q) : a x = c x := by
      exact (if h : x ∈ Set.range p then (ab x h).trans (agree x h hx) else _root_.ite_eq_right h)
    have g (x) : A.Good x a := by
      rcases cov x with h|h
      · exact (b.good x).congr (eventually_of_mem (hp.mem_nhds h) (fun y hy => (ab y hy).symm))
      · exact (c.good x).congr (eventually_of_mem (hq.mem_nhds h) (fun y hy => (ac y hy).symm))
    have j : DG.Joint A.stalk a := by
      rw [← add_sub_cancel ⇑b a]
      exact b.joint.add ((c.joint.sub b.joint).mono fun x => by
        rcases cov x with h|h
        · right; rw [Pi.sub_apply, ab x h, sub_self]
        · left; rw [Pi.sub_apply, Pi.sub_apply, ac x h])
    exact ⟨Γ.mk a g j, Γ.ext (fun y => congrArg (u y) (ab _ ⟨_, rfl⟩)),
      Γ.ext (fun z => congrArg (v z) (ac _ ⟨_, rfl⟩))⟩
  · intro d
    obtain ⟨b,rfl⟩ := sr d
    exact ⟨b,0, by rw [map_zero, sub_zero]⟩

/-- MV short exact sequence on RΓ, open cover.
The last side need only complete a commutative square. See
`Map.RΓ_comm'` for a criterion. -/
theorem ses_RΓ_open (comm : ∀ a, r.RΓ (u.RΓ a) = s.RΓ (v.RΓ a))
    (cover : Set.range p ∪ Set.range q = Set.univ)
    (overlap : Set.range i = p ⁻¹' Set.range q)
    (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q) (hi : IsOpenEmbedding i)
    (hu : u.Bijective) (hv : v.Bijective) (hr : r.Bijective) :
    DG.SES (u.RΓ.prod v.RΓ) (r.RΓ.coprod (-s.RΓ)) :=
  ses_Γ_open comm cover overlap.ge hp.isOpen_range hq.isOpen_range
    (hu.R_of_local hp.isLocalHomeomorph).injective
    (hv.R_of_local hq.isLocalHomeomorph).injective
    (hr.R_of_local hi.isLocalHomeomorph).injective
    (hu.surjective.RΓ_of_injective hp.injective)
    (hv.surjective.RΓ_of_injective hq.injective)
    (hr.surjective.RΓ_of_injective hi.injective)

end Open

section Closed

/-!
For a closed cover, use the short exact sequences of restriction to
the second piece. The kernel sheaf is supported on the first piece,
so resolution commutes with restricting this kernel.
-/

private theorem ses_square {A B C D K L : DG}
    {u : A.Hom B} {v : A.Hom C} {r : B.Hom D} {s : C.Hom D} {i : K.Hom A} {j : L.Hom B}
    (comm : ∀ a, r (u a) = s (v a)) (ses : DG.SES i v) (ses' : DG.SES j r)
    (e : K.Hom L) (sq : ∀ x, u (i x) = j (e x)) (he : Function.Bijective e) :
    DG.SES (u.prod v) (r.coprod (-s)) := by
  refine DG.ses_square_iff.mpr ⟨?_,?_,?_⟩
  · intro a h h'
    obtain ⟨x,rfl⟩ := (ses.exact a).mp h'
    rw [sq] at h
    have : x = 0 := he.injective (ses'.injective (by simpa using h))
    rw [this, map_zero]
  · intro b c
    refine ⟨?_, by rintro ⟨a,rfl,rfl⟩; exact comm a⟩
    intro h
    obtain ⟨a,rfl⟩ := ses.surjective c
    obtain ⟨y,hy⟩ := (ses'.exact (b - u a)).mp (by rw [map_sub, h, comm, sub_self])
    obtain ⟨x,rfl⟩ := he.surjective y
    exact ⟨i x+a, by rw [map_add, sq, hy, sub_add_cancel],
      by rw [map_add, ses.zero, zero_add]⟩
  · intro d
    obtain ⟨b,rfl⟩ := ses'.surjective d
    exact ⟨b,0, by simp⟩

private theorem ker_iff (hp : IsClosedEmbedding p) (hu : u.Injective) (x a) :
    a ∈ u.closedKer hp x ↔ (x ∈ Set.range p → a = 0) := by
  by_cases hx : x ∈ Set.range p
  · obtain ⟨y,rfl⟩ := hx
    rw [u.mem_closedKer_at]
    exact (map_eq_zero_iff _ (hu y)).trans (imp_iff_right ⟨y,rfl⟩).symm
  · exact iff_of_true (u.mem_closedKer_miss hp hx) (fun e => (hx e).elim)

/-- MV short exact sequence on RΓ, closed cover.
The last side need only complete a commutative square. -/
theorem ses_RΓ_closed (comm : ∀ a, r.RΓ (u.RΓ a) = s.RΓ (v.RΓ a))
    (cover : Set.range p ∪ Set.range q = Set.univ)
    (overlap : Set.range i = p ⁻¹' Set.range q)
    (hp : IsClosedEmbedding p) (hq : IsClosedEmbedding q) (hi : IsClosedEmbedding i)
    (hu : u.Bijective) (hv : v.Bijective) (hr : r.Bijective) :
    DG.SES (u.RΓ.prod v.RΓ) (r.RΓ.coprod (-s.RΓ)) := by
  let K := v.closedKer hq
  let L := r.closedKer hi
  have ses : DG.SES K.ι.RΓ v.RΓ := (v.closedKer_closedSES hq hv.surjective).RΓZero
  have ses' : DG.SES L.ι.RΓ r.RΓ := (r.closedKer_closedSES hi hr.surjective).RΓZero
  have eqv (y a) : a ∈ K (p y) ↔ u y a ∈ L y := by
    unfold K L
    rw [ker_iff hq hv.injective, ker_iff hi hr.injective, overlap, Set.mem_preimage,
      map_eq_zero_iff _ (hu y).injective]
  let m : K.sheaf.Map p L.sheaf := u.subMap K L (fun y a => (eqv y a).mp)
  have bm : m.Bijective := by
    intro y
    constructor
    · intro a b e
      exact Subtype.ext ((hu y).injective (congrArg Subtype.val e))
    · rintro ⟨b,hb⟩
      obtain ⟨a,rfl⟩ := (hu y).surjective b
      exact ⟨⟨a,(eqv y a).mpr hb⟩, rfl⟩
  refine ses_square comm ses ses' m.RΓ
    (Map.RΓ_comm' _ _ _ _ (fun _ => rfl) (fun _ _ => rfl)) (bm.RΓ_of_closed hp ?_)
  intro x hx
  have hx' : x ∈ Set.range q :=
    (Set.mem_union x (Set.range p) (Set.range q)).mp (cover.symm ▸ Set.mem_univ x) |>.resolve_left hx
  constructor
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  have ha0 := (ker_iff hq hv.injective x a).mp ha hx'
  have hb0 := (ker_iff hq hv.injective x b).mp hb hx'
  exact Subtype.ext (ha0.trans hb0.symm)

end Closed

end Sheaf
end

open CategoryTheory Topology TopologicalSpace

section

variable {X Y Z W : TopCat.{0}}
  {p : Y ⟶ X} {q : Z ⟶ X} {i : W ⟶ Y} {j : W ⟶ Z}

private theorem pull_comm (T : Theory TopCat.{0}) (sq : i ≫ p = j ≫ q) (a) :
    T.pull i (T.pull p a) = T.pull j (T.pull q a) := by
  rw [← T.pull_comp, sq, T.pull_comp]

private theorem bicart_iff {T T' : Theory TopCat.{0}} (u : T.Hom T') (sq : i ≫ p = j ≫ q)
    (hx : (u.app X).QI) (hy : (u.app Y).QI) (hz : (u.app Z).QI) (hw : (u.app W).QI) :
    DG.Bicart (T.pull p) (T.pull q) (T.pull i) (T.pull j) ↔
    DG.Bicart (T'.pull p) (T'.pull q) (T'.pull i) (T'.pull j) :=
  DG.Bicart.equiv _ _ _ _
    (fun x => (u.natural _ x).symm) (fun x => (u.natural _ x).symm)
    (fun x => (u.natural _ x).symm) (fun x => (u.natural _ x).symm)
    (pull_comm T sq) (pull_comm T' sq) hx hy hz hw

namespace CS
variable (M : Type) [AddCommGroup M]

private theorem bijective_move (f : X ⟶ Y) :
    (Sheaf.constantMove M (CMap.top f)).Bijective :=
  fun _ => Function.bijective_id

theorem pull_surjective (f : X ⟶ Y) (hf : Function.Injective f) :
    Function.Surjective ((CS M).pull f) :=
  (bijective_move M f).surjective.RΓ_of_injective hf

variable (sq : i ≫ p = j ≫ q) (cover : Set.range p ∪ Set.range q = Set.univ)
  (overlap : Set.range i = p ⁻¹' Set.range q)
include sq cover overlap

theorem ses_open (hp : IsOpenEmbedding p)
    (hq : IsOpenEmbedding q) (hi : IsOpenEmbedding i) :
    DG.SES (((CS M).pull p).prod ((CS M).pull q))
      (((CS M).pull i).coprod (-((CS M).pull j))) := by
  have comm := pull_comm (CS M) sq
  simp only [pull_eq] at comm ⊢
  exact Sheaf.ses_RΓ_open comm cover overlap hp hq hi
    (bijective_move M _) (bijective_move M _) (bijective_move M _)

theorem bicart_open (hp : IsOpenEmbedding p)
    (hq : IsOpenEmbedding q) (hi : IsOpenEmbedding i) :
    DG.Bicart ((CS M).pull p) ((CS M).pull q) ((CS M).pull i) ((CS M).pull j) :=
  .of_ses (ses_open M sq cover overlap hp hq hi)

theorem ses_closed (hp : IsClosedEmbedding p)
    (hq : IsClosedEmbedding q) (hi : IsClosedEmbedding i) :
    DG.SES (((CS M).pull p).prod ((CS M).pull q))
      (((CS M).pull i).coprod (-((CS M).pull j))) := by
  have comm := pull_comm (CS M) sq
  simp only [pull_eq] at comm ⊢
  exact Sheaf.ses_RΓ_closed comm cover overlap hp hq hi
    (bijective_move M _) (bijective_move M _) (bijective_move M _)

theorem bicart_closed (hp : IsClosedEmbedding p)
    (hq : IsClosedEmbedding q) (hi : IsClosedEmbedding i) :
    DG.Bicart ((CS M).pull p) ((CS M).pull q) ((CS M).pull i) ((CS M).pull j) :=
  .of_ses (ses_closed M sq cover overlap hp hq hi)

end CS
end

namespace Sing.CoSheaf

section
variable (X : Type) [TopologicalSpace X] [MetrizableSpace X]
variable (M : Type) [AddCommGroup M]

theorem flexible (P : Set X → Prop) : (CoSheaf X M).Flexible P :=
  fun {v} _ => res_surjective v M

theorem flabby : (CoSheaf X M).Flabby := flexible X M _

end

variable {X : Type} [TopologicalSpace X] [MetrizableSpace X] [StronglyLocallyContractibleSpace X]
variable (v : Set X) [StronglyLocallyContractibleSpace v] (M : Type) [AddCommGroup M]

theorem subtype_Γ_qi : (subtype v M).Γ.QI := by
  have h : ((CoSheaf X M).restrict v).Flabby :=
    (flexible X M (fun _ => True)).pull (.subtype v) IsInducing.subtypeVal (fun _ _ => trivial)
  have hu : ∀ x, ((subtype v M) x).QI :=
    pull_qi (.subtype v) M
  exact Sheaf.Map.QI.Γ_flabby hu h (flabby _ _)

theorem toSub_qi : (toSub v M).QI := by
  rw [← (DG.Hom.qi_of_bijective _ (toΓ_bijective v M)).comp_left_iff]
  have : (toΓ v M).comp (toSub v M) = (subtype v M).Γ := DG.Hom.ext (toΓ_toSub v)
  rw [this]
  exact subtype_Γ_qi v M

end Sing.CoSheaf

namespace GS
open Sing

variable (M : Type) [AddCommGroup M]

theorem fromCS_qi (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :
    ((fromCS M).app X).QI := by
  rw [fromCS_app]
  exact Sheaf.Map.QI.RΓ (CoSheaf.cnst_qi M)

theorem fromSing_qi (X : TopCat.{0}) [MetrizableSpace X] :
    ((fromSing M).app X).QI := by
  rw [fromSing_app]
  have h : (CoSheaf X M).η.Γ.QI := by
    exact (CoSheaf.flabby X M).η
  exact h.comp (DG.Hom.qi_of_bijective _ (CoSheaf.toΓ_bijective X M))

end GS

namespace Sing

section
variable {X Y Z W : TopCat.{0}}
  [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z] [MetrizableSpace W]
  [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace Y]
  [StronglyLocallyContractibleSpace Z] [StronglyLocallyContractibleSpace W]

theorem bicart_iff_cs {p : Y ⟶ X} {q : Z ⟶ X} {i : W ⟶ Y} {j : W ⟶ Z}
    (M : Type) [AddCommGroup M] (sq : i ≫ p = j ≫ q) :
    DG.Bicart ((Sing M).pull p) ((Sing M).pull q) ((Sing M).pull i) ((Sing M).pull j) ↔
    DG.Bicart ((CS M).pull p) ((CS M).pull q) ((CS M).pull i) ((CS M).pull j) :=
  (bicart_iff (GS.fromSing M) sq
    (GS.fromSing_qi M X) (GS.fromSing_qi M Y)
    (GS.fromSing_qi M Z) (GS.fromSing_qi M W)).trans
    (bicart_iff (GS.fromCS M) sq
      (GS.fromCS_qi M X) (GS.fromCS_qi M Y)
      (GS.fromCS_qi M Z) (GS.fromCS_qi M W)).symm

end

variable {X : Type} [TopologicalSpace X] [MetrizableSpace X]
  [StronglyLocallyContractibleSpace X]

theorem MV.of_closed {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [StronglyLocallyContractibleSpace Y]
    [StronglyLocallyContractibleSpace Z] [StronglyLocallyContractibleSpace W]
    {p : Y → X} {q : Z → X} {i : W → Y} {j : W → Z}
    (sq : ∀ w, p (i w) = q (j w))
    (cover : Set.range p ∪ Set.range q = Set.univ)
    (overlap : Set.range i = p ⁻¹' Set.range q)
    (hp : IsClosedEmbedding p) (hq : IsClosedEmbedding q) (hi : IsClosedEmbedding i) :
    MV i j p q := by
  have hj := hq.isInducing.continuous_iff.mpr
    ((hp.continuous.comp hi.continuous).congr sq)
  refine .of_co hi.continuous hj hp.continuous hq.continuous sq ?_
  have sq' :
      TopCat.ofHom ⟨i,hi.continuous⟩ ≫ TopCat.ofHom ⟨p,hp.continuous⟩ =
      TopCat.ofHom ⟨j,hj⟩ ≫ TopCat.ofHom ⟨q,hq.continuous⟩ := by
    ext
    exact sq _
  have := hp.isEmbedding.metrizableSpace
  have := hq.isEmbedding.metrizableSpace
  have := hi.isEmbedding.metrizableSpace
  intro M _
  have h := (bicart_iff_cs M sq').mpr (CS.bicart_closed M sq' cover overlap hp hq hi)
  exact h

theorem MV.closed {u v : Set X}
    [StronglyLocallyContractibleSpace u] [StronglyLocallyContractibleSpace v]
    [StronglyLocallyContractibleSpace ↥(u ∩ v)]
    (hu : IsClosed u) (hv : IsClosed v) (cover : u ∪ v = Set.univ) :
    MV (Set.inclusion (Set.inter_subset_left (s := u) (t := v)))
      (Set.inclusion Set.inter_subset_right) Subtype.val Subtype.val := by
  refine .of_closed (fun _ => rfl) (by simpa) ?_
    hu.isClosedEmbedding_subtypeVal hv.isClosedEmbedding_subtypeVal ?_
  · rw [Set.range_inclusion, Subtype.range_val]
    ext x
    exact and_iff_right x.property
  · exact .inclusion _ ((hu.inter hv).preimage continuous_subtype_val)

end Sing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
