module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cut.Diff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cut.Intersections

/-!
# Normal crossings via tangent spaces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {I J : Type} {k : Type} [Field k]
variable {X Y Z : Sch R} {a : R →+* S} {b : R →+* T} {e : R →+* k}
variable {c d : Cut X} {C : I → Cut X}


open Sch Cut

/-- Normal crossings at a point: independent derivatives for the cuts
through the point. -/
def CrossAt (C : I → Cut X) (x : X.pt a) : Prop :=
  ∀ w : ∀ i, (C i).L.fiber x, ∃ v : X.Tangent x,
    ∀ i (h : (C i).Zero x), h.diff v = w i

/-- Normal crossings at every field point. -/
structure Cross (C : I → Cut X) : Prop where
  atPt {k : Type} [Field k] {e : R →+* k} (x : X.pt e) : CrossAt C x

namespace Cut

def RegularAt (c : Cut X) (x : X.pt a) : Prop :=
  ∀ h : c.Zero x, Function.Surjective h.diff

structure Regular (c : Cut X) : Prop where
  atPt {k : Type} [Field k] {e : R →+* k} (x : X.pt e) : c.RegularAt x

@[simp]
lemma single_at (c : Cut X) (x : X.pt a) : CrossAt c.single x ↔ c.RegularAt x := by
  constructor
  · intro h he z
    obtain ⟨v,hv⟩ := h (fun _ => z)
    exact ⟨v,hv () he⟩
  · intro h w
    by_cases he : c.Zero x
    · obtain ⟨v,hv⟩ := h he (w ())
      exact ⟨v,fun _ _ => hv⟩
    · exact ⟨0,fun _ hh => (he hh).elim⟩

@[simp]
lemma single_cross : Cross c.single ↔ c.Regular :=
  ⟨fun h => ⟨fun x => (single_at ..).mp (h.atPt x)⟩, fun h =>
    ⟨fun x => (single_at ..).mpr (h.atPt x)⟩⟩


lemma Regular.diff_surjective (h : c.Regular) {x : X.pt e} (hx : c.Zero x) :
    Function.Surjective hx.diff := h.atPt x hx

lemma Regular.bc (h : c.Regular) (a : R →+* S) :
    (c.bc a).Regular where
  atPt {_} _ {g} x := h.atPt (e := g.comp a) x

abbrev active (C : I → Cut X) (x : X.pt a) := {i // (C i).Zero x}

/-- Joint differential at a point. -/
@[instance_reducible]
def diffs (C : I → Cut X) (x : X.pt a) :
    X.Tangent x →ₗ[S] (∀ i : active C x, (C i).L.fiber x) :=
  LinearMap.pi fun i => i.property.diff

/-- Joint differential when all cuts through point. -/
@[instance_reducible]
def diffsAll (C : I → Cut X) {x : X.pt a} (h : ∀ i, (C i).Zero x) :
    X.Tangent x →ₗ[S] (∀ i, (C i).L.fiber x) :=
  LinearMap.pi fun i => (h i).diff

end Cut

namespace CrossAt

variable {x : X.pt a} {D : J → Cut X}

lemma iff_surjective : CrossAt C x ↔ Function.Surjective (diffs C x) := by
  classical
  constructor
  · intro h w
    obtain ⟨v,hv⟩ := h (fun i => if he : (C i).Zero x then w ⟨i,he⟩ else 0)
    refine ⟨v,funext fun ⟨i,he⟩ => ?_⟩
    exact (hv i he).trans (_root_.dite_eq_left he)
  · intro h w
    obtain ⟨v,hv⟩ := h (fun i => w i)
    exact ⟨v,fun i he => congrFun hv ⟨i,he⟩⟩


lemma iff_all (he : ∀ i, (C i).Zero x) :
    CrossAt C x ↔ Function.Surjective (diffsAll C he) := by
  constructor
  · intro h w
    obtain ⟨v,hv⟩ := h w
    exact ⟨v,funext fun i => hv i (he i)⟩
  · intro h w
    obtain ⟨v,hv⟩ := h w
    exact ⟨v,fun i _ => congrFun hv i⟩

private lemma extend {M : I → Type} [∀ i, Inhabited (M i)]
    (f : J → I) (hf : Function.Injective f) (w : ∀ j, M (f j)) :
    ∃ z : ∀ i, M i, ∀ j, z (f j) = w j := by
  have h (i : I) : ∃ v : M i, ∀ j (e : f j = i), v = e ▸ w j := by
    by_cases h : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := h
      exact ⟨w j,fun j' e => by obtain rfl := hf e; rfl⟩
    · exact ⟨default,fun j e => (h ⟨j,e⟩).elim⟩
  choose z hz using h
  exact ⟨z,fun j => hz _ j rfl⟩

lemma select (h : CrossAt C x) (f : J → I) (hf : Function.Injective f) :
    CrossAt (fun j => C (f j)) x := by
  intro w
  let : ∀ i, Inhabited ((C i).L.fiber x) := fun _ => ⟨0⟩
  obtain ⟨z,hz⟩ := extend (M := fun i => (C i).L.fiber x) f hf w
  obtain ⟨v,hv⟩ := h z
  exact ⟨v,fun j he => (hv _ he).trans (hz j)⟩


lemma of_select (f : J → I) (hf : ∀ i, (C i).Zero x → i ∈ Set.range f)
    (h : CrossAt (fun j => C (f j)) x) : CrossAt C x := by
  intro w
  obtain ⟨v,hv⟩ := h (fun j => w (f j))
  refine ⟨v,fun i he => ?_⟩
  obtain ⟨j,rfl⟩ := hf i he
  exact hv j he

lemma trivial (h : ∀ i, ¬(C i).Zero x) : CrossAt C x :=
  fun _ => ⟨0,fun i hi => (h i hi).elim⟩

lemma regular (h : CrossAt C x) (i : I) : (C i).RegularAt x :=
  (single_at ..).mp (h.select (fun _ => i) (fun _ _ _ => rfl))

lemma iso (h : CrossAt C x) {D : I → Cut X} (e : ∀ i, (C i).Iso (D i)) :
    CrossAt D x := by
  intro w
  obtain ⟨v,hv⟩ := h (fun i => ((e i).e.app x).symm (w i))
  refine ⟨v,fun i hi => ?_⟩
  have he := ((e i).zero_iff x).mpr hi
  rw [he.diff_iso _ (e i) hi, hv i he, LinearEquiv.apply_symm_apply]

lemma pull (u : Y ⟶ X) (y : Y.pt a) (h : CrossAt C (u.app a y))
    (surj : Function.Surjective (u.tangent y)) :
    CrossAt (fun i => (C i).pull u) y := by
  intro w
  obtain ⟨v,hv⟩ := h w
  obtain ⟨v,rfl⟩ := surj v
  exact ⟨v,hv⟩


lemma of_pull (u : Y ⟶ X) {y : Y.pt a} (h : CrossAt (fun i => (C i).pull u) y) :
    CrossAt C (u.app a y) := by
  intro w
  obtain ⟨v,hv⟩ := h w
  exact ⟨u.tangent y v,hv⟩

lemma left (h : CrossAt (join C D) x) : CrossAt C x :=
  h.select Sum.inl Sum.inl_injective

lemma right (h : CrossAt (join C D) x) : CrossAt D x :=
  h.select Sum.inr Sum.inr_injective

lemma join_iff :
    CrossAt (join C D) x ↔
      ∀ (w : ∀ i, (C i).L.fiber x) (z : ∀ j, (D j).L.fiber x), ∃ v : X.Tangent x,
        (∀ i (he : (C i).Zero x), he.diff v = w i) ∧
        ∀ j (he : (D j).Zero x), he.diff v = z j := by
  constructor
  · intro h w z
    obtain ⟨v,hv⟩ := h (Sum.rec w z)
    exact ⟨v,fun i => hv (.inl i),fun j => hv (.inr j)⟩
  · intro h w
    obtain ⟨v,hv,hv'⟩ := h (fun i => w (.inl i)) (fun j => w (.inr j))
    exact ⟨v,Sum.rec hv hv'⟩

lemma swap (h : CrossAt (join C D) x) : CrossAt (join D C) x := by
  rw [join_iff] at *
  intro z w
  obtain ⟨v,hv,hv'⟩ := h w z
  exact ⟨v,hv',hv⟩


lemma addOne_iff :
    CrossAt (addOne C c) x ↔ CrossAt (join C c.single) x := by
  let f (i : Option I) : I ⊕ Unit := i.elim (.inr ()) .inl
  constructor
  · exact fun h => of_select f (fun i _ => by cases i with
      | inl i => exact ⟨some i,rfl⟩
      | inr => exact ⟨.none,rfl⟩) h
  · exact fun h => h.select f (by rintro (_ | _) (_ | _) <;> simp [f])

end CrossAt

namespace Cut.CutBy

variable {D : J → Cut X} {u : Y ⟶ X}

lemma tangent_range (h : CutBy C u) (y : Y.pt a) (v : X.Tangent (u.app a y)) :
    v ∈ Set.range (u.tangent y) ↔ ∀ i, (h.zero y i).diff v = 0 := by
  simp only [Zero.diff_zero]
  constructor
  · rintro ⟨w,rfl⟩
    exact fun i => h.zero w.val i
  · intro hv
    obtain ⟨z,hz⟩ := (h.range _).mpr hv
    refine ⟨⟨z,(mono_iff_app _).mp h.mono _ ?_⟩,Split.ext hz⟩
    rw [u.naturality, hz, v.reduce]

lemma tangent_exact (h : CutBy C u) (y : Y.pt a) :
    Function.Exact (u.tangent y) (diffsAll C (h.zero y)) := by
  intro v
  rw [h.tangent_range y v]
  exact funext_iff


lemma tangent_injective (h : CutBy C u) (y : Y.pt a) :
    Function.Injective (u.tangent y) := fun _ _ e =>
  Split.ext ((mono_iff_app _).mp h.mono _ (congrArg Split.val e))

lemma restrict_cross (h : CutBy C u) {y : Y.pt a}
    (hc : CrossAt (join C D) (u.app a y)) :
    CrossAt (fun j => (D j).pull u) y := by
  intro w
  obtain ⟨v,hv,hv'⟩ := CrossAt.join_iff.mp hc 0 w
  obtain ⟨z,rfl⟩ := (h.tangent_range y v).mpr fun i => hv i (h.zero y i)
  exact ⟨z,hv'⟩

end Cut.CutBy


namespace CrossAt

variable {D : J → Cut X}

/-- It suffices that D is cross on a test scheme annihilating all
active members of C. -/
lemma join_of_pull (u : Y ⟶ X) (y : Y.pt a)
    (van : ∀ i, (C i).Zero (u.app a y) → ∀ v : Y.Tangent y, (C i).Zero (u.app _ v.val))
    (hc : CrossAt C (u.app a y)) (hd : CrossAt (fun j => (D j).pull u) y) :
    CrossAt (join C D) (u.app a y) := by
  classical
  apply join_iff.mpr
  intro w z
  obtain ⟨v,hv⟩ := hc w
  let z' (j) : (D j).L.fiber (u.app a y) :=
    if he : (D j).Zero (u.app a y) then z j - he.diff v else 0
  obtain ⟨v',hv'⟩ := hd z'
  refine ⟨u.tangent y v' + v,fun i he => ?_, fun j he => ?_⟩
  · have : he.diff (u.tangent y v') = 0 := (he.diff_zero _).mpr (van i he v')
    rw [map_add, this, zero_add, hv i he]
  · have : he.diff (u.tangent y v') = z j - he.diff v :=
      (hv' j he).trans (_root_.dite_eq_left he)
    rw [map_add, this, sub_add_cancel]

lemma join_cutBy {u : Y ⟶ X} (h : CutBy C u) (y : Y.pt a) :
    CrossAt (join C D) (u.app a y) ↔
      CrossAt C (u.app a y) ∧ CrossAt (fun j => (D j).pull u) y :=
  ⟨fun hc => ⟨hc.left,h.restrict_cross hc⟩, fun p =>
    join_of_pull u y (fun i _ v => h.zero v.val i) p.1 p.2⟩


lemma prod {x : X.pt a} {y : Y.pt a} {D : J → Cut Y}
    (h : CrossAt C x) (g : CrossAt D y) :
    CrossAt (join (fun i => (C i).pull (prodFst X Y))
      (fun j => (D j).pull (prodSnd X Y))) (a := a) (x,y) := by
  apply join_iff.mpr
  intro w z
  obtain ⟨v,hv⟩ := h w
  obtain ⟨v',hv'⟩ := g z
  exact ⟨⟨(v.val,v'.val),Prod.ext v.reduce v'.reduce⟩,hv,hv'⟩

end CrossAt

namespace Cross

variable {D : J → Cut X}

lemma empty [IsEmpty I] (C : I → Cut X) : Cross C :=
  ⟨fun _ => CrossAt.trivial isEmptyElim⟩

lemma select (h : Cross C) (f : J → I) (hf : Function.Injective f) :
    Cross (fun j => C (f j)) := ⟨fun x => (h.atPt x).select f hf⟩

lemma iso (h : Cross C) {D : I → Cut X} (e : ∀ i, (C i).Iso (D i)) : Cross D :=
  ⟨fun x => (h.atPt x).iso e⟩

lemma regular (h : Cross C) (i : I) : (C i).Regular :=
  ⟨fun x => (h.atPt x).regular i⟩

lemma bc (h : Cross C) (a : R →+* S) : Cross (fun i => (C i).bc a) where
  atPt {_} _ {e} x := h.atPt (e := e.comp a) x

lemma left (h : Cross (join C D)) : Cross C := ⟨fun x => (h.atPt x).left⟩
lemma right (h : Cross (join C D)) : Cross D := ⟨fun x => (h.atPt x).right⟩


lemma swap (h : Cross (join C D)) : Cross (join D C) := ⟨fun x => (h.atPt x).swap⟩

lemma addOne_iff : Cross (addOne C c) ↔ Cross (join C c.single) :=
  ⟨fun h => ⟨fun x => CrossAt.addOne_iff.mp (h.atPt x)⟩,
    fun h => ⟨fun x => CrossAt.addOne_iff.mpr (h.atPt x)⟩⟩

lemma prod {D : J → Cut Y} (h : Cross C) (g : Cross D) :
    Cross (join (fun i => (C i).pull (prodFst X Y))
      (fun j => (D j).pull (prodSnd X Y))) :=
  ⟨fun p => (h.atPt p.1).prod (g.atPt p.2)⟩

lemma restrict {u : Y ⟶ X} (hc : Cross (join C D)) (h : CutBy C u) :
    Cross (fun j => (D j).pull u) :=
  ⟨fun _ => h.restrict_cross (hc.atPt _)⟩

lemma joinSelect (hc : Cross (join C D)) {K : Type} (f : K → I) (hf : Function.Injective f) :
    Cross (join (fun k => C (f k)) D) := by
  let g := Sum.map f (id : J → J)
  have e : join (fun k => C (f k)) D = fun t => join C D (g t) := by
    funext t; cases t <;> rfl
  rw [e]
  exact hc.select g (Sum.map_injective.mpr ⟨hf,Function.injective_id⟩)


lemma join_iff [Finite I] :
    Cross (join C D) ↔ Cross C ∧
      ∀ s : Set I, Cross (fun j => (D j).pull (meetι (fun i : s => C i))) := by
  constructor
  · exact fun h => ⟨h.left, fun s =>
      (h.joinSelect _ (Subtype.val_injective (p := (· ∈ s)))).restrict (cutBy_meet _)⟩
  · rintro ⟨h,g⟩
    constructor
    intro k _ e x
    let s := {i | (C i).Zero x}
    let B := fun i : s => C i
    let y : (meet B).pt e := ⟨x,fun i => i.property⟩
    exact CrossAt.join_of_pull (meetι B) y (fun i hi v => v.val.property ⟨i,hi⟩)
      (h.atPt x) ((g s).atPt y)

lemma join_single_iff :
    Cross (join C c.single) ↔ Cross C ∧ c.Regular ∧
      Cross (fun i => (C i).pull c.ι) := by
  constructor
  · exact fun h => ⟨h.left,h.right.regular (),h.swap.restrict (cutBy_ι _)⟩
  · rintro ⟨hc,hr,h⟩
    constructor
    intro k _ e x
    by_cases he : c.Zero x
    · let y : c.zero.pt e := ⟨x,he⟩
      exact ((CrossAt.join_cutBy (D := C) (cutBy_ι c) y).mpr
        ⟨(single_at ..).mpr (hr.atPt x),h.atPt y⟩).swap
    · apply CrossAt.of_select Sum.inl _ (hc.atPt x)
      rintro (i | j) hi
      · exact ⟨i,rfl⟩
      · exact (he hi).elim


lemma split (h : Cross C) (s : Set I) :
    Cross (join (fun i : s => C i) (fun i : ↑(sᶜ) => C i)) := by
  classical
  let f := Equiv.Set.sumCompl s
  have e : join (fun i : s => C i) (fun i : ↑(sᶜ) => C i) = fun j => C (f j) := by
    funext j; cases j <;> rfl
  rw [e]
  exact h.select f f.injective

end Cross

namespace Cut

lemma Regular.iso (h : c.Regular) (i : c.Iso d) : d.Regular :=
  single_cross.mp ((single_cross.mpr h).iso (fun _ => i))


lemma mul_zero (c d : Cut X) (x : X.pt e) :
    (c*d).Zero x ↔ c.Zero x ∨ d.Zero x := by
  have := mul_good c d x
  rw [field, field, field] at this
  tauto

lemma RegularAt.mul {x : X.pt e} (hc : c.RegularAt x) (hd : d.RegularAt x)
    (disj : c.Zero x → ¬d.Zero x) : (c*d).RegularAt x := by
  intro hz z
  rcases (mul_zero ..).mp hz with h|h
  · let f := ((d.field x).mpr (disj h)).frame
    let g : (c.L.fiber x).Frame := Classical.ofNonempty
    obtain ⟨a,ha⟩ := (g.mul f).spans z
    obtain ⟨v,hv⟩ := hc h (a • g.val)
    refine ⟨v, (h.diff_mul_right v d).trans (Eq.trans ?_ ha)⟩
    rw [hv]; exact (TensorProduct.smul_tmul' _ _ _).symm
  · let f := ((c.field x).mpr (fun e => disj e h)).frame
    let g : (d.L.fiber x).Frame := Classical.ofNonempty
    obtain ⟨a,ha⟩ := (f.mul g).spans z
    obtain ⟨v,hv⟩ := hd h (a • g.val)
    refine ⟨v, (h.diff_mul_left v c).trans (Eq.trans ?_ ha)⟩
    rw [hv]; exact TensorProduct.tmul_smul _ _ _

lemma Regular.mul (hc : c.Regular) (hd : d.Regular)
    (disj : ∀ {k} [Field k] {e : R →+* k} (x : X.pt e), c.Zero x → ¬d.Zero x) :
    (c*d).Regular :=
  ⟨fun x => (hc.atPt x).mul (hd.atPt x) (disj x)⟩

end Cut
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
