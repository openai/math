module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Tile
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.RawAPI
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The interval model: realization
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

open Ob Arr

/-- Abstract quotient groups while constructing raw data. -/
structure Boxes (C : Sheet) where
  G : Tile C → Type 1
  [grp : ∀ I, AddCommGroup (G I)]
  pr (I : Tile C) : C.El → G I
  surj (I : Tile C) (u : G I) : ∃ x ∈ I.hi, pr I x = u
  ker {I : Tile C} {x} : x ∈ I.hi → (pr I x = 0 ↔ x ∈ I.lo)
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → pr I (x + y) = pr I x + pr I y

attribute [instance] Boxes.grp

lemma boxes (C : Sheet) : Nonempty (Boxes C) := by
  classical
  let R (I : Tile C) := I.lo.sg.comap I.hi.sg.subtype
  let p (I : Tile C) := QuotientAddGroup.mk' (R I)
  let q (I : Tile C) (x : C.El) := if h : x ∈ I.hi then p I ⟨x, h⟩ else 0
  refine ⟨{ G := fun I => (↥I.hi.sg) ⧸ R I
            pr := q
            surj := ?_
            ker := ?_
            add := ?_ }⟩
  · intro I u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (R I) u
    have hx : x.val ∈ I.hi := x.property
    exact ⟨x, hx, dite_eq_left hx⟩

  · intro I x hx
    simp only [q, dite_eq_left hx]
    exact QuotientAddGroup.eq_zero_iff (N := R I) ⟨x, hx⟩
  · intro I x y hx hy
    simp only [q, dite_eq_left hx, dite_eq_left hy, dite_eq_left (I.hi.add_mem hx hy)]
    exact map_add (p I) ⟨x, hx⟩ ⟨y, hy⟩

namespace Boxes

variable {C : Sheet} (B : Boxes C) {I J : Tile C} {a : C.Arr} {x y : C.El}

@[simp] lemma zero (I) : B.pr I 0 = 0 := (B.ker I.hi.zero_mem).mpr I.lo.zero_mem

lemma neg (hx : x ∈ I.hi) : B.pr I (-x) = - B.pr I x := by
  rw [eq_neg_iff_add_eq_zero, ← B.add (I.hi.neg_mem hx) hx, neg_add_cancel, zero]

lemma diff (hx : x ∈ I.hi) (hy : y ∈ I.hi) :
    B.pr I x = B.pr I y ↔ x - y ∈ I.lo := by
  rw [← B.ker (I.hi.sub_mem hx hy), sub_eq_add_neg x y,
    B.add hx (I.hi.neg_mem hy), B.neg hy, ← sub_eq_add_neg, sub_eq_zero]

/-- A wire is induced by a host arrow carrying the intervals. -/
def Induced (I J : Tile C) (a : C.Arr) (f : B.G I →+ B.G J) : Prop :=
  ∀ x ∈ I.hi, f (B.pr I x) = B.pr J (a x)

lemma lift (h : Carries I J a) : ∃ f, B.Induced I J a f := by
  choose s hs e using B.surj I
  let t (u : B.G I) := B.pr J (a (s u))
  have m (x) (hx : x ∈ I.hi) : t (B.pr I x) = B.pr J (a x) := by
    dsimp [t]
    rw [B.diff (h.num (hs _)) (h.num hx), ← map_sub]
    exact h.den ((B.diff (hs _) hx).mp (e _))
  have mz : t 0 = 0 := by simpa using m 0 I.hi.zero_mem
  have ma (u v) : t (u + v) = t u + t v := by
    obtain ⟨x, hx, rfl⟩ := B.surj I u
    obtain ⟨y, hy, rfl⟩ := B.surj I v
    rw [← B.add hx hy, m _ (I.hi.add_mem hx hy), m _ hx, m _ hy,
      map_add, B.add (h.num hx) (h.num hy)]
  exact ⟨{ toFun := t, map_zero' := mz, map_add' := ma }, m⟩

def wire (I J : Tile C) : AddSubgroup (B.G I →+ B.G J) where
  carrier := {f | ∃ a, Carries I J a ∧ B.Induced I J a f}
  zero_mem' := ⟨_, .zero I J, fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨a, h, ha⟩ ⟨b, k, hb⟩
    refine ⟨_, h.add k, fun x hx => ?_⟩
    change f _ + g _ = _
    rw [ha _ hx, hb _ hx, add_apply (h.on.par k.on),
      B.add (h.num hx) (k.num hx)]
  neg_mem' := by
    rintro f ⟨a, h, ha⟩
    refine ⟨_, h.neg, fun x hx => ?_⟩
    change -(f _) = _
    rw [ha _ hx, neg_apply, B.neg (h.num hx)]

def Good {I : Tile C} (U : AddSubgroup (B.G I)) : Prop :=
  ∃ V : C.Cut, ∀ x, x ∈ V ↔ x ∈ I.hi ∧ B.pr I x ∈ U

lemma good_map {f} {U} (hf : f ∈ B.wire I J) (hu : B.Good U) :
    B.Good (U.map f) := by
  obtain ⟨a, h, ha⟩ := hf
  obtain ⟨V, m⟩ := hu
  refine ⟨a.map V ⊔ J.lo, fun y => ⟨fun h' => ?_, ?_⟩⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩ := Cut.mem_sup.mp h'
    obtain ⟨hx, hu⟩ := (m x).mp hx
    refine ⟨J.hi.add_mem (h.num hx) (J.led hz), _, hu, ?_⟩
    rw [ha _ hx, B.add (h.num hx) (J.led hz), (B.ker (J.led hz)).mpr hz, add_zero]
  · rintro ⟨hy, u, hu, he⟩
    obtain ⟨x, hx, rfl⟩ := B.surj I u
    rw [ha _ hx] at he
    have hz := (B.diff hy (h.num hx)).mp he.symm
    exact Cut.mem_sup.mpr ⟨_, a.mem_map_of_mem ((m x).mpr ⟨hx, hu⟩), _,
      hz, add_sub_cancel ..⟩

lemma good_comap {f} {U} (hf : f ∈ B.wire I J) (hu : B.Good U) :
    B.Good (U.comap f) := by
  obtain ⟨a, h, ha⟩ := hf
  obtain ⟨V, m⟩ := hu
  refine ⟨I.hi ⊓ a.comap V, fun x => ?_⟩
  rw [Cut.mem_inf, mem_comap, m]
  refine and_congr_right fun hx => ?_
  rw [AddSubgroup.mem_comap, ha _ hx, h.on.src]
  exact ⟨fun h => h.2.2, fun e => ⟨I.bound hx, h.num hx, e⟩⟩

/-- Splitting isomorphism via lifting the projections. -/
lemma existsSplit (I J : Tile C) :
    ∃ s : B.G (I ⊞ J) ≃+ B.G I × B.G J,
      ∀ z ∈ (I ⊞ J).hi, s (B.pr _ z) =
        (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) := by
  obtain ⟨f, hf⟩ := B.lift (Carries.fst I J)
  obtain ⟨g, hg⟩ := B.lift (Carries.snd I J)
  let p := f.prod g
  have e (z) (hz : z ∈ (I ⊞ J).hi) :
      p (B.pr _ z) = (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) :=
    Prod.ext (hf z hz) (hg z hz)
  suffices hb : Function.Bijective p from ⟨AddEquiv.ofBijective p hb, e⟩
  constructor
  · apply (injective_iff_map_eq_zero p).mpr
    intro u h
    obtain ⟨z, hz, rfl⟩ := B.surj _ u
    rw [e z hz] at h
    obtain ⟨hz', hx, hy⟩ := mem_box.mp hz
    exact (B.ker hz).mpr (mem_box.mpr ⟨hz',
      (B.ker hx).mp (congrArg Prod.fst h), (B.ker hy).mp (congrArg Prod.snd h)⟩)
  · rintro ⟨u, v⟩
    obtain ⟨x, hx, rfl⟩ := B.surj _ u
    obtain ⟨y, hy, rfl⟩ := B.surj _ v
    exact ⟨_, (e _ (zip_mem_box_of_mem _ _ hx hy)).trans (by
      rw [fst_zip, snd_zip, id_apply (I.bound hx), id_apply (J.bound hy)])⟩

def split (I J) := (B.existsSplit I J).choose

lemma split_pr {z} (hz : z ∈ (I ⊞ J).hi) :
    B.split I J (B.pr _ z) = (B.pr I (I.X.fst J.X z), B.pr J (I.X.snd J.X z)) :=
  (B.existsSplit I J).choose_spec z hz

lemma zip_pr (hx : x ∈ I.hi) (hy : y ∈ J.hi) :
    B.pr (I ⊞ J) (I.X.zip J.X x y) =
      (B.split I J).symm (B.pr I x, B.pr J y) := by
  apply (B.split I J).injective
  have hz : I.X.zip J.X x y ∈ (I ⊞ J).hi := zip_mem_box_of_mem _ _ hx hy
  rw [AddEquiv.apply_symm_apply, B.split_pr hz,
    fst_zip, snd_zip, id_apply (I.bound hx), id_apply (J.bound hy)]

def raw : Builder.Raw (Tile C) B.G where
  zero := .all 0
  plus := (· ⊞ ·)
  pair I J := (B.split I J).symm
  wire := B.wire
  good := B.Good
  zero_subsingleton := by
    constructor
    intro u v
    obtain ⟨x, hx, rfl⟩ := B.surj _ u
    obtain ⟨y, hy, rfl⟩ := B.surj _ v
    have ex : x = 0 := by simpa using hx
    have ey : y = 0 := by simpa using hy
    rw [ex, ey]
  wire_id I :=
    ⟨_, .id I, fun _ hx => by rw [id_apply (I.bound hx)]; rfl⟩

  wire_comp := by
    rintro I J K f g ⟨b, k, hb⟩ ⟨a, h, ha⟩
    exact ⟨_, k.comp h, fun x hx => by
      rw [AddMonoidHom.comp_apply, ha x hx, hb _ (h.num hx), comp_apply]⟩
  wire_inl I J := by
    refine ⟨_, .inl I J, fun x hx => ?_⟩
    have e := B.zip_pr hx J.hi.zero_mem
    rw [zip_zero_right, zero] at e
    exact e.symm
  wire_inr I J := by
    refine ⟨_, .inr I J, fun y hy => ?_⟩
    have e := B.zip_pr I.hi.zero_mem hy
    rw [zip_zero_left, zero] at e
    exact e.symm
  wire_fst I J := ⟨_, .fst I J, fun _ hz => congrArg Prod.fst (B.split_pr hz)⟩
  wire_snd I J := ⟨_, .snd I J, fun _ hz => congrArg Prod.snd (B.split_pr hz)⟩
  good_top I := ⟨I.hi, fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩⟩
  good_bot I := ⟨I.lo, fun _ =>
    ⟨fun h => ⟨I.led h, (B.ker (I.led h)).mpr h⟩, fun h => (B.ker h.1).mp h.2⟩⟩
  good_inf := by
    rintro I U V ⟨S, hs⟩ ⟨T, ht⟩
    refine ⟨S ⊓ T, fun x => ?_⟩
    rw [Cut.mem_inf, hs, ht, AddSubgroup.mem_inf]
    exact and_and_and_comm.trans (by rw [and_self])
  good_map := B.good_map
  good_comap := B.good_comap

end Boxes

public theorem exists_realization (C : Sheet) : ∃ D, Nonempty (Realization C D) := by
  obtain ⟨B⟩ := boxes C
  let r := B.raw
  refine ⟨r.sheet, ⟨{
    obj := r.obj
    bij := ⟨r.obj_injective, r.obj_surjective⟩
    zero := r.obj_zero
    plus := r.obj_plus
    cls := fun I x => r.single I (B.pr I x)
    mem := fun _ => r.single_mem _ _
    surj := ?_
    add := ?_
    ker := ?_
    zip := ?_
    pull := ?_
    induces := ?_
  }⟩⟩
  · intro I y hy
    obtain ⟨u, rfl⟩ := (r.mem_full _ _).mp hy
    obtain ⟨x, hx, rfl⟩ := B.surj I u
    exact ⟨x, hx, rfl⟩
  · intro I x y hx hy
    rw [B.add hx hy, map_add]
  · intro I x hx
    rw [← map_zero (r.single I), r.single_inj, B.ker hx]
  · intro I J x y hx hy
    rw [B.zip_pr hx hy]
    exact r.single_pair ..
  · intro I V
    obtain ⟨U, h⟩ := r.piece_good I V
    exact ⟨U, fun x => by rw [h, r.mem_piece]⟩
  · intro I J a h
    obtain ⟨f, hf⟩ := B.lift h
    refine ⟨r.wireArr f ⟨a, h, hf⟩, r.arrow_on .., fun x hx => ?_⟩
    rw [Builder.Raw.wireArr, r.arrow_single, hf x hx]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
