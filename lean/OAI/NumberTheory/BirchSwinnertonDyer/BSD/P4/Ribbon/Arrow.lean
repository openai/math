module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ink

/-!
# Arrow API

* `Writes m φ`: the arrow has profile φ (see `Signal`).
* `send C X Y φ`: canonical arrow with profile φ, if possible.
* `arrow C X Y f`, `res C X Y`: cases of integral and identity profile.
* `Has C X Y f`, `Link C X Y` assert that these work.
* `Has` and `Link` have `writes`, `trans`, etc.

There is a parallel API just for arrows of arch bands
(`BWrites`, `bsend`, `barrow`, `bres`, `BHas`, `BLink` etc.).
Mechanically parallel code so notation and dot-accessible lemma families are uniform.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Ribbon

open Classical in
/-- Send a matrix profile, if possible. -/
@[no_expose] noncomputable def send (C : Context) (X Y : Ribbon) (φ : Signal X Y) :
    X.wide C ⟶ Y.wide C :=
  if h : ∃ m : X.wide C ⟶ Y.wide C, Writes m φ then h.choose else 0

/-- Arrow for an integral matrix if available. -/
def arrow (C : Context) (X Y : Ribbon) (f : Msg X Y) : X.wide C ⟶ Y.wide C :=
  send C X Y (signal X Y f)

/-- Restriction/transport with identity profile, if available. -/
def res (C : Context) (X Y : Ribbon) : X.wide C ⟶ Y.wide C :=
  arrow C X Y (identity X Y)

def Has (C : Context) (X Y : Ribbon) (f : Msg X Y) : Prop :=
  Writes (arrow C X Y f) (signal X Y f)

structure Link (C : Context) (X Y : Ribbon) : Prop where
  shape : X.coeff.ι = Y.coeff.ι
  has : Has C X Y (identity X Y)

variable {C : Context} {X Y Z U : Ribbon}
variable {m n : X.wide C ⟶ Y.wide C} {φ ψ : Signal X Y}
variable {f g : Msg X Y} {k : Msg Y Z} {ι : Type*}

namespace Writes

lemma detect (h : Writes m φ) (j : Writes n ψ)
    (e : ∀ ℓ t g, Y.star.Positive t g → φ ℓ g = ψ ℓ g) : m = n :=
  (h.congr e).unique j

lemma sub (h : Writes m φ) (j : Writes n ψ) : Writes (m-n) (φ-ψ) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add j.neg

lemma sum (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star)
    {s : Finset ι} {m : ι → (X.wide C ⟶ Y.wide C)} {φ : ι → Signal X Y}
    (h : ∀ i ∈ s, Writes (m i) (φ i)) :
    Writes (∑ i ∈ s, m i) (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Writes.zero hx hy le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma eq_send (h : Writes m φ) : m = send C X Y φ := by
  have e : ∃ m : X.wide C ⟶ Y.wide C, Writes m φ := ⟨m,h⟩
  rw [send,dite_eq_left e]
  exact h.unique e.choose_spec

lemma on_send (h : Writes m φ) : Writes (send C X Y φ) φ := h.eq_send ▸ h

lemma eq_arrow (h : Writes m (signal X Y f)) : m = arrow C X Y f := h.eq_send

lemma has (h : Writes m (signal X Y f)) : Has C X Y f := h.on_send

lemma eq_res (h : Writes m (signal X Y (identity X Y))) : m = res C X Y := h.eq_send

lemma link (h : Writes m (signal X Y (identity X Y))) (e : X.coeff.ι = Y.coeff.ι) :
    Link C X Y := ⟨e,h.has⟩

end Writes

@[simp] lemma send_zero (C X Y) : send C X Y 0 = 0 := by
  unfold send
  split
  · next h =>
      have e := h.choose_spec
      exact e.unique (Writes.zero e.src e.tgt e.le)
  · rfl

@[simp] lemma arrow_zero (C X Y) : arrow C X Y 0 = 0 := by simp [arrow]

namespace Has

lemma writes (h : Has C X Y f) : Writes (arrow C X Y f) (signal X Y f) := h

lemma src (h : Has C X Y f) : X.Valid C := h.writes.src
lemma tgt (h : Has C X Y f) : Y.Valid C := h.writes.tgt
lemma le (h : Has C X Y f) : X.star ≤ Y.star := h.writes.le

lemma zero (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star) : Has C X Y 0 := by
  rw [Has,arrow_zero,signal_zero]
  exact .zero hx hy le

private lemma writes_add (h : Has C X Y f) (j : Has C X Y g) :
    Writes (arrow C X Y f + arrow C X Y g) (signal X Y (f+g)) := by
  rw [signal_add]
  exact h.writes.add j.writes

lemma add (h : Has C X Y f) (j : Has C X Y g) : Has C X Y (f+g) :=
  (h.writes_add j).has

lemma arrow_add (h : Has C X Y f) (j : Has C X Y g) :
    arrow C X Y (f+g) = arrow C X Y f + arrow C X Y g := (h.writes_add j).eq_arrow.symm

private lemma writes_neg (h : Has C X Y f) :
    Writes (-arrow C X Y f) (signal X Y (-f)) := by
  rw [signal_neg]
  exact h.writes.neg

lemma neg (h : Has C X Y f) : Has C X Y (-f) := h.writes_neg.has

lemma arrow_neg (h : Has C X Y f) : arrow C X Y (-f) = -arrow C X Y f :=
  h.writes_neg.eq_arrow.symm

lemma sub (h : Has C X Y f) (j : Has C X Y g) : Has C X Y (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add j.neg

lemma arrow_sub (h : Has C X Y f) (j : Has C X Y g) :
    arrow C X Y (f-g) = arrow C X Y f - arrow C X Y g := by
  rw [sub_eq_add_neg,h.arrow_add j.neg,j.arrow_neg,sub_eq_add_neg]

lemma sum (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star)
    {s : Finset ι} {f : ι → Msg X Y} (h : ∀ i ∈ s, Has C X Y (f i)) :
    Has C X Y (∑ i ∈ s, f i) := by
  have w := Writes.sum hx hy le (s := s) fun i hi => (h i hi).writes
  rw [← signal_sum] at w
  exact w.has

lemma arrow_sum {s : Finset ι} {f : ι → Msg X Y} (h : ∀ i ∈ s, Has C X Y (f i)) :
    arrow C X Y (∑ i ∈ s, f i) = ∑ i ∈ s, arrow C X Y (f i) := by
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  have a := h i hi
  symm; apply Writes.eq_arrow; rw [signal_sum]
  exact Writes.sum a.src a.tgt a.le fun i hi => (h i hi).writes

private lemma writes_id (hx : X.Valid C) : Writes (𝟙 (X.wide C)) (signal X X 1) := by
  have e : signal X X 1 = 1 := funext fun _ => funext fun _ => Matrix.castInt_one _
  rw [e]
  exact Writes.id hx

lemma id (hx : X.Valid C) : Has C X X 1 := (writes_id hx).has

lemma arrow_id (hx : X.Valid C) : arrow C X X 1 = 𝟙 _ := (writes_id hx).eq_arrow.symm

private lemma writes_trans (h : Has C X Y f) (j : Has C Y Z k) :
    Writes (arrow C X Y f ≫ arrow C Y Z k) (signal X Z (k*f)) := by
  rw [signal_mul X Y Z]
  exact h.writes.comp j.writes

lemma trans (h : Has C X Y f) (j : Has C Y Z k) : Has C X Z (k*f) :=
  (h.writes_trans j).has

lemma comp (h : Has C X Y f) (j : Has C Y Z k) :
    arrow C X Y f ≫ arrow C Y Z k = arrow C X Z (k*f) := (h.writes_trans j).eq_arrow

lemma comm {a : Msg X U} {b : Msg U Z}
    (h : Has C X Y f) (j : Has C Y Z k)
    (h' : Has C X U a) (j' : Has C U Z b)
    (e : k*f = b*a) :
    arrow C X Y f ≫ arrow C Y Z k = arrow C X U a ≫ arrow C U Z b := by
  rw [h.comp j,h'.comp j',e]

end Has

namespace Link

lemma writes (h : Link C X Y) : Writes (res C X Y) (signal X Y (identity X Y)) := h.has

lemma src (h : Link C X Y) : X.Valid C := h.has.src
lemma tgt (h : Link C X Y) : Y.Valid C := h.has.tgt
lemma le (h : Link C X Y) : X.star ≤ Y.star := h.has.le

lemma refl (hx : X.Valid C) : Link C X X :=
  ⟨rfl, identity_self X ▸ Has.id hx⟩

lemma trans (h : Link C X Y) (j : Link C Y Z) : Link C X Z := by
  refine ⟨h.shape.trans j.shape, ?_⟩
  have e := h.has.trans j.has
  have m : identity Y Z * identity X Y = identity X Z := align_mul h.shape j.shape
  rwa [m] at e

instance : Trans (Link C) (Link C) (Link C) := ⟨fun h j => h.trans j⟩

lemma comp (h : Link C X Y) (j : Link C Y Z) :
    res C X Y ≫ res C Y Z = res C X Z :=
  (h.has.comp j.has).trans (congrArg _ (align_mul h.shape j.shape))

lemma comm (h : Link C X Y) (j : Link C Y Z) (h' : Link C X U) (j' : Link C U Z) :
    res C X Y ≫ res C Y Z = res C X U ≫ res C U Z := by
  rw [h.comp j,h'.comp j']

lemma naturality {f : Msg X U} (h : Link C X Y) (j : Link C U Z)
    (a : Has C X U f) (b : Has C Y Z k) (e : HEq f k) :
    res C X Y ≫ arrow C Y Z k = arrow C X U f ≫ res C U Z :=
  h.has.comm b a j.has (align_square h.shape j.shape e)

lemma res_arrow {f : Msg X Z} (h : Link C X Y) (j : Has C Y Z k) (e : HEq k f) :
    res C X Y ≫ arrow C Y Z k = arrow C X Z f :=
  (h.has.comp j).trans (congrArg _ (align_right h.shape e))

lemma arrow_res {k : Msg X Z} (h : Link C Y Z) (j : Has C X Y f) (e : HEq f k) :
    arrow C X Y f ≫ res C Y Z = arrow C X Z k :=
  (j.comp h.has).trans (congrArg _ (align_left h.shape e))

end Link

lemma res_self (h : X.Valid C) : res C X X = 𝟙 _ := by
  rw [res,identity_self,Has.arrow_id h]

lemma res_of_eq (e : X = Y) (h : X.Valid C) :
    res C X Y = eqToHom (by rw [e]) := by
  subst Y; simp [res_self h]

lemma Link.cancel (h : Link C X Y) (j : Link C Y X) : res C X Y ≫ res C Y X = 𝟙 _ := by
  rw [h.comp j,res_self h.src]

/-- Isomorphism from mutual links. -/
@[simps] def Link.iso (h : Link C X Y) (j : Link C Y X) : X.wide C ≅ Y.wide C :=
  ⟨res C X Y,res C Y X,h.cancel j,j.cancel h⟩

lemma Link.isIso (h : Link C X Y) (j : Link C Y X) : IsIso (res C X Y) :=
  ⟨⟨res C Y X,h.cancel j,j.cancel h⟩⟩

end BSD.P4.Ribbon

/-! ## Parallel API for arch bands -/

namespace BSD.P4.Ribbon

open Classical in
/-- Send a matrix profile, if possible. -/
@[no_expose] noncomputable def bsend (C : Context) (X Y : Ribbon) (φ : Signal X Y) :
    X.arch C ⟶ Y.arch C :=
  if h : ∃ m : X.arch C ⟶ Y.arch C, BWrites m φ then h.choose else 0

/-- Arrow for an integral matrix if available. -/
def barrow (C : Context) (X Y : Ribbon) (f : Msg X Y) : X.arch C ⟶ Y.arch C :=
  bsend C X Y (signal X Y f)

/-- Restriction/transport with identity profile, if available. -/
def bres (C : Context) (X Y : Ribbon) : X.arch C ⟶ Y.arch C :=
  barrow C X Y (identity X Y)

def BHas (C : Context) (X Y : Ribbon) (f : Msg X Y) : Prop :=
  BWrites (barrow C X Y f) (signal X Y f)

structure BLink (C : Context) (X Y : Ribbon) : Prop where
  shape : X.coeff.ι = Y.coeff.ι
  has : BHas C X Y (identity X Y)

variable {C : Context} {X Y Z U : Ribbon}
variable {m n : X.arch C ⟶ Y.arch C} {φ ψ : Signal X Y}
variable {f g : Msg X Y} {k : Msg Y Z} {ι : Type*}

namespace BWrites

lemma detect (h : BWrites m φ) (j : BWrites n ψ)
    (e : ∀ ℓ t g, Y.star.Positive t g → φ ℓ g = ψ ℓ g) : m = n :=
  (h.congr e).unique j

lemma sub (h : BWrites m φ) (j : BWrites n ψ) : BWrites (m-n) (φ-ψ) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add j.neg

lemma sum (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star)
    {s : Finset ι} {m : ι → (X.arch C ⟶ Y.arch C)} {φ : ι → Signal X Y}
    (h : ∀ i ∈ s, BWrites (m i) (φ i)) :
    BWrites (∑ i ∈ s, m i) (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BWrites.zero hx hy le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma eq_send (h : BWrites m φ) : m = bsend C X Y φ := by
  have e : ∃ m : X.arch C ⟶ Y.arch C, BWrites m φ := ⟨m,h⟩
  rw [bsend,dite_eq_left e]
  exact h.unique e.choose_spec

lemma on_send (h : BWrites m φ) : BWrites (bsend C X Y φ) φ := h.eq_send ▸ h

lemma eq_arrow (h : BWrites m (signal X Y f)) : m = barrow C X Y f := h.eq_send

lemma has (h : BWrites m (signal X Y f)) : BHas C X Y f := h.on_send

lemma eq_res (h : BWrites m (signal X Y (identity X Y))) : m = bres C X Y := h.eq_send

lemma link (h : BWrites m (signal X Y (identity X Y))) (e : X.coeff.ι = Y.coeff.ι) :
    BLink C X Y := ⟨e,h.has⟩

end BWrites

@[simp] lemma bsend_zero (C X Y) : bsend C X Y 0 = 0 := by
  unfold bsend
  split
  · next h =>
      have e := h.choose_spec
      exact e.unique (BWrites.zero e.src e.tgt e.le)
  · rfl

@[simp] lemma barrow_zero (C X Y) : barrow C X Y 0 = 0 := by simp [barrow]

namespace BHas

lemma writes (h : BHas C X Y f) : BWrites (barrow C X Y f) (signal X Y f) := h

lemma src (h : BHas C X Y f) : X.Valid C := h.writes.src
lemma tgt (h : BHas C X Y f) : Y.Valid C := h.writes.tgt
lemma le (h : BHas C X Y f) : X.star ≤ Y.star := h.writes.le

lemma zero (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star) : BHas C X Y 0 := by
  rw [BHas,barrow_zero,signal_zero]
  exact .zero hx hy le

private lemma writes_add (h : BHas C X Y f) (j : BHas C X Y g) :
    BWrites (barrow C X Y f + barrow C X Y g) (signal X Y (f+g)) := by
  rw [signal_add]
  exact h.writes.add j.writes

lemma add (h : BHas C X Y f) (j : BHas C X Y g) : BHas C X Y (f+g) :=
  (h.writes_add j).has

lemma arrow_add (h : BHas C X Y f) (j : BHas C X Y g) :
    barrow C X Y (f+g) = barrow C X Y f + barrow C X Y g := (h.writes_add j).eq_arrow.symm

private lemma writes_neg (h : BHas C X Y f) :
    BWrites (-barrow C X Y f) (signal X Y (-f)) := by
  rw [signal_neg]
  exact h.writes.neg

lemma neg (h : BHas C X Y f) : BHas C X Y (-f) := h.writes_neg.has

lemma arrow_neg (h : BHas C X Y f) : barrow C X Y (-f) = -barrow C X Y f :=
  h.writes_neg.eq_arrow.symm

lemma sub (h : BHas C X Y f) (j : BHas C X Y g) : BHas C X Y (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add j.neg

lemma arrow_sub (h : BHas C X Y f) (j : BHas C X Y g) :
    barrow C X Y (f-g) = barrow C X Y f - barrow C X Y g := by
  rw [sub_eq_add_neg,h.arrow_add j.neg,j.arrow_neg,sub_eq_add_neg]

lemma sum (hx : X.Valid C) (hy : Y.Valid C) (le : X.star ≤ Y.star)
    {s : Finset ι} {f : ι → Msg X Y} (h : ∀ i ∈ s, BHas C X Y (f i)) :
    BHas C X Y (∑ i ∈ s, f i) := by
  have w := BWrites.sum hx hy le (s := s) fun i hi => (h i hi).writes
  rw [← signal_sum] at w
  exact w.has

lemma arrow_sum {s : Finset ι} {f : ι → Msg X Y} (h : ∀ i ∈ s, BHas C X Y (f i)) :
    barrow C X Y (∑ i ∈ s, f i) = ∑ i ∈ s, barrow C X Y (f i) := by
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  have a := h i hi
  symm; apply BWrites.eq_arrow; rw [signal_sum]
  exact BWrites.sum a.src a.tgt a.le fun i hi => (h i hi).writes

private lemma writes_id (hx : X.Valid C) : BWrites (𝟙 (X.arch C)) (signal X X 1) := by
  have e : signal X X 1 = 1 := funext fun _ => funext fun _ => Matrix.castInt_one _
  rw [e]
  exact BWrites.id hx

lemma id (hx : X.Valid C) : BHas C X X 1 := (writes_id hx).has

lemma arrow_id (hx : X.Valid C) : barrow C X X 1 = 𝟙 _ := (writes_id hx).eq_arrow.symm

private lemma writes_trans (h : BHas C X Y f) (j : BHas C Y Z k) :
    BWrites (barrow C X Y f ≫ barrow C Y Z k) (signal X Z (k*f)) := by
  rw [signal_mul X Y Z]
  exact h.writes.comp j.writes

lemma trans (h : BHas C X Y f) (j : BHas C Y Z k) : BHas C X Z (k*f) :=
  (h.writes_trans j).has

lemma comp (h : BHas C X Y f) (j : BHas C Y Z k) :
    barrow C X Y f ≫ barrow C Y Z k = barrow C X Z (k*f) := (h.writes_trans j).eq_arrow

lemma comm {a : Msg X U} {b : Msg U Z}
    (h : BHas C X Y f) (j : BHas C Y Z k)
    (h' : BHas C X U a) (j' : BHas C U Z b)
    (e : k*f = b*a) :
    barrow C X Y f ≫ barrow C Y Z k = barrow C X U a ≫ barrow C U Z b := by
  rw [h.comp j,h'.comp j',e]

end BHas

namespace BLink

lemma writes (h : BLink C X Y) : BWrites (bres C X Y) (signal X Y (identity X Y)) := h.has

lemma src (h : BLink C X Y) : X.Valid C := h.has.src
lemma tgt (h : BLink C X Y) : Y.Valid C := h.has.tgt
lemma le (h : BLink C X Y) : X.star ≤ Y.star := h.has.le

lemma refl (hx : X.Valid C) : BLink C X X :=
  ⟨rfl, identity_self X ▸ BHas.id hx⟩

lemma trans (h : BLink C X Y) (j : BLink C Y Z) : BLink C X Z := by
  refine ⟨h.shape.trans j.shape, ?_⟩
  have e := h.has.trans j.has
  have m : identity Y Z * identity X Y = identity X Z := align_mul h.shape j.shape
  rwa [m] at e

instance : Trans (BLink C) (BLink C) (BLink C) := ⟨fun h j => h.trans j⟩

lemma comp (h : BLink C X Y) (j : BLink C Y Z) :
    bres C X Y ≫ bres C Y Z = bres C X Z :=
  (h.has.comp j.has).trans (congrArg _ (align_mul h.shape j.shape))

lemma comm (h : BLink C X Y) (j : BLink C Y Z) (h' : BLink C X U) (j' : BLink C U Z) :
    bres C X Y ≫ bres C Y Z = bres C X U ≫ bres C U Z := by
  rw [h.comp j,h'.comp j']

lemma naturality {f : Msg X U} (h : BLink C X Y) (j : BLink C U Z)
    (a : BHas C X U f) (b : BHas C Y Z k) (e : HEq f k) :
    bres C X Y ≫ barrow C Y Z k = barrow C X U f ≫ bres C U Z :=
  h.has.comm b a j.has (align_square h.shape j.shape e)

lemma res_arrow {f : Msg X Z} (h : BLink C X Y) (j : BHas C Y Z k) (e : HEq k f) :
    bres C X Y ≫ barrow C Y Z k = barrow C X Z f :=
  (h.has.comp j).trans (congrArg _ (align_right h.shape e))

lemma arrow_res {k : Msg X Z} (h : BLink C Y Z) (j : BHas C X Y f) (e : HEq f k) :
    barrow C X Y f ≫ bres C Y Z = barrow C X Z k :=
  (j.comp h.has).trans (congrArg _ (align_left h.shape e))

end BLink

lemma bres_self (h : X.Valid C) : bres C X X = 𝟙 _ := by
  rw [bres,identity_self,BHas.arrow_id h]

lemma bres_of_eq (e : X = Y) (h : X.Valid C) :
    bres C X Y = eqToHom (by rw [e]) := by
  subst Y; simp [bres_self h]

lemma BLink.cancel (h : BLink C X Y) (j : BLink C Y X) : bres C X Y ≫ bres C Y X = 𝟙 _ := by
  rw [h.comp j,bres_self h.src]

/-- Isomorphism from mutual links. -/
@[simps] def BLink.iso (h : BLink C X Y) (j : BLink C Y X) : X.arch C ≅ Y.arch C :=
  ⟨bres C X Y,bres C Y X,h.cancel j,j.cancel h⟩

lemma BLink.isIso (h : BLink C X Y) (j : BLink C Y X) : IsIso (bres C X Y) :=
  ⟨⟨bres C Y X,h.cancel j,j.cancel h⟩⟩

end BSD.P4.Ribbon

/-! ## Compatibility -/

namespace BSD.P4.Ribbon

variable {C : Context} {X Y : Ribbon}
variable {m : X.wide C ⟶ Y.wide C} {φ : Signal X Y} {f : Msg X Y}

lemma Writes.band_send (h : Writes m φ) :
    (send C X Y φ).localMap (.infinite ratInf) = bsend C X Y φ :=
  h.on_send.band.eq_send

lemma Has.band (h : Has C X Y f) : BHas C X Y f :=
  h.writes.band.has

lemma Has.band_arrow (h : Has C X Y f) :
    (arrow C X Y f).localMap (.infinite ratInf) = barrow C X Y f :=
  h.writes.band.eq_arrow

lemma Link.band (h : Link C X Y) : BLink C X Y :=
  ⟨h.shape,h.has.band⟩

lemma Link.band_res (h : Link C X Y) :
    (res C X Y).localMap (.infinite ratInf) = bres C X Y :=
  h.writes.band.eq_res

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
