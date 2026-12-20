module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Line
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Basic.Finite.Prod

/-! Basic subspaces and regularity of divisor sections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG
open CategoryTheory Space
variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space A}

/-- A subspace is basic if the nonvanishing locus of a section of some line. -/
def Space.Sub.Basic (U : X.Sub) : Prop :=
  ∃ (L : Line X) (s : X.Fn) (hs : s ∈ L.sects), U = L.D hs

namespace Line
variable {s t : X.Fn}

lemma basic_D (L : Line X) (hs : s ∈ L.sects) : (L.D hs).Basic := ⟨L,s,hs,rfl⟩

variable {L M : Line X}

lemma D_mul (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    (L+M).D (mul_mem hs ht) = L.D hs ⊓ M.D ht := by
  ext; rw [D_apply, Fn.mul_apply, IsUnit.mul_iff]; exact Iff.rfl

lemma D_pow (hs : s ∈ L.sects) {n : ℕ} (hn : n ≠ 0) :
    (n • L).D (pow_mem hs n) = L.D hs := by
  ext; rw [D_apply, Fn.pow_apply, isUnit_pow_iff hn, D_apply]

lemma D_eq_top (hs : s ∈ L.sects) : L.D hs = ⊤ ↔ IsUnit s := by
  rw [eq_top_iff, Fn.isUnit_iff]
  exact ⟨fun h _ x => h x trivial,fun h _ x _ => h x⟩

lemma D_one : (0 : Line X).D one_mem = ⊤ := (D_eq_top _).2 isUnit_one

lemma pull_D (hs : s ∈ L.sects) (f : Y ⟶ X) :
    (L.D hs).pull f = (L.pull f).D (L.comap_mem f hs) := rfl

lemma base_D (hs : s ∈ L.sects) (φ : A →+* B) :
    (L.D hs).base φ = (L.base φ).D (L.extend_mem φ hs) := rfl

lemma pull_V (hs : s ∈ L.sects) (f : Y ⟶ X) :
    (L.V hs).pull f = (L.pull f).V (L.comap_mem f hs) := rfl

lemma base_V (hs : s ∈ L.sects) (φ : A →+* B) :
    (L.V hs).base φ = (L.base φ).V (L.extend_mem φ hs) := rfl

end Line
namespace Space.Sub.Basic
variable {U V : X.Sub}

lemma top : (⊤ : X.Sub).Basic := ⟨_,_,Line.one_mem,Line.D_one.symm⟩

lemma inf (h : U.Basic) (k : V.Basic) : (U ⊓ V).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h; obtain ⟨_,_,ht,rfl⟩ := k
  exact ⟨_,_,_,(Line.D_mul hs ht).symm⟩

lemma pull (h : U.Basic) (f : Y ⟶ X) : (U.pull f).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h
  exact ⟨_,_,_,Line.pull_D hs f⟩

lemma base (h : U.Basic) (φ : A →+* B) : (U.base φ).Basic := by
  obtain ⟨_,_,hs,rfl⟩ := h
  exact ⟨_,_,_,Line.base_D hs φ⟩

lemma mapOne_iff (h : U.Basic) {R S : LR A} (f : R →ₐ[A] S) [IsLocalHom f] (x : X R) :
    U (X.mapOne f x) ↔ U x := by
  obtain ⟨_,_,hs,rfl⟩ := h
  rw [Line.D_apply, mapOne, Line.mem_sects_grid.mp hs, Grid.one_apply,
    IsUnit.mul_iff, and_iff_right (Units.isUnit _), isUnit_map_iff, Line.D_apply]

end Space.Sub.Basic

namespace Space
variable {ι κ : Type}

/-- Pointwise-covering family of subspaces. -/
def Covers (T : ι → X.Sub) : Prop := ∀ ⦃R⦄ (x : X R), ∃ i, T i x

variable {T : ι → X.Sub}

namespace Covers
lemma pull (h : Covers T) (f : Y ⟶ X) : Covers (fun i => (T i).pull f) :=
  fun _ x => h (f x)
lemma base (h : Covers T) (φ : A →+* B) : Covers (fun i => (T i).base φ) :=
  fun R => @h (R.restrict φ)
lemma mono (h : Covers T) {S : κ → X.Sub} (f : ι → κ) (k : ∀ i, T i ≤ S (f i)) :
    Covers S := by
  intro R x; obtain ⟨i, hi⟩ := h x; exact ⟨_, k i x hi⟩
lemma top [Nonempty ι] : Covers (fun _ : ι => (⊤ : X.Sub)) :=
  fun _ _ => ⟨Classical.ofNonempty, trivial⟩
lemma inf (h : Covers T) {S : κ → X.Sub} (k : Covers S) :
    Covers (fun p : ι × κ => T p.1 ⊓ S p.2) := by
  intro R x; obtain ⟨i, hi⟩ := h x; obtain ⟨j, hj⟩ := k x; exact ⟨(i,j), hi,hj⟩
end Covers

/-- Finite covering family by basic subspaces. -/
structure BasicCover (T : ι → X.Sub) : Prop where
  finite : Finite ι
  basic i : (T i).Basic
  covers : Covers T

namespace BasicCover
lemma pull (h : BasicCover T) (f : Y ⟶ X) : BasicCover (fun i => (T i).pull f) :=
  ⟨h.finite, fun i => (h.basic i).pull f, h.covers.pull f⟩
lemma base (h : BasicCover T) (φ : A →+* B) : BasicCover (fun i => (T i).base φ) :=
  ⟨h.finite, fun i => (h.basic i).base φ, h.covers.base φ⟩
lemma top [Finite ι] [Nonempty ι] : BasicCover (fun _ : ι => (⊤ : X.Sub)) :=
  ⟨inferInstance, fun _ => .top, .top⟩
lemma inf (h : BasicCover T) {S : κ → X.Sub} (k : BasicCover S) :
    BasicCover (fun p : ι × κ => T p.1 ⊓ S p.2) :=
  have := h.finite
  have := k.finite
  ⟨inferInstance, fun _ => (h.basic _).inf (k.basic _), h.covers.inf k.covers⟩
end BasicCover

/-- Through every point there is a local germ where `s` evaluates to
a regular element. Used for effective Cartier divisor sections. -/
def Cartier (X : Space A) (s : X.Fn) : Prop :=
  ∀ ⦃R⦄ (x : X R), ∃ (S : LR A) (y : X S) (f : S →ₐ[A] R),
    IsLocalHom f ∧ X.mapOne f y = x ∧ IsRegular (s y)

namespace Cartier
variable {s t : X.Fn}

lemma of_isUnit (hs : IsUnit s) : X.Cartier s := fun R x =>
  ⟨R, x, .id _ _, ⟨fun _ => id⟩, mapOne_id _, ((Fn.isUnit_iff s).1 hs x).isRegular⟩

lemma one : X.Cartier 1 := of_isUnit isUnit_one

lemma pow (hs : X.Cartier s) (n : ℕ) : X.Cartier (s^n) := by
  intro R x
  obtain ⟨S, y, f, hf, rfl, hy⟩ := hs x
  exact ⟨S, y, f, hf, rfl, by rw [Fn.pow_apply]; exact hy.pow n⟩

lemma mul_unit (hs : X.Cartier s) (ht : IsUnit t) : X.Cartier (s*t) := by
  intro R x
  obtain ⟨S, y, f, hf, rfl, hy⟩ := hs x
  exact ⟨S, y, f, hf, rfl, hy.mul ((Fn.isUnit_iff t).1 ht y).isRegular⟩

lemma iso (hs : X.Cartier s) (e : Y ≅ X) : Y.Cartier (e.hom.comap s) := by
  intro R x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs (e.hom x)
  exact ⟨S, e.inv y, f, hf, by rw [← Hom.natural_one,he,inv_hom_apply],
    by rwa [Hom.comap_apply, hom_inv_apply]⟩

lemma restrict (hs : X.Cartier s) {U : X.Sub} (h : U.Basic) :
    U.space.Cartier (U.ι.comap s) := by
  intro R x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs x.1
  exact ⟨S, ⟨y, (h.mapOne_iff f y).mp (he.symm ▸ x.2)⟩, f, hf, Subtype.ext he, hy⟩

lemma of_cover (h : Covers T) (hs : ∀ i, (T i).space.Cartier ((T i).ι.comap s)) :
    X.Cartier s := by
  intro R x
  obtain ⟨i, hx⟩ := h x
  obtain ⟨S, y, f, hf, he, hy⟩ := hs i (R := R) ⟨x,hx⟩
  exact ⟨S, y.1, f, hf, congrArg Subtype.val he, hy⟩

end Cartier
end Space
end OAI.NumberTheory.BSD.RADCOM.AG
