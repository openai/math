module

public import OAI.NumberTheory.BSD.AG.VB.Line

/-!
# Line transition factors for maps of test rings

Our line bundles include (unrelated) choices of frames upon evaluation at
each point. Along a test ring map the values of any regular sections
transform by a common unit factor. Here we specify this factor from the
local frame; no global generation requisite.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Line

variable {X Y : Space} {R S T : LR}
variable {L M : Line X} {s : Val X}

private def ratio (x : X R) (f : R →+* S) : (Val X)ˣ →* Sˣ :=
  Units.map (Val.eval (X.map (S := S) f x)).toMonoidHom /
    Units.map (f.comp (Val.eval x)).toMonoidHom

def factor (L : Line X) (x : X R) (f : R →+* S) : Sˣ :=
  ratio x f (L.frame ⟨R,x⟩)

variable (L M)

theorem factor_val (x : X R) (f : R →+* S) :
    (L.factor (S := S) x f).val =
      (L.frame ⟨R,x⟩).val (X.map (S := S) f x) * f ((L.frame ⟨R,x⟩)⁻¹.val x) := by
  unfold factor ratio
  rfl

@[simp] theorem zero_factor (x : X R) (f : R →+* S) :
    (0 : Line X).factor (S := S) x f = 1 := map_one (ratio (S := S) x f)

@[simp] theorem add_factor (x : X R) (f : R →+* S) :
    (L + M).factor (S := S) x f = L.factor x f * M.factor x f :=
  map_mul (ratio (S := S) x f) (L.frame _) (M.frame _)

@[simp] theorem neg_factor (x : X R) (f : R →+* S) :
    (-L).factor (S := S) x f = (L.factor x f)⁻¹ :=
  map_inv (ratio (S := S) x f) (L.frame _)

@[simp] theorem sub_factor (x : X R) (f : R →+* S) :
    (L - M).factor (S := S) x f = L.factor x f / M.factor x f := by
  rw [sub_eq_add_neg, add_factor, neg_factor, div_eq_mul_inv]

@[simp] theorem nsmul_factor (n : ℕ) (x : X R) (f : R →+* S) :
    (n • L).factor (S := S) x f = L.factor x f ^ n := by
  unfold factor
  rw [nsmul_frame, map_pow]

@[simp] theorem zsmul_factor (n : ℤ) (x : X R) (f : R →+* S) :
    (n • L).factor (S := S) x f = L.factor x f ^ n := by
  cases n
  · simp
  · rw [negSucc_zsmul, neg_factor, nsmul_factor, zpow_negSucc]

@[simp] theorem pull_factor (p : Hom Y X) (y : Y R) (f : R →+* S) :
    (L.pull p).factor (S := S) y f = L.factor (p y) f := by
  ext
  rw [factor_val, factor_val, ← p.naturality]
  rfl

@[simp] theorem factor_id (x : X R) :
    L.factor (S := R) x (RingHom.id R) = 1 := by
  ext
  rw [factor_val, Space.map_id, RingHom.id_apply, ← Val.mul_apply, Units.mul_inv]
  rfl

variable {L M}

private theorem scalar_map {x : X R} (h : AG.RegAt ⟨R,x⟩ s) (f : R →+* S) :
    s (X.map (S := S) f x) = f (s x) := by
  obtain ⟨U,hx,h⟩ := h
  obtain ⟨a,ha⟩ := reg_iff.mp h (U.lift (test x) (fun p => U.piece.stable hx p.x))
  have he : s x = a := by rw [← test_id x]; exact ha R (RingHom.id R)
  rw [he]
  exact ha S f

theorem RegAt.map {x : X R} (h : L.RegAt ⟨R,x⟩ s) (f : R →+* S) :
    s (X.map (S := S) f x) = (L.factor (S := S) x f).val * f (s x) := by
  rw [factor_val, mul_assoc, ← map_mul, ← Val.mul_apply, ← scalar_map h (S := S) f,
    Val.mul_apply, ← mul_assoc, ← Val.mul_apply, Units.mul_inv]
  simp

theorem Section.map (h : L.Section s) (x : X R) (f : R →+* S) :
    s (X.map (S := S) f x) = (L.factor (S := S) x f).val * f (s x) :=
  (h _).map f

theorem Section.map_eq_zero (h : L.Section s) (x : X R) (f : R →+* S) :
    s (X.map (S := S) f x) = 0 ↔ f (s x) = 0 := by
  rw [h.map]
  exact Units.mul_right_eq_zero _

theorem Section.isUnit_map (h : L.Section s) (x : X R) (f : R →+* S) :
    IsUnit (s (X.map (S := S) f x)) ↔ IsUnit (f (s x)) := by
  rw [h.map, IsUnit.mul_iff]
  exact and_iff_right (Units.isUnit _)

theorem RegAt.mapPoint {x : X R} (h : L.RegAt ⟨R,x⟩ s) (f : R →+* S) :
    L.RegAt ⟨S, X.map f x⟩ s := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h.eventually
  exact hU ((Open.piece ⟨U,ho⟩).stable hx f)

theorem factor_comp (L : Line X) (x : X R) (f : R →+* S) (g : S →+* T) :
    (L.factor (S := T) x (g.comp f)).val =
      (L.factor (S := T) (X.map (S := S) f x) g).val * g (L.factor (S := S) x f).val := by
  have h := L.regAt_frame ⟨R, x⟩
  have hu : IsUnit ((L.frame ⟨R,x⟩).val x) := (L.frame _).isUnit.map (Val.eval x)
  apply (hu.map (g.comp f)).mul_right_cancel
  rw [← h.map (S := T), Space.map_comp, (h.mapPoint f).map (S := T), h.map (S := S)]
  rw [map_mul, ← mul_assoc]
  rfl

/-! ## Frames respecting local test maps

An additional property of certain lines, including the theta line, is that the
frames for evaluations vary naturally for **local** morphisms. We do not need to
compare the choices of *local frames around* points here.
-/

@[expose] def Normalized (L : Line X) : Prop :=
  ∀ ⦃R S : LR⦄ (x : X R) (f : R →+* S) [IsLocalHom f], L.factor (S := S) x f = 1

namespace Normalized

theorem zero : (0 : Line X).Normalized :=
  fun _ _ _ _ _ => zero_factor ..

theorem add (h : L.Normalized) (k : M.Normalized) : (L + M).Normalized := by
  intro R S x f _
  rw [add_factor, h, k, one_mul]

theorem neg (h : L.Normalized) : (-L).Normalized := by
  intro R S x f _
  rw [neg_factor, h, inv_one]

theorem sub (h : L.Normalized) (k : M.Normalized) : (L - M).Normalized :=
  h.add k.neg

theorem nsmul (h : L.Normalized) (n : ℕ) : (n • L).Normalized := by
  intro R S x f _
  rw [nsmul_factor, h, one_pow]

theorem zsmul (h : L.Normalized) (n : ℤ) : (n • L).Normalized := by
  intro R S x f _
  rw [zsmul_factor, h, one_zpow]

theorem pull (h : L.Normalized) (p : Hom Y X) : (L.pull p).Normalized := by
  intro R S y f _
  rw [pull_factor, h]

theorem sum {ι : Type*} {I : Finset ι} {L : ι → Line X}
    (h : ∀ i ∈ I, (L i).Normalized) :
    (∑ i ∈ I, L i).Normalized := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem map (h : L.Normalized) (hs : L.Section s) (x : X R) (f : R →+* S) [IsLocalHom f] :
    s (X.map (S := S) f x) = f (s x) := by
  rw [hs.map, h, Units.val_one, one_mul]

end Normalized
end OAI.NumberTheory.BSD.AG.Line
