module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library.Punctual

/-!
# Cyclotomic packets and the winding cup

Here only elementary identities on the Galois labels.
In the Laurent calculation κ is a ramified Kummer class
and pulse is a character varying along the deck action.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function GroupTheory.Langlands.GC Option Album.Library

section
variable {X : Type} [AddCommGroup X] {ℓ : ℕ}

def Killed (ℓ : ℕ) (X : Type) [AddCommGroup X] :=
  ∀ x : X, ℓ • x = 0

def ink (c : ZMod ℓ) (x : X) := c.val • x

theorem map_ink {Y : Type} [AddCommGroup Y] {H : Type} [FunLike H X Y]
    [AddMonoidHomClass H X Y] (f : H) (c : ZMod ℓ) (x : X) :
    f (ink c x) = ink c (f x) := map_nsmul f ..

theorem ink_sub' (c : ZMod ℓ) (x y : X) : ink c (x-y) = ink c x - ink c y :=
  smul_sub ..

theorem ink_zero (c : ZMod ℓ) : ink c (0 : X) = 0 := smul_zero ..

@[simp] theorem zero_ink (x : X) : ink (0 : ZMod ℓ) x = 0 := by simp [ink]

def stylus (R : Type) [Ring R] [Module R X] (c : ZMod ℓ) : X →ₗ[R] X where
  toFun := ink c
  map_add' _ _ := smul_add ..
  map_smul' _ _ := smul_comm ..

namespace Killed
variable [NeZero ℓ] (h : Killed ℓ X)
include h

theorem of_cast {c : ZMod ℓ} {m : ℤ} (e : ↑m = c) (x : X) : ink c x = m • x := by
  have d : (ℓ : ℤ) ∣ c.val - m :=
    (CharP.intCast_eq_zero_iff (ZMod ℓ) ℓ _).mp (by rw [Int.cast_sub,e]; simp)
  obtain ⟨k,q⟩ := d
  rw [ink,← natCast_zsmul x,← sub_eq_zero,← sub_smul,q,mul_comm,mul_smul,
    natCast_zsmul,h x,smul_zero]

theorem ink_add (c d : ZMod ℓ) (x : X) :
    ink (c+d) x = ink c x + ink d x := by
  rw [h.of_cast (m := (c.val : ℤ) + d.val) (by simp) x,add_smul]
  simp only [natCast_zsmul, ink]

theorem ink_sub (c d : ZMod ℓ) (x : X) :
    ink (c-d) x = ink c x - ink d x := by
  rw [eq_sub_iff_add_eq,← h.ink_add,sub_add_cancel]

theorem ink_one (x : X) : ink (1 : ZMod ℓ) x = x := by
  rw [h.of_cast (m := 1) (by simp),one_smul]

theorem ink_mul (c d : ZMod ℓ) (x : X) :
    ink (c*d) x = ink c (ink d x) := by
  rw [h.of_cast (m := (c.val : ℤ) * d.val) (by simp),mul_smul]
  simp only [natCast_zsmul,ink]

end Killed
end

abbrev Gal := AbsGal ℚ

/-- An action given by a scalar character. -/
structure Hue {M : Coef} (a : Dye M) (ℓ : ℕ) where
  χ : Gal →* (ZMod ℓ)ˣ
  act (g x) : a g x = ink (χ g).val x
  killed : Killed ℓ M

variable {M : Coef} {a : Dye M} {ℓ : ℕ}

/-- Pair of cocycles with scalar and trivial coefficients respectively. -/
structure ProfileInk (H : Hue a ℓ) where
  κ : Gal → ZMod ℓ
  pulse : Gal → ZMod ℓ
  κ_mul (g h) : κ (g * h) = κ g + (H.χ g).val * κ h
  pulse_mul (g h) : pulse (g * h) = pulse g + pulse h
  κ_lc : IsLocallyConstant κ
  pulse_lc : IsLocallyConstant pulse

variable {R : Type} [Ring R] {W : Nominal R}

theorem Killed.nominal (e : W.Exact) (h : Killed ℓ M) : Killed ℓ (W.val M) := by
  intro x
  have z : ℓ • AddMonoidHom.id M = 0 := AddMonoidHom.ext h
  have t := e.nsmul ℓ (AddMonoidHom.id M) x
  rw [z,e.zero,e.id] at t
  exact t.symm

theorem Hue.act_nominal (H : Hue a ℓ) (e : W.Exact) (g x) :
    W.map (a g) x = ink (H.χ g).val x := by
  have t : a g = (H.χ g).val.val • AddMonoidHom.id M := AddMonoidHom.ext (H.act g)
  rw [t,e.nsmul,e.id]; rfl

namespace ProfileInk

variable {H : Hue a ℓ} (U : ProfileInk H)

theorem κ_one : U.κ 1 = 0 := by simpa using U.κ_mul 1 1
theorem pulse_one : U.pulse 1 = 0 := by simpa using U.pulse_mul 1 1

def edge (g h) := U.κ h - U.κ g

/-- Pulse difference in reverse-label coordinates. -/
def step (g h) := U.pulse g - U.pulse h

theorem edge_mul (r g h) : U.edge (r*g) (r*h) = (H.χ r).val * U.edge g h := by
  unfold edge; rw [U.κ_mul,U.κ_mul,mul_sub]; abel

theorem edge_label (g h) : (H.χ g).val * U.edge g⁻¹ h⁻¹ = U.κ (g * h⁻¹) := by
  rw [← U.edge_mul,mul_inv_cancel,edge,U.κ_one,sub_zero]

theorem step_mul (r g h) : U.step (r*g) (r*h) = U.step g h := by
  unfold step; rw [U.pulse_mul,U.pulse_mul]; abel

theorem step_label (g h) : U.step g⁻¹ h⁻¹ = U.pulse (h * g⁻¹) := by
  rw [← U.step_mul h,mul_inv_cancel,step,U.pulse_one,sub_zero]

variable [NeZero ℓ] (e : W.Exact) (v : VPlace)

def formula (H : Hue a ℓ) (e : W.Exact) (v : VPlace) (n : ℕ)
    (f : Row Gal (n+1) → ZMod ℓ) (lc : IsLocallyConstant f)
    (eq : ∀ g x, f (Row.map (g * ·) x) = (H.χ g).val * f x) :
    W.val M →ₗ[R] packet W a v n where
  toFun w := ⟨fun x => ink (f x) w, lc.comp (ink · w),fun σ x => by
    dsimp only
    rw [eq,H.act_nominal e,(H.killed.nominal e).ink_mul]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => smul_comm ..)

def path : W.val M →ₗ[R] packet W a v 1 :=
  formula H e v 1 (fun x => U.edge x.1 x.2.1)
    ((U.κ_lc.comp_continuous (continuous_fst.comp continuous_snd)).sub
      (U.κ_lc.comp_continuous continuous_fst))
    (fun g x => U.edge_mul g x.1 x.2.1)

def cup (g h j) := U.step g h * U.edge h j

def wedge : W.val M →ₗ[R] packet W a v 2 :=
  formula H e v 2 (fun x => U.cup x.1 x.2.1 x.2.2.1)
    (((U.pulse_lc.comp_continuous continuous_fst).sub
      (U.pulse_lc.comp_continuous (continuous_fst.comp continuous_snd))).mul
      ((U.κ_lc.comp_continuous (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
        (U.κ_lc.comp_continuous (continuous_fst.comp continuous_snd))))
    (fun g x => by simp only [cup,Row.map]; rw [U.step_mul,U.edge_mul]; ring)

theorem d_path (w) : packet.d (U.path e v w) = 0 := by
  apply Subtype.ext
  funext ⟨i,j,k,_⟩
  change ink (U.edge j k) w - (ink (U.edge i k) w - ink (U.edge i j) w) = 0
  simp only [← (H.killed.nominal e).ink_sub]
  rw [show U.edge j k - (U.edge i k - U.edge i j) = 0 by unfold edge; abel,zero_ink]

theorem d_wedge (w) : packet.d (U.wedge e v w) = 0 := by
  apply Subtype.ext
  funext ⟨i,j,k,l,_⟩
  change ink (U.cup j k l) w -
    (ink (U.cup i k l) w - (ink (U.cup i j l) w - ink (U.cup i j k) w)) = 0
  simp only [← (H.killed.nominal e).ink_sub]
  have z : U.cup j k l - (U.cup i k l - (U.cup i j l - U.cup i j k)) = 0 := by
    unfold cup edge step
    ring
  rw [z,zero_ink]

theorem wire_path (w g) {i j} (ij : i < j) :
    wireValue (U.path e v w) i {i,j} g = ink (U.κ (g i * (g j)⁻¹)) w := by
  rw [wireValue,faceRow_pair ij,H.act_nominal e,← U.edge_label,
    (H.killed.nominal e).ink_mul]
  rfl

theorem wire_wedge (w s j g) :
    wireValue (U.wedge e v w) j s g =
      ink (U.pulse (g (rowHead (s.erase (rowHead s))) * (g (rowHead s))⁻¹))
        (wireValue (U.path e v w) j (s.erase (rowHead s)) g) := by
  let t := s.erase (rowHead s)
  let x := (g (rowHead s))⁻¹
  let y := (g (rowHead t))⁻¹
  let z := (g (rowHead (t.erase (rowHead t))))⁻¹
  rw [← U.step_label]
  change W.map (a (g j)) (ink (U.cup x y z) w) =
    ink (U.step x y) (W.map (a (g j)) (ink (U.edge y z) w))
  rw [cup,(H.killed.nominal e).ink_mul,map_ink]

end ProfileInk
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
