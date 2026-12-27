module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Carry

/-!
# Step comparison

Bound carry displacement by the scratch-bit commutator. Toggle a tuple of bits
together and write a tuple of shifts as a product of two tuples of involutions.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World.RC

open scoped ENNReal
open Equiv

variable {S : World} {C K W : Type} [Finite C] [Nonempty C] [Finite K] [Nonempty K]
    [Finite W] [AddCommGroup W]

private theorem collide {X : Type} [Finite X] [Nonempty X]
    (p q : Perm X) (x y : S.Room X) (hp : p ◂ₛ x = x) (hq : q ◂ₛ y = y) :
    edist (q ◂ₛ p ◂ₛ x) (p ◂ₛ q ◂ₛ x) ≤ 4 * edist y x := by
  have h : edist (q ◂ₛ x) x ≤ edist y x + edist y x := by
    refine (edist_triangle _ y _).trans (add_le_add ?_ le_rfl)
    rw [edist_comm]
    simpa [hq] using (Room.edist_perm y x q).le
  rw [hp]
  refine (edist_triangle _ x _).trans ?_
  have h' := (Room.edist_perm x (q ◂ₛ x) p).le.trans ((edist_comm _ _).le.trans h)
  rw [hp] at h'
  exact (add_le_add h h').trans_eq (by ring)

private theorem scratch {t : ℝ} (ht : 0 ≤ t) {x : S.Room C} (hx : x.Taps 0)
    (δ : C → W) (g : W → Perm K) (hg : ∀ u v k, g (u+v) k = g u (g v k)) :
    let z := x ⊗ₛ now (S.breeze K t)
    edist (control (g ∘ δ) ◂ₛ z) z ≤ ENNReal.ofReal (4 * t * √(Info.bits W)) := by
  intro z
  let p : Perm ((C × K) × W) := (shear (δ ∘ Prod.fst)).symm
  let q : Perm ((C × K) × W) := controlL (fun w => (Equiv.refl C).prodCongr (g w))
  have hp : p ◂ₛ (z ⊗ₛ now (S.breeze W 0)) = z ⊗ₛ now (S.breeze W 0) :=
    taps_control (hx.ten (taps_now S K le_rfl ht)) p (fun _ => rfl)
  have hq : q ◂ₛ (z ⊗ₛ now (S.breeze W t)) = z ⊗ₛ now (S.breeze W t) := by
    have qc : controlL g ◂ₛ (now (S.breeze K t) ⊗ₛ now (S.breeze W t)) =
        now (S.breeze K t) ⊗ₛ now (S.breeze W t) := by
      rw [← now_ten, ten_breeze, ← now_perm, perm_breeze]
    unfold z
    refine via qc (fun a => (prodAssoc C K W).symm ◂ₛ (x ⊗ₛ a)) ?_ ?_ <;>
      dance <;> intros <;> rfl
  have qpx :
      p ◂ₛ q ◂ₛ ((control (g ∘ δ) ◂ₛ z) ⊗ₛ now (S.breeze W 0)) =
      q ◂ₛ p ◂ₛ (z ⊗ₛ now (S.breeze W 0)) := by
    dance
    rintro ⟨c,k⟩ w
    exact Prod.ext (Prod.ext rfl (hg w (δ c) k).symm) rfl
  have h := collide p q _ _ hp hq
  rw [← qpx, Room.edist_perm, Room.edist_perm, Room.edist_ten_right,
    Room.edist_ten_left, edist_now, edist_dist, breeze_zero, dist_breeze_zero _ _ ht] at h
  rwa [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private theorem scratch_two {t : ℝ} (ht : 0 ≤ t) {x : S.Room C} (hx : x.Taps 0)
    (δ : C → W) (f g : W → Perm K) (k : C → Perm K)
    (hf : ∀ u v z, f (u+v) z = f u (f v z))
    (hg : ∀ u v z, g (u+v) z = g u (g v z))
    (hk : ∀ c z, k c z = f (δ c) (g (δ c) z)) :
    let z := x ⊗ₛ now (S.breeze K t)
    edist (control k ◂ₛ z) z ≤ ENNReal.ofReal (8 * t * √(Info.bits W)) := by
  intro z
  have h : control k ◂ₛ z = control (f ∘ δ) ◂ₛ control (g ∘ δ) ◂ₛ z := by
    dance
    rintro ⟨c,a⟩
    exact Prod.ext rfl (hk c a)
  rw [h]
  refine (edist_triangle _ (control (f ∘ δ) ◂ₛ z) _).trans ?_
  rw [Room.edist_perm]
  refine (add_le_add (scratch ht hx δ g hg) (scratch ht hx δ f hf)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private theorem bits (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private def toggle {X : Type} [AddCommGroup X] (a : X) (i : ZMod 2) : Perm X :=
  if i = 0 then Equiv.refl X else Equiv.subLeft a

private theorem toggle_add {X : Type} [AddCommGroup X] (a : X) (i j : ZMod 2) (x : X) :
    toggle a (i+j) x = toggle a i (toggle a j x) := by
  have h : (1:ZMod 2)+1 = 0 := by decide
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;> simp [toggle,h]

private theorem toggle_stride (b : Band) (i : ZMod 2) (x : b.Label) :
    x + b.stride b.lo i =
      toggle (b.stride b.lo 1) i (toggle 0 i x) := by
  rcases bits i with rfl|rfl <;> simp [toggle, b.stride_zero, add_comm]

variable {α : Type} [Finite α] {a b c : α → Band}

private def reflect (p : Labels c) (w : α → ZMod 2) : Perm (Labels c) :=
  piCongrRight fun i => toggle (p i) (w i)

omit [Finite α] in
private theorem reflect_add (p : Labels c) (u v : α → ZMod 2) (x : Labels c) :
    reflect p (u+v) x = reflect p u (reflect p v x) :=
  funext fun i => toggle_add (p i) (u i) (v i) (x i)

private theorem bits_le (α : Type) [Finite α] :
    √(Info.bits (α → ZMod 2)) ≤ Nat.card α := by
  rw [Info.bits, Nat.card_fun, Nat.card_zmod, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, Real.sqrt_le_iff, sq]
  constructor
  · positivity
  cases Nat.card α with
  | zero => simp
  | succ n =>
    gcongr
    apply (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans
    push_cast
    linarith [show 0 ≤ (n:ℝ) by positivity]

private theorem step (h : Labels.Split a b c)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x : S.Sky (Labels a)} (hx : x.Caps 0 t) :
    dist (send x t)
        (h.equiv.symm ◂ₛ ((0 : S.Flight (Labels b)) ⊗ₛ S.breeze (Labels c) s)) ≤
      dist x (h.equiv.symm ◂ₛ (S.beacon (Labels b) 0 ⊗ₛ S.beacon (Labels c) s)) +
        8 * t * Nat.card α := by
  let k (p : Labels b × Labels b) := Equiv.addRight (Labels.borrowShift b c p.1 p.2)
  have ht := hx.le
  rw [← S.breeze_zero]
  refine compare_split h.equiv k ?_ hx ⟨le_rfl,ht⟩ ⟨hs,hst⟩ (by positivity) ?_
  · intro q z r m
    rw [h.borrow_sub, ← sub_add_eq_sub_sub]
    rfl
  · let hi : Labels c := fun i => (c i).stride (c i).lo 1
    let borrow (p : Labels b × Labels b) (i : α) := (b i).borrow (p.1 i) (p.2 i)
    have hk (p) (z) : k p z = reflect hi (borrow p) (reflect 0 (borrow p) z) :=
      funext fun i => toggle_stride (c i) (borrow p i) (z i)
    have hw := (taps_old S (Labels b) le_rfl le_rfl).ten (taps_now S (Labels b) le_rfl ht)
    exact le_trans
      (scratch_two ht hw borrow _ _ k (reflect_add hi) (reflect_add 0) hk)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (bits_le α) (by positivity)))

end BSD.Ad.World.RC

namespace BSD.Ad.World.RC
public theorem hasKit : Nonempty RecenterKit :=
  ⟨{
    recenter := send
    dist_recenter := dist_send
    recenter_ten := send_ten
    recenter_perm := send_perm
    recenter_beacon S X _ _ _ _ hs hst := send_eq (cool_beacon S X hs hst)
    j_recenter := fun H _ _ hx => j_send H hx
    caps_probe := fun S _ _ _ _ _ _ _ _ _ F _ ht => caps_probe S F ht
    recenter_flag := fun S _ _ _ _ _ _ _ _ _ F _ ht => send_probe S F ht
    recenter_step := step
  }⟩
end BSD.Ad.World.RC

end OAI.NumberTheory.BirchSwinnertonDyer
