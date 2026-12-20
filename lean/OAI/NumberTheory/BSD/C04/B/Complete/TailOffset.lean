module

public import OAI.NumberTheory.BSD.C04.B.Complete.TailPair

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr)
variable {B D : Box} {a b c w t : ℝ}
variable {m n : ℕ}

@[expose] def P : Bool → pr
  | false => H.p
  | true => H.q

theorem add_nat (w : ℝ) (n : ℕ) : w ≤ w + n :=
  le_add_of_nonneg_right (Nat.cast_nonneg n)

theorem add_nat_mono (w : ℝ) (h : n ≤ m) : w + n ≤ w + m :=
  add_le_add le_rfl (Nat.cast_le.mpr h)

theorem shift (h : a ≤ b) (n : ℕ) : a + n ≤ b + n := add_le_add h le_rfl

abbrev coeff (B : Box) (w : ℝ) (n : ℕ) (i) :=
  H.rad B (H.P i) (add_nat (w + n) n)

@[expose] def obj (B : Box) (w : ℝ) (n : ℕ) := Pair.bundle (H.coeff B w n)

abbrev π (B : Box) (w : ℝ) (n : ℕ) (i : Bool) : H.obj B w n ⟶ᵦ H.U B (w + n) :=
  Pair.π (H.coeff B w n) i

theorem rel (B : Box) (w : ℝ) (n : ℕ) :
    H.rad B (H.P true) (add_nat (w + n) n) ∘ᵦ H.π B w n false =
      H.rad B (H.P false) (add_nat (w + n) n) ∘ᵦ H.π B w n true :=
  Pair.rel _

theorem ext_π {Z : A.Bundle} {f g : Z ⟶ᵦ H.obj B w n}
    (e : ∀ i, H.π B w n i ∘ᵦ f = H.π B w n i ∘ᵦ g) : f = g :=
  Pair.ext _ e

/-- Compare `U` to each offset. -/
def start (B : Box) (w : ℝ) (n : ℕ) : H.U B w ⟶ᵦ H.obj B w n :=
  Pair.lift _ fun i => H.rad B (H.P i) (add_nat w n)

theorem π_start (B : Box) (w : ℝ) (n : ℕ) (i) :
    H.π B w n i ∘ᵦ H.start B w n = H.rad B (H.P i) (add_nat w n) :=
  Pair.π_lift (H.coeff B w n) _ (H.rad_comm _ _ _ _ _ _ _ (by ring)) _

/-- Increasing the offset. -/
def up (B : Box) (w : ℝ) (h : n ≤ m) : H.obj B w n ⟶ᵦ H.obj B w m :=
  Pair.lift _ fun i => H.rad B (H.P i) (add_nat_mono w h) ∘ᵦ H.π B w n i

private theorem braid (B : Box) (p q : pr) (w : ℝ) (h : n ≤ m)
    {X : A.Bundle} (a : X ⟶ᵦ H.U B (w+n)) :
    H.rad B q (add_nat (w+m) m) ∘ᵦ H.rad B p (add_nat_mono w h) ∘ᵦ a =
      (H.rad B q (add_nat_mono (w+m) h) ∘ᵦ H.rad B p (shift (add_nat_mono w h) n)) ∘ᵦ
        H.rad B q (add_nat (w+n) n) ∘ᵦ a := by
  rw [← H.rad_comp B q (add_nat (w+m) n) (add_nat_mono (w+m) h), comp_assoc]
  rw [← comp_assoc (H.rad B q (add_nat (w+m) n)),
      H.rad_comm B p q (add_nat_mono w h) (add_nat (w+m) n) (add_nat (w+n) n)
        (shift (add_nat_mono w h) n) (by ring)]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem π_up (B : Box) (w : ℝ) (h : n ≤ m) (i) :
    H.π B w m i ∘ᵦ H.up B w h =
      H.rad B (H.P i) (add_nat_mono w h) ∘ᵦ H.π B w n i := by
  unfold up π
  apply Pair.π_lift
  dsimp only [coeff]
  rw [H.braid B _ _ w h, H.braid B (H.P true) _ w h,
      H.rad_comm B _ _ (shift (add_nat_mono w h) n) _ (shift (add_nat_mono w h) n)
        (add_nat_mono (w+m) h) (by ring), H.rel]

/-- Radix at a fixed offset. -/
def orad (B : Box) (p : pr) (h : a ≤ b) (n : ℕ) : H.obj B a n ⟶ᵦ H.obj B b n :=
  Pair.lift _ fun i => H.rad B p (shift h n) ∘ᵦ H.π B a n i

theorem π_orad (B : Box) (p : pr) (h : a ≤ b) (n : ℕ) (i) :
    H.π B b n i ∘ᵦ H.orad B p h n = H.rad B p (shift h n) ∘ᵦ H.π B a n i := by
  unfold orad
  apply Pair.π_lift
  dsimp only [coeff]
  have key (i) (u : H.obj B a n ⟶ᵦ H.U B (a+n)) :
      H.rad B (H.P i) (add_nat (b+n) n) ∘ᵦ H.rad B p (shift h n) ∘ᵦ u =
      H.rad B p (shift (shift h n) n) ∘ᵦ H.rad B (H.P i) (add_nat (a+n) n) ∘ᵦ u := by
    rw [← comp_assoc, ← comp_assoc, H.rad_comm B p _ _ _ (add_nat (a+n) n)
          (shift (shift h n) n) (by ring)]
  rw [key true, key false, H.rel]

/-- Restriction at a fixed offset. -/
def ores (h : D ≤ B) (w : ℝ) (n : ℕ) : H.obj B w n ⟶ᵦ H.obj D w n :=
  Pair.lift _ fun i => H.res h (w+n) ∘ᵦ H.π B w n i

theorem π_ores (h : D ≤ B) (w : ℝ) (n : ℕ) (i) :
    H.π D w n i ∘ᵦ H.ores h w n = H.res h (w+n) ∘ᵦ H.π B w n i := by
  unfold ores
  apply Pair.π_lift
  dsimp only [coeff]
  rw [← comp_assoc, ← H.res_rad, comp_assoc, H.rel, ← comp_assoc, H.res_rad, comp_assoc]

/-! ## Relations -/

theorem up_id (B : Box) (w : ℝ) (n : ℕ) :
    H.up B w (le_refl n) = (H.obj B w n).id := by
  apply H.ext_π; intro i
  rw [π_up, rad_id, id_comp, comp_id]

theorem up_comp (B : Box) (w : ℝ) {k} (h : n ≤ m) (h' : m ≤ k) :
    H.up B w h' ∘ᵦ H.up B w h = H.up B w (h.trans h') := by
  apply H.ext_π; intro i
  rw [← comp_assoc, π_up, comp_assoc, π_up, π_up, ← comp_assoc, rad_comp]

theorem up_start (B : Box) (w : ℝ) (h : n ≤ m) :
    H.up B w h ∘ᵦ H.start B w n = H.start B w m := by
  apply H.ext_π; intro i
  rw [← comp_assoc, π_up, comp_assoc, π_start, π_start, rad_comp]

theorem orad_start (B : Box) (p : pr) (h : a ≤ b) (n : ℕ) :
    H.orad B p h n ∘ᵦ H.start B a n = H.start B b n ∘ᵦ H.rad B p h := by
  apply H.ext_π; intro i
  rw [← comp_assoc, π_orad, comp_assoc, π_start, ← comp_assoc, π_start]
  exact H.rad_comm _ _ _ _ _ _ _ (by ring)

theorem ores_start (h : D ≤ B) (w : ℝ) (n : ℕ) :
    H.ores h w n ∘ᵦ H.start B w n = H.start D w n ∘ᵦ H.res h w := by
  apply H.ext_π; intro i
  rw [← comp_assoc, π_ores, comp_assoc, π_start, ← comp_assoc, π_start, res_rad]

theorem orad_id (B : Box) (p : pr) (w : ℝ) (n : ℕ) :
    H.orad B p (le_refl w) n = (H.obj B w n).id := by
  apply H.ext_π; intro i
  rw [π_orad, rad_id, id_comp, comp_id]

theorem orad_comp (B : Box) (p : pr) (h : a ≤ b) (h' : b ≤ c) (n : ℕ) :
    H.orad B p h' n ∘ᵦ H.orad B p h n = H.orad B p (h.trans h') n := by
  apply H.ext_π; intro i
  rw [← comp_assoc, π_orad, comp_assoc, π_orad, π_orad, ← comp_assoc, rad_comp]

theorem ores_id (B : Box) (w : ℝ) (n : ℕ) :
    H.ores (le_refl B) w n = (H.obj B w n).id := by
  apply H.ext_π; intro i
  rw [π_ores, res_id, id_comp, comp_id]

theorem ores_comp {B' : Box} (h : D ≤ B) (h' : B ≤ B') (w : ℝ) (n : ℕ) :
    H.ores h w n ∘ᵦ H.ores h' w n = H.ores (h.trans h') w n := by
  apply H.ext_π; intro i
  rw [← comp_assoc, π_ores, comp_assoc, π_ores, π_ores, ← comp_assoc, res_comp]

omit [A.Tensor] in
private theorem paste {X Y Y' Z X₁ Y₁ Y₁' Z₁ : A.Bundle}
    {x : X ⟶ᵦ X₁} {y : Y ⟶ᵦ Y₁} {y' : Y' ⟶ᵦ Y₁'} {z : Z ⟶ᵦ Z₁}
    {f : X ⟶ᵦ Y} {g : Y ⟶ᵦ Z} {f' : X ⟶ᵦ Y'} {g' : Y' ⟶ᵦ Z}
    {f₁ : X₁ ⟶ᵦ Y₁} {g₁ : Y₁ ⟶ᵦ Z₁} {f₁' : X₁ ⟶ᵦ Y₁'} {g₁' : Y₁' ⟶ᵦ Z₁}
    (a : z ∘ᵦ g = g₁ ∘ᵦ y) (b : y ∘ᵦ f = f₁ ∘ᵦ x)
    (c : z ∘ᵦ g' = g₁' ∘ᵦ y') (d : y' ∘ᵦ f' = f₁' ∘ᵦ x)
    (e : g₁ ∘ᵦ f₁ = g₁' ∘ᵦ f₁') : z ∘ᵦ g ∘ᵦ f = z ∘ᵦ g' ∘ᵦ f' := by
  rw [← comp_assoc, a, comp_assoc, b, ← comp_assoc, e,
      comp_assoc, ← d, ← comp_assoc, ← c, comp_assoc]

theorem orad_comm (B : Box) (p q : pr) {d : ℝ}
    (hab : a ≤ b) (hbd : b ≤ d) (hac : a ≤ c) (hcd : c ≤ d) (he : b-a = d-c) (n : ℕ) :
    H.orad B q hbd n ∘ᵦ H.orad B p hab n = H.orad B p hcd n ∘ᵦ H.orad B q hac n := by
  apply H.ext_π; intro i
  exact paste (H.π_orad ..) (H.π_orad ..) (H.π_orad ..) (H.π_orad ..)
    (H.rad_comm _ _ _ _ _ _ _ (by linarith))

theorem orad_up (B : Box) (p : pr) (h : a ≤ b) (hn : n ≤ m) :
    H.orad B p h m ∘ᵦ H.up B a hn = H.up B b hn ∘ᵦ H.orad B p h n := by
  apply H.ext_π; intro i
  exact paste (H.π_orad ..) (H.π_up ..) (H.π_up ..) (H.π_orad ..)
    (H.rad_comm _ _ _ _ _ _ _ (by ring))

theorem ores_up (h : D ≤ B) (w) (hn : n ≤ m) :
    H.ores h w m ∘ᵦ H.up B w hn = H.up D w hn ∘ᵦ H.ores h w n := by
  apply H.ext_π; intro i
  exact paste (H.π_ores ..) (H.π_up ..) (H.π_up ..) (H.π_ores ..) (H.res_rad ..)

theorem ores_orad (h : D ≤ B) (p : pr) (hab : a ≤ b) (n : ℕ) :
    H.ores h b n ∘ᵦ H.orad B p hab n = H.orad D p hab n ∘ᵦ H.ores h a n := by
  apply H.ext_π; intro i
  exact paste (H.π_ores ..) (H.π_orad ..) (H.π_orad ..) (H.π_ores ..) (H.res_rad ..)

end OAI.NumberTheory.BSD.C04.TailData
