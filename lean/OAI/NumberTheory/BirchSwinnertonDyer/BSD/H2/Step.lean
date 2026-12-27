module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.Cross

/-!
# Steps of anchored systems

Isometric maps on centered states at labels. In particular, label
permutations, tensors, anchors and specializations are preserved and heights
don't increase. This is the comparison notion used in saturation;
it need not come from an embedding of the entire underlying systems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory
open P2.Count (Scale)

variable {P : Places} {G H K : Rig} {σ : Scale}
variable {A B : Label σ} {j : Option P}
variable {X : Anchored P G σ} {Y : Anchored P H σ} {Z : Anchored P K σ}


structure Step (X : Anchored P G σ) (Y : Anchored P H σ) where
  /-- Meaningful on centered states only. -/
  map (j : Option P) {A : Label σ} : X.st j A → Y.st j A
  centered {j : Option P} {A : Label σ} {x : X.st j A} :
    Centered x → Centered (map j x)
  dist_map {j : Option P} {A : Label σ} {x y : X.st j A} :
    Centered x → Centered y → dist (map j x) (map j y) = dist x y
  map_c (j t A) : map j (X.c j t A) = Y.c j t A
  map_act {j : Option P} {A B : Label σ} (e : A ≅ B) {x : X.st j A} :
    Centered x → map j (X.act e x) = Y.act e (map j x)
  map_ten {j : Option P} {A B : Label σ} {x : X.st j A} {y : X.st j B} :
    Centered x → Centered y → map j (X.ten x y) = Y.ten (map j x) (map j y)
  map_R (v) {A : Label σ} {x : X.st none A} :
    Centered x → map (some v) (X.R v x) = Y.R v (map none x)
  h_le {A : Label σ} {x : X.st none A} : Centered x → Y.h (map none x) ≤ X.h x

section
variable {F : Assignment G σ} {U : Raw G}
variable {x : F.point U A} {y : F.point U B}

lemma Centered.as_act (hx : Centered x) (e : A ≅ B) : Centered (F.act e x) :=
  hx.act _

lemma Centered.as_ten [U.Geo] (hx : Centered x) (hy : Centered y) :
    Centered (F.ten x y) := (hx.ten hy).act _

end

namespace Step

attribute [simp] map_c

variable (f : Step X Y)

@[simp] lemma map_zero (j : Option P) (A : Label σ) :
    f.map j (0 : X.st j A) = 0 := by
  simpa using f.map_c j 0 A

lemma map_inj {x y : X.st j A} (hx : Centered x) (hy : Centered y) :
    f.map j x = f.map j y ↔ x = y := by
  rw [← dist_eq_zero, f.dist_map hx hy, dist_eq_zero]

lemma norm_map {x : X.st j A} (hx : Centered x) :
    dist 0 (f.map j x) = dist 0 x := by
  rw [← f.map_zero, f.dist_map centered_zero hx]

lemma pair_map {x y : X.st j A} (hx : Centered x) (hy : Centered y) :
    pair (f.map j x) (f.map j y) = pair x y := by
  rw [pair, f.dist_map hx hy, f.norm_map hx, f.norm_map hy]
  rfl

lemma emits {x : X.st j A} {y : X.st j B} (hx : Centered x) (hy : Centered y)
    (u : Label.Map A B) :
    Y.emits (f.map j x) u (f.map j y) ↔ X.emits x u y := by
  unfold Assignment.emits
  rw [← f.map_ten hx hy, ← f.map_act _ (hx.as_ten hy)]
  exact f.map_inj ((hx.as_ten hy).as_act _) (hx.as_ten hy)


lemma map_mix (t : ℝ) {x y : X.st j A} (hx : Centered x) (hy : Centered y) :
    f.map j (mix t x y) = mix t (f.map j x) (f.map j y) := by
  rw [← mix_clip _ (f.map j x)]
  apply IsMix.eq_mix _ (clip_mem _)
  have h := hx.mix hy t
  rw [IsMix, f.dist_map hx h, f.dist_map h hy, f.dist_map hx hy]
  exact isMix_mix_clip ..

lemma map_scale (t : ℝ) {x : X.st none A} (hx : Centered x) :
    f.map none (scale t x) = scale t (f.map none x) := by
  rcases le_total t 0 with ht | ht
  · rw [scale_nonpos ht, scale_nonpos ht, f.map_zero]
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have h := hx.scale t
  rw [dist_sq_pair, pair_scale_right ht, f.pair_map h hx,
    pair_scale_left ht, pair_self, f.norm_map h, dist_zero_scale ht,
    dist_zero_scale ht, f.norm_map hx]
  ring

lemma J_map (v : P) {x : X.st none A} {z : X.st (some v) A}
    (hx : Centered x) (hz : Centered z) :
    (Y.solar _ v).J (f.map none x) (f.map (some v) z) = (X.solar _ v).J x z := by
  have e (t : ℝ) :
      pair (Y.solar _ v (scale t (f.map none x))) (f.map (some v) z) =
        pair (X.solar _ v (scale t x)) z := by
    rw [← f.map_scale t hx, System.solar_apply, ← f.map_R v (hx.scale t)]
    exact f.pair_map ((X.centered_R ..).mpr (hx.scale t)) hz
  apply le_antisymm
  · apply Solar.J_le _ _ _ (dist 0 z ^ 2 / 2)
    intro t ht
    rw [e]
    exact Solar.pair_le_J _ ht ..
  · apply Solar.le_J _ _ _ 0
    intro t ht
    rw [e, add_zero]
    exact Solar.J_le_pair _ ht ..


def id (X : Anchored P G σ) : Step X X where
  map _ {_} x := x
  centered hx := hx
  dist_map _ _ := rfl
  map_c _ _ _ := rfl
  map_act _ := fun _ => rfl
  map_ten _ _ := rfl
  map_R _ := fun _ => rfl
  h_le _ := le_refl _

def trans (g : Step Y Z) : Step X Z where
  map j {_} x := g.map j (f.map j x)
  centered hx := g.centered (f.centered hx)
  dist_map hx hy := (g.dist_map (f.centered hx) (f.centered hy)).trans (f.dist_map hx hy)
  map_c j t A := by simp
  map_act e := fun hx => by rw [f.map_act e hx, g.map_act e (f.centered hx)]
  map_ten hx hy := by rw [f.map_ten hx hy, g.map_ten (f.centered hx) (f.centered hy)]
  map_R v := fun hx => by rw [f.map_R v hx, g.map_R v (f.centered hx)]
  h_le hx := (g.h_le (f.centered hx)).trans (f.h_le hx)

end Step

namespace Sat

/-- Expense and objective for one reference per site. -/
def spend (X : Anchored P G σ) (s : Finset P) {A : Label σ}
    (z : ∀ j, X.st j A) : X.st none A → WithTop ℝ :=
  expense P.weight (X.solar _) X.h s (fun v => z (some v)) (z none)

def phi (X : Anchored P G σ) (s : Finset P) {A : Label σ}
    (z : ∀ j, X.st j A) : X.st none A → WithTop ℝ :=
  objective (spend X s z)

lemma prox_spend (s : Finset P) (z : ∀ j, X.st j A) :
    prox (spend X s z) = X.optimum s z := rfl

end Sat

namespace Step
open Sat
variable (f : Step X Y)

lemma spend_le (s : Finset P) {z : ∀ j, X.st j A} (hz : ∀ j, Centered (z j))
    {x : X.st none A} (hx : Centered x) :
    spend Y s (fun j => f.map j (z j)) (f.map none x) ≤ spend X s z x := by
  simp only [spend, expense, aug, Jsum, f.pair_map hx (hz none),
    fun v => f.J_map v hx (hz _)]
  exact add_le_add (add_le_add (f.h_le hx) le_rfl) le_rfl

lemma phi_le (s : Finset P) {z : ∀ j, X.st j A} (hz : ∀ j, Centered (z j))
    {x : X.st none A} (hx : Centered x) :
    phi Y s (fun j => f.map j (z j)) (f.map none x) ≤ phi X s z x := by
  unfold phi objective
  rw [f.norm_map hx]
  exact add_le_add (f.spend_le s hz hx) le_rfl

end Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
