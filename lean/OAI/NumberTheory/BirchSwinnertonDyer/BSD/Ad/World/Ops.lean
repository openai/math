module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Actions

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

/-!
# Operations in stabilized space

For coherence and split test import `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb`.
-/

theorem bare_exists (f : ℕ → Core S.e A) :
    ∃ x : S.Space A, ∀ w : S.Layout, x.Rep w (fun n => f n ⊗ₛ w.seat n) := by
  exact bare_exists_aux f

/-- Point needing no spectators. -/
def bare (S : World) {A : Slot} [Live A] (f : ℕ → Core S.e A) : S.Space A :=
  (bare_exists (S:=S) f).choose

theorem bare_rep (S : World) {A : Slot} [Live A] (f : ℕ → Core S.e A) (w : S.Layout) :
    (S.bare f).Rep w (fun n => f n ⊗ₛ w.seat n) :=
  (bare_exists (S:=S) f).choose_spec w

namespace Space

theorem ten_exists (x : S.Space A) (y : S.Space B) :
    ∃ z : S.Space (A*B), ∀ w a v b, x.Rep w a → y.Rep v b →
      z.Rep (w.pair v) (w.pairs v a b) := by
  exact ten_exists_aux x y

theorem act_exists (g : ℕ → Gate S.e A B) (x : S.Space A) :
    ∃ y : S.Space B, ∀ w a, x.Rep w a →
      y.Rep w (fun n => (a n).act ((g n).kron (.refl _))) := by
  exact act_exists_aux g x

/-- Tensor. -/
def ten (x : S.Space A) (y : S.Space B) : S.Space (A*B) :=
  (ten_exists x y).choose

/-- Projective action. -/
def act (g : ℕ → Gate S.e A B) (x : S.Space A) : S.Space B :=
  (act_exists g x).choose

/-- Relabeling. -/
def perm (r : Reindex A B) := act (S:=S) (fun _ => .perm r)

instance : Zero (S.Space A) := ⟨S.bare (fun _ => 0)⟩
instance : Inhabited (S.Space A) := ⟨0⟩

theorem bare_zero : S.bare (fun _ => (0 : Core S.e A)) = 0 := rfl

variable {x : S.Space A} {y : S.Space B}
variable {w v : S.Layout} {a : w.Shot A} {b : v.Shot B}

theorem Rep.ten (ha : x.Rep w a) (hb : y.Rep v b) :
    (x ⊗ₛ y).Rep (w.pair v) (w.pairs v a b) :=
  (ten_exists x y).choose_spec _ _ _ _ ha hb

theorem Rep.act (ha : x.Rep w a) (g : ℕ → Gate S.e A B) :
    (x.act g).Rep w (fun n => (a n).act ((g n).kron (.refl _))) :=
  (act_exists g x).choose_spec _ _ ha

theorem Rep.perm (ha : x.Rep w a) (r : Reindex A B) :
    (r ◂ₛ x).Rep w (fun n => r.mul (.refl _) ◂ₛ a n) := by
  simpa [Core.perm, Gate.perm_mul, Space.perm] using ha.act (fun _ => .perm r)

theorem act_congr {g h : ℕ → Gate S.e A B} (e : ∀ᶠ n in deep, g n = h n)
    (x : S.Space A) : x.act g = x.act h := by
  obtain ⟨w,a,ha⟩ := x.represented
  refine (ha.act g).uniq ((ha.act h).congr ?_)
  exact e.mono fun n en => by rw [en]

end Space

section
variable (S)

theorem edist_bare (f g : ℕ → Core S.e A) :
    Tendsto (fun n => ENNReal.ofReal (S.μ * dist (f n) (g n))) deep
      (𝓝 (edist (S.bare f) (S.bare g))) := by
  simpa using (S.bare_rep f default).edist_lim (S.bare_rep g _)

theorem same_bare {f g : ℕ → Core S.e A}
    (c : ℝ) (h : ∀ᶠ n in deep, dist (f n) (g n) ≤ c) : (S.bare f).Same (S.bare g) := by
  apply (S.bare_rep f default).same_of_bound (S.bare_rep g _) c
  simpa using h

theorem eq_bare {f g : ℕ → Core S.e A}
    (h : Tendsto (fun n => dist (f n) (g n)) deep (𝓝 0)) :
    S.bare f = S.bare g := by
  symm
  apply (S.bare_rep g default).uniq
  apply ((S.bare_rep f _).close_iff _).mp
  simpa using h

theorem bare_congr {f g : ℕ → Core S.e A}
    (h : ∀ᶠ n in deep, f n = g n) : S.bare f = S.bare g :=
  eq_bare S (tendsto_const_nhds.congr' (h.mono fun _ hn => (dist_eq_zero.mpr hn).symm))

theorem act_bare (g : ℕ → Gate S.e A B) (f) :
    (S.bare f).act g = S.bare (fun n => (f n).act (g n)) := by
  symm
  apply (S.bare_rep _ default).uniq
  simpa [Core.act_kron] using (S.bare_rep f default).act g

theorem perm_bare (r : Reindex A B) (f) :
    r ◂ₛ S.bare f = S.bare (fun n => r ◂ₛ f n) := act_bare ..

end

namespace Space

theorem isometry_act (g : ℕ → Gate S.e A B) :
    Isometry (act g) := by
  intro x z
  obtain ⟨w,a,b,ha,hb⟩ := x.common₂ z
  apply tendsto_nhds_unique _ (ha.edist_lim hb)
  simpa using (ha.act g).edist_lim (hb.act g)

@[simp] theorem edist_act (g : ℕ → Gate S.e A B) (x z : S.Space A) :
    edist (x.act g : S.Space B) (z.act g) = edist x z :=
  (isometry_act g).edist_eq x z

theorem isometry_perm (r : Reindex A B) :
    Isometry (perm (S:=S) r) := isometry_act _

@[simp] theorem edist_perm (r : Reindex A B) (x z : S.Space A) :
    edist (r ◂ₛ x) (r ◂ₛ z) = edist x z :=
  (isometry_perm r).edist_eq x z

theorem Rep.lim_sq {x y : S.Space A} {w a b}
    (ha : x.Rep w a) (hb : y.Rep w b) :
    Tendsto (fun n => ENNReal.ofReal (S.μ ^ 2 * dist (a n) (b n) ^ 2)) deep
      (𝓝 (edist x y ^ 2)) := by
  have h := ((ENNReal.continuous_pow 2).tendsto _).comp (ha.edist_lim hb)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp [← mul_pow, ENNReal.ofReal_pow (mul_nonneg S.μ_pos.le dist_nonneg)]

variable {x x' : S.Space A} {y y' : S.Space B}

theorem edist_sq_ten (x : S.Space A) (y : S.Space B) (x' : S.Space A) (y' : S.Space B) :
    edist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = edist x x' ^ 2 + edist y y' ^ 2 := by
  obtain ⟨w,a,a',ha,ha'⟩ := x.common₂ x'
  obtain ⟨v,b,b',hb,hb'⟩ := y.common₂ y'
  refine tendsto_nhds_unique ((ha.ten hb).lim_sq (ha'.ten hb')) ?_
  apply ((ha.lim_sq ha').add (hb.lim_sq hb')).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [Layout.pairs]
  rw [Core.dist_perm, Core.dist_sq_ten, mul_add,
    ENNReal.ofReal_add (by positivity) (by positivity)]

theorem same_ten :
    (x ⊗ₛ y).Same (x' ⊗ₛ y') ↔ x.Same x' ∧ y.Same y' := by
  simpa [ENNReal.pow_ne_top_iff, Same] using
    (show edist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 ≠ ⊤ ↔
       edist x x' ^ 2 ≠ ⊤ ∧ edist y y' ^ 2 ≠ ⊤ by
      rw [edist_sq_ten, ENNReal.add_ne_top])

theorem Same.ten (hx : x.Same x') (hy : y.Same y') :
    (x ⊗ₛ y).Same (x' ⊗ₛ y') :=
  same_ten.mpr ⟨hx,hy⟩

theorem ten_eq_ten :
    x ⊗ₛ y = x' ⊗ₛ y' ↔ x = x' ∧ y = y' := by
  simpa using (show edist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = 0 ↔
      x = x' ∧ y = y' by simp [edist_sq_ten])

@[simp] theorem edist_ten_left (x : S.Space A) (y y' : S.Space B) :
    edist (x ⊗ₛ y) (x ⊗ₛ y') = edist y y' := by
  apply (ENNReal.pow_right_strictMono two_ne_zero).injective
  simp [edist_sq_ten]

@[simp] theorem edist_ten_right (x x' : S.Space A) (y : S.Space B) :
    edist (x ⊗ₛ y) (x' ⊗ₛ y) = edist x x' := by
  apply (ENNReal.pow_right_strictMono two_ne_zero).injective
  simp [edist_sq_ten]

variable (x x' y y') (g : ℕ → Gate S.e A B) (h : ℕ → Gate S.e B C)
variable (r : Reindex A B) (s : Reindex B C)

theorem Same.act {x x' : S.Space A} (hx : x.Same x') (g : ℕ → Gate S.e A B) :
    (x.act g).Same (x'.act g) := by simpa only [Same, edist_act] using hx

theorem Same.perm {x x' : S.Space A} (hx : x.Same x') (r : Reindex A B) :
    (r ◂ₛ x).Same (r ◂ₛ x') := hx.act _

@[simp] theorem act_refl : x.act (fun _ => .refl A) = x := by
  obtain ⟨w,a,ha⟩ := x.represented
  apply (ha.act _).uniq
  refine ha.congr (Eventually.of_forall fun n => ?_)
  have e : (Gate.refl (e:=S.e) A).kron (.refl (w.slot n)) = .refl _ := by
    apply Gate.ext; simp
  rw [e, Core.act_refl]

theorem act_trans :
    x.act (fun n => (g n).trans (h n)) = (x.act g).act h := by
  obtain ⟨w,a,ha⟩ := x.represented
  apply (ha.act _).uniq
  refine ((ha.act g).act h).congr (Eventually.of_forall fun n => ?_)
  have e : ((g n).kron (.refl (w.slot n))).trans ((h n).kron (.refl _)) =
      ((g n).trans (h n)).kron (.refl _) := by
    apply Gate.ext
    simp [Mat.kron_mm]
  rw [← Core.act_trans, e]

@[simp] theorem act_symm_act : (x.act g).act (fun n => (g n).symm) = x := by
  simp [← act_trans]

@[simp] theorem act_act_symm : (y.act (fun n => (g n).symm)).act g = y := by
  simp [← act_trans]

@[simp] theorem perm_refl : (.refl A) ◂ₛ x = x := by simp [perm]

theorem perm_trans : r.trans s ◂ₛ x = s ◂ₛ r ◂ₛ x := by
  simp [perm, Gate.perm_trans, act_trans]

@[simp] theorem perm_symm_perm : r.symm ◂ₛ r ◂ₛ x = x :=
  act_symm_act _ _

@[simp] theorem perm_perm_symm : r ◂ₛ r.symm ◂ₛ y = y :=
  act_act_symm _ _

@[simp] theorem perm_zero : r ◂ₛ (0 : S.Space A) = 0 := by
  simp only [← bare_zero, perm_bare, Core.perm_zero]

end Space

namespace Neb

variable {p : S.Space A} {q : S.Space B}

def ten (x : S.Neb p) (y : S.Neb q) : S.Neb (p ⊗ₛ q) :=
  ⟨x.val ⊗ₛ y.val, x.same.ten y.same⟩

def act (g : ℕ → Gate S.e A B) (x : S.Neb p) : S.Neb (p.act g) :=
  ⟨x.val.act g, x.same.act g⟩

def perm (r : Reindex A B) (x : S.Neb p) : S.Neb (r ◂ₛ p) :=
  x.act (fun _ => .perm r)

variable (g : ℕ → Gate S.e A B) (r : Reindex A B)
variable (x : S.Neb p) (y : S.Neb q) (x' : S.Neb p) (y' : S.Neb q)

@[simp] theorem val_ten : (x ⊗ₛ y).val = x.val ⊗ₛ y.val := rfl

@[simp] theorem val_act : (x.act g).val = x.val.act g := rfl

@[simp] theorem val_perm : (r ◂ₛ x).val = r ◂ₛ x.val := rfl

theorem isometry_act : Isometry (act (p:=p) g) :=
  fun _ _ => Space.edist_act ..

theorem isometry_perm : Isometry (perm (p:=p) r) :=
  fun _ _ => Space.edist_perm ..

@[simp] theorem dist_act : dist (x.act g) (x'.act g) = dist x x' :=
  (isometry_act g).dist_eq ..

@[simp] theorem dist_perm : dist (r ◂ₛ x) (r ◂ₛ x') = dist x x' :=
  (isometry_perm r).dist_eq ..

theorem dist_sq_ten :
    dist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have h : edist (x ⊗ₛ y) (x' ⊗ₛ y') ^ 2 = edist x x' ^ 2 + edist y y' ^ 2 :=
    Space.edist_sq_ten ..
  simpa [ENNReal.toReal_add
    (ENNReal.pow_ne_top (edist_ne_top x x')) (ENNReal.pow_ne_top (edist_ne_top y y')),
    ← dist_edist] using congrArg ENNReal.toReal h

end Neb

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
