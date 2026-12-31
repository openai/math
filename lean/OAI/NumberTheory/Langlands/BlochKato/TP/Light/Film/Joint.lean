module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Read

/-!
# Light: two marks at a seam

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma turn_joint : p.turn.joint b a F d = p.joint a b F.dual d := sup_right_comm ..

lemma turn_joint_dual : p.turn.joint b a F.dual d = p.joint a b F d := by
  rw [turn_joint,Profile.dual_dual]

lemma joint_eq : p.joint a b F d = p.marked F a d ⊔ p.w (d - p.y b) := rfl

lemma joint_pair : p.joint a b F d = p.z F d ⊔ p.pair a b d := sup_assoc ..

lemma z_le_joint : p.z F d ≤ p.joint a b F d := le_sup_left.trans le_sup_left

lemma pair_le_joint : p.pair a b d ≤ p.joint a b F d :=
  joint_pair.ge.trans' le_sup_right

lemma Wide.mono {s} (w : p.Wide r d) (t : s ≤ r) : p.Wide s d :=
  ⟨t.trans_lt w.1,t.trans_lt w.2⟩

end

namespace Lit
variable (l : p.Lit R)
include l

lemma peb_marked (g : Gentle F) (a d) : Peb (p.marked F a d) :=
  l.valid.small_marked g a d

lemma marked_len (g : R.Rated F r) (ha : 0 ≤ a) (w : p.Wide r (d - p.x a)) :
    spanLen (p.w d) - spanLen (p.marked F a d) = Pole.width a * F.moment * p.f d :=
  l.valid.marked_len g.gentle ha (w.high g)

lemma marked_le (g : Gentle F) (ha : 0 ≤ a) (d) : p.marked F a d ≤ p.w d :=
  l.valid.marked_le g ha d


lemma marked_anti (f : Gentle F) (g : Gentle G) (h : F ≤ G) (a d) :
    p.marked G a d ≤ p.marked F a d :=
  sup_le_sup (l.z_anti f g h d) le_rfl

lemma marked_reflect (g : R.Rated F r) (h : a ⊓ b = 0)
    (w : p.Wide r (d - p.x b - p.x a)) :
    p.w (d - p.x b) ⊓ p.marked F a d = p.marked F a (d - p.x b) :=
  (l.valid.stable_x g.gentle h (w.high g)).reflects

lemma marked_y (f : Gentle F) (hb : 0 ≤ b) (a d) :
    p.marked F a (d - p.y b) ≤ p.marked F a d :=
  l.valid.marked_y f a hb d

lemma peb_joint (g : Gentle F) (a b d) : Peb (p.joint a b F d) :=
  have := l.clear
  (l.peb_marked g _ _).sup (l.small _)

lemma joint_le (g : Gentle F) (ha : 0 ≤ a) (hb : 0 ≤ b) (d) :
    p.joint a b F d ≤ p.w d :=
  sup_le (l.marked_le g ha d) (l.shrink_y hb d)

lemma joint_anti (f : Gentle F) (g : Gentle G) (h : F ≤ G) (a b d) :
    p.joint a b G d ≤ p.joint a b F d :=
  sup_le_sup (l.marked_anti f g h a d) le_rfl

variable {c t : Pole K}

lemma joint_mono (h : a ≤ c) (k : b ≤ t) (F d) : p.joint c t F d ≤ p.joint a b F d :=
  sup_le_sup (sup_le_sup le_rfl (l.mono_x h d)) (l.mono_y k d)


/-- CRT reflect on the joint read, x direction. -/
lemma joint_reflect_x (f : R.Rated F r) (h : a ⊓ c = 0) (hb : 0 ≤ b)
    (w : p.Wide r (d - p.x c - p.x a)) :
    p.w (d - p.x c) ⊓ p.joint a b F d = p.joint a b F (d - p.x c) := by
  have u := f.nonneg.trans w.1.le
  have i := l.w_sup_x h (d := d - p.y b) (by
    rwa [sub_right_comm,sub_right_comm d,sub_right_comm _ (p.y b),l.u_y])
  rw [sub_right_comm d (p.y b), sub_right_comm d (p.y b)] at i
  have j : p.w (d - p.x a - p.y b) ≤ p.marked F a d := (l.shrink_y hb _).trans le_sup_right
  rw [joint_eq, ← i, ← sup_assoc, sup_eq_left.mpr j,
    ← inf_sup_assoc_of_le _ (l.shrink_y hb _), l.marked_reflect f h w]
  rfl


open Beam (posL posR)

/-- Meet on disjoint x marks. -/
lemma joint_inf (f : R.Rated F r) (h : a ⊓ c = 0) (hb : 0 ≤ b)
    (w : p.Wide r (d - p.x (a+c))) :
    p.joint a b F d ⊓ p.joint c b F d = p.joint (a+c) b F d := by
  refine le_antisymm ?_ (le_inf
    (l.joint_mono (le_add_of_nonneg_right (posR h)) le_rfl F d)
    (l.joint_mono (le_add_of_nonneg_left (posL h)) le_rfl F d))
  have e : d - p.x c - p.x a = d - p.x (a+c) := by rw [map_add]; abel
  let Y := p.z F d ⊔ p.w (d - p.y b)
  have i (x) : p.joint x b F d = p.w (d - p.x x) ⊔ Y := by
    rw [joint, sup_comm (p.z F d), sup_assoc]
  have j (x) : Y ≤ p.joint x b F d := by rw [i]; exact le_sup_right
  rw [i c, ← inf_sup_assoc_of_le _ (j a), inf_comm,
    l.joint_reflect_x f h hb (by rwa [e])]
  refine sup_le ?_ (j _)
  rw [joint,joint,e, sub_right_comm d (p.x c)]
  exact sup_le_sup (sup_le_sup (l.z_shrink_x f.gentle (posR h) d) le_rfl)
    (l.shrink_x (posR h) _)

variable [R.Valid]

lemma joint_reflect_y (f : R.Rated F r) (h : b ⊓ t = 0) (ha : 0 ≤ a)
    (w : p.Wide r (d - p.y t - p.y b)) :
    p.w (d - p.y t) ⊓ p.joint a b F d = p.joint a b F (d - p.y t) := by
  rw [← turn_joint_dual (p := p) (d := d),
    ← turn_joint_dual (p := p) (d := d - p.y t)]
  exact l.turn.joint_reflect_x f.dual h ha (p.turn_wide.mpr w)

lemma joint_reflect (f : R.Rated F r) (h : a ⊓ c = 0) (k : b ⊓ t = 0)
    (w : p.Wide r (d - p.x a - p.y b)) :
    p.w d ⊓ p.joint a b F (d + p.x c + p.y t) = p.joint a b F d := by
  have x := l.joint_reflect_x f h (posL k) (d := d + p.x c) (by
    rw [add_sub_cancel_right]; exact l.widen_y (posL k) w)
  have y := l.joint_reflect_y f k (posL h) (d := d + p.x c + p.y t) (by
    rw [add_sub_cancel_right]; apply l.widen_x (posR h)
    rw [sub_right_comm,add_sub_cancel_right]
    apply l.widen_x (posL h)
    rwa [sub_right_comm])
  rw [add_sub_cancel_right] at x y
  rw [← x,← y,← inf_assoc,inf_eq_left.mpr (l.grow_x (posR h) d)]

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
