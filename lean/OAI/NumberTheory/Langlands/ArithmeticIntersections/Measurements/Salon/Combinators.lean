module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Core
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Defined

/-!
# Multisite packets: combinators for clients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon

open OC Filter Oscillator

variable {p : ℕ} [Fact p.Prime] {s : Scale} {f : Frame s}

variable {P : Spool p s} {V W I : Type} {m n : ℕ} {r t u : ℝ}

namespace Post

open MvPolynomial
variable {w : V → ℝ}

lemma safe_one : Safe (p := p) f (fun _ _ _ => 1) w 0 := by
  constructor
  · exact .of_forall fun _ => .of_forall fun _ _ _ => defined_one
  · exact ⟨0, .of_forall fun _ _ _ => by simp⟩
  · exact fun ε he => .of_forall fun _ _ _ => gauss_one.mono
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

lemma sound_one : Sound (p := p) f (fun _ _ _ => 1) 0 := by
  constructor
  · exact .of_forall fun E => .of_forall fun _ _ _ => E.one_mem
  · exact fun ε he => .of_forall fun _ _ _ => grade_one.mono
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

section
variable {x y : Post s (Poly p V)}

lemma Safe.mono (h : Safe f x w t) (hu : u ≤ t) : Safe f x w u :=
  { h with
    cost := fun ε he => (h.cost ε he).mono fun _ k _ _ =>
      (k _ _).mono (mul_le_mul_of_nonneg_right (sub_le_sub_right hu _) (by positivity)) }

lemma Safe.mul (h : Safe f x w t) (g : Safe f y w u) :
    Safe f (fun i k l => x i k l * y i k l) w (t + u) := by
  constructor
  · filter_upwards [h.fixed, g.fixed] with E a b
    filter_upwards [a, b] with i a b k l
    exact (a _ _).mul (b _ _)
  · obtain ⟨m, a⟩ := h.degree
    obtain ⟨n, b⟩ := g.degree
    use m + n
    filter_upwards [a, b] with i a b k l
    rw [add_mul]
    exact (totalDegree_mul ..).trans (Nat.add_le_add (a _ _) (b _ _))
  · intro ε he
    filter_upwards [h.cost _ (half_pos he), g.cost _ (half_pos he)] with i a b k l
    exact ((a _ _).mul (b _ _)).mono (by apply le_of_eq; ring)
end

section
variable {x y : Post s (QpBar p)}

lemma Sound.mono (h : Sound f x t) (hu : u ≤ t) : Sound f x u :=
  { h with
    cost := fun ε he => (h.cost ε he).mono fun _ k _ _ =>
      (k _ _).mono (mul_le_mul_of_nonneg_right (sub_le_sub_right hu _) (by positivity)) }

lemma Sound.mul (h : Sound f x t) (g : Sound f y u) :
    Sound f (fun i k l => x i k l * y i k l) (t + u) := by
  constructor
  · filter_upwards [h.fixed, g.fixed] with E a b
    filter_upwards [a, b] with i a b k l
    exact E.mul_mem (a _ _) (b _ _)
  · intro ε he
    filter_upwards [h.cost _ (half_pos he), g.cost _ (half_pos he)] with i a b k l
    exact ((a _ _).mul (b _ _)).mono (by apply le_of_eq; ring)
end

lemma safe_prod {h : Finset I} {x : I → Post s (Poly p V)} {c : I → ℝ}
    (g : ∀ a ∈ h, Safe f (x a) w (c a)) :
    Safe f (fun i k l => ∏ a ∈ h, x a i k l) w (∑ a ∈ h, c a) := by
  classical
  induction h using Finset.induction_on with
  | empty => simpa using (safe_one (p := p) (f := f) (w := w))
  | insert a h ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (g _ (Finset.mem_insert_self ..)).mul (ih fun _ hb => g _ (Finset.mem_insert_of_mem hb))

lemma sound_prod {h : Finset I} {x : I → Post s (QpBar p)} {c : I → ℝ}
    (g : ∀ a ∈ h, Sound f (x a) (c a)) :
    Sound f (fun i k l => ∏ a ∈ h, x a i k l) (∑ a ∈ h, c a) := by
  classical
  induction h using Finset.induction_on with
  | empty => simpa using (sound_one (p := p) (f := f))
  | insert a h ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (g _ (Finset.mem_insert_self ..)).mul (ih fun _ hb => g _ (Finset.mem_insert_of_mem hb))

lemma Sound.C {x : Post s (QpBar p)} (h : Sound f x t) :
    Safe f (fun i k l => C (x i k l)) w t where
  fixed := h.fixed.mono fun _ g => g.mono fun _ a _ _ => defined_C (a ..)
  degree := ⟨0, .of_forall fun _ _ _ => by simp⟩
  cost ε he := (h.cost ε he).mono fun _ a _ _ => gauss_C (a ..)

variable {x : Post s (Poly p V)}

lemma Safe.rename {z : W → ℝ} (h : Safe f x w t) (a : V → W) (ha : ∀ v, w v ≤ z (a v)) :
    Safe f (fun i k l => rename a (x i k l)) z t where
  fixed := h.fixed.mono fun _ g => g.mono fun _ b _ _ => (b _ _).rename _
  degree := by
    obtain ⟨d, b⟩ := h.degree
    exact ⟨d, b.mono fun _ b _ _ => (totalDegree_rename_le ..).trans (b ..)⟩
  cost ε he := (h.cost ε he).mono fun _ b _ _ => (b _ _).rename ha

lemma Safe.mux (h : Safe f x w t) (hP : P.Works f r m) (j : P.J) :
    Safe f (P.mux j x) w (-r + t) := by
  have g := (hP.encode j).C.mul h
  unfold Spool.mux Spool.zip
  simp only [Algebra.smul_def, algebraMap_eq]
  constructor
  · exact g.fixed.mono fun _ a => a.mono fun _ b _ _ => defined_sum fun _ _ => b _ _
  · obtain ⟨d, a⟩ := g.degree
    refine ⟨d, a.mono fun _ b _ _ => ?_⟩
    apply totalDegree_finsetSum_le
    exact fun _ _ => b _ _
  · exact fun ε he => (g.cost ε he).mono fun _ b _ _ => gauss_sum fun _ _ => b _ _

lemma Sound.mux {x : Post s (QpBar p)} (h : Sound f x t) (hP : P.Works f r m) (j : P.J) :
    Sound f (P.mux j x) (-r + t) := by
  have g := (hP.encode j).mul h
  unfold Spool.mux Spool.zip
  simp only [smul_eq_mul]
  constructor
  · exact g.fixed.mono fun E a => a.mono fun _ b _ _ => E.sum_mem fun _ _ => b _ _
  · exact fun ε he => (g.cost ε he).mono fun _ b _ _ => grade_sum fun _ _ => b _ _

def entries (x : Post s (Poly p V)) (i : s.ι) : Set (Poly p V) :=
  {z | ∃ k l, x i k l = z}

lemma Safe.tame [Finite V] (h : Safe f x w t) : Tame s x.entries := by
  obtain ⟨d, hd⟩ := h.degree
  constructor
  · refine ⟨d, hd.mono ?_⟩
    rintro _ a _ ⟨_, _, rfl⟩
    exact a ..
  · obtain ⟨c, hc⟩ := (Set.finite_range w).bddAbove
    let C := max 0 c
    use min 0 (t - 1) - d * C
    filter_upwards [hd, h.cost 1 one_pos] with i hi b
    rintro _ ⟨k, l, rfl⟩
    refine ((b _ _).reweight (C := C) (le_max_left ..) (fun v => ?_) (hi _ _)).mono ?_
    · simpa [C] using (hc (Set.mem_range_self v)).trans (le_max_right 0 c)
    · push_cast
      have := mul_le_mul_of_nonpos_left
        (show (f.k i : ℝ) ≤ s.K i by exact_mod_cast f.k_le i) (min_le_left (0 : ℝ) (t - 1))
      linarith [mul_le_mul_of_nonneg_right (min_le_right 0 (t - 1))
        (Nat.cast_nonneg (α := ℝ) (f.k i))]
  · filter_upwards [h.fixed] with _ a
    filter_upwards [a] with _ b
    rintro _ ⟨_, _, rfl⟩
    exact b _ _

end Post

namespace Spool

variable {A : Type} [AddCommGroup A] [Module (QpBar p) A]
  {x : s.ι → A} {y : P.J → Post s A}
variable {B : Type} [AddCommGroup B] [Module (QpBar p) B]

lemma Leads.mono (h : P.Leads m x y) (mn : m ≤ n) : P.Leads n x y :=
  Eventually.mono h fun _ hi k => (hi k).mono (Nat.mul_le_mul_right _ mn)

lemma leads_const (x : s.ι → A) : P.Leads m x (fun _ i _ _ => x i) := by
  refine .of_forall fun i _ => ?_
  convert Template.Grid.Band.const (x i) using 1
  funext a; rcases a with _ | ⟨_, _⟩ <;> rfl

lemma Leads.map (h : P.Leads m x y) (L : A →ₗ[QpBar p] B) :
    P.Leads m (fun i => L (x i)) (fun j i k l => L (y j i k l)) := by
  filter_upwards [h] with i a k
  convert (a k).map L using 1
  funext b; rcases b with _ | ⟨_, _⟩ <;> rfl

lemma map_mux (P : Spool p s) (j : P.J) (x : Post s A) (L : A →ₗ[QpBar p] B)
    (i : s.ι) (k l : Chair i) :
    L (P.mux j x i k l) = P.mux j (fun i k l => L (x i k l)) i k l := by
  simp [mux, zip, map_sum, map_smul]

variable {R : Type} [CommRing R] [Algebra (QpBar p) R]
  {u u' : s.ι → R} {v v' : P.J → Post s R}

lemma Leads.mul (h : P.Leads m u v) (h' : P.Leads n u' v') :
    P.Leads (m + n) (fun i => u i * u' i) (fun j i k l => v j i k l * v' j i k l) := by
  filter_upwards [h, h'] with i a b k
  rw [add_mul]
  convert (a k).mul (b k) using 1
  funext c; rcases c with _ | ⟨_, _⟩ <;> rfl

lemma leads_prod {h : Finset I} {x : I → s.ι → R} {y : I → P.J → Post s R} {d : I → ℕ}
    (a : ∀ b ∈ h, P.Leads (d b) (x b) (y b)) :
    P.Leads (∑ b ∈ h, d b) (fun i => ∏ b ∈ h, x b i) (fun j i k l => ∏ b ∈ h, y b j i k l) := by
  classical
  induction h using Finset.induction_on with
  | empty => simpa using leads_const (P := P) (m := 0) (fun _ => (1 : R))
  | insert b h hb ih =>
      simp only [Finset.prod_insert hb, Finset.sum_insert hb]
      exact (a _ (Finset.mem_insert_self ..)).mul (ih fun _ hc => a _ (Finset.mem_insert_of_mem hc))

end Spool

variable {H T : Type} {a b : Reading p H T → ℝ}

lemma Tone.neg (ha : Tone a) : Tone (fun x => - a x) := by
  simpa using ha.mul (-1)

lemma Tone.sub (ha : Tone a) (hb : Tone b) : Tone (fun x => a x - b x) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

lemma tone_sum {h : Finset I} {g : I → Reading p H T → ℝ}
    (a : ∀ i ∈ h, Tone (g i)) :
    Tone (fun x => ∑ i ∈ h, g i x) := by
  classical
  induction h using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i h hi ih =>
      simp only [Finset.sum_insert hi]
      exact (a _ (Finset.mem_insert_self ..)).add (ih fun _ hc => a _ (Finset.mem_insert_of_mem hc))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon
