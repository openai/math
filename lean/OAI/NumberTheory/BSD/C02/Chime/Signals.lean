module

public import OAI.NumberTheory.BSD.C02.Chime.Moves
public import OAI.NumberTheory.RankCircuits.Bose.Tap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Bell

open Transcendence.Tensor RankCircuits RankCircuits.Bose ExtendedRiemannHypothesis Filter WireGeometry
open scoped Classical

variable {p : Nat.Primes} {A B : Type}


open Polynomial

variable {α β : Type}

section

variable (p)

abbrev Dev.recorder (f : α → β) (x : Site) : Dev (α → Cp p) :=
  Dev.atom x (fun _ => 0) (fun i a => if f a = i then 1 else 0)

def record (f : α → β) (x : Site) : Bell p (α → Cp p) :=
  mk p fun _ => Dev.recorder p f x

variable [CommRing A] [Algebra (Cp p) A]

abbrev Dev.tapped [Monoid B] (t : ℕ+) (y : B) (x : Site) (b : ℝ) : Dev B :=
  Dev.atom x (fun n : ℕ => b / t * n) (fun n => y ^ n)

def taps (y : ℕ+ → A) (x : ℕ+ → Site) (b : ℕ+ → ℝ) : Bell p A :=
  mk p fun t => Dev.tapped t (y t) (x t) (b t)

def tap (y : A) (x : Site) (b : ℝ) : Bell p A :=
  taps p (fun _ => y) (fun _ => x) (fun _ => b)

structure Shot where
  site : Site
  depth : ℝ

abbrev Dev.rooting (t : ℕ+) (u : Shot) : Dev (A[X] →ₗ[Cp p] A) :=
  Dev.atom u.site (fun n : ℕ => -(u.depth / t * n))
    (fun n => (lcoeff A n).restrictScalars (Cp p))

/-- Restore the coefficients of one auxiliary variable, scoring its exponent. -/
def roots (u : ℕ+ → Shot) : Bell p A[X] →o Bell p A :=
  via fun t => Dev.rooting p t (u t)

def root (u : Shot) : Bell p A[X] →o Bell p A :=
  roots p fun _ => u

def fee (t : ℕ+) (u d : Shot) : ℝ :=
  hingeCost (rho d.site u.site) (u.depth / t - d.depth / t)

/-- Inside a split of `y`: taps on `X` at `u`, `y-X` at `d`. -/
def splits (y : ℕ+ → A) (u d : ℕ+ → Shot) : Bell p A[X] :=
  taps p (fun _ => X) (fun t => (u t).site) (fun t => (u t).depth) *
  taps p (fun t => C (y t) - X) (fun t => (d t).site) (fun t => (d t).depth)

/-- Open a split with a continuation; subtract the mandatory price even at `y=0`. -/
def binds (y : ℕ+ → A) (u d : ℕ+ → Shot) : Bell p A[X] →o Bell p A where
  toFun k := roots p u (splits p y u d * k) * cashes (fun t => -fee t (u t) (d t))
  monotone' := fun _ _ h => mul_le_mul_left ((roots p u).monotone (mul_le_mul_right h _)) _

def masks (y : ℕ+ → A) (u d : ℕ+ → Shot) : Bell p A :=
  binds p y u d 1

def split (y : A) (u d : Shot) : Bell p A[X] :=
  splits p (fun _ => y) (fun _ => u) (fun _ => d)

def bind (y : A) (u d : Shot) : Bell p A[X] →o Bell p A :=
  binds p (fun _ => y) (fun _ => u) (fun _ => d)

def mask (y : A) (u d : Shot) : Bell p A :=
  bind p y u d 1

end

lemma mix_record (p) (f : α → β) {s x y z} (h : Mid s x y z) :
    Mix s (record p f x) (record p f y) (record p f z) :=
  .of (Eventually.of_forall fun _ => .atom h _ (fun _ => by simp))

lemma move_record (p) (g : Site ≃ Site) (hg) (f : α → β) (x) :
    move g hg (record p f x) = record p f (g x) :=
  congrArg (mk p) (funext fun _ => Dev.move_atom ..)

variable [CommRing A] [Algebra (Cp p) A]
variable [CommRing B] [Algebra (Cp p) B]

lemma sends_taps (f : ℕ+ → A →ₐ[Cp p] B) (y x b) :
    sends f (taps p y x b) = taps p (fun t => f t (y t)) x b :=
  eq_of_device (Eventually.of_forall fun t _ => Device.tap_map _ (f t) ..)

@[simp] lemma send_tap (f : A →ₐ[Cp p] B) (y x b) :
    send f (tap p y x b) = tap p (f y) x b :=
  sends_taps ..

lemma move_taps (g : Site ≃ Site) (hg) (y : ℕ+ → A) (x b) :
    move g hg (taps p y x b) = taps p y (fun t => g (x t)) b :=
  congrArg (mk p) (funext fun _ => Dev.move_atom ..)

lemma mix_taps (y : ℕ+ → A) {s : ℝ} {x z w : ℕ+ → Site} {a b c : ℕ+ → ℝ}
    (h : ∀ᶠ t in divF, Mid s (x t) (z t) (w t))
    (i : ∀ᶠ t in divF, c t ≤ (1-s) * a t + s * b t) :
    Mix s (taps p y x a) (taps p y z b) (taps p y w c) := by
  apply Mix.of
  filter_upwards [h,i] with t ht it
  refine Path.atom ht _ (fun n => ?_)
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right it (by positivity : 0 ≤ (t : ℝ))) (Nat.cast_nonneg n))
  exact le_of_eq (by ring)

lemma stock_taps (y : ℕ+ → A) (x b) : (taps p y x b).Stock := by
  have h : 1 ≤ taps p y x b :=
    le_of_device (Eventually.of_forall fun _ _ => (Device.stock_tap ..).1)
  exact ⟨h, le_antisymm
    (le_of_device (Eventually.of_forall fun _ _ => (Device.stock_tap ..).2))
    (le_mul_of_one_le_right' h)⟩

lemma stock_tap (y : A) (x b) : (tap p y x b).Stock := stock_taps ..

lemma send_roots (f : A →ₐ[Cp p] B) (u) (x) :
    send f (roots p u x) = roots p u (send (mapAlgHom f) x) := by
  induction x using induction
  exact eq_of_device (Eventually.of_forall fun _ _ =>
    Device.same_equiv (.refl _) (fun _ _ _ h => h)
      (fun _ => (coeff_mapAlgHom_apply f ..).symm) (fun _ => rfl))

lemma roots_mul (u) (x : Bell p A) (z) :
    roots p u (send CAlgHom x * z) = x * roots p u z := by
  induction x using induction
  induction z using induction
  exact eq_of_device (Eventually.of_forall fun _ _ =>
    Device.same_equiv
      ⟨fun z => (z.2.1,z.1,z.2.2), fun z => (z.2.1,z.1,z.2.2), fun _ => rfl, fun _ => rfl⟩
      (fun _ _ _ h => ⟨h.2.1,h.1,h.2.2⟩)
      (fun _ => coeff_C_mul ..) (fun _ => add_left_comm ..))

lemma send_splits (f : A →ₐ[Cp p] B) (y u d) :
    send (mapAlgHom f) (splits p y u d) = splits p (fun t => f (y t)) u d := by
  simp [splits,send,sends_taps]

lemma binds_eq (y : ℕ+ → A) (u d k) :
    binds p y u d k = roots p u (splits p y u d * k) * cashes (fun t => -fee t (u t) (d t)) := rfl

lemma binds_mul (y u d) (x : Bell p A) (z) :
    binds p y u d (send CAlgHom x * z) = x * binds p y u d z := by
  rw [binds_eq,binds_eq,mul_left_comm (splits p y u d), roots_mul,mul_assoc]

lemma send_binds (f : A →ₐ[Cp p] B) (y u d z) :
    send f (binds p y u d z) = binds p (fun t => f (y t)) u d (send (mapAlgHom f) z) := by
  rw [binds_eq,binds_eq,map_mul,send_roots,map_mul,send_splits]
  simp only [send,sends_cashes]

lemma send_masks (f : A →ₐ[Cp p] B) (y u d) :
    send f (masks p y u d) = masks p (fun t => f (y t)) u d := by
  rw [masks,masks,send_binds,map_one]

lemma send_mask (f : A →ₐ[Cp p] B) (y u d) :
    send f (mask p y u d) = mask p (f y) u d :=
  send_masks ..

lemma stock_splits (y : ℕ+ → A) (u d) : (splits p y u d).Stock :=
  (stock_taps ..).mul (stock_taps ..)

abbrev Shot.map (g : Site → Site) (u : Shot) : Shot := ⟨g u.site,u.depth⟩

lemma move_roots (g : Site ≃ Site) (hg) (u) (x : Bell p A[X]) :
    move g hg (roots p u x) = roots p (fun t => Shot.map g (u t)) (move g hg x) := by
  rw [roots,roots,move_via]
  congr 2
  ext1
  exact Dev.move_atom ..

lemma move_binds (g : Site ≃ Site) (hg) (y u d) (x : Bell p A[X]) :
    move g hg (binds p y u d x) =
      binds p y (fun t => Shot.map g (u t)) (fun t => Shot.map g (d t)) (move g hg x) := by
  simp [binds_eq,splits,move_roots,move_taps,fee,Shot.map,hg]

lemma move_masks (g : Site ≃ Site) (hg) (y : ℕ+ → A) (u d) :
    move g hg (masks p y u d) =
      masks p y (fun t => Shot.map g (u t)) (fun t => Shot.map g (d t)) := by
  rw [masks,masks,move_binds,map_one]

lemma move_mask (g : Site ≃ Site) (hg) (y : A) (u d) :
    move g hg (mask p y u d) = mask p y (Shot.map g u) (Shot.map g d) := move_masks ..

structure Shot.Blend (s : ℝ) (a b c : Shot) : Prop where
  mid : Mid s a.site b.site c.site
  eq : c.depth = (1-s)*a.depth + s*b.depth

variable {s : ℝ} {u v w d e f : ℕ+ → Shot}

lemma Mix.roots {x y z : Bell p A[X]} (h : Mix s x y z)
    (j : ∀ᶠ t in divF, Shot.Blend s (u t) (v t) (w t)) :
    Mix s (roots p u x) (roots p v y) (roots p w z) := by
  apply h.via
  filter_upwards [j] with t k
  exact Path.atom k.mid _ (fun n => le_of_eq (by rw [k.eq]; ring))

lemma Mix.binds {x y z : Bell p A[X]} (h : Mix s x y z) (a)
    (j : ∀ᶠ t in divF, Shot.Blend s (u t) (v t) (w t))
    (k : ∀ᶠ t in divF, Shot.Blend s (d t) (e t) (f t))
    (l : ∀ᶠ t in divF,
      fee t (w t) (f t) = (1-s)*fee t (u t) (d t) + s*fee t (v t) (e t)) :
    Mix s (binds p a u d x) (binds p a v e y) (binds p a w f z) := by
  rw [binds_eq,binds_eq,binds_eq]
  apply Mix.mul _ (mix_cashes (l.mono fun _ hl => by rw [hl]; exact le_of_eq (by ring)))
  apply Mix.roots _ j
  apply Mix.mul _ h

  apply Mix.mul
  · exact mix_taps _ (j.mono fun _ hj => hj.mid) (j.mono fun _ hj => hj.eq.le)
  · exact mix_taps _ (k.mono fun _ hk => hk.mid) (k.mono fun _ hk => hk.eq.le)

lemma mix_mask (y : A) {u v w d e f}
    (j : Shot.Blend s u v w) (k : Shot.Blend s d e f)
    (l : ∀ t, fee t w f = (1-s)*fee t u d + s*fee t v e) :
    Mix s (mask p y u d) (mask p y v e) (mask p y w f) :=
  (Mix.refl _).binds (fun _ => y) (Eventually.of_forall fun _ => j)
    (Eventually.of_forall fun _ => k) (Eventually.of_forall l)

end OAI.NumberTheory.BSD.C02.Bell
