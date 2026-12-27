module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Height

/-! Moderately controlled fees. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide

open BSD.Bound

variable {V I J : Type} (h : V → ℝ) (u : I → ℝ)

namespace Toll
variable (f : Toll)

/-- For use when comparing representatives at an output endpoint:
choose sufficiently high *input depth*. -/
private theorem back_exists (y : ℝ) : ∃ n : ℕ, f (-n) ≤ y := by
  obtain ⟨x,hx⟩ := f.low y
  exact ⟨⌈-x⌉₊,(f.mono (neg_le.mpr (Nat.le_ceil _))).trans hx⟩

/-- Choose sufficiently low input pole. -/
@[no_expose] noncomputable def back (y : ℝ) : ℝ := -Nat.find (back_exists f y)

theorem back_le (y) : f (f.back y) ≤ y := Nat.find_spec (back_exists f y)

theorem back_of {y} (hy : f 0 ≤ y) : f.back y = 0 := by
  have := Nat.find_min' (back_exists f y) (m := 0) (by simpa)
  simp [back, Nat.eq_zero_of_le_zero this]

theorem abs_back_le {x y} (hx : f x ≤ y) : |f.back y| ≤ |x|+1 := by
  simp only [back, abs_neg, Nat.abs_cast]
  refine le_trans ?_ (Nat.ceil_lt_add_one (abs_nonneg x)).le
  exact_mod_cast Nat.find_min' (back_exists f y) ((f.mono
    (neg_le.mpr ((neg_le_abs _).trans (Nat.le_ceil _)))).trans hx)

def far (l : ℝ) : ℝ := -f.back (-l)

theorem le_far (l) : l ≤ f.edge (f.far l) := by
  rw [far, edge_neg, le_neg]
  exact f.back_le _

end Toll

namespace Fee
variable (f : Fee V)

def back (a : Pole V) : Pole V := Finsupp.ofSupportFinite (fun v => (f v).back (a v))
  (finite_combo f.finite a.hasFiniteSupport fun _ hx hy => Toll.back_of _ (hx.trans hy.symm).le)

@[simp] theorem back_apply (a : Pole V) (v) : f.back a v = (f v).back (a v) := rfl

theorem back_le (a : Pole V) : f.pay (f.back a) ≤ a := fun _ => Toll.back_le ..

end Fee

structure Toll.Test (f : I → Toll) : Prop where
  eval {x} : Moderate u x → Moderate u (fun i => f i (x i))
  back {y} : Moderate u y → Moderate u (fun i => (f i).back (y i))

structure Fee.Test (f : I → Fee V) : Prop where
  pay {a} : SmallPole h u a → SmallPole h u (fun i => (f i).pay (a i))
  back {b} : SmallPole h u b → SmallPole h u (fun i => (f i).back (b i))

def Toll.Tame (f : I → Toll) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    Toll.Test w (fun j => f (r j))

namespace Toll.Tame
variable {f : I → Toll} {u}

theorem here (hf : Toll.Tame u f) : Toll.Test u f :=
  hf id (Poly.refl _)

theorem reindex (hf : Toll.Tame u f) (r : J → I) :
    Toll.Tame (fun j => u (r j)) (fun j => f (r j)) :=
  fun _ _ s e => hf (fun k => r (s k)) e

theorem mono (hf : Toll.Tame u f) {w} (e : Poly w u) : Toll.Tame w f :=
  fun _ _ r e' => hf r (e'.trans (e.comp r))

end Toll.Tame

def Fee.Tame (f : I → Fee V) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    Fee.Test h w (fun j => f (r j))

namespace Fee.Tame
variable {f : I → Fee V} {h u}

theorem here (hf : Fee.Tame h u f) : Fee.Test h u f :=
  hf id (Poly.refl _)

theorem reindex (hf : Fee.Tame h u f) (r : J → I) :
    Fee.Tame h (fun j => u (r j)) (fun j => f (r j)) :=
  fun _ _ s e => hf (fun k => r (s k)) e

theorem mono (hf : Fee.Tame h u f) {w} (e : Poly w u) : Fee.Tame h w f :=
  fun _ _ r e' => hf r (e'.trans (e.comp r))

end Fee.Tame

variable {h u}

namespace Toll
variable {f g : I → Toll} {x y : I → ℝ}

theorem Test.edge (hf : Test u f) (hx : Moderate u x) :
    Moderate u (fun i => (f i).edge (x i)) := (hf.eval hx.neg).neg

theorem Test.far (hf : Test u f) (hy : Moderate u y) :
    Moderate u (fun i => (f i).far (y i)) := (hf.back hy.neg).neg

theorem moderate_back (hx : Moderate u x) (e : ∀ i, f i (x i) ≤ y i) :
    Moderate u (fun i => (f i).back (y i)) :=
  (hx.abs.add (Moderate.const _ _)).of_le' fun _ => abs_back_le _ (e _)

theorem Tame.one (u : I → ℝ) : Tame u (fun _ => 1) :=
  fun _ _ _ _ => ⟨fun hx => hx, fun hy => moderate_back hy (fun _ => le_rfl)⟩

theorem Tame.shift (hx : Moderate u x) : Tame u (fun i => shift (x i)) :=
  fun _ _ r e =>
    have hm := (hx.comp r).mono e
    ⟨fun hy => hy.add hm, fun hy => moderate_back (hy.sub hm) (by simp)⟩

theorem Tame.mul (hf : Tame u f) (hg : Tame u g) : Tame u (fun i => f i * g i) :=
  fun _ _ r e => ⟨fun hx => (hf r e).eval ((hg r e).eval hx),
    fun hy => moderate_back ((hg r e).back ((hf r e).back hy))
      fun _ => (Toll.mono _ (back_le _ _)).trans (back_le _ _)⟩

theorem Tame.sup (hf : Tame u f) (hg : Tame u g) : Tame u (fun i => f i ⊔ g i) :=
  fun _ _ r e => ⟨fun hx => ((hf r e).eval hx).max ((hg r e).eval hx),
    fun hy => moderate_back (((hf r e).back hy).min ((hg r e).back hy))
      fun _ => sup_le ((Toll.mono _ inf_le_left).trans (back_le _ _))
        ((Toll.mono _ inf_le_right).trans (back_le _ _))⟩

end Toll

namespace Fee
variable {f g : I → Fee V} {a b : I → Pole V}

theorem Test.toll (hf : Test h u f) {v : I → V} (mv : Moderate u (fun i => h (v i))) :
    Toll.Test u (fun i => f i (v i)) where
  eval hx := ((hf.pay (SmallPole.single mv hx)).eval v).congr (by simp)
  back hy := ((hf.back (SmallPole.single mv hy)).eval v).congr (by simp)

theorem Tame.toll (hf : Tame h u f) {v : I → V} (mv : Moderate u (fun i => h (v i))) :
    Toll.Tame u (fun i => f i (v i)) :=
  fun _ _ r e => (hf r e).toll ((mv.comp r).mono e)

theorem small_back (ha : SmallPole h u a) (e : ∀ i, (f i).pay (a i) ≤ b i) :
    SmallPole h u (fun i => (f i).back (b i)) := by
  apply SmallPole.mk
  · refine ha.support.subset fun i v hv => ?_
    simp at hv ⊢
    intro hx
    exact hv (Toll.back_of _ (by simpa [hx] using e i v))
  · exact Toll.moderate_back ((ha.comp Sigma.fst).eval _) (fun _ => e _ _)

theorem Tame.one (h : V → ℝ) (u : I → ℝ) : Tame h u (fun _ => 1) :=
  fun _ _ _ _ => ⟨fun ha => ha.congr (by simp), fun hb => small_back hb (by simp)⟩

theorem Tame.shift (ha : SmallPole h u a) : Tame h u (fun i => shift (a i)) :=
  fun _ _ r e =>
    have hm := (ha.comp r).mono e
    ⟨fun hb => (hb.add hm).congr (by simp), fun hb => small_back (hb.sub hm) (by simp)⟩

theorem Tame.mul (hf : Tame h u f) (hg : Tame h u g) : Tame h u (fun i => f i * g i) :=
  fun _ _ r e => ⟨fun ha => ((hf r e).pay ((hg r e).pay ha)).congr (by simp),
    fun hb => small_back ((hg r e).back ((hf r e).back hb)) fun _ => by
      rw [mul_pay]
      exact (pay_mono le_rfl (back_le _ _)).trans (back_le _ _)⟩

theorem Tame.sup (hf : Tame h u f) (hg : Tame h u g) : Tame h u (fun i => f i ⊔ g i) :=
  fun _ _ r e => ⟨fun ha => (((hf r e).pay ha).sup ((hg r e).pay ha)).congr (by simp),
    fun hb => small_back (((hf r e).back hb).inf ((hg r e).back hb)) fun _ => by
      rw [sup_pay]
      exact sup_le ((pay_mono le_rfl inf_le_left).trans (back_le _ _))
        ((pay_mono le_rfl inf_le_right).trans (back_le _ _))⟩

/-- Constructor from local tolls plus a support estimate at zero. -/
theorem Tame.of_local (hs : SmallSet h u (fun i => ((f i).pay 0).support))
    (ht : ∀ {J : Type} {w} (r : J → I), Poly w (fun j => u (r j)) →
      ∀ {v : J → V}, Moderate w (fun j => h (v j)) → Toll.Test w (fun j => f (r j) (v j))) :
    Tame h u f := by
  classical
  intro J w r e
  have hs' := (hs.comp r).mono e
  constructor
  · intro a ma
    have ms : SmallSet h w (fun j => ((f (r j)).pay (a j)).support) := by
      refine (ma.support.union hs').subset fun j v hv => ?_
      simp at hv ⊢
      by_contra! he
      exact hv (by rw [he.1, he.2])
    apply SmallPole.mk ms
    exact (ht _ (e.comp Sigma.fst) ((ms.comp Sigma.fst).mem (fun x => x.2.2))).eval
      ((ma.comp Sigma.fst).eval _)
  · intro b mb
    have ms : SmallSet h w (fun j => ((f (r j)).back (b j)).support) := by
      refine (mb.support.union hs').subset fun j v hv => ?_
      simp at hv ⊢
      by_contra! he
      exact hv (Toll.back_of _ (by rw [he.1, he.2]))
    apply SmallPole.mk ms
    exact (ht _ (e.comp Sigma.fst) ((ms.comp Sigma.fst).mem (fun x => x.2.2))).back
      ((mb.comp Sigma.fst).eval _)

end Fee
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide
