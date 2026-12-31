module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Toll

/-!
# Reserve x-price under which a late beam can be hit exactly at one base digit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

/-- At the first layer all sufficiently inset principal parts are hit.
The reserve price includes the move fee and is bounded by `r` times cutoff, independently
of delay. -/
def Loupe (D : Day K E) (S : Finset (Place ℚ)) (k r : ℝ) : Prop :=
  ∀ (f : Flint K) ⦃x y⦄, x ≠ y → ∀ ⦃a⦄, f.b < a → ∀ d,
    let m := f.mark x y
    let e := d - toll K S x (r * a)
    ∀ (le : e+m ≤ d+m),
      LinearMap.range ((((D.bulb x a).F 1).up (f.cuts x y) le).H 0)
        ≤ LinearMap.range (((((f.ignite S k x y D a).op 1).map (f.pay S k x y d)).H 0))

variable {S : Finset (Place ℚ)} {k r a : ℝ}

lemma toll_mono (x : ℕ) {a b} (h : a ≤ b) :
    toll K S x a ≤ toll K S x b := by
  rw [toll,toll,tack_le_tack]
  intro _
  rw [Pixel.stamp_apply,Pixel.stamp_apply]
  split <;> simp [h]

lemma toll_nn (x : ℕ) (n : 0 ≤ a) : 0 ≤ toll K S x a :=
  map_nonneg (tack K x) (Pixel.stamp_nonneg S n)

variable {q : Floor K} {d : Paint K} {x y : ℕ}

@[simp] lemma floor_w_sub_toll :
    q.w (d - toll K S x a) x = q.w d x - S.card * a := by
  simp [toll,tack_eq]

@[simp] lemma floor_w_add_toll :
    q.w (d + toll K S x a) x = q.w d x + S.card * a := by
  simp [toll,tack_eq]

lemma Lit.sub_toll {c} (h : Lit q c y d) (room : c x + S.card * a ≤ q.w d x) :
    Lit q c y (d - toll K S x a) := by
  refine ⟨by simp [toll,tack_eq,h.rect], fun i ne => ?_⟩
  rcases eq_or_ne i x with rfl|n
  · rwa [floor_w_sub_toll,le_sub_iff_add_le]
  · simpa [toll,tack_eq,n] using h.hot _ ne

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {D : Day K E}

lemma Loupe.cast (h : Loupe D S k r) (u : Dawn D q k)
    (f : Flint K) (ne : x ≠ y) (lt : f.b < a)
    (bake : Bake q (hem x (k*a)) (d - toll K S x (r*a) + f.mark x y))
    (le : d - toll K S x (r*a) ≤ d) :
    miss E ((f.cast S k x y D a d).f 1) ≤
      miss E ((((D.bulb x a).F 1).up ∅ le).H 1) := by
  rw [miss,miss,E.length_quotient,E.length_quotient]
  refine E.h_mono (Set.Subset.refl _) ?_
  let e := d - toll K S x (r*a)
  let A := (D.bulb x a).F 1
  let le' := add_le_add_left le (f.mark x y)
  have p := f.pierce x y A e
  have t := f.pierce x y A d
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,rfl⟩ := p.epi
    (bake.pure ((u.bulb x (f.pos.trans lt).le).woven 1) _ (by decide)) w
  obtain ⟨z,ez⟩ := h f ne lt d le' ⟨v,rfl⟩
  exact ⟨z, (congrArg t.δ ez).trans
    (p.move t (A.to_up _ le) (A.to_up _ le') (A.to_up _ le') v)⟩

lemma Loupe.bound (h : Loupe D S k r) (u : Dawn D q k)
    (f : Flint K) (rr : 0 < r) {c}
    (high : Pier .nil q k x y d c)
    (lt : f.b < a) (ac : a ≤ c)
    (bake : Bake q (hem x (k*a)) (d - toll K S x (r*a) + f.mark x y))
    (room : k*a + S.card * (r*a) ≤ q.w d x)
    (N : ℕ) (budget : k*a + N*(2*(k*a) + S.card*(r*a)) ≤ q.w d x) :
    N • miss E ((f.cast S k x y D a d).f 1) ≤ weight E ((D.bulb x c).F 1) ∅ d 1 := by
  have apos := f.pos.trans lt
  have nx : 0 ≤ Pole.pin K (Pixel.stamp S (r*a)) :=
    mark_nonneg.mp (toll_nn x (by positivity))
  let le := sub_le_self d (toll_nn (S:=S) x (mul_nonneg rr.le apos.le))
  refine (nsmul_le_nsmul_right (h.cast u f high.ne lt bake le) N).trans ?_
  refine le_trans ?_ (E.length_le_of_injective _ (u.inject high apos.le ac 1))
  have low := u.smaller high apos.le ac
  have kpos := u.pos
  let z := -(q.w d y)
  apply ((u.bulb x apos.le).woven 1).gap_bound high.ne (r:=z) (neg_pos.mpr high.cold)
    nx low.lit (low.lit.sub_toll (by simpa using room)) (hem_away high.ne.symm _) (by simp [z])
    (t:=2*(k*a)+S.card*(r*a)) (by positivity) (by simp)
  simpa using budget

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
