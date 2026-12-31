module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Afterimage.Tail

/-!
# Transfer of charged independence
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter

namespace Afterimage

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}}
variable (T : Transfer src κ)
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module (src n).R (V n)]
variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module (src n).R (X n)]
variable {ι : Type}

def Trial (P : ∀ n, ℝ → Set (V n)) (U : ∀ n, ℝ → Set (X n)) (C : ℝ) (g : ℕ) (c : ℝ)
    (n : ℕ) (t : ι → V n) (x : X n) : Prop :=
  ∀ B A : ℝ, 1 ≤ B → B ≤ A → flash n * A ≤ mg n →
    (∀ i, t i ∈ P n A) → x ∈ U n (flash n * B / c) →
    (src n).Force (C * (1 + Real.log (A / B) / Real.log g))
      (fun m => ∀ i, m • t i ∈ P n B)

variable [Finite ι] {T} {P : ∀ n, ℝ → Set (V n)} {U : ∀ n, ℝ → Set (X n)}
variable (h : Gauge src P) (h' : Gauge src U) {C ε c : ℝ} {g : ℕ}

lemma lift {v : T.Obj V} (hv : v ∈ h.b T topCut) (hc : 1 ≤ c) :
    ∀ᶠ k in atTop, ∀ᶠ p : Padding in atTop, ∀ᶠ ω in T.env,
      liftD k (T.idx ω) • T.rep v ω ∈ P (T.idx ω) (q (T.idx ω) * budget k p c (T.idx ω)) := by
  have hcut : topCut ≤ uf.cls (fun n => (q n : ℝ)) := by
    growth [Q_space qp_one, den_Q.one_le]
  have withlift := T.lift_low h (topCut_ge.trans hcut) ((h.ball T).mono topCut_ge hcut hv)
  obtain ⟨_,_,_,cost⟩ := id h
  filter_upwards [withlift] with k hk
  filter_upwards [hk] with p hp
  filter_upwards [hp, T.eventually cost, T.eventually (fits hc k p)] with ω ht hc f
  exact hc.mono f.cover f.fits ht

lemma force (a : Affordable ε C g) (he : 0 ≤ ε) (hc : 1 ≤ c)
    {t : ι → T.Obj V} (ht : ∀ i, t i ∈ h.b T topCut)
    {x : T.Obj X} (hx : x ∈ h'.b T Flash.intReal)
    (htrial : ∀ᶠ ω in T.env, ∀ d : ℤ,
      Trial (src := src) P U C g c (T.idx ω) (fun i => d • T.rep (t i) ω) (d • T.rep x ω))
    (i : ι) :
    T.target.Force ε (fun m => m • t i ∈ h.b T 1) := by
  have eq : Flash.intReal = uf.cls (fun n => (flash n : ℝ)) := by
    unfold Flash
    ultra; simp
  rw [eq] at hx
  have den := eq ▸ den_flash.one_le
  obtain ⟨k, hx', ht'⟩ := ((T.lift_low h' den hx).and
    (eventually_all.mpr (fun i => lift h (ht i) hc))).exists
  obtain ⟨p, hx'', ht''⟩ := (hx'.and (eventually_all.mpr ht')).exists
  obtain ⟨p', bound⟩ := extend hc k p
  refine T.force_ball h le_rfl ((fits hc k p).mono fun _ h => h.lo) k p' bound he ?_
  filter_upwards [hx'', eventually_all.mpr ht'', T.eventually (fits hc k p),
    T.eventually a, htrial] with ω hx ht f fee hi
  rw [f.price] at hx
  have H := hi _ _ _ f.lo f.lo' f.hi ht hx
  rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le f.lo).ne'] at H
  exact (H.mono fee).imp (fun _ hm => hm i)

/-- If a critical-width relation in the output scale window can be tested by
finite independence, the corresponding inputs almost vanish. We only ask
`Trial` at representatives of the corresponding values and their integer
multiples. -/
theorem window {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    [Module T.target.R Y] [Module T.target.R Z]
    {w : Window (h.ball T) Y} {u : Window (h'.ball T) Z}
    (a : Affordable ε C g) (he : 0 ≤ ε) (hc : 1 ≤ c)
    {t : ι → T.Obj V} {y : ι → Y} (ht : ∀ i, w.Rep 1 (t i) (y i))
    {x : T.Obj X} (hx : u.Rep Flash x 0)
    (htrial : ∀ᶠ ω in T.env, ∀ d : ℤ,
      Trial (src := src) P U C g c (T.idx ω) (fun i => d • T.rep (t i) ω) (d • T.rep x ω))
    (i : ι) :
    T.target.Force ε (fun m => m • y i = 0) := by
  have ht' (i) := (ht i).mem Den.one
  simp only [intReal_one, one_mul] at ht'
  refine (force h h' a he hc ht' ((hx.zero_iff den_flash).mp rfl) htrial i).imp fun m hm => ?_
  exact ((Window.Rep.smul _ (ht i)).zero_iff Den.one).mpr (intReal_one.symm ▸ hm)

end Afterimage
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
