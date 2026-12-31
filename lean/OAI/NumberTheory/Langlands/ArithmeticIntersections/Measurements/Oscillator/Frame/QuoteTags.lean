module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp.Same
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.RackPorts

/-!
Comparing and moving requests on the same oscillator forest.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Frame

variable {f : Frame s} {r : Reader s (QpBar p) N D} [Finite L]
variable {M : Osc p L} {T U : Stamp s p N L}

variable [Process]
variable (law : r.Law (localBudget f p))
include law

variable (d : Penalty) (c : Caps)

section
variable [Helpers]

lemma cap_iso (hm : M.Valid) (ht : T.Legal M) (hr : T.rack.Same U.rack)
    (e : T.tag.Val ≃ U.tag.Val)
    (fmt : ∀ x t t', T.tag.fmt.eqAt x t t' ↔ U.tag.fmt.eqAt x (e t) (e t'))
    (score : ∀ t, T.tag.score t = U.tag.score (e t))
    (eq : ∀ l t, ∀ᶠ i in s.U, T.val l t i = U.val l (e t) i) :
    f.cap r M d c T = f.cap r M d c U := by
  have hv := Process.valid f d c hm ht
  obtain ⟨a, b, eqr⟩ := hr.symm.ports
  refine (Helpers.iso law hv (.pair (.refl _) a) (.pair (.refl _) b) e.symm ?_ ?_ ?_).2.symm
  · intro _ _ _
    rw [fmt]
    simp
  · intro u
    rw [score]
    simp
  · intro l u
    filter_upwards [eq l (e.symm u)] with i hi y x
    rw [Equiv.apply_symm_apply] at hi
    exact congrArg (f.kernel M c l i y.1 x.1)
      (congrArg₂ (· * ·) hi.symm (eqr l i y.2 x.2))

lemma damp_iso (hm : M.Valid) (ht : T.Legal M) (hr : T.rack.Same U.rack)
    (e : T.tag.Val ≃ U.tag.Val)
    (fmt : ∀ x t t', T.tag.fmt.eqAt x t t' ↔ U.tag.fmt.eqAt x (e t) (e t'))
    (score : ∀ t, T.tag.score t = U.tag.score (e t))
    (eq : ∀ l t, ∀ᶠ i in s.U, T.val l t i = U.val l (e t) i) :
    f.damp r M d T = f.damp r M d U :=
  iSup_congr fun _ ↦ cap_iso law d _ hm ht hr e fmt score eq

lemma cap_same (hm : M.Valid) (ht : T.Legal M) (h : T.Same U) :
    f.cap r M d c T = f.cap r M d c U := by
  obtain ⟨hr, e, hf, hs, hv⟩ := h
  exact cap_iso law d c hm ht hr e hf hs (by simp [hv])

lemma damp_same (hm : M.Valid) (ht : T.Legal M) (h : T.Same U) :
    f.damp r M d T = f.damp r M d U :=
  iSup_congr fun _ ↦ cap_same law d _ hm ht h

end

/-- Erasure of a tag at polynomial level is an erasure of its extracted
literal tensor. -/
lemma cap_thin (hm : M.Valid) (ht : T.Legal M) (hu : U.Legal M)
    {cost : ℝ} (h : T.Thin U cost) :
    f.cap r M d c U ≤ (f.cap r M d c T).shift cost := by
  classical
  obtain ⟨hr, q, live, he, hs, hc, hv⟩ := h
  have vt := Process.valid f d c hm ht
  have vu := Process.valid f d c hm hu
  obtain ⟨a, b, eqr⟩ := hr.symm.ports
  let u : Iso (f.src M d c U) (f.src M d c T) := .pair (.refl _) a
  let v : Iso (f.dst M d c U) (f.dst M d c T) := .pair (.refl _) b
  have supp : ∀ l t, ∀ᶠ i in s.U, ∀ y x,
      f.entries M c T l t i (v.route.row i y) (u.route.row i x) ≠ 0 → live t := by
    intro l t
    filter_upwards [hs l t] with i hi y x
    exact fun h ↦ hi (fun hz ↦ h (by simp [entries, Stamp.tile, hz]))
  refine le_trans (law.congr vu ?_).le
    (law.thin vt u.route v.route q live he supp cost ?_)
  · intro l u
    filter_upwards [hv l u] with i hi y x
    let := Fintype.ofFinite T.tag.Val
    change f.kernel M c l i y.1 x.1 (U.val l u i * U.rack.val l i y.2 x.2) =
      ∑ᶠ t, if q t = some u then
        f.kernel M c l i y.1 x.1 (T.val l t i * T.rack.val l i (b.row i y.2) (a.row i x.2))
      else 0
    simp [eqr, hi, Directed.eraseSum, finsum_eq_sum_of_fintype, Finset.sum_mul, apply_ite, ite_mul]
  · intro r hr l t t' hq
    filter_upwards [supp l t] with i hi y x h
    rw [add_assoc _ (T.tag.score t)]
    rw [show v.route.row i y = v.row i y from rfl, show u.route.row i x = u.row i x from rfl,
      v.score, u.score]
    exact add_le_add le_rfl ((hc t t' (hi y x h) hq).trans (by gcongr))

lemma damp_thin (hm : M.Valid) (ht : T.Legal M) (hu : U.Legal M)
    {cost : ℝ} (h : T.Thin U cost) :
    f.damp r M d U ≤ (f.damp r M d T).shift cost := by
  unfold damp
  rw [Probe.iSup_shift]
  exact iSup_mono fun _ ↦ cap_thin law d _ hm ht hu h

lemma cap_shift (hm : M.Valid) (ht : T.Legal M) (a : ℝ) :
    f.cap r M d c (T.shift a) = (f.cap r M d c T).shift a := by
  have hu : (T.shift a).Legal M := ht
  refine le_antisymm (cap_thin law d c hm ht hu (T.thin_shift a)) ?_
  rw [Probe.shift_le_iff, ← EReal.coe_neg]
  exact cap_thin law d c hm hu ht (T.shift_thin a)

lemma damp_shift (hm : M.Valid) (ht : T.Legal M) (a : ℝ) :
    f.damp r M d (T.shift a) = (f.damp r M d T).shift a := by
  simp [damp, cap_shift law d _ hm ht]

lemma cap_zero (hm : M.Valid) (ht : T.Legal M)
    (h : ∀ l t, ∀ᶠ i in s.U, T.val l t i = 0) :
    f.cap r M d c T = ⊥ := by
  have v := Process.valid f d c hm ht
  refine (law.congr v ?_).trans (law.zero T.tag v.grade)
  intro l t
  filter_upwards [h l t] with i hi y x
  simp [entries, Stamp.tile, hi]

lemma damp_zero (hm : M.Valid) (ht : T.Legal M)
    (h : ∀ l t, ∀ᶠ i in s.U, T.val l t i = 0) :
    f.damp r M d T = ⊥ := by
  simp [damp, cap_zero law d _ hm ht h]

lemma cap_face (hm : M.Valid) (ht : T.Legal M)
    (v : T.tag.Val → ℝ) (k : ℝ) (hv : T.tag.fmt.LocalSum v)
    (supp : ∀ l t, ∀ᶠ i in s.U, T.val l t i ≠ 0 → k ≤ v t)
    (w : L → T.tag.Val → s.ι → Poly p Var)
    (hw : (Stamp.mk T.tag w T.rack).Legal M)
    (eq : ∀ l t, ∀ᶠ i in s.U, w l t i = if k = v t then T.val l t i else 0) :
    f.cap r M d c ⟨T.tag, w, T.rack⟩ ≤ f.cap r M d c T := by
  refine le_trans (law.congr (Process.valid f d c hm hw) ?_).le
    (law.face (Process.valid f d c hm ht) v k hv ?_)
  · intro l t
    filter_upwards [eq l t] with i hi y x
    by_cases hk : k = v t <;> simp [entries, Stamp.tile, hi, hk]
  · intro l t
    filter_upwards [supp l t] with i hi y x h
    exact hi (fun he ↦ h (by simp [entries, Stamp.tile, he]))

lemma damp_face (hm : M.Valid) (ht : T.Legal M)
    (v : T.tag.Val → ℝ) (k : ℝ) (hv : T.tag.fmt.LocalSum v)
    (supp : ∀ l t, ∀ᶠ i in s.U, T.val l t i ≠ 0 → k ≤ v t)
    (w : L → T.tag.Val → s.ι → Poly p Var)
    (hw : (Stamp.mk T.tag w T.rack).Legal M)
    (eq : ∀ l t, ∀ᶠ i in s.U, w l t i = if k = v t then T.val l t i else 0) :
    f.damp r M d ⟨T.tag, w, T.rack⟩ ≤ f.damp r M d T :=
  iSup_mono fun _ ↦ cap_face law d _ hm ht v k hv supp w hw eq

section
variable [Helpers]
variable {I J K : Type} [Finite I] [Finite J] [Finite K]
variable (x : Book N) (key : L → K) (a : I → ℝ) (b : J → ℝ)
variable (A : Tag N)
variable (v : L → I × A.Val → s.ι → Poly p Var)
variable (w : L → J × A.Val → s.ι → Poly p Var)
variable (m : K → s.ι → J → I → QpBar p)
variable (cost : ℝ)
variable {R : Rack s p L}

lemma cap_control (hm : M.Valid)
    (hv : (Stamp.mk (.single x a ⊗ₜₛ A) v R).Legal M)
    (adm : ∀ k j i, LocalAdm s (fun n ↦ {m k n j i}))
    (bound : ∀ d' > cost, ∀ k j i, ∀ᶠ n in s.U,
      Grade (m k n j i) ((b j - a i - d') * f.k n))
    (eq : ∀ l j t, ∀ᶠ n in s.U,
      w l (j, t) n = ∑ᶠ i, m (key l) n j i • v l (i, t) n) :
    r.record x key * f.cap r M d c ⟨.single x b ⊗ₜₛ A, w, R⟩ ≤
      (r.record x key * f.cap r M d c ⟨.single x a ⊗ₜₛ A, v, R⟩).shift cost := by
  refine Helpers.control law x key a b _ (Process.valid f d c hm hv)
    m adm cost ?_ _ ?_
  · intro d' hd k j i
    filter_upwards [bound d' hd k j i] with n hn
    rwa [show b j - a i - d' = -(d' + a i - b j) by ring] at hn
  · intro l j t
    filter_upwards [eq l j t] with n hn y z
    let := Fintype.ofFinite I
    simp [entries, Stamp.tile, hn, Finset.sum_mul, finsum_eq_sum_of_fintype]

lemma damp_control (hm : M.Valid)
    (hv : (Stamp.mk (.single x a ⊗ₜₛ A) v R).Legal M)
    (adm : ∀ k j i, LocalAdm s (fun n ↦ {m k n j i}))
    (bound : ∀ d' > cost, ∀ k j i, ∀ᶠ n in s.U,
      Grade (m k n j i) ((b j - a i - d') * f.k n))
    (eq : ∀ l j t, ∀ᶠ n in s.U,
      w l (j, t) n = ∑ᶠ i, m (key l) n j i • v l (i, t) n) :
    r.record x key * f.damp r M d ⟨.single x b ⊗ₜₛ A, w, R⟩ ≤
      (r.record x key * f.damp r M d ⟨.single x a ⊗ₜₛ A, v, R⟩).shift cost := by
  unfold damp
  rw [Probe.mul_iSup, Probe.mul_iSup, Probe.iSup_shift]
  exact iSup_mono fun _ ↦ cap_control law d _ x key a b A v w m cost hm hv adm bound eq

end

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
