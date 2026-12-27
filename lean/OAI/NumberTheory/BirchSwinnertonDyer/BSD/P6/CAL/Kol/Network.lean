module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Lang
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Two-step Kolyvagin descent on point packets

Interface `Network` and theorem `packet_descent`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common Gauge Packet CRep
def Clean (E : EC ℚ) : Prop :=
  ∀ r : Nat.Primes, r.val ≠ 2 → r ≠ seven → E.tamagawa (ratPlace r) = 1

/-- Packet input for use with curves with Gaussian CM.
Seed: anti-symmetrization transfers to a point giving a nonzero
mod-`p` Kummer class. -/
def Network (E E' : EC ℚ) (p : Nat.Primes) : Prop :=
  ∃ (S : Scenario) (T : E.pts Ω →+ E'.pts Ω),
  Function.Injective T ∧
  (∀ g m, T ((S.χ g).val • (g • m)) = g • T m) ∧
  ∃ (A₀ : Packet E S (dummy p) (dummy p)) (P : E'.pts ℚ),
  T (A₀.B () ()) = E'.extend ℚ Ω P ∧
  (¬∃ y, p.val • y = P) ∧
  ∀ ℓ, Admissible p ℓ →
    ∃ (X : Axis S p ℓ) (D : Screen E p ℓ) (A₁ : Packet E S X.gauge (dummy p)),
    Link D A₁ A₀ ∧
    ∀ q, Admissible p q → q ≠ ℓ →
      ∃ (Y : Axis S p q) (D' : Screen E p q) (A₂ : Packet E S Y.gauge X.gauge),
      Link D' A₂ A₁

variable {E E' : EC ℚ} {S : Scenario} {p ℓ : Nat.Primes}
    {I J : Type} [Fintype I] [Fintype J]
    {x : Gauge p I} {y : Gauge p J} {T : E.pts Ω →+ E'.pts Ω}
    {c : (V E' p).Z1} {A : Packet E S x y}

private lemma get_away (h : ∀ g, valV (c g) = T (A.deriv g))
    (hT : Compatible E E' S x y T) (clean : Clean E') {W : Set Nat.Primes}
    (hq : ∀ r : Nat.Primes, r.val ≠ 2 → r ∉ W →
      ∀ g ∈ (ratPlace r).decomp, (r ≠ seven → g ∈ (ratPlace r).inertia) →
        x.Quiet g ∧ y.Quiet g) :
    Away c W := by
  intro r hr hW
  refine primitive (T A.U) (fun g hg hi ↦ ?_)
  obtain ⟨hx, hy⟩ := hq r hr hW g hg (fun h₇ ↦ hi (clean r hr h₇))
  rw [h, A.quiet g hx hy, map_sub, hT]

private lemma get_exc (h : ∀ g, valV (c g) = T (A.deriv g))
    (hT : Function.Injective T) (m : Meek E' p)
    (ha : Admissible p ℓ) (he : ∃ g ∈ (ratPlace ℓ).inertia, A.deriv g ≠ 0) :
    Exception c ℓ := by
  intro hc
  obtain ⟨g, hg, hne⟩ := he
  exact hne (hT (by rw [← h, m.inertia ha hc hg, map_zero, map_zero]))

private lemma get_ne (h : ∀ g, valV (c g) = T (A.deriv g)) {g : Γ} (hc : c g ≠ 0) :
    A.deriv g ≠ 0 :=
  fun he ↦ hc (valV_injective (by rw [h, he, map_zero, map_zero]))

lemma sign_cancel (a : ℤˣ) : a.val * a.val = 1 := by
  rcases Int.units_eq_one_or a with rfl|rfl <;> simp

lemma Network.steps (N : Network E E' p)
    (clean : Clean E) (clean' : Clean E')
    (m : Meek E p) (m' : Meek E' p) :
    Steps E E' p := by
  obtain ⟨S, T, inj, tw, A₀, P, hr, hP, next₁⟩ := N
  have t₀ : Compatible E E' S (dummy p) (dummy p) T := by
    intro g u
    simp only [dummy, mul_one]
    exact tw g u
  obtain ⟨c₀, h₀⟩ := A₀.transfer T t₀
  have hroot : p.val • T A₀.U = E'.extend ℚ Ω P := by
    have hu : A₀.U = A₀.R () () := by simp [Packet.U, weighted, dummy]
    rw [hu, ← map_nsmul, A₀.root, hr]
  obtain ⟨obs₀, ne₀⟩ := seed (c := c₀) (T A₀.U) P hroot hP (fun g ↦ by
    rw [h₀, A₀.quiet g (dummy_quiet p g) (dummy_quiet p g), map_sub, t₀])
  refine ⟨c₀, obs₀, ne₀, ?_⟩
  intro ℓ hℓ he₀
  obtain ⟨X, D, A₁, L₁, next₂⟩ := next₁ ℓ hℓ
  have t₁ : Compatible E E S X.gauge (dummy p) (.id _) := by
    intro g u
    simp [Axis.gauge, dummy]
  obtain ⟨c₁, h₁⟩ := A₁.transfer _ t₁
  refine ⟨c₁, ?_, ?_, ?_⟩
  · exact get_away h₁ t₁ clean fun r hr hW g hg hi ↦
      ⟨X.quiet_local hr hW hg hi, dummy_quiet _ _⟩
  · exact get_exc h₁ Function.injective_id m hℓ
      (L₁.nonzero (fun _ _ ↦ rfl) (dummy_quiet _ _) rfl (get_ne h₀ he₀))
  intro q hq hne he₁
  obtain ⟨Y, D', A₂, L₂⟩ := next₂ q hq hne
  have t₂ : Compatible E E' S Y.gauge X.gauge T := by
    intro g u
    simp only [Axis.gauge, sign_cancel, mul_one]
    exact tw g u
  obtain ⟨c₂, h₂⟩ := A₂.transfer T t₂
  refine ⟨c₂, ?_, ?_⟩
  · exact get_away h₂ t₂ clean' fun r hr hW g hg hi ↦
      ⟨Y.quiet_local hr (fun e ↦ hW (Or.inl e)) hg hi,
       X.quiet_local hr (fun e ↦ hW (Or.inr e)) hg hi⟩
  · apply get_exc h₂ inj m' hq
    exact L₂.nonzero
      (fun _ ↦ X.trivial_inertia hq.ne_two (fun e ↦ hq.ne_seven (congrArg _ e)) hne)
      (X.quiet_sq _ (S.inert hq))
      (by simp [Axis.gauge, S.inert hq])
      (get_ne h₁ he₁)

theorem packet_descent (hp : 2 < p.val) (N : Network E E' p)
    (D : Shape E p) (D' : Shape E' p)
    (clean : Clean E) (clean' : Clean E')
    (R : Reciprocity E p) (R' : Reciprocity E' p) :
    (∀ s : E.Sha, p.val • s = 0 → s = 0) ∧
    (∀ s : E'.Sha, p.val • s = 0 → s = 0) :=
  descent D D' R R' hp (N.steps clean clean' D.meek D'.meek)

/-! ## Reduction input for the packet network

Prime-to-residue torsion reduces bijectively. Thus every Kummer cocycle
at an admissible prime vanishes on inertia. Also Frobenius squared fixes
the `p`-part of any reduction killed by `ℓ+1`, by lifting torsion and using
Gaussian CM. This yields the test used at a turn of the axis.
-/

abbrev base (ℓ : Nat.Primes) := (ratPlace ℓ).Completion
abbrev closureOf (ℓ : Nat.Primes) := AlgebraicClosure (base ℓ)
abbrev inc (ℓ : Nat.Primes) := (ratPlace ℓ).prolong

structure Reduction (E : EC ℚ) (ℓ : Nat.Primes) where
  M : Type
  [add : AddCommGroup M]
  localRed : E.pts (closureOf ℓ) →+ M
  trivial (g : GalAbs (base ℓ)) (hg : g ∈ localInertia (base ℓ)) (u) :
    localRed (g.restrictScalars ℚ • u) = localRed u
  action (g : GalAbs (base ℓ)) {u v} : localRed u = localRed v →
    localRed (g.restrictScalars ℚ • u) = localRed (g.restrictScalars ℚ • v)
  inject {n : ℕ} (h : ¬ℓ.val ∣ n) {u} : n • u = 0 → localRed u = 0 → u = 0
  card {n : ℕ} (h : ¬ℓ.val ∣ n) : Nat.card (ntors M n) = n ^ 2

attribute [instance] Reduction.add

namespace Reduction

def red (D : Reduction E ℓ) : E.pts Ω →+ D.M := D.localRed.comp (E.mapPts (inc ℓ))

lemma inertia (D : Reduction E ℓ) {g : Γ} (hg : g ∈ (ratPlace ℓ).inertia)
    (u : E.pts Ω) : D.red (g • u) = D.red u := by
  obtain ⟨s, hs, rfl⟩ := hg
  exact (congrArg D.localRed (E.mapPts_galRestrict (inc ℓ) s u)).trans (D.trivial s hs _)

lemma frob (D : Reduction E ℓ) {u v : E.pts Ω} (h : D.red u = D.red v) :
    D.red (F ℓ • u) = D.red (F ℓ • v) := by
  let f := localFrob (base ℓ)
  exact (congrArg D.localRed (E.mapPts_galRestrict (inc ℓ) f u)).trans
    ((D.action f h).trans (congrArg D.localRed (E.mapPts_galRestrict (inc ℓ) f v)).symm)

lemma zero (D : Reduction E ℓ) {n : ℕ} (h : ¬ℓ.val ∣ n)
    {u : E.pts Ω} (ht : n • u = 0) (hr : D.red u = 0) : u = 0 :=
  E.mapPts_injective (inc ℓ) ((D.inject h (by rw [← map_nsmul, ht, map_zero]) hr).trans
    (map_zero _).symm)

lemma lift (D : Reduction E ℓ) {n : ℕ} (h : ¬ℓ.val ∣ n)
    (y : D.M) (ht : n • y = 0) : ∃ u, n • u = 0 ∧ D.red u = y := by
  have : NeZero n := ⟨fun e ↦ h (by rw [e]; exact dvd_zero _)⟩
  have hc : Nat.card (ntors (E.pts Ω) n) = n ^ 2 :=
    (E.card_ntors (algebraMap ℚ Ω) n).trans (by rw [E.dim_eq_one, mul_one])
  have : Finite (ntors (E.pts Ω) n) := Nat.finite_of_card_ne_zero
    (by rw [hc]; exact pow_ne_zero _ (NeZero.ne _))
  have : Finite (ntors D.M n) := Nat.finite_of_card_ne_zero
    (by rw [D.card h]; exact pow_ne_zero _ (NeZero.ne _))
  have hs : Function.Surjective (ntors.map n D.red) := by
    apply onto_of_card (hc.trans (D.card h).symm)
    rw [injective_iff_map_eq_zero]
    exact fun u hu ↦ Subtype.ext (D.zero h u.property (congrArg Subtype.val hu))
  obtain ⟨u, hu⟩ := hs ⟨y, ht⟩
  exact ⟨u, u.property, congrArg Subtype.val hu⟩

lemma vanishes (D : Reduction E ℓ) (h : ℓ ≠ p)
    (z : (VL E p (pl ℓ)).Z1) (hz : H1.mk z ∈ Kummer E p (pl ℓ)) (g)
    (hg : g ∈ localInertia (base ℓ)) : z g = 0 := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨y, -, hy⟩ := (E.kummerModLoc_eq_mk_iff (L := base ℓ) p.val (inc ℓ) x z).mp hx
  apply valV_injective
  rw [map_zero]
  have aux (w : E.pts (closureOf ℓ)) : D.localRed (g.restrictScalars ℚ • w - w) = 0 := by
    rw [map_sub, D.trivial g hg, sub_self]
  exact D.zero (not_dvd h) (valV_tors _) ((congrArg D.localRed (hy g)).trans (aux y))

lemma meek (D : ∀ ℓ, Admissible p ℓ → Reduction E ℓ) : Meek E p :=
  fun ℓ h ↦ (D ℓ h).vanishes h.ne_p

private lemma square (G : Gauss E) (h : Admissible p ℓ) {k : ℕ}
    (hd : p.val ^ k ∣ ℓ.val + 1) (x : E.pts Ω) (hx : (p.val ^ k) • x = 0) :
    F ℓ ^ 2 • x = x := by
  have hn : ¬ℓ.val ∣ p.val ^ k := fun he ↦ not_dvd h.ne_p (ℓ.prop.dvd_of_dvd_pow he)
  let t := (cycMod ℚ (p.val ^ k) (F ℓ)).val
  have ht : t = -1 := (cycMod_arithFrob (ratPlace ℓ) hn).trans (cast_neg_one hd)
  rw [G.square _ h.gauss x hx]
  have ha : p.val ^ k ∣ t.val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ht,
      neg_add_cancel]
  have hs : (t.val + 1) • x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx).trans ha)
  rw [add_smul, one_smul] at hs
  exact neg_eq_iff_add_eq_zero.mpr hs

private lemma test_at (D : Reduction E ℓ) (G : Gauss E) (h : Admissible p ℓ)
    (v : E.pts Ω) (ht : p.val • (F ℓ ^ 2 • v - v) = 0)
    (hv : (ℓ.val + 1) • D.red v = 0) : F ℓ ^ 2 • v - v = 0 := by
  obtain ⟨k, t, ht', he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero ℓ.val) p.val p.prop.ne_one
  have hn := not_dvd h.ne_p
  obtain ⟨x, hx, hr⟩ := D.lift
    (fun h ↦ hn (ℓ.prop.dvd_of_dvd_pow (show ℓ.val ∣ p.val ^ k from h)))
    (D.red (t • v)) (by rw [map_nsmul, ← mul_smul, ← he, hv])
  have hf : D.red (F ℓ ^ 2 • (t • v)) = D.red (t • v) := by
    rw [← hr, ← square G h ⟨t, he⟩ x hx, sq, mul_smul, mul_smul]
    exact D.frob (D.frob hr.symm)
  have ha : t • (F ℓ ^ 2 • v - v) = 0 := by
    apply D.zero hn
    · rw [smul_comm, ht, smul_zero]
    · rw [smul_sub, smul_comm, map_sub, hf, sub_self]
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha)
  rw [(p.prop.coprime_iff_not_dvd.mpr ht').gcd_eq_one,
    addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at hd
  exact hd

def screen (D : Reduction E ℓ) (G : Gauss E) (h : Admissible p ℓ) : Screen E p ℓ where
  M := D.M
  red := D.red
  inertia _ hg := D.inertia hg
  frob := D.frob
  test u ht hu := by
    have e : F ℓ ^ 2 • (F ℓ • u) - F ℓ • u = F ℓ • (F ℓ ^ 2 • u - u) := by
      rw [sq, mul_smul, smul_sub, mul_smul]
    have he := D.test_at G h _ (by rw [e, smul_comm, ht, smul_zero]) hu
    rwa [e, smul_eq_zero_iff_eq] at he

end Reduction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
