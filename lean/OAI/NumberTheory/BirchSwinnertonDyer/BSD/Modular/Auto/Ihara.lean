module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.PrimeDiag

/-!
# Ihara's lemma

For localized symbols. We give a direct proof: a square of cusps and
an S-unit calculation give a mixed two-prime relation; Hecke
eigenvalues twice force vanishing.

In `Raw.ihara`, let z be a localized symbol fixed by the local SL₂ at q.
By covariance, it suffices to show that evaluation at the identity on the
cusp pair (∞, 0) vanishes on every translate of z.
The first Hecke argument gives invariance of this evaluation under integral
lower unipotents. Rational rotation gives upper unipotent invariance, so
the second Hecke argument forces the evaluation itself to vanish.

No congruence subgroup theorem needed.
This is part of the independent proof of modularity.

-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto

/-- Invariant under SL₂ at a place. -/
@[expose] public def SLFixed (q : Nat.Primes) {V : Type*} [SMul G V] (x : V) : Prop :=
  ∀ g : GL2 ℚ_[q], g.det = 1 → here q g • x = x

namespace Ihara

/-! ## An S-unit calculation -/

/-- A rational number agrees with a residue class, modulo N away from q. -/
def Agrees (q : Nat.Primes) {N : ℕ} [NeZero N] (a : ℚ) (z : ZMod N) : Prop :=
  ∃ x : Rhat, Rhat.reduce N x = z ∧
    ∀ s : Nat.Primes, s ≠ q → (x s : ℚ_[s]) = a

variable {q r ℓ : Nat.Primes} {N : ℕ} [NeZero N]
variable {a b : ℚ} {z w : ZMod N}

lemma Agrees.nat (m : ℕ) : Agrees q m (m : ZMod N) :=
  ⟨m, map_natCast .., fun _ _ => by simp⟩

lemma Agrees.mul (h : Agrees q a z) (h' : Agrees q b w) : Agrees q (a*b) (z*w) := by
  obtain ⟨x, rfl, h⟩ := h
  obtain ⟨y, rfl, h'⟩ := h'
  exact ⟨x*y, map_mul .., fun s hs => by simp [h s hs, h' s hs]⟩

lemma Agrees.pow (h : Agrees q a z) (n : ℕ) : Agrees q (a^n) (z^n) := by
  obtain ⟨x, rfl, h⟩ := h
  exact ⟨x^n, map_pow .., fun s hs => by simp [h s hs]⟩

lemma Agrees.geom (h : Agrees q a (1 : ZMod N)) (n : ℕ) :
    Agrees q (∑ i ∈ Finset.range n, a^i) (n : ZMod N) := by
  obtain ⟨x, hx, h⟩ := h
  refine ⟨∑ i ∈ Finset.range n, x^i, by simp [hx], fun s hs => ?_⟩
  simp [h s hs]

variable (q N) in
lemma exists_unit : ∃ d : ℕ, 1 < d ∧ Agrees q d (1 : ZMod N) ∧
    Agrees q (d : ℚ)⁻¹ (1 : ZMod N) := by
  let n := orderOf (Uhat.reduce N (primeUnit q))
  let u := primeUnit q ^ n
  have hu : Uhat.reduce N u = 1 := by rw [show u = primeUnit q ^ n from rfl, map_pow, pow_orderOf_eq_one]
  refine ⟨q.val ^ n, one_lt_pow₀ q.property.one_lt (orderOf_pos _).ne',
    ⟨Uhat.val u, ?_, ?_⟩, Uhat.val (u⁻¹), ?_, ?_⟩
  · rw [← Uhat.coe_reduce, hu]; rfl
  · intro s hs; simp [u, hs]
  · rw [← Uhat.coe_reduce, map_inv, hu]; simp
  · intro s hs
    change (includeUnit s ((u s)⁻¹) : ℚ_[s]) = _
    rw [map_inv, Units.val_inv_eq_inv_val]
    simp [u, hs]

lemma single_dvd {c : ℕ} (hc : ℓ.val.Coprime c) (X : ℤ_[ℓ]) :
    (c : ZMod N) ∣ Rhat.reduce N (Pi.single ℓ X) := by
  rw [← map_natCast (Rhat.reduce N)]
  apply map_dvd
  have : IsUnit (c : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hc)
  obtain ⟨y, rfl⟩ := this.dvd (a := X)
  exact ⟨Pi.single ℓ y, funext fun s => by
    by_cases h : s = ℓ
    · subst s; simp
    · simp [h]⟩

/-- If `X`, `Y` live at distinct places, we can independently scale two
factors in the identity d − 1 = ab, by raising d to powers twice. -/
lemma square_params (q : Nat.Primes) (h : ℓ ≠ r) (X : ℤ_[ℓ]) (Y : ℤ_[r]) :
    ∃ a b : ℚ, 1+a*b ≠ 0 ∧
      Agrees q a (Rhat.reduce N (Pi.single ℓ X)) ∧
      Agrees q b (Rhat.reduce N (Pi.single r Y)) ∧
      Agrees q (b / (1+a*b)) (Rhat.reduce N (Pi.single r Y)) := by
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_unit q N
  let B := ℓ.val ^ (d-1).factorization ℓ
  let A := (d-1) / B
  have e : (A : ℚ) * B = (d : ℚ) - 1 := by
    rw [mul_comm, ← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ d by omega)]
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self (d-1) ℓ
  have hA : ℓ.val.Coprime A := Nat.coprime_ordCompl ℓ.property (by omega)
  have hB : r.val.Coprime B := Nat.Coprime.pow_right _
    ((Nat.coprime_primes r.property ℓ.property).mpr (fun h' => h.symm (Subtype.ext h')))
  obtain ⟨i, hi⟩ := single_dvd (N := N) hA X
  obtain ⟨j, hj⟩ := single_dvd (N := N) hB Y
  let a := (A : ℚ) * ∑ k ∈ Finset.range i.val, (d : ℚ)^k
  let b := (B : ℚ) * ∑ k ∈ Finset.range j.val, ((d : ℚ)^i.val)^k
  have e' : 1 + a*b = ((d : ℚ)^i.val)^j.val := by
    rw [add_comm, ← eq_sub_iff_add_eq, ← mul_geom_sum, ← mul_geom_sum, ← e]
    unfold a b
    ring
  refine ⟨a, b, ?_⟩
  rw [e', hi, hj]
  have hb : Agrees q b ((B : ZMod N) * j) := by
    have hpow := hd₁.pow i.val
    rw [one_pow] at hpow
    simpa only [ZMod.natCast_zmod_val] using (Agrees.nat B).mul (hpow.geom j.val)
  refine ⟨?_, ?_, hb, ?_⟩
  · have : 0 < d := by omega
    positivity
  · simpa only [ZMod.natCast_zmod_val] using (Agrees.nat A).mul (hd₁.geom i.val)
  · rw [div_eq_mul_inv]
    simpa only [one_pow, mul_one, inv_pow] using hb.mul ((hd₂.pow i.val).pow j.val)

end Ihara

/-! ## Mixed relation -/

variable {V : Type*} {x : V} {q r ℓ : Nat.Primes} {N : ℕ}

public lemma SLFixed.translate [MulAction G V] (hx : SLFixed q x) (g : G) :
    SLFixed q (g • x) := by
  intro h hh
  have e : here q h * g = g * here q ((g q)⁻¹ * h * g q) := G.ext fun s => by
    by_cases hs : s = q
    · subst s; simp [mul_assoc]
    · simp [hs]
  rw [← mul_smul, e, mul_smul, hx _ (by simp [hh])]

namespace Ihara

variable [NeZero N]

section
variable [MulAction G V]

lemma compare (hx : SLFixed q x) (hN : Fixed (Level.principal N) x)
    (g : G) (k l : Khat)
    (h : ∀ s, s ≠ q → g s = includeG k s)
    (hd : (g q).det = (includeG k q).det)
    (he : Khat.reduce N k = Khat.reduce N l) :
    g • x = includeG l • x := by
  have e : includeG k * here q ((includeG k q)⁻¹ * g q) = g := G.ext fun s => by
    by_cases hs : s = q
    · subst s; simp
    · simpa [hs] using (h s hs).symm
  rw [← e, mul_smul, hx _ (by rw [map_mul, map_inv, hd, inv_mul_cancel])]
  apply hN.smul_eq
  rw [← map_inv, ← map_mul, Level.include_mem_principal, map_mul, map_inv, he, inv_mul_cancel]

lemma compare_upper (hx : SLFixed q x) (hN : Fixed (Level.principal N) x)
    {X : ℤ_[ℓ]} {a : ℚ}
    (ha : Agrees q a (Rhat.reduce N (Pi.single ℓ X))) :
    ratG (GQ.upper a) • x = hereK ℓ (GL2.upper X) • x := by
  rw [hereK_upper]
  obtain ⟨y, hy, h⟩ := ha
  refine compare hx hN _ (Khat.upper y) _ (fun s hs => ?_) ?_ ?_
  · simp [h s hs]
  · simp
  · simp [hy]

lemma compare_lower (hx : SLFixed q x) (hN : Fixed (Level.principal N) x)
    {X : ℤ_[ℓ]} {a : ℚ}
    (ha : Agrees q a (Rhat.reduce N (Pi.single ℓ X))) :
    ratG (GQ.lower a) • x = hereK ℓ (GL2.lower X) • x := by
  rw [hereK_lower]
  obtain ⟨y, hy, h⟩ := ha
  refine compare hx hN _ (Khat.lower y) _ (fun s hs => ?_) ?_ ?_
  · simp [h s hs]
  · simp
  · simp [hy]

end

open OnePoint

variable {A : Type*} [AddCommGroup A] {z : Raw A}
local notation "o" => (↑(0 : ℚ) : OnePoint ℚ)

def E : Raw A →+ A := Raw.eval 1 ∞ o

lemma E_rat (z : Raw A) (g : GQ) :
    E (ratG g • z) = z 1 (g⁻¹ • ∞) (g⁻¹ • o) := by
  change z (1 * ratG g) ∞ o = _
  simpa using z.covariance g 1 ∞ o

lemma square (z : Raw A) (a b : ℚ) (hd : 1 + a*b ≠ 0) :
    E (ratG (GQ.lower b) • ratG (GQ.upper a) • z) - E (ratG (GQ.upper a) • z)
      = E (ratG (GQ.lower (b / (1+a*b))) • z) - E z := by
  have h0 (c : ℚ) : (GQ.lower c)⁻¹ • o = o := by simp [GQ.smul_zero]
  have he : ((GQ.upper a)⁻¹ * (GQ.lower b)⁻¹) • (∞ : OnePoint ℚ) =
      (GQ.lower (b / (1+a*b)))⁻¹ • (∞ : OnePoint ℚ) := by
    rw [eq_inv_smul_iff, ← mul_smul, GQ.smul_infty_eq]
    simp [GQ.mul_apply]
    rw [div_mul_cancel₀ _ hd, add_neg_cancel]
  rw [← mul_smul, ← map_mul, E_rat, E_rat, E_rat, mul_inv_rev,
    he, mul_smul, h0, h0, (show (GQ.upper a)⁻¹ • (∞ : OnePoint ℚ) = ∞ by simp)]
  exact (show ∀ u v, z 1 u v - z 1 ∞ v = z 1 u o - z 1 ∞ o from by
    intro u v
    rw [← z.cocycle 1 u v o, ← z.cocycle 1 ∞ v o, add_sub_add_right_eq_sub]) _ _

lemma mixed (hz : SLFixed q z) (h : ℓ ≠ r) (X : ℤ_[ℓ]) (Y : ℤ_[r]) :
    E (hereK ℓ (GL2.upper X) • (hereK r (GL2.lower Y) • z - z)) =
      E (hereK r (GL2.lower Y) • z - z) := by
  obtain ⟨n, hn, hN⟩ := z.smooth.principal
  have : NeZero n := ⟨hn⟩
  obtain ⟨a, b, hd, ha, hb, hb'⟩ := square_params (N := n) q h X Y
  have hN' : Fixed (Level.principal n) (hereK ℓ (GL2.upper X) • z) := by
    apply hN.translate
    apply (Level.principal n).top_le_normalizer
    simp
  have e := square z a b hd
  rw [compare_upper hz hN ha, compare_lower hz hN hb', compare_lower (hz.translate _) hN' hb] at e
  have hc : Commute (hereK ℓ (GL2.upper X)) (hereK r (GL2.lower Y)) := by
    apply here_commute
    simp [h]
  rw [smul_sub, map_sub, map_sub, ← mul_smul, hc.eq, mul_smul, e]

/-! ## Two applications of the Hecke eigenvalues -/

lemma eis (h : (ℓ : ℕ) ≡ 1 [MOD N]) (hN : Fixed (Level.principal N) z)
    (hu : ∀ X, E (hereK ℓ (GL2.upper X) • diagL ℓ • z) = E (diagL ℓ • z)) :
    E (hecke ℓ z) = ((ℓ : ℕ)+1) • E z := by
  have ee (g : GQ) (hi : g • (∞ : OnePoint ℚ) = ∞) (ho : g • o = o) :
      E (ratG g • z) = E z := by
    rw [E_rat, inv_smul_eq_iff.mpr hi.symm, inv_smul_eq_iff.mpr ho.symm]; rfl
  have eL : E (diagL ℓ • z) = E z := by
    rw [hN.smul_eq (diagL_compare h)]
    apply ee <;> simp [GQ.smul_zero]
  have eR : E (diagR ℓ • z) = E z := by
    rw [hN.smul_eq (diagR_compare h)]
    apply ee <;> simp [GQ.smul_zero, GL2.cuspOf, ℓ.property.ne_zero]
  simp [hecke_apply, up_apply, mul_smul, unip, hu, eL, eR, succ_nsmul]

open Filter

variable {p : Nat.Primes} [Module ℤ_[p] A] {t : Packet p}

lemma push_zero (hz : SLFixed q z) (hl : Localized t z) (f : AddMonoid.End (Raw A))
    (hf : ∀ᶠ ℓ : Nat.Primes in cofinite, HereMap ℓ f ∧ ∀ y, SLFixed q y → Localized t y →
      ∀ X, E (hereK ℓ (GL2.upper X) • f y) = E (f y)) :
    E (f z) = 0 := by
  obtain ⟨n, hn, hN⟩ := (f z).smooth.principal
  have : NeZero n := ⟨hn⟩
  obtain ⟨ℓ, ⟨hs, hd, hk⟩, ⟨hm, hu⟩, hne⟩ :=
    ((hl.split_freq n hn).and_eventually (hf.and (eventually_cofinite_ne q))).exists
  refine zero_of_eis_map (E.comp f)
    (P := fun y => SLFixed q y ∧ Localized t y ∧ Fixed (Level.principal n) (f y))
    hd ?_ ?_ ⟨hz, hl, hN⟩ hk
  · rintro y ⟨h1, h2, h3⟩
    rw [hm.map_diff]
    refine ⟨?_, (t.localOp_diff ℓ).localized h2, h3.diff t (Level.principal_at (prime_not_dvd_of_modEq hs))⟩
    intro g hg
    rw [← (t.localOp_diff ℓ).hereMap hne.symm, h1 g hg]
  · rintro y ⟨h1, h2, h3⟩
    change E (f (hecke ℓ y)) = _
    rw [hm.map_hecke]
    apply eis hs h3
    intro X
    rw [diagL, ← hm]
    exact hu _ (h1.translate _) (h2.translate y.smooth _) X

lemma E_lower (hz : SLFixed q z) (hl : Localized t z) (Y : ℤ_[r]) :
    E (hereK r (GL2.lower Y) • z) = E z := by
  rw [← sub_eq_zero, ← map_sub]
  refine push_zero hz hl (act (hereK r (GL2.lower Y)) - 1) ?_
  filter_upwards [eventually_cofinite_ne r] with ℓ h
  exact ⟨((LocalOp.translateK _).sub .one).hereMap h, fun _ hy _ X => mixed hy h X Y⟩

omit [Module ℤ_[p] A] in
lemma E_rot (z : Raw A) :
    E (ratG GQ.rot • z) = - E z := by
  rw [E_rat, inv_smul_eq_iff.mpr GQ.rot_zero.symm, inv_smul_eq_iff.mpr GQ.rot_infty.symm]
  exact z.swap ..

lemma E_upper (hz : SLFixed q z) (hl : Localized t z) (X : ℤ_[ℓ]) :
    E (hereK ℓ (GL2.upper X) • z) = E z := by
  have e : ratG GQ.rot * hereK ℓ (GL2.upper X) =
      hereK ℓ (GL2.lower (-X)) * ratG GQ.rot := by
    apply G.ext
    intro s
    by_cases h : s = ℓ
    · subst s
      ext i j; fin_cases i <;> fin_cases j <;> simp [GL2.mul_apply]
    · simp [h]
  apply neg_injective
  rw [← E_rot, ← E_rot z, ← mul_smul, e, mul_smul]
  exact E_lower (hz.translate _) (hl.translate z.smooth _) _

lemma E_zero (hz : SLFixed q z) (hl : Localized t z) : E z = 0 :=
  push_zero hz hl 1 <| Eventually.of_forall fun _ => ⟨fun _ _ => rfl, fun _ => E_upper⟩

end Ihara

/-! ## Vanishing and two degeneracy maps -/

public section

variable {p : Nat.Primes} {t : Packet p}

/-- Ihara vanishing (no central character or surjectivity hypotheses). -/
theorem Raw.ihara {A : Type*} [AddCommGroup A] [Module ℤ_[p] A] {z : Raw A}
    (hz : SLFixed q z) (hl : Localized t z) : z = 0 := by
  ext g a b
  by_cases h : a = b
  · simp [h]
  obtain ⟨s, rfl, rfl⟩ := GQ.exists_pair h
  let c := (ratG s)⁻¹ * g
  rw [← show ratG s * c = g by simp [c], z.covariant]
  have ee := Ihara.E_zero (hz.translate c) (hl.translate z.smooth c)
  change z (1 * c) _ _ = 0 at ee
  simpa using ee

theorem H.ihara {z : H t} (hz : SLFixed q z) : z = 0 := by
  apply H.ext
  rw [map_zero]
  exact Raw.ihara (q := q) (fun g hg => by rw [← H.raw_translate, hz g hg]) z.localized_raw

lemma slFixed_pair [AddCommGroup V] [DistribMulAction G V] (hc : Central x)
    (h : FixedAt q ⊤ x) (hw : FixedAt q ⊤ (weyl q • x)) : SLFixed q x := by
  have hl (a : ℚ_[q]) : here q (GL2.lower a) • x = x := by
    obtain ⟨n, hn⟩ := exists_local_clear a
    induction n generalizing x a with
    | zero =>
      let b : ℤ_[q] := ⟨a, by simpa using hn⟩
      simpa [hereK, b] using h.spherical (GL2.lower b)
    | succ n ih =>
      apply MulAction.injective (diagR q)
      have e : diagR q * here q (GL2.lower a) =
          here q (GL2.lower (a * q.val)) * diagR q := by
        simp [diagR, ← map_mul, GL2.diag_lower, mul_comm a]
      dsimp only
      rw [← mul_smul, e, mul_smul, ← h.weyl_eq_diagR]
      exact ih (hc.translate _) hw (by rwa [hc.weyl_weyl]) _
        (by rwa [mul_assoc, ← pow_succ'])
  have hu (a : ℚ_[q]) : here q (GL2.upper a) • x = x := by
    have hs : here q GL2.swap • x = x := by simpa [hereK] using h.spherical GL2.swap
    apply MulAction.injective (here q GL2.swap)
    dsimp only
    rw [← mul_smul, ← map_mul, GL2.swap_upper, map_mul, mul_smul, hs, hl]
  exact GL2.mem_of_unipotents (U := (MulAction.stabilizer G x).comap (here q)) hu hl

theorem H.zero_of_fixed_weyl {z : H t}
    (h : FixedAt q ⊤ z) (hw : FixedAt q ⊤ (weyl q • z)) : z = 0 :=
  H.ihara (slFixed_pair z.central h hw)

/-- Independence of the two degeneracy inclusions. -/
theorem H.ihara_pair {y z : H t}
    (hy : FixedAt q ⊤ y) (hz : FixedAt q ⊤ z)
    (he : y + weyl q • z = 0) : y = 0 ∧ z = 0 := by
  have h0 := H.zero_of_fixed_weyl hz (by
    rw [← add_eq_zero_iff_neg_eq.mp he]
    exact hy.neg)
  exact ⟨by simpa [h0] using he, h0⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto
