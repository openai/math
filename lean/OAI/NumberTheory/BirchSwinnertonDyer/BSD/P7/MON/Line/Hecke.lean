module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Ideles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProductImpl

/-!
# Hecke characters and avatars

A character here is written in locally constant convention. It is
not required to be trivial on the principal ideles. Rather, its
restriction is given by integer powers of all the embeddings. To
get the idelic continuous character trivial on principal ideles at
a chosen coefficient prime, divide out the corresponding powers on
the product of the completions at that prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

open CFT

/-- Our local uniformizer normalization. -/
def Parameter (v : FPlace K) (x : v.Completionˣ) : Prop :=
  ‖(x : v.Completion)‖ ^ v.localDegree = (v.q : ℝ)⁻¹

lemma exists_parameter (v : FPlace K) : ∃ x, Parameter v x := by
  obtain ⟨x, hx⟩ := LocalFld.ord_surjective v.Completion (Multiplicative.ofAdd 1)
  have e := v.modulus_eq x
  rw [hx] at e
  refine ⟨x, e.trans ?_⟩
  simp

variable (K) in
structure Hecke where
  b : Tag K → ℤ
  char : Ide K →* ℂˣ
  small : ∀ᶠ x in 𝓝 1, char x = 1
  main : ∀ a, char (principal K a) = monomial b a

lemma Hecke.number_field (Y : Hecke K) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      center K ≤ E ∧ ∀ x, (Y.char x : ℂ) ∈ E :=
  ray_number_field _ Y.small _ (fun a => by rw [Y.main]; exact monomial_mem _ _)

structure Hecke.Echo (Y : Hecke K) (ℓ : Primes) (θ : GalAbs K →* ℂ) : Prop where
  unram (v : FPlace K) (hv : v.p ≠ ℓ) : v.inertia ≤ θ.ker ↔ Calm Y.char v
  frob (v : FPlace K) (hv : v.p ≠ ℓ) (hi : v.inertia ≤ θ.ker)
    (x : v.Completionˣ) (hx : Parameter v x) :
    (Y.char (inject (.finite v) x) : ℂ) = θ v.arithFrob

variable {ℓ : Primes} [Algebra ℚ_[ℓ] ℂ]
  {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F]
  {h : F →ₐ[ℚ_[ℓ]] ℂ} {A : Ide K →* Fˣ} {θ : GalAbs K →* ℂ}

structure Base (A : Ide K →* Fˣ) : Prop where
  cont : Continuous A
  principal : TrivialOnPrincipal A

structure Packet (h : F →ₐ[ℚ_[ℓ]] ℂ) (θ : GalAbs K →* ℂ) (A : Ide K →* Fˣ) : Prop
    extends Base A where
  unram (v : FPlace K) : v.inertia ≤ θ.ker ↔ Calm A v
  frob (v : FPlace K) (hv : v.inertia ≤ θ.ker) (x : v.Completionˣ) (m : ℤ)
    (hx : ‖(x : v.Completion)‖ ^ v.localDegree = (v.q : ℝ) ^ (-m)) :
    h (A (inject (.finite v) x)) = θ v.arithFrob ^ m

private lemma val_one (u : Fˣ) : h u = 1 ↔ u = 1 :=
  ⟨fun e => Units.ext (h.injective (e.trans (map_one h).symm)), by rintro rfl; exact map_one h⟩

lemma Base.packet (pa : Base A) {a : GalAbs K →* Fˣ} (lk : Linked a A)
    (ha : ∀ x, h (a x) = θ x) : Packet h θ A := by
  have ek : θ.ker = a.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← ha, val_one]
  refine ⟨pa, fun v => by rw [ek]; exact lk.unram _, ?_⟩
  intro v hv x m hx
  rw [ek] at hv
  rw [lk.frob _ hv _ _ hx, Units.val_zpow_eq_zpow_val, map_zpow₀, ha]

lemma Packet.frob_parameter (pa : Packet h θ A)
    {v : FPlace K} (hv : v.inertia ≤ θ.ker) {x : v.Completionˣ} (hx : Parameter v x) :
    h (A (inject (.finite v) x)) = θ v.arithFrob := by
  rw [pa.frob v hv x 1 (by simpa [Parameter] using hx), zpow_one]

lemma Packet.eventually_calm (pa : Packet h θ A) (ht : Thin θ) :
    ∀ᶠ v in cofinite, Calm A v :=
  ht.mono (fun _ hv => (pa.unram _).mp hv)

/-- Full idelic equation, allowing an integer power. -/
def Hecke.Sounds (Y : Hecke K) (L : Labels K h) (A : Ide K →* Fˣ) (n : ℤ) : Prop :=
  ∀ x, h (↑(A x ^ n * L.mark Y.b (extract ℓ x)) : F) = Y.char x

variable {Y : Hecke K} {L : Labels K h} {n : ℤ}

lemma Hecke.Sounds.other (hy : Y.Sounds L A n)
    {v : FPlace K} (hv : v.p ≠ ℓ) (x : v.Completionˣ) :
    (Y.char (inject (.finite v) x) : ℂ) = h (A (inject (.finite v) x)) ^ n := by
  rw [← hy, extract_other _ hv, map_one, mul_one, Units.val_zpow_eq_zpow_val, map_zpow₀]

lemma Packet.other (pa : Packet h θ A) (hy : Y.Sounds L A n)
    {v : FPlace K} (hv : v.p ≠ ℓ) (hi : v.inertia ≤ θ.ker)
    {x : v.Completionˣ} (hx : Parameter v x) :
    (Y.char (inject (.finite v) x) : ℂ) = θ v.arithFrob ^ n := by
  rw [hy.other hv, pa.frob_parameter hi hx]

lemma Packet.echo (pa : Packet h θ A) (hy : Y.Sounds L A 1) : Y.Echo ℓ θ := by
  constructor
  · intro v hv
    rw [pa.unram]
    refine forall_congr' (fun x => imp_congr_right (fun _ => ?_))
    rw [← Units.val_eq_one (a := Y.char _), hy.other hv, zpow_one, val_one]
  · intro v hv hi x hx
    rw [pa.other hy hv hi hx, zpow_one]

/-- Local algebraicity up to a power. -/
def Germ (L : Labels K h) (A : Ide K →* Fˣ) (b : Tag K → ℤ) (n : ℤ) : Prop :=
  ∀ᶠ x in 𝓝 1, localPart ℓ A x ^ n = L.mark b x

lemma Packet.sound [LocalFld F] (pa : Packet h θ A) (ht : Thin θ)
    {b : Tag K → ℤ} (hg : Germ L A b n) :
    ∃ Y : Hecke K, Y.b = b ∧ Y.Sounds L A n := by
  let B := A ^ n * (L.mark b).comp (extract ℓ)
  have hs : ∀ᶠ x in 𝓝 1, B x = 1 := by
    have t : Tendsto (extract (K := K) ℓ) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_extract (K := K) ℓ).tendsto 1
    filter_upwards [t.eventually hg, outer_open ℓ pa.cont (pa.eventually_calm ht)] with x he ho
    change A x ^ n * L.mark b (extract ℓ x) = 1
    rw [← he, ← mul_zpow, ← outer_apply, ho, one_zpow]
  let j := Units.map h.toRingHom.toMonoidHom
  have hp (a : Kˣ) : (j.comp B) (principal K a) = monomial b a := by
    apply Units.ext
    change h (↑(A (principal K a) ^ n * L.mark b _) : F) = _
    rw [pa.principal, one_zpow, one_mul, extract_principal, L.global_mark]
  exact ⟨⟨b, j.comp B, hs.mono (fun x hx => by rw [MonoidHom.comp_apply, hx, map_one]),
    hp⟩, rfl, fun _ => rfl⟩

lemma pow_abs_eq {M : Type*} [DivisionMonoid M] {x y : M} {z : ℤ}
    (he : x ^ z = y ^ z) : x ^ z.natAbs = y ^ z.natAbs := by
  cases z with
  | ofNat n => simpa using he
  | negSucc n => exact inv_injective (by simpa using he)

lemma Germ.of_dvd [LocalFld F] (ca : Continuous A)
    {b : Tag K → ℤ} (hg : Germ L A b n) (hn : n ≠ 0)
    (hd : ∀ σ, n ∣ b σ) :
    ∃ b', Germ L A b' 1 := by
  choose b' e using hd
  have hb (σ) : b' σ * n = b σ := (mul_comm _ _).trans (e σ).symm
  refine ⟨b', ?_⟩
  let u := localPart ℓ A / L.mark b'
  have c : Continuous u := (continuous_localPart ca).div' (L.continuous_mark _)
  have t : Tendsto u (𝓝 1) (𝓝 1) := by simpa using c.tendsto 1
  filter_upwards [t.eventually (close_pow_one (mt Int.natAbs_eq_zero.mp hn)), hg]
    with x hx he
  rw [zpow_one]
  apply div_eq_one.mp
  apply hx
  rw [show u x = _ / _ from rfl, div_pow, div_eq_one]
  exact pow_abs_eq (he.trans (L.mark_zpow hb x).symm)

private lemma realize_aux (Y : Hecke K) (L : Labels K h)
    (hr : ∀ x, (Y.char x : ℂ) ∈ Set.range h) :
    ∃ A, Base A ∧ Y.Sounds L A 1 := by
  obtain ⟨B, hb⟩ := lift_units h ((Units.coeHom _).comp Y.char) hr
  change ∀ x, h (B x) = (Y.char x : ℂ) at hb
  have cb : Continuous B := by
    refine continuous_of_continuousAt_one B (continuousAt_const.congr (f := fun _ => B 1) ?_)
    filter_upwards [Y.small] with x hx
    apply Units.ext
    apply (show Function.Injective h from h.injective)
    rw [hb, hb, map_one, hx]
  let A := B / (L.mark Y.b).comp (extract ℓ)
  have ca : Continuous A :=
    cb.div' ((L.continuous_mark _).comp (continuous_extract _))
  have ha : TrivialOnPrincipal A := by
    intro a
    change B (principal K a) / _ = 1
    rw [MonoidHom.comp_apply, extract_principal, div_eq_one]
    apply Units.ext
    apply (show Function.Injective h from h.injective)
    rw [hb, L.global_mark, Y.main]
  refine ⟨A, ⟨ca, ha⟩, fun x => ?_⟩
  rw [zpow_one, show A x = B x / L.mark Y.b (extract ℓ x) from rfl, div_mul_cancel, hb]

lemma Hecke.realize (Y : Hecke K) (ℓ : Primes) [Algebra ℚ_[ℓ] ℂ] :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : LocalFld F)
        (_ : NormedAlgebra ℚ_[ℓ] F) (_ : FiniteDimensional ℚ_[ℓ] F)
        (h : F →ₐ[ℚ_[ℓ]] ℂ) (L : Labels K h) (A : Ide K →* Fˣ),
      Base A ∧ Y.Sounds L A 1 := by
  obtain ⟨E, hE, hc, hy⟩ := Y.number_field
  obtain ⟨F, i, l, r, d, h, hs⟩ := exists_coeff ℓ E
  obtain ⟨L⟩ : Nonempty (Labels K h) := Labels.nonempty (fun _ hx => hs (hc hx))
  exact ⟨F, i, l, r, d, h, L, realize_aux Y L (fun x => hs (hy x))⟩

section Echo

omit [Algebra ℚ_[ℓ] ℂ]

lemma echo_match {ℓ' : Primes} {θ' : GalAbs K →* ℂ} (ht : Thin θ)
    (hy : Y.Echo ℓ θ) (hy' : Y.Echo ℓ' θ') :
    Thin θ' ∧ ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
        ∀ v : FPlace K, v.p ≠ ℓ → v.p ≠ ℓ' →
          (v.inertia ≤ θ.ker ↔ v.inertia ≤ θ'.ker) ∧
          (v.inertia ≤ θ.ker →
            θ v.arithFrob = θ' v.arithFrob ∧ θ v.arithFrob ∈ E) := by
  have e (v : FPlace K) (hv : v.p ≠ ℓ) (hv' : v.p ≠ ℓ') :
      v.inertia ≤ θ.ker ↔ v.inertia ≤ θ'.ker :=
    (hy.unram _ hv).trans (hy'.unram _ hv').symm
  constructor
  · have t := FPlace.tendsto_p (K := K)
    filter_upwards [ht, t.eventually (eventually_cofinite_ne ℓ),
      t.eventually (eventually_cofinite_ne ℓ')] with v hi hv hv'
    exact (e v hv hv').mp hi
  · obtain ⟨E, d, _, hs⟩ := Y.number_field
    refine ⟨E, d, fun v hv hv' => ⟨e v hv hv', fun hi => ?_⟩⟩
    obtain ⟨x, hx⟩ := exists_parameter v
    rw [← hy.frob v hv hi x hx]
    exact ⟨hy'.frob v hv' ((e v hv hv').mp hi) x hx, hs _⟩

end Echo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
