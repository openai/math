module

public import OAI.NumberTheory.ABC.Assembly.Spec
public import OAI.NumberTheory.ABC.Assembly.Network
public import OAI.NumberTheory.ABC.Decoder.Spec
import OAI.NumberTheory.ABC.Assembly.Split
import OAI.NumberTheory.ABC.Assembly.Decode

/-!
# Proof of Assembly

We combine the signs, polarization, decoding, and transport interfaces.
The choice of size thresholds for packets and transport matrices precedes
the choice of the probes and hence also of the prime.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

open Filter Real NumberField Decoder Transport

variable {σ : Scale} {K : Type} [Field K] [NumberField K]

section Height

open Asymptotics

private theorem eventual_bound (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop,
      |h₀| * (1 + u * log T + u * log T + v * log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u : ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v : ℝ)
  have c := isLittleO_const_id_atTop (1:ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)

private theorem log_bound {m T e : ℕ} (hm : 0 < m) (h : m ≤ T ^ e) :
    log m ≤ e * log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private theorem tall (h₀ : ℝ) (u v : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ d : Cost.Data K σ,
      Fintype.card d.Row ≤ T ^ u → Fintype.card d.Col ≤ T ^ u →
      Fintype.card d.D ≤ T ^ v → (∀ i, T ≤ d.h i) →
      d.Tall h₀ := by
  filter_upwards [eventual_bound h₀ u v] with T hT
  intro d hr hc hD hh i
  apply le_trans _ (hT.trans (hh i))
  have hr₀ : 0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc₀ : 0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD₀ : 0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  gcongr
  · exact le_abs_self _
  · exact log_bound Fintype.card_pos hr
  · exact log_bound Fintype.card_pos hc
  · exact log_bound Fintype.card_pos hD

end Height

variable {seed : Seed σ} {r : Plan seed} {T q : ℕ} {P : PacketSys (G seed.s ℤ)}

section

open Classical in
/-- Characteristic-zero data. -/
private def data (box : BoxTheorems) (net : Network r q P)
    (f : Fits σ T q) (d : ProbeData K σ) (hd : ∀ i, d.h i = T * seed.H i) :
    Cost.Data K σ where
  toLooseProbeData := d.toLooseProbeData
  D := net.D
  Minus := Box seed.s r.start
  Plus := Box seed.s r.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := (box.log_card (by have := seed.s_lo; omega) r.threshold').trans r.budget_start
  size_plus := (box.log_card (by have := seed.s_lo; omega)
    (r.threshold'.trans r.start_le_hub)).trans r.budget_hub
  R := net.R
  det_ne := net.det_ne
  small i j y x := by
    rw [hd]
    exact net.small f i j y x

variable (box : BoxTheorems) (net : Network r q P)
    (f : Fits σ T q) (d : ProbeData K σ) (hd : ∀ i, d.h i = T * seed.H i)

private theorem decodable (polar : Polar.PolarStatement)
    (strong : P.Strong σ.a q)
    (robust : ∀ (p : ℕ) [Fact p.Prime], (P p).Robust σ.a q)
    (certs : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
      seed.Certified T d red) :
    (data box net f d hd).Decodable := by
  obtain ⟨e, size⟩ := packet_size strong
  have decode := masked_decode polar seed.s_hi f r.moments P robust (Box.val (L := r.hub))
  refine ⟨e, (certs.and_eventually (size.and (decode.and net.split))).mono ?_⟩
  rintro p ⟨⟨inst, red, cert⟩, sz, dec, split⟩
  let witness : (data box net f d hd).Residue p := {
    red
    V := (P p).V
    B := (P p).B
    aspect := packet_aspect seed.s_hi (strong p)
    «π» := (P p).π
    Fminus := fun m => (P p).F (Box.val m)
    Fplus := fun i j m => (P p).F (Box.val m * central seed.s (r.y i j))
    proj_minus := fun _ => (P p).left_inv _
    proj_plus := fun _ _ _ => (P p).left_inv _
    split := split
    decode := dec seed.z cert }
  exact ⟨inst, witness, sz⟩

end

public theorem assemble
    (signs : Polar.SignsStatement) (polar : Polar.PolarStatement)
    (decoder : Decoder.Spec) (box : BoxTheorems) (networks : NetworksExist) :
    Spec := by
  intro σ seed K _ _ probes h₀
  obtain ⟨r⟩ := plan_exists signs seed
  obtain ⟨v, nets⟩ := networks r
  have packets := (eventually_ge_atTop (seed.s ^ 3)).mono
    (decoder seed.s seed.two_le_s σ.a σ.a_pos σ.a_le)
  have joint := eventually_fit σ (packets.and nets)
  obtain ⟨u, probes⟩ := probes
  obtain ⟨T, ⟨d, hd, hr, hc, certs⟩, ⟨q, f, ⟨P, strong, robust⟩, make⟩, high⟩ :=
    (probes.and_eventually (joint.and (tall (K := K) (σ := σ) h₀ u (2*v)))).exists
  obtain ⟨net, sz⟩ := make P strong
  let built := data box net f d hd
  refine ⟨built, d.wins, high built hr hc ?_ ?_, decodable box net f d hd polar strong robust certs⟩
  · rw [pow_mul]
    exact sz.trans (Nat.pow_le_pow_left f.q_le v)
  · intro i
    change (T : ℝ) ≤ d.h i
    rw [hd]
    exact le_mul_of_one_le_right (by positivity) (seed.one_le_H i)

/-- Incompatibility now implies the finite obstruction. -/
public theorem obstruct (assembly : Spec) (no_transport : Cost.NoTransport) :
    FiniteObstruction := by
  intro σ seed K _ _ probes
  obtain ⟨h₀,h⟩ := no_transport σ
  obtain ⟨d, wins, height, dec⟩ := assembly σ seed K probes h₀
  exact h K d wins height dec

end OAI.NumberTheory.ABC.Assembly
