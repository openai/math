module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Switch.Growth

/-!
# Assemble toggles

With the fixed data (Gear), choose w extra doublings for offsets. Use a
fixed auxiliary prime q (allowed to depend on S,ℓ). At all sufficiently
late stages, apply the previous results for each edge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed.Switch

open MvPolynomial

open Filter

variable {X : Surface} {S : Finset Nat.Primes} {p q ℓ : Nat.Primes} {r : Knob} {s : Stage r}
  {d : Atlas X p ℓ} {N w : ℕ}

def twist (d : Atlas X p ℓ) (a : ℤ) : Twist X where
  c σ := a • d.c σ
  mul σ τ := by rw [d.mul, smul_add, map_zsmul]

def mark (m : ℕ) (d : Atlas X p ℓ) (a : ℤ) (ρ : X.Pt) :=
  marks m ρ (fun u => a • d.cp u)

variable {m : ℕ} {a : ℤ} {ρ τ : X.Pt}

lemma mark_act (σ : Gal X.K) (hσ : X.act σ ρ = ρ) (i : Fin m) (u) :
    mark m d a ρ i (σ.val • u) = (twist d a).go σ (mark m d a ρ i u) := by
  rw [mark,marks,Twist.go,marks,map_add,map_nsmul,hσ,d.cp_eq,smul_add,map_zsmul,add_right_comm]
  rfl

lemma mark_equivariant (R : Core d S s w N)
    (h : (2^w * s.D : ℕ) • ρ = 0) :
    Equivariant R.F (mark m d a ρ) := by
  intro σ hσ i u
  rw [mark_act σ (R.tors h σ (Gal.antitone R.EF hσ)), Twist.go]
  change _ + a • d.c σ = _
  rw [R.trivial hσ, smul_zero, add_zero]

namespace Gear
variable (G : Gear X)

lemma scaled (R : Core d S s w N) (σ) :
    Scaled R.F (-(twist d a).c σ) (G.L.e * base s) (G.scaleFee s R.F) := by
  apply G.scale R.F (R.KE.trans R.EF) _ ((R.over σ).zsmul a).neg
  obtain ⟨n,hn,he⟩ := d.tors σ
  rw [X.ht_neg,X.ht_zsmul,X.ht_tors hn he,mul_zero]

lemma full_eventually (S : Finset Nat.Primes) (ℓ : Nat.Primes) (N : ℕ) (r : Knob) :
    ∀ᶠ s in r.life, ∀ p, Params X S s p ℓ →
      ∀ (d : Atlas X p ℓ) (R : Core d S s G.w N) (a : ℤ) (ρ : X.Pt),
        a ≠ 0 → a.natAbs < 2^s.m → (2^G.w * s.D : ℕ) • ρ = 0 →
        Full R.F (mark G.m d a ρ) (G.d s) (G.k s) (H X s) := by
  filter_upwards [G.index_small r, G.threshold r, G.eqs r, G.budget r]
    with s hidx hthr heq hbud
  intro p hp d R a ρ ha ha' ht
  have hF := R.KE.trans R.EF
  have he : Equivariant R.F (mark G.m d a ρ) := mark_equivariant R ht
  have init := initial G.I G.basis hF he (A_pos X s).le (hthr p hp.hi)
  refine full G.E G.L G.lawCost G.idx hF (hp.good hp.out_p) (twist d a) (Gal R.E)
    (base_pos s) (G.d_ge s) init (fun σ hσ => mark_act σ (R.tors ht σ hσ))
    ?_ (fun σ _ => G.scaled R σ) heq (hbud _ R.degree R.discr)
  intro T hT hne hact
  exact Nat.cast_lt (α := ℝ) |>.mp (hidx.trans_le (R.period ha ha' T hT hne hact))

lemma auxiliary (S : Finset Nat.Primes) (ℓ : Nat.Primes) :
    ∃ q, G.proj.Good q ∧ q ∉ S ∧ q ≠ ℓ := by
  have h : ∀ᶠ q in cofinite, q ∉ S ∧ q ≠ ℓ :=
    by
      apply Eventually.and
      · simp [eventually_cofinite]
      exact eventually_cofinite_ne _
  exact (G.projGood.and h).exists

lemma prime_to (hp : Params X S s p ℓ) :
    ¬ p.val ∣ 2^G.w * s.D := by
  have he : ∃ n : ℕ, s.D = 2^n := ⟨_,s.pow_two_eq _⟩
  obtain ⟨n,hn⟩ := he
  rw [hn, ← pow_add]
  intro h
  exact (hp.odd hp.out_p).not_ge
    (Nat.le_of_dvd (by decide : 0 < 2) (p.property.dvd_of_dvd_pow h))

theorem toggle (S : Finset Nat.Primes) (hS : ∀ p ∉ S, Tubes X p)
    (ℓ : Nat.Primes) (N : ℕ) (r : Knob) :
    ∀ᶠ s in r.life, ∀ p, Params X S s p ℓ →
      ∀ (d : Atlas X p ℓ) (_ : Core d S s G.w N), Toggle d s G.m.factorial := by
  obtain ⟨q,hproj,hq,hqℓ⟩ := G.auxiliary S ℓ
  filter_upwards [G.full_eventually S ℓ N r, G.ample r, G.d_small r, G.lower r, G.dH' r,
    G.height r, r.tendsto_P.eventually (eventually_gt_atTop (Real.log q))]
    with s hfull ham hsmall hlo hdh hht hqlo
  intro p hp d R a ha ha' τ hne ht
  obtain ⟨ρ,hρ,h⟩ := G.step s.D ⟨_,s.pow_two_eq _⟩ τ ht
  have hf := hfull p hp d R a ρ ha ha' hρ
  have hg := hp.good hp.out_p
  have he : Equivariant R.F (mark G.m d a ρ) := mark_equivariant R hρ
  have hd : G.d s < p.val := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply hsmall.trans_le
    simpa [Real.exp_log (Nat.cast_pos (α := ℝ) |>.mpr p.property.pos)] using
      Real.exp_le_exp.mpr hp.lo
  have hqp : q ≠ p := fun e => hqlo.not_ge (e.symm ▸ hp.lo)
  have tests : Tests R.F (mark G.m d a ρ) (G.d s) (G.k s) (H X s) G.proj q :=
    { over := R.KE.trans R.EF
      qm := hqp
      good := hg
      tubes := hS p hp.out_p
      proj := hproj
      unram := R.unram hq hqℓ
      kp := G.k_pos s
      klt := by
        have := (Nat.le_mul_of_pos_left _ (Nat.succ_pos G.m)).trans ham
        omega
      ample := ham
      lower := hlo p q hp.hi hqlo _ R.degree R.discr
      separate _ _ _ hij _ := marks_separate hg (G.prime_to hp) hρ h hne hij
      equivariant := he
      full := hf }
  obtain ⟨b,hb⟩ := G.harvest p q _ _ _ _ _ tests
  obtain ⟨b',h₁,h₂,y,hy,hy₁,hy₂⟩ := deliver (z := fun u => a • d.cp u) (ρ := ρ) hg
    (G.d_pos s) hb he G.batch G.gap (by positivity) (G.rich s) (G.HH' s) hdh hht
    (X.ht_tors (by positivity) hρ) h
  simp only [mul_smul, natCast_zsmul]
  exact ⟨b',h₁,h₂,y,hy,hy₁,hy₂⟩

end Gear
end Seed.Switch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
