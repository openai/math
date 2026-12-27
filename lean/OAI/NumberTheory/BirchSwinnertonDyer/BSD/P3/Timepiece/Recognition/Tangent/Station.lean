module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Cofinal

/-!
# Reciprocity at periodic stations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent

open Hub Cyc Filter Topology
open PowerSeries hiding C

variable {p : Nat.Primes} {H K : Level p} {m d n : ℕ} {C D : Column p}
  {σ τ : J p}

/-- A site including choices. -/
structure Station (C : Column p) (H : Level p) (m : ℕ) where
  round : Round H
  pos : 0 < m
  central : Central H (anchor p ^ m)
  t : C.F
  here : t ∈ C.fixed H m
  radius : ‖t‖ = ρ H
  spool : Spool p m t

namespace Station

lemma often (C : Column p) [IsSepClosed C.F] (r : Round H) :
    ∀ᶠ m in periods, Nonempty (Station C H m) := by
  filter_upwards [eventually_pos, eventually_central H (anchor p), C.parameter_fixed H]
    with m pos c ⟨t,ht,rt⟩
  have ne : t ≠ 0 := norm_pos_iff.mp (rt.symm ▸ ρ_pos H)
  obtain ⟨s⟩ := spool_exists p m pos ne
  exact ⟨⟨r,pos,c,t,ht,rt,s⟩⟩

end Station

def act (C : Column p) (σ : J p) : C.F →+* C.F :=
  MulSemiringAction.toRingHom _ _ σ

lemma act_apply (C : Column p) (σ : J p) (x : C.F) : act C σ x = σ • x := rfl

lemma act_mul (C : Column p) (σ τ : J p) : act C (σ * τ) = (act C σ).comp (act C τ) :=
  RingHom.ext fun _ => mul_smul ..

lemma sub_triangle {F : Type*} [NormedField F] [IsUltrametricDist F] {x y z : F} {r : ℝ}
    (h : ‖x-z‖ < r) (k : ‖y-z‖ < r) : ‖x-y‖ < r := by
  rw [← sub_sub_sub_cancel_right x y z, sub_eq_add_neg (x-z)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h (by rwa [norm_neg]))

lemma act_quiet (C : Column p) (σ : J p) : Quiet (act C σ) := by
  refine ⟨C.norm_act _, fun {x} hx => ?_⟩
  obtain ⟨a,ha⟩ := C.residue hx
  have : ‖σ • (x - C.κ a)‖ < 1 := by simpa
  rw [smul_sub, C.smul_κ] at this
  exact sub_triangle this ha

namespace Station
variable (A : Station C H m)

lemma nz : A.t ≠ 0 := norm_pos_iff.mp (A.radius.symm ▸ ρ_pos H)

lemma small : ‖A.t‖ < 1 := A.radius.symm ▸ ρ_lt_one H

lemma fix (hσ : σ ∈ H) : act C σ A.t = A.t := A.here.1 σ hσ

lemma expand {x} (hx : x ∈ C.fixed H m) (hx' : ‖x‖ ≤ 1) :
    ∃ a, wind p m a = a ∧ Readout A.t a x := by
  have e := exists_expand (D := fun y => y ^ digit p m = y) A.small ?_ hx hx'
  · obtain ⟨a,ha,hr⟩ := e
    exact ⟨a, by ext; rw [coeff_wind, ha], hr⟩
  intro y hy yn
  obtain ⟨b,hb,be⟩ := C.residue_periodic hy.2 yn
  have sub := (C.fixed H m).sub_mem hy (C.κ_mem_fixed hb H)
  refine ⟨C.κ b, (y - C.κ b) / A.t, ?_, ?_, (C.fixed H m).div_mem sub A.here, ?_⟩
  · rw [digit, ← map_pow, mem_Fq.mp hb]
  · rw [mul_div_cancel₀ _ A.nz, add_sub_cancel]
  rw [norm_div, A.radius, div_le_one (ρ_pos H)]
  exact C.le_radius sub.1 be

lemma expand_small {x} (hx : x ∈ C.fixed H m) (hx' : ‖x‖ < 1) :
    ∃ a, wind p m a = a ∧ Readout A.t a x ∧ constantCoeff a = 0 := by
  obtain ⟨a,ha,hr⟩ := A.expand hx hx'.le
  refine ⟨a, ha, hr, by_contra fun hn => hx'.ne ?_⟩
  exact (read_unit A.pos ha hr).mpr hn

def ticket (σ : J p) := A.spool.ticket (act C σ)

lemma ticket_finite (hσ : σ ∈ H) : wind p m (A.ticket σ) = A.ticket σ :=
  A.spool.ticket_fixed (A.fix hσ)

/-- Reciprocal unit character on H. Only used there. -/
def χ (σ : J p) : C.F :=
  Classical.epsilon (fun x => x ∈ C.fixed H m ∧ Readout A.t (A.ticket σ) x)

private lemma spec (hσ : σ ∈ H) :
    A.χ σ ∈ C.fixed H m ∧ Readout A.t (A.ticket σ) (A.χ σ) := by
  let h := A.ticket_finite hσ
  unfold χ
  apply Classical.epsilon_spec (p := fun x => x ∈ C.fixed H m ∧ Readout A.t (A.ticket σ) x)
  refine exists_read (C.compact A.pos H 1) A.small A.here ?_ (light_fixed A.pos h)
  intro n
  obtain ⟨a,ha,e⟩ := C.eq_κ_of_pow A.pos (fixed_digits h n)
  exact e ▸ C.κ_mem_fixed ha H

lemma mem (hσ : σ ∈ H) : A.χ σ ∈ C.fixed H m := (A.spec hσ).1

lemma read (hσ : σ ∈ H) : Readout A.t (A.ticket σ) (A.χ σ) := (A.spec hσ).2

lemma norm (hσ : σ ∈ H) : ‖A.χ σ‖ = 1 :=
  (read_unit A.pos (A.ticket_finite hσ) (A.read hσ)).mpr (A.spool.ticket_cc _)

lemma ne (hσ : σ ∈ H) : A.χ σ ≠ 0 := norm_ne_zero_iff.mp (by simp [A.norm hσ])

lemma mul (hσ : σ ∈ H) (hτ : τ ∈ H) : A.χ (σ*τ) = A.χ σ * A.χ τ := by
  have e := A.spool.ticket_product (σ := act C σ) (A.fix hτ)
    (fun _ => (act_quiet C σ).fixed A.pos)
  apply (A.read (mul_mem hσ hτ)).unique
  rw [ticket, act_mul, e]
  exact (A.read hσ).mul (A.read hτ)

lemma one : A.χ 1 = 1 := by
  apply mul_right_cancel₀ (A.ne (one_mem H))
  rw [← A.mul (one_mem H) (one_mem H), one_mul, one_mul]

lemma div (hσ : σ ∈ H) (hτ : τ ∈ H) : A.χ (σ/τ) = A.χ σ / A.χ τ := by
  rw [eq_div_iff (A.ne hτ), ← A.mul (div_mem hσ hτ) hτ, div_mul_cancel]

lemma pow (hσ : σ ∈ H) (k : ℕ) : A.χ (σ^k) = A.χ σ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, A.one]
  | succ k ih => rw [pow_succ, A.mul (pow_mem hσ k) hσ, ih, pow_succ]

lemma dist_cyclic (hσ : σ ∈ H) (hτ : τ ∈ H) :
    ‖A.χ τ - A.χ σ‖ = ‖A.χ (σ⁻¹ * τ) - 1‖ := by
  calc
    _ = ‖A.χ σ * (A.χ (σ⁻¹*τ)-1)‖ := by
      rw [mul_sub, ← A.mul hσ (mul_mem (inv_mem hσ) hτ), mul_inv_cancel_left, mul_one]
    _ = _ := by rw [norm_mul, A.norm hσ, one_mul]

lemma independent (B : Station C H m) (hσ : σ ∈ H) : A.χ σ = B.χ σ := by
  obtain ⟨a,ha,hr,h0⟩ := B.expand_small A.here A.small
  have e : plug h0 (A.ticket σ) = B.ticket σ :=
    A.spool.same B.spool A.pos A.nz (act_quiet C σ)
      (A.fix hσ) (B.fix hσ) h0 ha hr (by rw [B.radius, A.radius])
  exact Readout.unique (e ▸ (A.read hσ).chain hr h0) (B.read hσ)

lemma transport (B : Station D H m)
    (φ : C.F →+* D.F) (hn : ∀ x, ‖φ x‖ = ‖x‖) (hm : φ A.t ∈ D.fixed H m)
    (hσ : σ ∈ H) (hτ : τ ∈ H)
    (he : ∀ x, τ • φ x = φ (σ • x)) :
    B.χ τ = φ (A.χ σ) := by
  let E : Station D H m := ⟨A.round, A.pos, A.central, _, hm, by rw [hn, A.radius],
    A.spool.image φ⟩
  rw [B.independent E hτ]
  apply (E.read hτ).unique
  have e : E.ticket τ = map φ (A.ticket σ) := A.spool.ticket_image (RingHom.ext he)
  rw [e]
  exact (A.read hσ).image φ hn

lemma χ_act (j : J p) (hσ : σ ∈ H) :
    A.χ (adj j.val σ) = j • A.χ σ := by
  have hj := A.round j.val
  refine A.transport A (act C j) (C.norm_act j)
    (C.smul_mem_fixed hj A.central A.here) hσ (hj.mem.mpr hσ) ?_
  intro x
  rw [act_apply, act_apply, ← mul_smul, ← mul_smul, adj_J, inv_mul_cancel_right]

lemma χ_S (hσ : σ ∈ H) : A.χ (adj (anchor p) σ) = C.S (A.χ σ) := by
  have hs := A.round (anchor p)
  exact A.transport A C.S.toRingHom C.norm_S (C.S_mem_fixed hs A.here)
    hσ (hs.mem.mpr hσ) (fun x => (C.S_smul σ x).symm)

lemma χ_S_pow (k : ℕ) (hσ : σ ∈ H) : A.χ (adj (anchor p ^ k) σ) = (C.S ^ k) (A.χ σ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', adj_mul, RingAut.mul_apply, ← ih]
    apply A.χ_S ((A.round _).mem.mpr hσ)

lemma invariant (hσ : σ ∈ H) : A.χ (adj (anchor p ^ m) σ) = A.χ σ := by
  rw [A.χ_S_pow _ hσ]
  exact (A.mem hσ).2

/-- Transfer when only the inertia level changes, in terms of coset representatives. -/
lemma ramified (B : Station C K m) (le : K ≤ H) (hσ : σ ∈ H)
    (r v : Fin (rel H K) → J p) (e : Equiv.Perm (Fin (rel H K)))
    (hr : ∀ i, r i ∈ H) (hv : ∀ i, v i ∈ K)
    (dist : ∀ i j, (r i)⁻¹ * r j ∈ K → i = j)
    (he : ∀ i, σ * r i = r (e i) * v i) :
    A.χ σ = ∏ i, B.χ (v i) := by
  obtain ⟨a,ha,hrd,h0⟩ := B.expand_small (C.fixed_anti le A.here) A.small
  have eq : plug h0 (A.ticket σ) = ∏ i, B.ticket (v i) := by
    refine A.spool.transfer B.spool A.pos A.nz (act_quiet C σ) (A.fix hσ) h0 ha hrd
      (fun i => act C (r i)) (fun i => act C (v i)) e (fun i => act_quiet ..)
      (fun i => A.fix (hr i)) (fun i => B.fix (hv i)) ?_ ?_ ?_
    · intro i; rw [← act_mul, ← act_mul, he]
    · intro i j hij
      change r i • B.t = r j • B.t at hij
      refine dist _ _ (by_contra fun hn => ?_)
      apply Column.moves_parameter (B.round _) hn B.here.1 B.radius
      rw [mul_smul, ← hij, inv_smul_smul]
    · rw [Fintype.card_fin, B.radius, A.radius, ← ρ_eq_pow le]
  apply ((A.read hσ).chain hrd h0).unique
  rw [eq]
  exact read_prod B.small (fun i => B.read (hv i)) _

-- Readout after applying a power of arithmetic Frobenius to the ticket.
private lemma read_wind (k : ℕ) (ht : (C.S ^ k) A.t = A.t) (hσ : σ ∈ H) :
    Readout A.t (wind p k (A.ticket σ)) (A.χ (adj (anchor p ^ k)⁻¹ σ)) := by
  let φ := (C.S ^ k).symm.toRingHom
  have e (x) : (C.S ^ k) (φ x) = x := RingEquiv.apply_symm_apply _ _
  have hn x : ‖φ x‖ = ‖x‖ := by rw [← C.norm_S_pow k, e]
  have he : map φ (A.ticket σ) = wind p k (A.ticket σ) := by
    ext i
    rw [coeff_map, coeff_wind]
    obtain ⟨a,-,ha⟩ := C.eq_κ_of_pow A.pos (fixed_digits (A.ticket_finite hσ) i)
    rw [← ha]
    apply (C.S ^ k).injective
    rw [e, map_pow, digit, C.S_pow_κ]
  have he' : φ (A.χ σ) = A.χ (adj (anchor p ^ k)⁻¹ σ) := by
    apply (C.S ^ k).injective
    rw [e, ← A.χ_S_pow k ((A.round _).mem.mpr hσ), adj_adj_inv]
  have he'' : φ A.t = A.t := (C.S ^ k).injective (by rw [e, ht])
  rw [← he', ← he, ← he'']
  exact (A.read hσ).image φ hn

include A in
/-- Go up by period, retaining the parameter. -/
lemma raised [IsSepClosed C.F] (hd : 0 < d) (dvd : m ∣ d)
    (central : Central H (anchor p ^ d)) :
    ∃ B : Station C H d, B.t ∈ C.fixed H m := by
  obtain ⟨s⟩ := spool_exists p d hd A.nz
  exact ⟨⟨A.round, hd, central, _, C.fixed_mono dvd A.here, A.radius, s⟩, A.here⟩

/-- Transfer when only the period changes, retaining an old parameter. -/
lemma unramified (B : Station C H d) (ht : B.t ∈ C.fixed H m)
    (c : ℕ) (e : d = m*c) (hσ : σ ∈ H) :
    A.χ σ = ∏ i ∈ Finset.range c, B.χ (adj (anchor p ^ (m*i))⁻¹ σ) := by
  let E : Station C H m := ⟨A.round, A.pos, A.central, _, ht, B.radius, B.spool.down c e⟩
  rw [A.independent E hσ]
  apply (E.read hσ).unique
  have eq : E.ticket σ = ∏ i ∈ Finset.range c, wind p (m*i) (B.ticket σ) :=
    B.spool.ticket_down c e _
  rw [eq]
  exact read_prod B.small
    (fun i => B.read_wind (m*i) (C.S_pow_dvd (dvd_mul_right m i) ht.2) hσ) _

end Station

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
