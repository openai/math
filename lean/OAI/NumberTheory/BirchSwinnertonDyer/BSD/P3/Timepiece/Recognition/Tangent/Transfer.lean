module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Marker

/-!
# Ramified transfer

A formal calculation for our equal-characteristic unit characters.
Product over cosets and change of parameter: the error in comparing
the two Lang equations is an integral unit, harmless for inertia.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent

open PowerSeries IsUltrametricDist

variable {F : Type*} [NormedField F] [IsUltrametricDist F]
  {p : Nat.Primes} [CharP F p] {m : ℕ} {t u : F}
  {a f g : PowerSeries F} {ι : Type*} [Fintype ι]

/-- A norm-preserving map acting trivially on the residue field. -/
structure Quiet (σ : F →+* F) : Prop where
  norm : ∀ x, ‖σ x‖ = ‖x‖
  small {x : F} : ‖x‖ ≤ 1 → ‖σ x - x‖ < 1

variable {σ : F →+* F}

omit [IsUltrametricDist F] in
lemma Quiet.fixed (h : Quiet σ) (hm : 0 < m) {x : F}
    (hx : x ^ digit p m = x) : σ x = x := by
  by_contra hn
  refine (h.small (norm_le_of_digit hm hx)).ne
    (norm_one_of_digit (p := p) hm ?_ (sub_ne_zero.mpr hn))
  rw [← tau_apply, map_sub, tau_apply, tau_apply, ← map_pow, hx]

omit [IsUltrametricDist F] in
lemma Quiet.series (h : Quiet σ) (hm : 0 < m)
    (hf : wind p m f = f) : map σ f = f := by
  ext; rw [coeff_map]; exact h.fixed hm (fixed_digits hf _)

private lemma light_solution (hm : 0 < m) (hf : wind p m f = g * f) (hg : Light g) :
    Light f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! hn
    have h : ‖coeff n f‖ ^ digit p m ≤ ‖coeff n f‖ := by
      rw [← norm_pow, ← coeff_wind, hf, coeff_mul]
      refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) ?_
      intro i hi
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hg _)).trans ?_
      have := Finset.mem_antidiagonal.mp hi
      rcases lt_or_ge i.2 n with h|h
      · exact (ih _ h).trans hn.le
      · rw [show i.2 = n by omega]
    exact h.not_gt (by simpa using pow_lt_pow_right₀ hn (digit_large p hm))

private lemma Quiet.solution (h : Quiet σ) (hm : 0 < m) (hf : wind p m f = g * f)
    (hg : Light g) (hgσ : map σ g = g) (hg0 : ‖constantCoeff g‖ = 1) :
    map σ f = f := by
  by_contra hn
  let b := map σ f - f
  obtain ⟨n, hs⟩ := start_some (f := b) (sub_ne_zero.mpr hn)
  have hlt : ‖coeff n b‖ < 1 := by
    unfold b; rw [map_sub, coeff_map]
    exact h.small (light_solution hm hf hg _)
  have key : wind p m b = g * b := by
    unfold b
    rw [map_sub, wind_map, hf, map_mul, hgσ, mul_sub]
  apply (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hs.2) hlt (digit_large p hm)).ne
  rw [pow_one, ← norm_pow]
  rw [← coeff_wind, key, coeff_mul, Finset.sum_eq_single_of_mem (0,n)
    (Finset.mem_antidiagonal.mpr (by simp))]
  · simp [norm_mul, coeff_zero_eq_constantCoeff, hg0]
  · rintro ⟨i,j⟩ hij hne
    simp only [ne_eq, Prod.mk.injEq, Finset.mem_antidiagonal] at hij hne
    dsimp; rw [hs.1 j (by omega), mul_zero]

/-- Comparing two equations whose factors differ by an integral unit. -/
private lemma Quiet.compare (h : Quiet σ) (hm : 0 < m)
    {f f' r r' b b' : F⟦X⟧}
    (hf : constantCoeff f ≠ 0) (hf' : constantCoeff f' ≠ 0)
    (hw : wind p m f = r * f) (hw' : wind p m f' = r' * f')
    (hσ : map σ r = r) (hσ' : map σ r' = r')
    (he : ∃ E, Light E ∧ ‖constantCoeff E‖ = 1 ∧ r = E * r')
    (hb : map σ f = b * f) (hb' : map σ f' = b' * f') : b = b' := by
  have cr' : constantCoeff r' ≠ 0 := by
    intro hn
    have := congrArg constantCoeff hw'
    rw [cc_wind, map_mul, hn, zero_mul] at this
    exact pow_ne_zero _ hf' this
  obtain ⟨E, hE, hu, e⟩ := he
  obtain ⟨D, d⟩ := exists_div hf' f
  have dfix : map σ D = D := by
    refine h.solution (p := p) hm ?_ hE ?_ ?_
    · apply ((unit_of_cc hf').map (wind p m)).mul_right_cancel
      rw [← map_mul, ← d, hw, e, d, hw']
      ring
    · apply (unit_of_cc cr').mul_right_cancel
      calc
        _ = map σ E * map σ r' := by rw [hσ']
        _ = E * r' := by rw [← map_mul, ← e, hσ]
    · exact hu
  apply (unit_of_cc hf).mul_right_cancel
  rw [← hb, d, map_mul, dfix, hb']
  ring

private lemma integral_error {z : ι → F}
    (h0 : constantCoeff a = 0) (ha : Light a)
    (ht : ‖t‖ ≤ 1) (ht0 : t ≠ 0)
    (hz : Function.Injective z)
    (hmass : ∏ i, ‖z i‖ = ‖t‖)
    (hr : ∀ i, Readout (z i) a t) :
    ∃ E, Light E ∧ ‖constantCoeff E‖ = 1 ∧ plug h0 (tab t) = E * ∏ i, tab (z i) := by

  obtain ⟨Q, hQ, e⟩ := split_many hz (ha.sub (light_const ht)) (s := Finset.univ)
    (fun i _ => by simpa using (hr i).sub (read_const (hr i).disk ht))
  have ep : plug h0 (tab t) = Q * ∏ i, tab (z i) := by
    rw [tab, map_sub, plug_X, plug_C, e, mul_comm]; rfl
  refine ⟨Q,hQ,?_,ep⟩
  have := congrArg (fun x => ‖constantCoeff x‖) ep
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr ht0)
  simpa [plug_cc, tab_cc, norm_prod, hmass] using this.symm

/-- Transfer of tickets at a totally ramified step. Use even for
a step of degree one to get parameter independence.

Here `a` expands `t` with respect to `u`; `r` are coset
representatives; `v` and `e` come from decomposing left multiplication
by σ in those cosets. Only primitive properties used. -/
lemma Spool.transfer (S : Spool p m t) (T : Spool p m u)
    (hm : 0 < m) (ht0 : t ≠ 0) (hσ : Quiet σ) (hst : σ t = t)
    (h0 : constantCoeff a = 0) (ha : wind p m a = a) (hread : Readout u a t)
    (r v : ι → F →+* F) (e : Equiv.Perm ι)
    (hq : ∀ i, Quiet (r i)) (hr : ∀ i, r i t = t) (hv : ∀ i, v i u = u)
    (hcomp : ∀ i, σ.comp (r i) = (r (e i)).comp (v i))
    (hinj : Function.Injective (fun i => r i u))
    (hmass : ‖u‖ ^ Fintype.card ι = ‖t‖) :
    plug h0 (S.ticket σ) = ∏ i, T.ticket (v i) := by
  refine hσ.compare (p := p) (f := plug h0 S.f) (r := plug h0 (tab t))
    (f' := ∏ i, map (r i) T.f) (r' := ∏ i, tab (r i u))
    hm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [plug_cc]; exact S.cc
  · simp [map_cc, Finset.prod_ne_zero_iff, T.cc]
  · calc
      _ = plug h0 (wind p m S.f) := map_plug h0 ha _
      _ = _ := by rw [S.rule, map_mul]
  · rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [wind_map, T.rule, map_mul, map_tab]
  · rw [map_plug h0 (hσ.series hm ha), map_tab, hst]
  · have h (i) : σ (r i u) = r (e i) u := by
      rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply, hv]
    simp_rw [map_prod, map_tab, h]
    exact Equiv.prod_comp e (fun i => tab (r i u))
  · refine integral_error h0 (light_fixed hm ha) hread.bound ht0 hinj ?_ ?_
    · simp_rw [fun i => (hq i).norm u]
      simpa using hmass
    intro i
    have hi := hread.image (r i) (hq i).norm
    rw [(hq i).series hm ha, hr] at hi
    exact hi
  · rw [map_plug h0 (hσ.series hm ha), S.ticket_spec, map_mul]
  · conv_rhs => rw [← Equiv.prod_comp e (fun i => map (r i) T.f)]
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : map σ (map (r i) T.f) = map (r (e i)) (map (v i) T.f) := by
      ext
      simp only [coeff_map]
      exact DFunLike.congr_fun (hcomp i) _
    rw [hc, T.ticket_spec, map_mul,
      (hq (e i)).series hm (T.ticket_fixed (hv i))]

lemma Spool.same (S : Spool p m t) (T : Spool p m u)
    (hm : 0 < m) (ht0 : t ≠ 0) (hσ : Quiet σ)
    (hst : σ t = t) (hsu : σ u = u)
    (h0 : constantCoeff a = 0) (ha : wind p m a = a) (hread : Readout u a t)
    (hmass : ‖u‖ = ‖t‖) :
    plug h0 (S.ticket σ) = T.ticket σ := by
  have q : Quiet (RingHom.id F) := ⟨fun _ => rfl, fun _ => by simp⟩
  simpa using S.transfer (ι := Unit) T hm ht0 hσ hst h0 ha hread
    (fun _ => RingHom.id F) (fun _ => σ) 1 (fun _ => q) (fun _ => rfl)
    (fun _ => hsu) (by simp) (Function.injective_of_subsingleton _)
    (by simpa using hmass)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
