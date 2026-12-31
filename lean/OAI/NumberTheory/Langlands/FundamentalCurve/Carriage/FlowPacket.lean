module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Schedule
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.FlowBalance

/-! Recognition of loci by the flow for open normal H. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Carriage

open Tower Level Multiplicative Set

public section

@[expose] def stamp : Option Nat.Primes → Set Nat.Primes
  | none => univ
  | some p => {p}

theorem stamp_nonempty (v) : (stamp v).Nonempty := by
  cases v
  · exact univ_nonempty
  · exact singleton_nonempty _

private theorem stamp_injective : Function.Injective stamp := by
  have h (p : Nat.Primes) : ({p} : Set Nat.Primes) ≠ univ :=
    fun h => infinite_univ (h ▸ finite_singleton p)
  rintro (_|p) (_|q)
  · exact fun _ => rfl
  · exact fun e => (h _ e.symm).elim
  · exact fun e => (h _ e).elim
  · simp [stamp]

end

private theorem log_mem {v p} (h : p ∈ stamp v) :
    logPrime p ∈ (Place.ratEquiv.symm v).times := by
  cases v with
  | none => rw [Place.ratEquiv_symm_none]; trivial
  | some q =>
    have : p = q := h
    subst p
    rw [Place.ratEquiv_symm_some, Place.times, FinPlace.q_rat, FinPlace.p_ratEquiv_symm]
    exact AddSubgroup.mem_zmultiples _

private theorem stamped {v p n} (h : primeTime (p,n) ∈ (Place.ratEquiv.symm v).times) :
    p ∈ stamp v := by
  cases v with
  | none => trivial
  | some q =>
    rw [Place.ratEquiv_symm_some, Place.times, FinPlace.q_rat, FinPlace.p_ratEquiv_symm] at h
    obtain ⟨k,hk⟩ := h
    change k • logPrime q = primeTime (p,n) at hk
    rw [zsmul_eq_mul] at hk
    have hpos : 0 < k := by
      have : 0 < (k:ℝ) := pos_of_mul_pos_left ((primeTime_pos _).trans_eq hk.symm)
        (logPrime_pos q).le
      exact_mod_cast this
    let m : ℕ+ := ⟨k.toNat, by omega⟩
    have : primeTime (q,m) = primeTime (p,n) := by
      rw [← hk, primeTime, show (m:ℕ) = k.toNat from rfl, show (k.toNat:ℝ) = k by
        exact_mod_cast (Int.toNat_of_nonneg hpos.le)]
    exact congrArg Prod.fst (primeTime_injective this).symm

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
    {W : WireClass B.R} {U : B.R.wires.Sub} {D : Carriage T W U}

@[expose] public def marks (D : Carriage T W U) (x : W.spec U) : Set Nat.Primes :=
  {p | ∃ n, D.flow (primeTime (p,n)) x = x}

namespace Schedule

variable [HaveCompact] (l : D.Schedule) (h : D.H.Normal) (ho : IsOpen (D.H : Set T.K))

include l h ho

private theorem marks_q (x : (full (T:=T)).CompactPt) :
    D.marks (D.q x.point) = stamp x.label := by
  ext p
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨g,-,hg⟩ := (l.stab h _ _).mp hn
    refine stamped (n := n) ((x.times _).mpr
      ⟨((1,g)*(ofAdd (primeTime (p,n)),1) : T.Z), CompactPt.point_injective hg, ?_⟩)
    simp
  · intro hp
    obtain ⟨z,hz,ht⟩ := (x.times _).mp (log_mem hp)
    have := D.H.quotient_finite_of_isOpen ho
    let n : ℕ+ := ⟨D.H.index, Nat.card_pos⟩
    refine ⟨n, (l.stab h _ _).mpr ⟨z.2 ^ (n:ℕ), D.H.pow_index_mem z.2, ?_⟩⟩
    have e : ((1, z.2 ^ (n:ℕ)) * (ofAdd (primeTime (p,n)), 1) : T.Z) = z ^ (n:ℕ) := by
      apply Prod.ext
      · simp [primeTime, ← ht, ← nsmul_eq_mul]
      · simp
    rw [e]
    exact congrArg CompactPt.point (show z ^ (n:ℕ) • x = x from
      (MulAction.stabilizer _ x).pow_mem hz _)

private theorem marks_locus {v x} (hx : x ∈ W.locus U v) :
    D.marks x = stamp v := by
  obtain ⟨e,rfl⟩ := hx
  let L := full (T:=T)
  have hr := l.marks_q h ho (L.compactPt v e)
  rw [L.label_compactPt, L.point_compactPt] at hr
  rw [← D.q_entry]
  exact hr

public theorem locus_flow (x v) :
    x ∈ W.locus U v ↔ ¬x.IsGeneric ∧ D.marks x = stamp v := by
  refine ⟨fun hx => ⟨l.locus_ng hx, l.marks_locus h ho hx⟩, ?_⟩
  rintro ⟨hx,hm⟩
  by_cases ha : ∃ w, x ∈ W.locus U w
  · obtain ⟨w,hw⟩ := ha
    rwa [stamp_injective (hm.symm.trans (l.marks_locus h ho hw))]
  obtain ⟨p,hp⟩ := stamp_nonempty v
  rw [← hm] at hp
  obtain ⟨n,hn⟩ := hp
  exact ((primeTime_pos _).ne'
    ((l.flow_wandering ⟨hx,not_exists.mp ha⟩ _).mp hn)).elim

public theorem packet (v) : FlowBalance.Packet D.flow (W.locus U v) where
  compact := l.compact_locus _
  zero := l.act_one
  add := l.flow_add
  cont := l.flow_cont
  periods hx := by
    obtain ⟨p,hp⟩ := stamp_nonempty v
    rw [← l.marks_locus h ho hx] at hp
    obtain ⟨n,hn⟩ := hp
    exact ⟨_, primeTime_pos _, hn⟩
  opens hx := (l.flow_open ho (l.locus_ng hx)).isOpen_range

open _root_.MeasureTheory

public theorem law [MeasurableSpace (W.spec U)] [BorelSpace (W.spec U)] (v) :
    FlowBalance.Law D.flow (W.locus U v) (W.orbitMeasure U v) where
  probability := l.probability _
  support := by
    rw [l.orbitMeasure_eq_map v]
    exact (ae_map_iff (l.cont_entry v).measurable.aemeasurable
      (l.compact_locus v).isClosed.measurableSet).mpr (ae_of_all _ fun e => ⟨e,rfl⟩)
  invariance t :=
    ⟨(l.cont_act (l.time_avail (ofAdd t))).measurable, l.inv _ (l.time_avail _)⟩
  balance {x y} hx hy := by
    obtain ⟨z,hz⟩ : ∃ z, D.act z x = y :=
      show y ∈ range (D.act · x) by rwa [← l.span_eq h, l.span_locus hx]
    have hi : Function.Injective (D.act z) := by
      apply Function.LeftInverse.injective (g := D.act z⁻¹)
      intro
      rw [← l.act_mul h, inv_mul_cancel, l.act_one]
    have ha t : D.act z (D.flow t x) = D.flow t y := by
      have e : z * (ofAdd t,1) = (ofAdd t,1) * z :=
        Prod.ext (mul_comm _ _) (by simp)
      rw [← hz, flow, ← l.act_mul h, e, l.act_mul h]; rfl
    have hpre : D.act z ⁻¹' FlowBalance.orbit D.flow y = FlowBalance.orbit D.flow x := by
      ext a
      change (∃ t, D.flow t y = D.act z a) ↔ ∃ t, D.flow t x = a
      simp_rw [← ha, hi.eq_iff]
    have hv := l.act_avail h z
    rw [← hpre, ← Measure.map_apply (l.cont_act hv).measurable
        ((l.packet h ho v).opens hy).measurableSet, l.inv v hv]

end Schedule
end OAI.NumberTheory.Langlands.FundamentalCurve.Carriage
