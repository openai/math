module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Bid.Stress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BridgeAPI

/-!
# Building one-round scripts

The shrink provider improves energy by a factor ρ < 1, but jumps
to higher degrees. After sufficiently many shrinks, use the port
provider to return to the original degree for a fixed-factor loss.

All this requires good tails. As the script is fixed, we just need to know
*some* sufficiently small positive tail target at each checkpoint; and
that its radius can be as large as necessary (at the expense of subsequently
smaller correction budgets). The dependency order allows inserting the
repack step at the *start* to give the required first tail target.

The geometric providers and motif template theorem have been phrased
so that all script and cost parameters can be fixed before the final
accuracy thresholds.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

open _root_.Filter Filter

variable {m : Motif}

theorem Supported.books (h : Supported m) :
    ∃ D : ℕ, ∀ᶠ R in atTop, ∀ᶠ M in atTop, ∃ k : Book m, k.Ok D R M := by
  obtain ⟨D,hD⟩ := (energy_templates m.dem m.sup m.connected m.p_pos
    m.J_pos.le m.slack h).exists
  refine ⟨D, hD.mono fun _ h => h.mono fun _ g => ?_⟩
  choose t ht using g
  exact ⟨⟨t⟩,ht⟩

theorem supported_point : Supported Motif.point := by
  intro d hd
  simp [Motif.GoodFor, Motif.point, hd.self]

variable {d d' : ℕ} {ρ : ℝ}

theorem Regular.rule (h : Regular Supported d d' ρ) (hr : 0 < ρ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u v : Checkpoint, u.d = d → v.d = d' →
      ρ * u.y + L * u.t < v.y → v.r = L * u.r → L * u.t ≤ v.t →
        Nonempty (Rule u v) := by
  obtain ⟨m,p,C,supp,info⟩ := h
  obtain ⟨D,books⟩ := supp.books
  obtain ⟨K,cap⟩ := Bid.cap_exists m p C D
  refine ⟨K^20, one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans cap.two),
    fun u v ud vd hv rad ht => ?_⟩
  subst d d'
  obtain ⟨B,Bpos,Ble⟩ : ∃ B : ℕ, 1 ≤ B ∧ ρ*u.y + K^20*(u.r/B + u.t) ≤ v.y := by
    obtain ⟨B,hB⟩ := exists_nat_gt (max 0 (K^20*u.r / (v.y-(ρ*u.y+K^20*u.t))))
    obtain ⟨Bp,Bq⟩ := max_lt_iff.mp hB
    refine ⟨B, Nat.succ_le_of_lt (by exact_mod_cast Bp), ?_⟩
    rw [div_lt_iff₀ (sub_pos.mpr hv), mul_comm (B:ℝ), ← div_lt_iff₀ Bp, mul_div_assoc] at Bq
    linarith only [Bq]
  refine ⟨⟨m,C,D,B,Bpos,books,?_⟩⟩
  intro q S b Ω P Z a n X R M k hC hd hh hs gn _ _ room ok hold _
  obtain ⟨f,fit,factor,lay,pay,read⟩ := info b hC q S hd hh hs gn
  obtain ⟨g⟩ := gn
  refine ⟨f,.none S,fit,.none ..,⟨g,⟨lay g⟩⟩,fun ω => lay (n ω).g,?_,?_⟩
  · exact ((Reads.wired (fun ω => request (.none S) (n ω)) Wired.id.fst).trans
      (read.pull (fun ω => (n ω).g))).mono (by simp)
  · intro ω j t ht'
    constructor
    · exact ((j.bid t).stress_energy cap ok (pay _) fit.arcs (hold ω) room Bpos
        hr factor ht').trans (mul_le_mul_of_nonneg_right Ble (sq_nonneg _))
    · rw [rad]
      exact ((j.bid t).stress_tail cap ok (pay _) fit.arcs (hold ω) room Bpos).trans
        (mul_le_mul_of_nonneg_right ht (sq_nonneg _))

private theorem point_out {q : ℕ} {S : Shape q} {P Z : Type}
    {f : Frame Motif.point S} {a : ISA S.Slot Z} {k : Book Motif.point}
    (b : Bid f P a k) :
    b.outWidth = b.r.direct b.n.w := by
  funext e
  rw [Bid.outWidth,Routing.width]
  rw [Finset.sum_eq_zero, add_zero]
  rintro ⟨⟨z,_⟩,_⟩
  exact Empty.elim z

theorem Repack.rule {A t : ℝ} (h : Repack d d' A t) (hA : 0 < A) (ht : 0 < t) :
    ∃ (r : ℝ) (hr : 1 ≤ r), Nonempty (Rule (Checkpoint.base d) ⟨d',A,t,r,hA,ht,hr⟩) := by
  obtain ⟨C,info⟩ := h
  obtain ⟨D,books⟩ := supported_point.books
  refine ⟨max 1 C, le_max_left .., ⟨⟨Motif.point,C,D,1,le_rfl,books,?_⟩⟩⟩
  intro q S b Ω P Z a n X R M k hC hd hh hs gn xp xs _ _ hold width
  obtain ⟨f,p,fit,pfit,lay,pack,read⟩ := info b hC q S hd hh hs gn X xp xs
  obtain ⟨g⟩ := gn
  let i (ω : Ω) : ToPack S X b := ⟨(n ω).g,(n ω).w,
    by simpa [Checkpoint.base] using (hold ω).energy, width ω⟩
  refine ⟨f,p,fit,pfit,⟨g,⟨lay (.dummy X b g)⟩⟩,fun ω => lay (i ω),read.pull i,?_⟩
  intro ω j t _
  rw [point_out]
  obtain ⟨en,ta⟩ := pack (i ω) (j.bid t).pick
  exact ⟨en, (Checkpoint.tail_mono _ _
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) X.cast_nonneg) (Nat.cast_nonneg _))).trans ta⟩

/-- A viable intermediate target says that some positive tail allowance
suffices, regardless of tail radius. -/
def Viable (dest d : ℕ) (y : ℝ) : Prop :=
  ∃ (hy : 0 < y) (t : ℝ) (ht : 0 < t), ∀ (r : ℝ) (hr : 1 ≤ r),
    ∃ v, v.Goal dest ∧ Nonempty (Script ⟨d,y,t,r,hy,ht,hr⟩ v)

theorem viable_end (d : ℕ) : Viable d d (1/4) :=
  ⟨by norm_num,1,one_pos,fun _ _ => ⟨_,⟨rfl,le_rfl⟩,⟨.nil _⟩⟩⟩

theorem viable_hop {dest : ℕ} {y z : ℝ} (h : Regular Supported d d' ρ)
    (hr : 0 < ρ) (hy : 0 < y) (hz : ρ*y < z) (next : Viable dest d' z) : Viable dest d y := by
  obtain ⟨L,L1,hrule⟩ := h.rule hr
  have Lp : 0 < L := zero_lt_one.trans_le L1
  obtain ⟨zp,s,sp,ns⟩ := next
  obtain ⟨t,tp,ht⟩ := exists_between
    (lt_min (div_pos (sub_pos.mpr hz) Lp) (div_pos sp Lp))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  rw [lt_div_iff₀' Lp] at ht₁ ht₂
  refine ⟨hy,t,tp, fun r r1 => ?_⟩
  obtain ⟨v,hv,⟨sv⟩⟩ := ns (L*r) (one_le_mul_of_one_le_of_one_le L1 r1)
  refine ⟨v,hv,⟨.cons (Classical.choice (hrule _ _ rfl rfl ?_ rfl ht₂.le)) sv⟩⟩
  change ρ*y + L*t < z
  linarith only [ht₁]

/-- Many shrink steps, followed by a port step. We follow energy allowances
y, σy, σ²y, ... where σ > ρ gives slack at every shrink. -/
theorem viable_all {dest : ℕ} {P : ℝ} (p : 0 < P)
    (ports : ∀ N : ℕ, ∃ j, N ≤ j ∧ Regular Supported (2^j) dest P)
    (shrink : HasShrink Supported) {i : ℕ} (hi : 1 ≤ i) {y : ℝ} (hy : 0 < y) :
    Viable dest (2^i) y := by
  obtain ⟨ρ,rp,r1,shrink⟩ := shrink
  obtain ⟨σ,rs,s1⟩ := exists_between r1
  have sp := rp.trans rs
  suffices many : ∀ n : ℕ, ∀ i, 1 ≤ i → ∀ y : ℝ, 0 < y →
      P * (σ^(n+1) * y) < 1/4 → Viable dest (2^i) y by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < 1/4/P/y/σ by positivity) s1
    rw [lt_div_iff₀ sp, lt_div_iff₀ hy, lt_div_iff₀' p, ← pow_succ] at hn
    exact many n i hi y hy hn
  intro n
  induction n with
  | zero =>
    intro i hi y hy h
    obtain ⟨N,hN⟩ := shrink i hi
    obtain ⟨j,hj,jp⟩ := ports N
    simp only [zero_add, pow_one] at h
    exact viable_hop (hN j hj) rp hy (mul_lt_mul_of_pos_right rs hy)
      (viable_hop jp p (mul_pos sp hy) h (viable_end _))
  | succ n ih =>
    intro i hi y hy h
    obtain ⟨N,hN⟩ := shrink i hi
    rw [pow_succ, mul_assoc _ σ] at h
    exact viable_hop (hN (max 1 N) (le_max_right ..)) rp hy (mul_lt_mul_of_pos_right rs hy)
      (ih (max 1 N) (le_max_left ..) _ (mul_pos sp hy) h)

theorem round_exists (shrink : HasShrink Supported) (ports : HasPorts Supported)
    (packs : HasRepacks) : RoundExists := by
  obtain ⟨i,P,hi,p,out⟩ := ports 3
  obtain ⟨j,A,hj,ha,pack⟩ := packs i (by omega)
  obtain ⟨_,t,ht,plan⟩ := viable_all p out shrink hj ha
  obtain ⟨r,hr,⟨first⟩⟩ := (pack t ht).rule ha ht
  obtain ⟨v,hv,⟨s⟩⟩ := plan r hr
  exact ⟨2^i,Nat.pow_le_pow_right (show 2 > 0 by decide) hi,v,hv,⟨.cons first s⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
