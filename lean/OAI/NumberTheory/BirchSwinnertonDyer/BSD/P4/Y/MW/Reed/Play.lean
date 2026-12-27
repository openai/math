module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed.Cane.Mouth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pitch


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed

open Common PowerSeries Filter

set_option autoImplicit false
set_option maxHeartbeats 50000

namespace Cane

variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] {a : ℝ} (J : Cane K a)


include J in
lemma small : (a^5)⁻¹ ≤ a⁻¹ :=
  inv_anti₀ J.pos (le_self_pow₀ J.one_le (by decide))

include J in
lemma tight : (a^5)⁻¹ ≤ 1 := J.small.trans (inv_le_one_of_one_le₀ J.one_le)

include J in
lemma room : 0 < (a^5)⁻¹ := inv_pos.mpr (pow_pos J.pos _)

variable [Venue K] [IsUltrametricDist K]

lemma clear {c : ℝ} (hc : a^2 ≤ c) (cap : MW.Cap K c) :
    J.Clear (a^5)⁻¹ c := by
  refine ⟨J.room,J.small, ?_,hc,cap, ?_⟩
  · intro x y hx hy e
    exact J.cap.ultra_inj J.one_le J.lead hx hy
      (J.sync (hx.trans_le J.small) (hy.trans_le J.small) e (τ K))
  · intro x hx
    have ac : a ≤ c := (le_self_pow₀ J.one_le (by decide : 2 ≠ 0)).trans hc
    apply (inv_anti₀ J.pos ac).trans
    by_cases hz : x = 0
    · subst x
      rw [DiskSeries.eval_at_zero]
      exact J.hum_low
    have e := J.cap.ultra J.one_le (by decide : 1 ≤ 2)
      (by intro i hi; interval_cases i; simpa using J.null)
      J.lead (hx.trans_le J.small) hx
    nth_rw 1 [J.hum_eq] at e
    rw [map_mul,DiskSeries.eval_X,norm_mul,pow_one,mul_comm _ ‖x‖] at e
    rw [mul_left_cancel₀ (norm_ne_zero_iff.mpr hz) e]
    exact J.lead

omit [IsUltrametricDist K] in
lemma twice_put (x : K) (hx : ‖x‖ < a⁻¹) :
    2 • J.put x = (stage J.t x hx).point := by
  rw [J.put_def x hx]
  let f := DiskSeries.eval x hx
  let e : (E K).pt (algebraMap K (DiskSeries K a⁻¹)) →+ T K :=
    (E K).map f.toRingHom (RingHom.ext f.commutes)
  change 2 • e J.s.point = e J.t.point
  rw [J.twice,map_nsmul]

lemma twice_inj {x y : K} (hx : ‖x‖ < (a^5)⁻¹) (hy : ‖y‖ < (a^5)⁻¹)
    (e : 2 • J.put x = 2 • J.put y) : x = y := by
  rw [J.twice_put x (hx.trans_le J.small),J.twice_put y (hy.trans_le J.small)] at e
  have s := ext_sigma _ (stage_sigma J.t_sigma _ _) (stage_sigma J.t_sigma _ _) e
  refine J.tau.ultra_inj J.one_le J.lead_twice
    (hx := hx.trans_le J.small) (hy := hy.trans_le J.small) hx hy ?_
  rw [← stage_read,← stage_read,s]

lemma exists_clear : ∃ c, J.Clear (a^5)⁻¹ c := by
  obtain ⟨c,hc⟩ := (tuned.tight K).cap
  exact ⟨_,J.clear (le_max_left _ c) (hc.mono (le_max_right ..))⟩

omit [Venue K] [Algebra ℚ K] in
lemma two_small : ‖(2 : K)‖ ≤ 1 := by
  simpa using IsUltrametricDist.norm_natCast_le_one K 2

lemma twice_disk {x : K} (hx : ‖x‖ < (a^5)⁻¹) :
    ∃ y, ‖y‖ < (a^5)⁻¹ ∧ ‖y‖ = ‖(2 : K)‖ * ‖x‖ ∧ 2 • J.put x = J.put y := by
  obtain ⟨c,h⟩ := J.exists_clear
  have sx := hx.trans_le J.small
  have hit := hit_read (stage_sigma J.t_sigma x sx)
  rw [stage_read, ← J.twice_put] at hit
  have n := J.theta.ultra J.one_le le_rfl J.low
    (by rw [J.jet]; exact J.four) sx hx
  rw [J.jet, show (4 : K) = 2^2 by norm_num,norm_pow, ← mul_pow] at n
  have r : ‖(2 : K)‖ * ‖x‖ < (a^5)⁻¹ :=
    (mul_le_of_le_one_left (norm_nonneg _) two_small).trans_lt hx
  obtain ⟨y,hy,eq,e⟩ := h.cover hit (n.trans_lt (by gcongr))
  refine ⟨y,hy, ?_,e.symm⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rwa [← norm_pow,eq]

omit [IsUltrametricDist K] in
lemma relation (x : K) (hx : ‖x‖ < a⁻¹) :
    stamp (2 • J.put x) =
      ‖DiskSeries.eval x hx (J.s.read (stretch K))‖ * stamp (J.put x) ^ 4 := by
  rw [stamp, ← (tuned.tight K).zoom, J.put_def x hx, ← stage_read]
  obtain ⟨r,-,e⟩ := (tuned.tight K).receipt (stage J.s x hx)
  rw [e,stamp,e,LineBundle.Total.read_pow,stage_sigma J.s_sigma,one_pow,norm_one,pow_one,one_mul]
  rfl

lemma stamp_twice (x : K) (hx : ‖x‖ < (a^5)⁻¹) :
    stamp (2 • J.put x) = stamp (J.put x) ^ 4 := by
  have lead : ‖coeff 0 (J.s.read (stretch K)).val‖ = 1 := by
    have e := (J.relation 0 (by rw [norm_zero]; exact inv_pos.mpr J.pos)).symm
    rw [DiskSeries.eval_at_zero] at e
    simpa using e
  have n := J.isom.ultra J.one_le (by decide : 0 ≤ 2) (by simp)
    (by rw [lead]; exact inv_le_one_of_one_le₀ J.one_le)
    (hx.trans_le J.small) hx
  rw [J.relation x (hx.trans_le J.small),n,lead,pow_zero,one_mul,one_mul]

lemma repeat_disk {x : K} (hx : ‖x‖ < (a^5)⁻¹) (n : ℕ) :
    ∃ y, ‖y‖ < (a^5)⁻¹ ∧ ‖y‖ = ‖(2 : K)‖^n * ‖x‖ ∧
      (2^n : ℕ) • J.put x = J.put y ∧
      stamp (J.put y) = stamp (J.put x) ^ (4^n : ℕ) := by
  induction n with
  | zero => exact ⟨x,hx, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,nz,ez,sz⟩ := ih
    obtain ⟨y,hy,ny,ey⟩ := J.twice_disk hz
    refine ⟨y,hy, ?_, ?_, ?_⟩
    · rw [ny,nz,pow_succ',mul_assoc]
    · rw [pow_succ',mul_smul,ez,ey]
    · rw [← ey,J.stamp_twice z hz,sz,pow_succ 4 n,pow_mul]

lemma stamp_one {x : K} (hx : ‖x‖ < (a^5)⁻¹) :
    stamp (J.put x) = 1 := by
  obtain ⟨c,h⟩ := (tuned.tight K).cap
  have cp := zero_lt_one.trans_le h.one_le
  have bnd (n : ℕ) : stamp (J.put x) ^ (4^n : ℕ) ∈ Set.Icc c⁻¹ c := by
    obtain ⟨y,hy,-,-,e⟩ := J.repeat_disk hx n
    rw [← e]
    have m := h.low (J.put y)
    rw [hit_size (J.hit y (hy.trans_le J.small)),norm_pow,
      max_eq_right (mul_le_of_le_one_left (stamp_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hy.trans_le J.tight).le))] at m
    exact ⟨m,h.stamp_le _⟩
  have n4 (n : ℕ) : n ≤ 4^n := (Nat.lt_pow_self (by decide)).le
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr cp) hlt
    exact hn.not_ge ((bnd n).1.trans
      (pow_le_pow_of_le_one (stamp_nonneg _) hlt.le (n4 n)))
  · obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c hgt
    exact hn.not_ge ((pow_le_pow_right₀ hgt.le (n4 n)).trans (bnd n).2)

lemma repeat_inj (n : ℕ) {x y : K} (hx : ‖x‖ < (a^5)⁻¹) (hy : ‖y‖ < (a^5)⁻¹)
    (e : (2^n : ℕ) • J.put x = (2^n : ℕ) • J.put y) :
    J.put x = J.put y := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    obtain ⟨x',hx',-,ex,-⟩ := J.repeat_disk hx n
    obtain ⟨y',hy',-,ey,-⟩ := J.repeat_disk hy n
    rw [pow_succ',mul_smul,mul_smul,ex,ey] at e
    apply ih
    rw [ex,ey,J.twice_inj hx' hy' e]

/-- The half-spacing estimate, via doubling of a putative point
too deep in the disk. -/
lemma half {c b : ℝ} (clear : J.Clear (a^5)⁻¹ c) (M : Dyad)
    {x : K} (hx : ‖x‖ < (a^5)⁻¹) (px : 0 < ‖x‖)
    (price : c * b⁻¹ ≤ (‖(2 : K)‖ ^ M.a * ‖x‖)^2)
    (u : T K) (hu : 2 • u = 0) :
    b⁻¹ ≤ g ((M.m / 2) • J.put x + u) := by
  have p : 0 < ‖(2 : K)‖ ^ M.a * ‖x‖ :=
    mul_pos (pow_pos (norm_pos_iff.mpr (by norm_num)) _) px
  have s : ‖(2 : K)‖ ^ M.a * ‖x‖ < (a^5)⁻¹ :=
    (mul_le_of_le_one_left px.le (pow_le_one₀ (norm_nonneg _) two_small)).trans_lt hx
  by_contra! h
  obtain ⟨z,nz,ez⟩ := clear.near _ p s.le
    ((mul_lt_mul_of_pos_left h (zero_lt_one.trans_le clear.cap.one_le)).trans_le price)
  obtain ⟨v,hv,nv,ev⟩ := J.twice_disk (nz.trans s)
  obtain ⟨w,hw,nw,ew,-⟩ := J.repeat_disk hx M.a
  have eq : v = w := clear.inj hv hw (by
    rw [← ev,ez,smul_add,hu,add_zero, ← mul_smul,M.twice_half]
    exact ew)
  exact (mul_le_of_le_one_left (norm_nonneg z) (two_small (K := K))).not_gt
    (by rwa [← nv, eq, nw])

lemma trial {c b : ℝ} (clear : J.Clear (a^5)⁻¹ c) (M : Dyad)
    (hb : 1 < b) {δ : K} (n : 0 < ‖δ‖) (s : ‖δ‖ < (a^5)⁻¹)
    (price : c * b⁻¹ ≤ (‖(2 : K)‖ ^ M.a * ‖δ‖)^2) :
    ∃ D : Bud K, D.Disc M b ∧ b⁻¹ ≤ ‖D.δ‖ := by
  have pb := zero_lt_one.trans hb
  have low : c * b⁻¹ ≤ ‖δ‖ := by
    apply price.trans
    calc
      _ ≤ ‖δ‖^2 := by
        gcongr
        exact mul_le_of_le_one_left n.le (pow_le_one₀ (norm_nonneg _) two_small)
      _ ≤ _ := by rw [sq]; exact mul_le_of_le_one_left n.le (s.le.trans J.tight)
  have cb : c ≤ b := by
    rw [← div_le_one pb, div_eq_mul_inv]
    exact low.trans (s.le.trans J.tight)
  obtain ⟨D,eδ,eput,grows⟩ := clear.scale hb cb δ (norm_pos_iff.mp n) s
  have tiny (t : K) (ht : ‖t‖ ≤ 1) : ‖δ*t‖ < (a^5)⁻¹ :=
    (norm_mul _ _).trans_lt ((mul_le_of_le_one_right n.le ht).trans_lt s)
  have tag (t) (ht : ‖t‖ ≤ 1) : stamp (D.put t) = 1 := by
    rw [eput]
    exact J.stamp_one (tiny t ht)
  refine ⟨D, ⟨grows, clear.cap.mono cb, .inl inferInstance, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [tag t ht,one_pow]
    exact ⟨inv_le_one_of_one_le₀ hb.le,hb.le⟩
  · intro t ht
    rw [Bud.Cold,D.g_put t ht.le,tag t ht.le,ht,mul_one,mul_one]
    exact le_mul_of_one_le_left (sq_nonneg _) hb.le
  · intro t ht u hu ne
    by_contra h
    obtain ⟨t',ht',e⟩ := grows.cover _ h
    simp only [eput] at e
    have eq := J.repeat_inj M.a (tiny t ht) (tiny t' ht') (by
      change M.m • _ = M.m • _
      rw [e,smul_add,hu,add_zero])
    rw [←eq] at e
    exact ne (by simpa using e.symm)
  · intro t ht u hu
    have nd : ‖δ*t‖ = ‖δ‖ := by rw [norm_mul,ht,mul_one]
    rw [eput]
    exact J.half clear M (tiny t ht.le) (by rwa [nd]) (by rwa [nd]) u hu
  · rw [eδ]
    exact (le_mul_of_one_le_left (inv_nonneg.mpr pb.le) clear.cap.one_le).trans low

include J in
lemma fixed :
    ∃ B : ℝ, 1 < B ∧ ∀ M : Dyad,
      let b := B * ((‖(2 : K)‖^M.a)^2)⁻¹
      ∃ D : Bud K, D.Disc M b ∧ b⁻¹ ≤ ‖D.δ‖ := by
  obtain ⟨c,h⟩ := J.exists_clear
  obtain ⟨δ,p,s⟩ := NormedField.exists_norm_lt K J.room
  let B := c / ‖δ‖^2
  have hB : 1 < B := by
    unfold B
    rw [lt_div_iff₀ (by positivity),one_mul]
    exact (pow_lt_one₀ p.le (s.trans_le J.tight) (by decide)).trans_le h.cap.one_le
  refine ⟨B,hB,fun M => ?_⟩
  have pp : 0 < ‖(2 : K)‖ := norm_pos_iff.mpr (by norm_num)
  apply J.trial h M _ p s
  · have cp := zero_lt_one.trans_le h.cap.one_le
    unfold B
    exact le_of_eq (by field_simp)
  · apply hB.trans_le
    exact le_mul_of_one_le_right (zero_lt_one.trans hB).le
      (one_le_inv₀ (by positivity) |>.mpr
        (pow_le_one₀ (by positivity) (pow_le_one₀ pp.le two_small)))

lemma cheap (D : Cane K 1) (cap : MW.Cap K 1) (b : ℝ) (hb : 1 < b) (M : Dyad) :
    ∃ D : Bud K, D.Disc M b ∧ b⁻¹ ≤ ‖D.δ‖ := by
  have two : ‖(2 : K)‖ = 1 := by
    apply le_antisymm two_small
    have := D.four
    rw [inv_one, show (4 : K) = 2^2 by norm_num, norm_pow] at this
    exact this.trans (by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) two_small)
  obtain ⟨x,px,sx⟩ := NormedField.exists_norm_lt K zero_lt_one
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one px (inv_lt_one_of_one_lt₀ hb)
  have pn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hn; exact sx.not_gt hn)
  obtain ⟨δ,hd⟩ := IsAlgClosed.exists_pow_nat_eq x (by positivity : 0 < 2*n)
  have pd : 0 < ‖δ‖ := by
    refine norm_pos_iff.mpr ?_
    rintro rfl
    rw [← hd,zero_pow (by positivity),norm_zero] at px
    exact lt_irrefl _ px
  rw [← hd,norm_pow] at hn sx
  have s : ‖δ‖ < (1^5)⁻¹ := by
    rw [one_pow,inv_one]
    by_contra! hi
    exact sx.not_ge (one_le_pow₀ hi)
  apply D.trial (D.clear (by norm_num) cap) M hb pd s
  rw [one_mul,two,one_pow,one_mul]
  exact (lt_of_pow_lt_pow_left₀ n (sq_nonneg _) (by rwa [← pow_mul])).le

end Cane

lemma norm_nat (p : Nat.Primes) (n : ℕ) : ‖(n : Cp p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← norm_algebraMap' (Cp p) (n : ℚ_[p]),map_natCast]

public theorem reeds : Reeds := by
  refine ⟨Cane.basalt, ?_, ?_, ?_⟩
  · filter_upwards [canes.2.2, tuned.good] with p h cap
    exact h.some.cheap cap
  · intro p hp
    have t : ‖(2 : Cp p)‖ = 1 := by
      have := norm_nat p 2
      rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.prop Nat.prime_two).mpr hp)] at this
      simpa using this
    obtain ⟨a,⟨J⟩⟩ := canes.2.1 p
    simpa [t] using J.fixed
  · intro p hp
    have t : ‖(2 : Cp p)‖ = (2 : ℝ)⁻¹ := by
      have d := norm_nat p p.val
      rw [Padic.norm_p] at d
      simpa only [show (p.val : Cp p) = 2 by exact_mod_cast hp,
        show (p.val : ℝ) = 2 by exact_mod_cast hp] using d
    obtain ⟨a,⟨J⟩⟩ := canes.2.1 p
    obtain ⟨B,hB,h⟩ := J.fixed
    exact ⟨B,2,hB,by simpa [t,inv_pow,Dyad.m] using h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Reed
