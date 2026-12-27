module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Rainbow.Rainbow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Stitch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.P3 Common.Hodge AInf Function Filter

variable {p : Nat.Primes} {h : EdgeProfile p}
  {S : Type} [CommRing S]


/-- Threshold for aligned profile. -/
structure Bank (h : EdgeProfile p) where
  d : ℤ
  aligned : h.OnDegree 0
  bound : h.height 0 ≤ (p:ℝ)^d

lemma bank_exists (hd : h.OnDegree 0) : Nonempty (Bank h) := by
  obtain ⟨n, e⟩ := pow_unbounded_of_one_lt (h.height 0)
    (show (1:ℝ)<p by exact_mod_cast p.2.one_lt)
  exact ⟨n, hd, by rw [zpow_natCast]; exact e.le⟩

namespace Bank
variable (l : Bank h)

abbrev u : Band p h.R where
  x := h.x.toRingHom
  y := h.y.toRingHom
  d := l.d
  link i hi := h.associated_xi l.aligned i
    (l.bound.trans (zpow_right_mono₀ (by exact_mod_cast p.2.one_lt.le) hi))
  pair := ⟨h.isRegular_p, by simpa [EdgeProfile.X] using h.cancel_X 1⟩
  completeP := h.complete_p
  completeX := h.complete_X

variable (o : Dir)

abbrev Z (s : ℚ≥0) := l.u.face o (zPow p s)
abbrev w (s : ℚ≥0) := l.Z .toX s

lemma w_one : l.w 1 = h.X := by rw [w, Z, zPow_one]; rfl

lemma w_nat (n : ℕ) : l.w n = h.X^n := by rw [w, Z, zPow_nat, map_pow]; rfl

lemma Z_mul (s : ℚ≥0) (n : ℕ) :
    l.Z o (s*n) = l.Z o s ^ n := by
  rw [Z, zPow_mul_natCast, map_pow]

lemma dvd (s t : ℚ≥0) (hst : (s:ℝ) + h.height 0 < t) :
    l.Z o s ∣ l.Z o.rev t := by
  cases o
  · exact h.xy_dvd l.aligned s t hst
  · exact h.yx_dvd l.aligned s t hst

lemma dvd_shift {r : ℚ≥0} (hr : h.height 0 < r) (s : ℚ≥0) :
    l.Z o s ∣ l.Z o r * l.Z o.rev s := by
  rcases le_total s r with le | le
  · exact dvd_mul_of_dvd_left (map_dvd _ (zPow_dvd p le)) _
  have d := l.dvd o (s-r) s (by
    refine (add_lt_add_right hr _).trans_eq ?_
    rw [← NNRat.cast_add, tsub_add_cancel_of_le le])
  conv_lhs => rw [Z, ← add_tsub_cancel_of_le le, zPow_add, map_mul]
  exact mul_dvd_mul_left _ d

lemma unit_Z (s : ℚ≥0) : IsUnit (h.toPunct (l.Z o s)) := by
  have ux (a) : IsUnit (h.toPunct (l.Z .toX a)) :=
    zPow_of_unit (h.toPunct.toRingHom.comp _) zero_lt_one
      (by rw [zPow_one]; exact IsLocalization.Away.algebraMap_isUnit h.X) _
  cases o
  · exact ux s
  obtain ⟨n, hn⟩ := exists_nat_gt ((s:ℝ) + h.height 0)
  exact isUnit_of_dvd_unit (map_dvd _ (l.dvd .toY s n (by rwa [NNRat.cast_natCast]))) (ux _)

/-- Ratio. -/
def v (s : ℚ≥0) : h.Punct :=
  (l.unit_Z o s).unit⁻¹.val * h.toPunct (l.Z o.rev s)

lemma mul_v (s : ℚ≥0) :
    h.toPunct (l.Z o s) * l.v o s = h.toPunct (l.Z o.rev s) :=
  Units.mul_inv_cancel_left (l.unit_Z o s).unit _

lemma clears {r : ℚ≥0} (hr : h.height 0 < r) (s : ℚ≥0) (n : ℕ) :
    h.toPunct (l.Z o r) * l.v o s ^ n ∈ h.toPunct.toRingHom.range := by
  obtain ⟨a, e⟩ := l.dvd_shift o hr (s*n)
  rw [Z_mul, Z_mul] at e
  refine ⟨a, ((l.unit_Z o s).pow n).mul_left_cancel ?_⟩
  rw [mul_left_comm _ _ (_ ^ n), ← mul_pow, mul_v]
  simpa only [map_mul, map_pow] using! congrArg h.toPunct e.symm

omit l in
lemma geom_unit {R : Type} [CommRing R]
    [IsPrecomplete (pIdeal p R) R] [IsHausdorff (pIdeal p S) S]
    (f : R →+* S) {w x : S} (hw : IsUnit w)
    (clear : ∀ i : ℕ, w * x^i ∈ f.range) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (1 - p^n*x) := by
  choose a ha using clear
  let u (m : ℕ) := ∑ i ∈ Finset.range m, ((p:R)^n)^i * a i
  obtain ⟨b, hb⟩ := adic_limit (p : R) u fun m => by
    unfold u
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_pow_self _ (by omega)) m) _
  refine isUnit_of_dvd_unit ⟨f b, ?_⟩ hw
  refine adic_eq (p:S) fun m => ?_
  rw [← sub_add_sub_cancel _ ((1 - p^n*x)* f (u m))]
  refine dvd_add ?_ ?_
  · have eq : f (u m) = w * ∑ i ∈ Finset.range m, (p^n*x)^i := by
      simp only [u, map_sum, map_mul, map_pow, map_natCast, ha, Finset.mul_sum, mul_pow,
        mul_left_comm w]
    rw [eq, mul_left_comm, mul_neg_geom_sum, mul_one_sub, sub_sub_cancel]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega)) x) m) w
  · rw [← mul_sub, ← map_sub]
    exact dvd_mul_of_dvd_right (map_dvd_p p f (dvd_sub_comm.mp (hb m))) _

lemma width (h : EdgeProfile p) : ∃ r : ℚ≥0, h.height 0 < r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (h.height 0)
  exact ⟨n, by rwa [NNRat.cast_natCast]⟩

private lemma mismatch_exact {i j : ℤ} (lt : i < j) (f : h.Punct →+* S)
    (hx : f (h.toPunct (l.Z o ((p:ℚ≥0)^i))) = p)
    (hy : f (h.toPunct (l.Z o.rev ((p:ℚ≥0)^j))) = p) :
    (1:S) = 0 := by
  let n := (p:ℕ) ^ (j-i).toNat
  have gt : 1 < n := one_lt_pow₀ p.2.one_lt (by omega)
  let s := (p:ℚ≥0)^j
  obtain ⟨r, hr⟩ := width h
  have := h.complete_p
  have u := (geom_unit (p:=p) _ (l.unit_Z o r) (l.clears o hr s)
    (n := n-1) (by omega)).map f
  have pu : IsUnit (p:S) := by rw [← hx]; exact (l.unit_Z o _).map f
  apply pu.mul_left_cancel
  apply u.mul_right_cancel
  rw [mul_one, mul_zero, zero_mul, map_sub, map_one, map_mul, map_pow, map_natCast,
    mul_one_sub, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel gt.le]
  have e : f (h.toPunct (l.Z o s)) = p^n := by
    rw [← hx, ← map_pow, ← map_pow, ← Z_mul]
    have : s = (p:ℚ≥0)^i * n := by
      dsimp [s, n]
      rw [Nat.cast_pow, ← zpow_natCast, ← zpow_add₀, show i + ↑(j-i).toNat = j by omega]
      exact_mod_cast p.2.ne_zero
    rw [this]
  rw [← e, ← map_mul, mul_v]
  exact sub_eq_zero.mpr hy.symm

lemma mismatch {i j : ℤ} (lt : i < j) (f : h.R →+* S) (u : IsUnit (f h.X))
    (hx : IsNilpotent (f (l.Z o ((p:ℚ≥0)^i)) - p))
    (hy : IsNilpotent (f (l.Z o.rev ((p:ℚ≥0)^j)) - p)) :
    Subsingleton S := by
  let F : h.Punct →+* S := IsLocalization.Away.lift h.X u
  have e (a : h.R) : F (h.toPunct a) = f a := IsLocalization.Away.lift_eq ..
  let g := Ideal.Quotient.mk (nilradical S)
  have nil : IsNilpotent (1:S) := by
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, map_one]
    apply l.mismatch_exact o lt (g.comp F)
    all_goals rw [RingHom.comp_apply, e, ← map_natCast g, ← sub_eq_zero,
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    · exact hx
    · exact hy
  obtain ⟨_, e⟩ := nil
  exact subsingleton_of_zero_eq_one (by simpa using e.symm)

/-! ## Disk pullback -/

variable (c : Cut p)

/-- Pullback along y has bounded loss on weight. -/
lemma y_bounded (x : l.u.D c) (e : (p : l.u.D c)*x = l.u.of c (l.u.y c.rad)) :
    x ∈ Rainbow.pb p := by
  have pos : (0:ℝ) < c.a := by exact_mod_cast c.pos
  obtain ⟨d, hd⟩ := exists_nat_gt (h.height 0 / c.a)
  rw [div_lt_iff₀ pos] at hd
  refine ⟨d, ?_⟩
  have base (a) : l.u.of c a ∈ Rainbow.A p := ⟨_, rfl⟩
  intro n
  rcases le_total n d with le | le
  · rw [← Nat.sub_add_cancel le, pow_add, mul_assoc, ← mul_pow, e]
    exact mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (base _) _)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨a, ea⟩ := l.dvd .toX (c.a*m) (c.a*(↑(d+m) : ℚ≥0)) (by push_cast; linarith)
  rw [Z_mul, Z_mul] at ea
  let r := l.u.rad c
  refine ⟨Ball.T p r ^ m * Ball.of p r a, ((Disc.unit p r).pow m).mul_left_cancel ?_⟩
  rw [← mul_assoc _ (_ ^ d), ← pow_add, add_comm m, ← mul_pow, e, ← map_pow]
  change _ = l.u.of c (l.Z Dir.toX.rev c.a ^ (d+m))
  rw [ea, ← map_natCast (Rainbow.inc p), ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, Ball.rel,
    ← map_pow, ← map_mul]
  rfl

lemma access : l.u.Access c := by
  constructor
  · obtain ⟨x, e⟩ := (Disc.unit p (l.u.rad c)).dvd (a:= l.u.of c (l.u.y c.rad))
    obtain ⟨B, le, hx, _, _⟩ := Rainbow.adjoin p (Ball.regular _ _ (l.u.pair_rad c))
      (l.y_bounded c x e.symm)
    let f := ((l.u.of c).comp l.u.y).codRestrict B fun _ => le ⟨_, rfl⟩
    obtain ⟨g, eg⟩ := Ball.exists_lift p c.rad f
      ⟨⟨x, hx⟩, Subtype.ext (by simpa [f] using e)⟩
    refine ⟨InvertP.lift p (B.subtype.comp g) (Disc.unit ..), fun _ => ?_⟩
    rw [← Disc.inc_of, Disc.inc, InvertP.lift_algebraMap]
    exact congrArg B.subtype (RingHom.congr_fun eg _)
  obtain ⟨n, hn⟩ := exists_nat_gt ((1:ℝ)+ h.height 0)
  have d := h.xy_dvd l.aligned 1 n (by simpa using hn)
  rw [zPow_one, zPow_nat, map_pow] at d
  left
  intro x hx
  exact l.u.sep_X_of c x fun i => (pow_dvd_pow_of_dvd (map_dvd _ d) i).trans
    (by rw [map_pow, ← pow_mul]; exact hx _)

/-! ## Power estimate -/

/-- On a branch, high powers of the discrepancy are small with an
additive loss independent of the power. -/
lemma power {g : WeilGroup p} (hg : g ∈ h.support) (a : AInf p) (m : ℕ) :
    ∃ (U : TopologicalSpace.Clopens (WeilGroup p)) (_ : g ∈ U) (d : ℕ) (s : h.R),
      h.toPunct s = h.toPunct (h.X ^ d) * h.mask U ∧
      ∀ n : ℕ, (l.u.y a - l.u.x (WeilGroup.gal g • a))^n * s ∈
        Ideal.span {(p:h.R), h.X^m} ^ n := by
  obtain ⟨U, hu, app⟩ := h.small_clopen l.aligned g hg a m
  obtain ⟨d, H⟩ := h.canExtend_many {U} id
  let e : h.CanExtend U (h.X ^ d) := H _ (Finset.mem_singleton_self _)
  let diff := h.y a - h.x (WeilGroup.gal g • a)
  let f := h.res _ (h.restrict_le U)
  have hd : f diff ∈ Ideal.span {f p, f (h.X^m)} := by
    rw [map_pow, map_natCast]
    unfold diff f
    rw [EdgeProfile.res_X, map_sub, EdgeProfile.res_x, EdgeProfile.res_y]
    exact app g hu
  obtain ⟨x, y, eq⟩ := Ideal.mem_span_pair.mp hd
  let J := Ideal.span {(p:h.R), h.X^m}
  refine ⟨U, hu, d, e.transfer 1, e.toPunct_transfer_one, ?_⟩
  suffices ∀ n : ℕ, ∀ b, diff^n * e.transfer b ∈ J^n from fun n => this n 1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro b
    have r : diff * e.transfer b = p * e.transfer (x*b) + h.X^m * e.transfer (y*b) := by
      rw [← e.transfer_mul, ← e.transfer_mul, ← e.transfer_mul, ← e.transfer_add,
        ← mul_assoc, ← mul_assoc, mul_comm _ x, mul_comm _ y, ← add_mul]
      exact congrArg (fun z => e.transfer (z*b)) eq.symm
    rw [pow_succ diff, mul_assoc, r, mul_add, mul_left_comm _ (p:h.R),
      mul_left_comm _ (h.X^m), pow_succ']
    exact add_mem (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (ih _))
      (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (ih _))

end Bank
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
