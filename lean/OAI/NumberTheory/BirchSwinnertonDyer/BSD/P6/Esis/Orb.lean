module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Kite

/-!
# Multi-prime tiles

A punctured distribution on the tiles sums to zero on
an orbit of multi-prime order. We use transitivity of the
special linear group, and the distribution law across
order strata (including repeated prime powers).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
open Matrix Finset Polar Edge

variable {D : ℕ}

/-- Order involving two distinct primes. -/
def Color (P : Tile D) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ addOrderOf P ∧ q ∣ addOrderOf P

namespace Color

variable {P : Tile D} {p q : ℕ}

theorem ne_zero (h : Color P) : P ≠ 0 := by
  obtain ⟨p,_,hp,_,_,d,_⟩ := h
  rintro rfl
  rw [addOrderOf_zero] at d
  exact hp.not_dvd_one d

theorem of_red (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) {dp : p ∣ D} {dq : q ∣ D}
    (ep : redTile dp P ≠ 0) (eq : redTile dq P ≠ 0) : Color P := by
  have d {r : ℕ} (hr : r.Prime) {dr : r ∣ D} (er : redTile dr P ≠ 0) :
      r ∣ addOrderOf P := by
    have : Fact (r.Prime) := ⟨hr⟩
    exact (addOrderOf_eq_prime (tile_order _) er) ▸ addOrderOf_map_dvd _ _
  exact ⟨_,_,hp,hq,hne,d hp ep,d hq eq⟩

end Color

/-! ## Transitivity -/

variable [NeZero D]

lemma extends_box {P : Tile D} (h : addOrderOf P = D) :
    Function.Surjective (box P) := by
  classical
  let f : Tile D →+ ZMod D := ⟨⟨box P, by simp [box]⟩,box_add_right P⟩
  let k := Fintype.card f.range
  have kill (Q) : k • box P Q = 0 :=
    congrArg Subtype.val (card_nsmul_eq_zero (x := (⟨f Q,Q,rfl⟩ : f.range)))
  have dvd : D ∣ k := by
    rw [← h, addOrderOf_dvd_iff_nsmul_eq_zero]
    ext i; fin_cases i
    · simpa [box] using kill ![0,1]
    · simpa [box] using kill ![-1,0]
  change Function.Surjective f
  rw [← AddMonoidHom.range_eq_top]
  apply AddSubgroup.eq_top_of_card_eq
  simp only [Nat.card_eq_fintype_card]
  refine le_antisymm (Fintype.card_subtype_le _) ?_
  rw [ZMod.card]
  exact Nat.le_of_dvd Fintype.card_pos dvd

lemma extends_display {P : Tile D} (h : addOrderOf P = D) :
    ∃ s : Step D, display (incl D s) (Pi.single 0 1) = P := by
  obtain ⟨Q,e⟩ := extends_box h 1
  refine ⟨⟨Matrix.of ![P,Q],by rw [det_fin_two]; exact e⟩,?_⟩
  rw [display_def,single_vecMul,one_smul]
  rfl

lemma tile_trans {P Q : Tile D} (h : addOrderOf P = addOrderOf Q) :
    ∃ s : Step D, display (incl D s) P = Q := by
  generalize hn : addOrderOf Q = n at h
  have : NeZero n := ⟨hn ▸ (addOrderOf_pos Q).ne'⟩
  obtain ⟨l,e⟩ : n ∣ D := hn ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr (tile_order Q)
  obtain ⟨P,rfl⟩ := (exists_thick e P).mpr (h ▸ addOrderOf_nsmul_eq_zero P)
  obtain ⟨Q,rfl⟩ := (exists_thick e Q).mpr (hn ▸ addOrderOf_nsmul_eq_zero Q)
  rw [addOrderOf_injective _ (thick_injective e)] at h hn
  obtain ⟨a,ea⟩ := extends_display h
  obtain ⟨b,eb⟩ := extends_display hn
  obtain ⟨g,eg⟩ := red_surjective n (a⁻¹ * b)
  refine ⟨red D g, mark_injective _ ?_⟩
  rw [mark_thick]
  change spot _ (thick _ _) = _
  rw [spot_thick,redLabel_incl_red,eg,map_mul,map_inv]
  change mark _ (display _ P) = _
  rw [display_mul,← ea,display_inv,eb]

variable {A : Type*} [AddCommGroup A]

private def shell (D : ℕ) [NeZero D] (n : ℕ) : Finset (Tile D) :=
  {P | addOrderOf P = n}

private lemma mem_shell {P : Tile D} {n} : P ∈ shell D n ↔ addOrderOf P = n := by simp [shell]

private lemma orbit_zero (P : Tile D) (f : Tile D → A)
    (h : ∑ Q ∈ shell D (addOrderOf P), f Q = 0) :
    ∑ s : Step D, f (display (incl D s) P) = 0 := by
  let g (s : Step D) := display (incl D s) P
  rw [← sum_fiberwise_of_maps_to
    (g := g) (t := shell D (addOrderOf P)) (fun s _ => mem_shell.mpr ((display (incl D s)).addOrderOf_eq P))]
  trans #{s | g s = P} • ∑ Q ∈ shell D (addOrderOf P), f Q
  · rw [smul_sum]
    refine sum_congr rfl fun Q hQ => ?_
    rw [sum_congr rfl (g := fun _ => f Q) (fun s hs => congrArg f (mem_filter.mp hs).2),sum_const]
    congr 1
    obtain ⟨t,rfl⟩ := tile_trans (mem_shell.mp hQ).symm
    symm
    refine card_bij' (fun s _ => s*t) (fun s _ => s*t⁻¹) ?_ ?_ (by simp) (by simp)
    · simp [g, display_mul]
    · simp +contextual [g, display_mul,display_inv]
  rw [h,smul_zero]

private lemma p_order (P : Tile D) {p m : ℕ} (hp : p.Prime) :
    addOrderOf (p • P) = m ↔
      addOrderOf P = m*p ∨ (¬ p ∣ m ∧ addOrderOf P = m) := by
  rw [addOrderOf_nsmul]
  constructor
  · rintro rfl
    by_cases h : p ∣ addOrderOf P
    · left; rw [Nat.gcd_eq_right h,Nat.div_mul_cancel h]
    · rw [Nat.gcd_comm, (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one,Nat.div_one]
      exact .inr ⟨h,rfl⟩
  rintro (e|⟨h,e⟩)
  · rw [e,Nat.gcd_eq_right (dvd_mul_left ..),Nat.mul_div_cancel _ hp.pos]
  · rw [e,Nat.gcd_comm, (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one,Nat.div_one]

/-- Trace cancellation for a punctured distribution. -/
theorem Color.sum_zero {P : Tile D} (h : Color P) (f : Tile D → A)
    (hf : ∀ p : ℕ, p.Prime → p ∣ D → ∀ R Q : Tile D, R ≠ 0 → p • Q = R →
      ∑ S : Tile D with p • S = R, f S = f R) :
    ∑ s : Step D, f (display (incl D s) P) = 0 := by
  apply orbit_zero
  induction e : addOrderOf P using Nat.strong_induction_on generalizing P with
  | h n ih =>
  obtain ⟨p,q,hp,hq,ne,dp,dq⟩ := h
  have d : p ∣ D := dp.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (tile_order P))
  obtain ⟨m,rfl⟩ : ∃ m, n = m*p := dvd_iff_exists_eq_mul_left.mp (e ▸ dp)
  have pos : 0 < m := Nat.pos_of_mul_pos_right (e ▸ addOrderOf_pos P)
  have lt : m < m*p := lt_mul_of_one_lt_right pos hp.one_lt
  have dm : q ∣ m := (hq.dvd_mul.mp (e ▸ dq)).resolve_right (by
    rw [Nat.prime_dvd_prime_iff_eq hq hp]; exact Ne.symm ne)
  have k := (p_order P hp).mpr (.inl e)
  have eq : ∑ R ∈ shell D m, f R = ∑ S with p • S ∈ shell D m, f S := by
    rw [← sum_fiberwise_eq_sum_filter]
    refine sum_congr rfl (fun R hR => ?_)
    have z : R ≠ 0 := by rintro rfl; apply hq.not_dvd_one; rwa [← (mem_shell.mp hR),addOrderOf_zero] at dm
    obtain ⟨s,rfl⟩ := tile_trans (k.trans (mem_shell.mp hR).symm)
    exact (hf p hp d _ _ z (map_nsmul _ _ _).symm).symm
  by_cases b : p ∣ m
  · rw [show univ.filter (fun S => p • S ∈ shell D m) = shell D (m*p) by
          ext; rw [mem_filter,mem_shell,p_order _ hp]; simp [mem_shell,b]] at eq
    rw [← eq]
    exact ih m lt ⟨p,q,hp,hq,ne,k.symm ▸ b,k.symm ▸ dm⟩ k
  · have dis : Disjoint (shell D (m*p)) (shell D m) := disjoint_left.mpr (fun _ l r =>
        lt.ne ((mem_shell.mp r).symm.trans (mem_shell.mp l)))
    rw [show univ.filter (fun S => p • S ∈ shell D m) = shell D (m*p) ∪ shell D m by
          ext; rw [mem_filter,mem_shell,p_order _ hp]; simp [mem_shell,b],sum_union dis] at eq
    exact right_eq_add.mp eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
