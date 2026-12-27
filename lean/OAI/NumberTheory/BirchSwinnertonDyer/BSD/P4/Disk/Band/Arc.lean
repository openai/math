module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut.Delta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction

/-!
# Boundary evaluations for a band

We evaluate the two faces on the horizon, both literally
to obtain maps on Mer, and after twisting with Frobenius
to obtain two "arcs" on crystalline periods.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open Common.Hodge BSD.P3 AInf Function Filter

variable {p : Nat.Primes} {R S : Type} [CommRing R] [CommRing S]

namespace Band

variable (u : Band p R) (n : ℕ) (o : Dir)

abbrev HoopN := u.C (u.stage n)
abbrev rimN := u.Rm (u.stage n)
abbrev hoop := Hoop.of p (u.rad (u.stage n))
abbrev base := (u.hoop n).comp (u.face o)
abbrev rimOf := Rim.of p (u.rad (u.stage n))
abbrev inc := Rim.inc p (u.rad (u.stage n))

lemma assoc_X : Associated (p : u.HoopN n) (u.hoop n u.X ^ u.a n) := by
  rw [← map_pow, ← rad_stage]
  exact Hoop.assoc ..

lemma dvd_of_le {m : ℕ} (le : m ≤ u.a n) : u.hoop n u.X ^ m ∣ (p : u.HoopN n) :=
  (pow_dvd_pow _ le).trans (u.assoc_X n).symm.dvd

lemma dvd_sub {m : ℕ} (lt : m < u.a n) (b : u.HoopN n) :
    u.hoop n u.X ^ m - (p:_)*b ∣ u.hoop n u.X ^ m := by
  have jac := jac_of_pow p _ (u.assoc_X n).dvd
  obtain ⟨c, e⟩ := u.dvd_of_le n lt
  rw [e, pow_succ, mul_assoc, mul_assoc, ← mul_one_sub]
  refine IsUnit.mul_right_dvd ?_ |>.mpr dvd_rfl
  rw [sub_eq_add_neg, add_comm, ← mul_neg]
  exact Ideal.mem_jacobson_bot.mp jac _

lemma dvd_mod {i : ℕ} (hi : u.d ≤ i) (lt : (p:ℕ)^i < u.a n)
    {s : AInf p} (h : red s ∣ red (xi p i)) :
    u.base n o s ∣ u.hoop n u.X ^ ((p:ℕ)^i) := by
  obtain ⟨b, h⟩ := lift_dvd_red h
  have h := map_dvd (u.base n o) h
  have d := ((u.link_face o hi).symm.trans ((associated_xi p i).map u.x)).map (u.hoop n)
  rw [map_sub, zpow_natCast, ← Nat.cast_pow, zPow_nat, map_pow, map_natCast,
    map_sub, map_pow, map_natCast] at d
  obtain ⟨c, e⟩ := d.dvd
  rw [map_sub, map_mul, map_natCast] at h
  refine (dvd_mul_of_dvd_left h c).trans ?_
  rw [sub_mul, base, RingHom.comp_apply, ← e, mul_assoc, sub_sub, ← mul_one_add]
  exact u.dvd_sub n lt _

lemma boundary : (p:ℕ)^(u.k n+1) < u.a n := by
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (u.t_pos n)

lemma dvd_d : u.base n o (AInf.d p (u.m n)) ∣ (p:u.HoopN n)^2 := by
  have le : u.d ≤ ↑(u.k n+1) := (u.le_k n).trans (by omega)
  have lt := u.boundary n
  rw [show (u.m n : ℤ) = ↑(u.k n+1) + 1 by unfold m; omega, ← d_mul_xi, map_mul, pow_two]
  exact mul_dvd_mul
    ((u.dvd_mod n o le lt (red_d_dvd_xi ..)).trans (u.dvd_of_le n lt.le))
    ((u.dvd_mod n o le lt dvd_rfl).trans (u.dvd_of_le n lt.le))

lemma assoc_xi : Associated (p : u.HoopN n) (u.base n o (xi p (u.m n))) :=
  associated_p (u.base n o) (u.dvd_stage n o (u.hoop n) (Hoop.assoc ..).dvd)
    (u.stage n).upper

lemma dvd_d_succ : u.base n o (AInf.d p (u.m n+1)) ∣ (p:u.HoopN n)^3 := by
  rw [← d_mul_xi, map_mul, pow_succ]
  exact mul_dvd_mul (u.dvd_d n o) (u.assoc_xi n o).symm.dvd

/-! ## Mer -/

/-- Unary disk pullback extended meromorphically to the circle. -/
def pullMer : (u.stage n).M →+* u.rimN n :=
  Loc.lift _ ((Rim.disc p _).comp ((u.access n).pull o)) (by
    rw [RingHom.comp_apply, Access.pull_of, Rim.disc_of]
    exact isUnit_of_dvd_unit (map_dvd (u.inc n) (u.dvd_d n o)) (by
      rw [map_pow, map_natCast]
      exact (Rim.p_unit ..).pow _))

lemma pullMer_inc (x) :
    u.pullMer n o ((u.stage n).inc x) = Rim.disc p _ ((u.access n).pull o x) :=
  Loc.lift_of ..

lemma pullMer_mer (a) :
    u.pullMer n o ((u.stage n).mer (Mer.of p a)) = u.rimOf n (u.face o a) := by
  rw [Cut.mer_of, pullMer_inc, Access.pull_of, Rim.disc_of]

lemma horizon_d (i : ℤ) : IsUnit (u.horizon.of (u.face o (AInf.d p i))) := by
  obtain ⟨j, ij, dj⟩ : ∃ j : ℕ, i ≤ j ∧ u.d ≤ j :=
    ⟨(max i u.d).toNat, by omega, by omega⟩
  have d := (map_dvd red (d_dvd_d p ij)).trans (red_d_dvd_xi ..)
  refine u.horizon.unit_of_local (fun n => ?_) ((p:ℕ)^j)
    ((u.cofinal_a.eventually (eventually_gt_atTop ((p:ℕ)^j))).mono fun n h => ?_)
  · rw [Horizon.proj_of]
    change IsUnit (u.rimOf n _)
    rw [← pullMer_mer]
    exact ((Mer.isUnit_d p i).map _).map _
  · obtain ⟨b, e⟩ := u.dvd_mod n o dj h d
    refine ⟨_, ⟨b, rfl⟩, ?_⟩
    rw [Horizon.proj_of]
    have e' := congrArg (u.inc n) e
    rw [map_pow, map_mul] at e'
    exact e'

/-- Unary meromorphic elements as bounded sequences. -/
def mer : Mer p →+* u.horizon.B :=
  Mer.lift (u.horizon.of.comp (u.face o)) (u.horizon_d o)

lemma mer_of (a) : u.mer o (Mer.of p a) = u.horizon.of (u.face o a) := Mer.lift_of ..

lemma proj_mer :
    (u.horizon.proj n).comp (u.mer o) =
      (u.pullMer n o).comp (u.stage n).mer :=
  Mer.ringHom_ext fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, mer_of, Horizon.proj_of, pullMer_mer]

/-! ## Crystalline evaluations -/

def segment : ACris p →+* u.HoopN n :=
  (Hoop.ball p _).comp ((u.ball n o).comp (u.stage n).deltaInt)

lemma segment_ainf (a : AInf p) :
    u.segment n o (algebraMap _ _ a) = u.base n o ((phi ^ (u.m n:ℤ)) a) := by
  rw [segment, RingHom.comp_apply, RingHom.comp_apply, Cut.deltaInt_ainf, ball_of]; rfl

lemma segment_cut (a : ACris p) :
    u.inc n (u.segment n o a) = u.pullMer n o ((u.stage n).delta (algebraMap _ _ a)) := by
  rw [Cut.delta_acris, pullMer_inc, pull_stage, Disc.inc, InvertP.map_algebraMap]
  exact (Rim.disc_inc ..).symm

lemma segment_t :
    u.segment n o (ACris.t p) ∣ (p:u.HoopN n)^3 := by
  refine (map_dvd _ (ACris.t_associated_d p).dvd).trans ?_
  rw [segment_ainf, phi_zpow_d, add_comm]
  exact u.dvd_d_succ n o

/-- Arcs: the two projections, twisted by growing Frobenius powers. -/
def arc : ACris p →+* u.horizon.B :=
  u.horizon.pack.comp (RingHom.pi fun n => u.segment n o)

lemma proj_arc (a) :
    u.horizon.proj n (u.arc o a) = u.inc n (u.segment n o a) :=
  u.horizon.proj_pack n _

lemma proj_arc_z :
    u.horizon.proj n (u.arc o (algebraMap _ _ (z p))) =
      u.rimOf n (u.face o (z p)) ^ u.q n := by
  rw [proj_arc, segment_ainf, ← zPow_one, phi_zpow_zPow, one_mul,
    zpow_natCast, ← Nat.cast_pow, zPow_nat, map_pow, map_pow, zPow_one]
  rfl

lemma unit_arc_z :
    IsUnit (u.horizon.inc (u.arc .toX (algebraMap _ _ (z p)))) :=
  u.horizon.unit_inc_pack _ p fun n => by
    change u.segment n .toX _ ∣ _
    rw [segment_ainf, ← zPow_one, phi_zpow_zPow, one_mul,
      zpow_natCast, ← Nat.cast_pow, zPow_nat, map_pow,
      show u.m n = u.k n + 1 + 1 by rfl, pow_succ, pow_mul]
    exact pow_dvd_pow_of_dvd (u.dvd_of_le n (u.boundary n).le) _

def cris : BCris p →+* u.horizon.RatB :=
  BCris.lift (u.horizon.inc.comp (u.arc o)) (u.horizon.unit_inc_pack _ _ fun _ => segment_t _ _ _)

lemma cris_acris (a : ACris p) :
    u.cris o (algebraMap _ _ a) = u.horizon.inc (u.arc o a) := BCris.lift_acris ..

lemma proj_cris :
    (u.horizon.projR n).comp (u.cris o) =
      (u.pullMer n o).comp (u.stage n).delta :=
  BCris.hom_ext _ _ (fun _ => by
    rw [RingHom.comp_apply, RingHom.comp_apply, cris_acris, Horizon.projR_inc, proj_arc, segment_cut])

/-! ## Spectral detection of labels -/

/-- A branch estimate: mod p, after multiplying by some fixed
element off 𝔮, high p-power transforms approximate to the
corresponding power of X. -/
def Near (J : Ideal R) (g : Gp p) : Prop :=
  ∀ a, ∃ s ∉ J, ∀ᶠ n : ℕ in atTop,
    (u.y a - u.x (g • a))^((p:ℕ)^n) * s ∈ Ideal.span {(p:R), u.X ^ ((p:ℕ)^n)}

/-- The estimate holds with an appropriate choice of label. -/
def Covered (L : Set (Gp p)) : Prop :=
  ∀ (J : Ideal R), J.IsPrime → (p:R) ∈ J → u.X ∉ J → ∃ g ∈ L, u.Near J g

lemma ainf_agree [IsAdicComplete (pIdeal p S) S] (f g : AInf p →+* S) (h : ∀ a, (p : S) ∣ f a - g a) :
    f = g :=
  RingHom.ext fun a => adic_eq (p : S) (ainf_dvd _ _ h a)

private lemma segment_mod {a b : AInf p} {s : R}
    (h : (u.y a - u.x b) ^ u.q n * s ∈ Ideal.span {(p:R), u.X ^ u.q n}) :
    (p : u.HoopN n) ∣
      (u.segment n .toY (algebraMap _ _ a) - u.segment n .toX (algebraMap _ _ b)) *
        u.hoop n s := by
  let I := Ideal.span {(p:u.HoopN n)}
  let f := Ideal.Quotient.mk I
  have kill (x) : f x = 0 ↔ (p:u.HoopN n) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have zero : (p : _ ⧸ I) = 0 := by rw [← map_natCast f, kill]
  have φ (o : Dir) (c : AInf p) :
      f (u.segment n o (algebraMap _ _ c)) = f (u.base n o c) ^ u.q n := by
    rw [segment_ainf, ← map_pow, ← map_pow, ← sub_eq_zero,
      ← map_sub, ← map_sub, kill, ← map_natCast (u.base n o)]
    exact map_dvd _ (phi_mod _ _)
  rw [← kill, map_mul, map_sub, φ, φ]
  have sub (x y : _ ⧸ I) : x ^ u.q n - y ^ u.q n = (x-y) ^ u.q n := by
    obtain ⟨z, hz⟩ := exists_add_pow_prime_pow_eq p.2 (x-y) y (u.m n)
    rw [zero, zero_mul, zero_mul, zero_mul, add_zero, sub_add_cancel] at hz
    exact sub_eq_iff_eq_add.mpr hz
  obtain ⟨r,t,e⟩ := Ideal.mem_span_pair.mp h
  rw [sub, ← map_sub]
  change (f (u.hoop n (u.y a) - u.hoop n (u.x b)))^_ * _ = 0
  rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← e, kill,
    map_add, map_mul, map_mul, map_pow, map_natCast]
  exact dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_right
    ((u.assoc_X n).dvd.trans (pow_dvd_pow _ (u.a_lt n).le)) _)

section

variable [IsLocalRing S] (f : u.horizon.B →+* S)

abbrev shadow : Ideal R := Ideal.comap (f.comp u.horizon.of) (IsLocalRing.maximalIdeal S)

variable {u} {f : u.horizon.B →+* S} {L : Set (Gp p)} {g : Gp p}

lemma Covered.exists_label [IsAdicComplete (pIdeal p S) S] (h : u.Covered L)
    (f : u.horizon.B →+* S) :
    ∃ g ∈ L, u.Near (u.shadow f) g := by
  refine h _ inferInstance ?_ ?_
  · rw [shadow, Ideal.mem_comap, map_natCast, ← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsAdicComplete.le_jacobson_bot (pIdeal p S) (Ideal.mem_span_singleton.mpr dvd_rfl)
  · exact (IsLocalRing.notMem_maximalIdeal.mpr (u.horizon.unit_w.map f))

lemma Near.arc_mod (hg : u.Near (u.shadow f) g) (a : AInf p) :
    (p : S) ∣ f (u.arc .toY (algebraMap _ _ a)) -
      f (u.arc .toX (algebraMap _ _ (g • a))) := by
  obtain ⟨s, hs, h⟩ := hg a
  have v : IsUnit (f (u.horizon.of s)) := IsLocalRing.notMem_maximalIdeal.mp hs
  rw [← v.dvd_mul_right, ← map_sub, ← map_mul, ← map_natCast f]
  refine map_dvd f (u.horizon.dvd_p_of_local _ ((u.cofinal_m.eventually h).mono fun n hn => ?_))
  rw [map_mul, map_sub, proj_arc, proj_arc, Horizon.proj_of]
  obtain ⟨b, e⟩ := u.segment_mod n hn
  have e := congrArg (u.inc n) e
  rw [map_mul, map_sub, map_mul, map_natCast] at e
  exact ⟨_, ⟨b, rfl⟩, e⟩

lemma Near.arc_eq [IsAdicComplete (pIdeal p S) S]
    (hg : u.Near (u.shadow f) g) (hs : IsRegular (p : S)) (a : ACris p) :
    f (u.arc .toY a) = f (u.arc .toX (g • a)) := by
  let F := f.comp (u.arc .toY)
  let G := (f.comp (u.arc .toX)).comp (MulSemiringAction.toRingHom _ _ g)
  refine RingHom.congr_fun (ACris.hom_ext hs F G (RingHom.congr_fun
    (ainf_agree (F.comp (algebraMap _ _)) (G.comp (algebraMap _ _)) ?_))) a
  intro b
  change _ ∣ _ - f (u.arc .toX (g • _))
  rw [← algebraMap.smul']
  exact hg.arc_mod b

end

end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
