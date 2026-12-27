module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Horizon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Dir

/-!
# Two-point disks

We develop disk transport at the level of a "band" (A-inf → R ← A-inf plus geometry).
This lets us use the same comparison for the edges, and to carry out
the crystalline-lattice construction with the prismatic pair.

Here we prepare:

* restriction;
* simultaneous legs;
* band disk geometry;
* the family of circles we will use to approach the boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open Common.Hodge BSD.P3 AInf Function Filter

variable {p : Nat.Primes} {R S : Type} [CommRing R] [CommRing S]

/-! ## Frequency and disk restriction -/

variable {c d : Cut p}

lemma Cut.mono (h : d.a ≤ c.a) : d.j ≤ c.j :=
  le_of_not_gt fun he => not_lt_of_ge ((d.le he).trans h) c.upper

abbrev Cut.res (h : d.a ≤ c.a) : c.D →+* d.D :=
  Disc.res p _ _ (zPow_dvd p h)

lemma Cut.res_of (h : d.a ≤ c.a) (a) : Cut.res h (c.of a) = d.of a :=
  Disc.res_of ..

lemma Cut.res_eq {e : Cut p} (h : d.a ≤ c.a) (k : e.a ≤ d.a) :
    (Cut.res k).comp (Cut.res h) = Cut.res (k.trans h) := by
  refine c.visible_z.ext_sep (fun a => ?_) ?_
  · rw [RingHom.comp_apply, res_of, res_of, res_of]
  rw [RingHom.comp_apply, res_of, res_of]
  exact e.sep_z

lemma zPow_nat (p : Nat.Primes) (n : ℕ) :
    zPow p n = z p ^ n := by
  rw [← one_mul (n:ℚ≥0), zPow_mul_natCast, zPow_one]

lemma zPow_of_unit (f : AInf p →+* R) {a : ℚ≥0} (ha : 0 < a)
    (h : IsUnit (f (zPow p a))) (b : ℚ≥0) :
    IsUnit (f (zPow p b)) := by
  obtain ⟨n, dn⟩ := zPow_dvd_pow p b ha
  exact isUnit_of_dvd_unit (map_dvd f dn) (by rw [map_pow]; exact h.pow _)

/-- A complete two-point base with associate legs from some threshold on. -/
structure Band (p : Nat.Primes) (R : Type) [CommRing R] where
  x : AInf p →+* R
  y : AInf p →+* R
  d : ℤ
  link (i : ℤ) (hi : d ≤ i) : Associated (x (xi p i)) (y (xi p i))
  pair : Pair (p : R) (x (z p))
  completeP : IsAdicComplete (pIdeal p R) R
  completeX : IsAdicComplete (Ideal.span {x (z p)}) R

namespace Band
variable (u : Band p R)

abbrev X := u.x (z p)
def face (o : Dir) : AInf p →+* R := o.dest u.x u.y

lemma link_face (o : Dir) {i : ℤ} (hi : u.d ≤ i) :
    Associated (u.x (xi p i)) (u.face o (xi p i)) := by
  cases o
  · exact .refl _
  · exact u.link i hi

lemma sep_X : Sep u.X :=
  letI := u.completeX
  (isHausdorff_span_iff _).mp inferInstance

lemma face_padic (o : Dir) (a : ℤ_[p]) :
    u.face o (algebraMap _ _ a) = u.x (algebraMap _ _ a) :=
  letI := u.completeP
  letI := (u.x.comp (algebraMap ℤ_[p] _)).toAlgebra
  commutes_padic (u.face o) a

/-! ## Simultaneous legs -/

/-- Evaluate both vertices at the same leg. -/
structure Twin (i : ℤ) (f : R →+* S) (x y : BDRPlus p →+* S) : Prop where
  leg (o : Dir) (a : AInf p) : (o.dest x y) (legPlus p i a) = f (u.face o a)
  nil (o : Dir) : IsNilpotent (f (u.face o (xi p i)))

lemma twin (i : ℤ) (f : R →+* S)
    (hp : IsUnit (p : S))
    (hn : ∀ o, IsNilpotent (f (u.face o (xi p i)))) :
    u.Twin i f
      (jetEval i (f.comp u.x) hp (hn .toX))
      (jetEval i (f.comp u.y) hp (hn .toY)) where
  leg o a := by cases o <;> exact jetEval_legPlus ..
  nil := hn

namespace Twin

variable {u} {i : ℤ} {f : R →+* S} {x y : BDRPlus p →+* S}
    (h : u.Twin i f x y)
include h

lemma nil_t (o : Dir) : IsNilpotent ((o.dest x y) (BDRPlus.t p)) := by
  have d := map_dvd (o.dest x y) (legPlus_xi_assoc p i).dvd
  rw [h.leg] at d
  exact (nilradical S).mem_of_dvd d (h.nil o)

lemma unit (a : ℚ≥0) : IsUnit (f (u.x (zPow p a))) := by
  change IsUnit (f (u.face .toX _))
  rw [← h.leg]
  exact (zPow_of_unit _ zero_lt_one (by rw [zPow_one]; exact legPlus_z_unit ..) a).map x

lemma rat (a : ℚ_[p]) : y (algebraMap _ _ a) = x (algebraMap _ _ a) := by
  refine RingHom.congr_fun (qp_ext p (y.comp _) (x.comp _) ?_) a
  intro b
  rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  rw [← legPlus_algebraMap p i, ← Dir.dest_toY x y, h.leg, face_padic]
  exact (h.leg .toX _).symm

end Twin

/-! ## Disk -/

abbrev rad (c : Cut p) := u.x c.rad
abbrev D (c : Cut p) := Disc p (u.rad c)
abbrev H (c : Cut p) := Hole p (u.rad c)
abbrev C (c : Cut p) := Hoop p (u.rad c)
abbrev Rm (c : Cut p) := Rim p (u.rad c)

abbrev of (c : Cut p) := Disc.of p (u.rad c)
abbrev punct (c : Cut p) := Hole.disc p (u.rad c)
abbrev hole (c : Cut p) := Hole.of p (u.rad c)
abbrev rim (c : Cut p) := Hole.rim p (u.rad c)

variable (c)

lemma pair_rad : Pair (p : R) (u.rad c) := by
  obtain ⟨n,dn⟩ := zPow_dvd_pow p c.a zero_lt_one
  rw [zPow_one] at dn
  exact Disc.pair_smaller p _ _ (map_dvd u.x dn) (by rw [map_pow]; exact u.pair.pow_right _)

lemma visible_X : Visible p u.X (u.of c) := by
  have := u.completeP
  simpa only [zPow_one] using c.visible_zPow_x u.x (u.pair_rad c) 1

lemma sep_X_of : Sep (u.of c u.X) := by
  simpa only [zPow_one] using c.sep_zPow_x u.x (u.pair_rad c) 1 zero_lt_one

lemma inj : Injective (u.of c) :=
  (u.visible_X c).injective u.sep_X

lemma punct_inj : Injective (u.punct c) :=
  Hole.disc_inj _ _ (u.pair_rad c)

lemma unit_hole (a : ℚ≥0) : IsUnit (u.hole c (u.x (zPow p a))) :=
  zPow_of_unit ((u.hole c).comp _) c.pos (Hole.unit ..) a

lemma visible_xi {i} (hi : i < c.j) :
    Visible p (u.x (xi p i)) (u.of c) :=
  letI := u.completeP
  c.visible_xi_x u.x (u.pair_rad c) hi

lemma sep_xi {i} (hi : i < c.j) :
    Sep (u.of c (u.x (xi p i))) :=
  letI := u.completeP
  c.sep_xi_x u.x (u.pair_rad c) hi

variable {c}

lemma dvd_rad (h : d.a ≤ c.a) : u.rad d ∣ u.rad c :=
  map_dvd u.x (zPow_dvd p h)

abbrev res (h : d.a ≤ c.a) : u.D c →+* u.D d :=
  Disc.res p _ _ (u.dvd_rad h)

lemma res_of (h : d.a ≤ c.a) (a) :
    u.res h (u.of c a) = u.of d a := Disc.res_of ..

def resH (h : d.a ≤ c.a) : u.H c →+* u.H d :=
  Loc.lift _ ((u.punct d).comp (u.res h)) (by
    rw [RingHom.comp_apply, res_of]; exact u.unit_hole d c.a)

lemma resH_punct (h : d.a ≤ c.a) (a) :
    u.resH h (u.punct c a) = u.punct d (u.res h a) :=
  Loc.lift_of ..

lemma resH_hole (h : d.a ≤ c.a) (a) :
    u.resH h (u.hole c a) = u.hole d a :=
  (u.resH_punct h _).trans (by rw [res_of]; rfl)

lemma visible_res (h : d.a ≤ c.a) :
    Visible p (u.of c (u.rad c)) (u.res h) := by
  have := u.completeP
  apply (Disc.visible p _ (u.pair_rad c)).of_comp
  rw [RingHom.ext (f := (u.res h).comp _) (u.res_of h)]
  exact d.visible_zPow_x u.x (u.pair_rad d) c.a

/-- A pole bound can be checked on a smaller disk. -/
lemma member_punct (h : d.a ≤ c.a) (a : u.H c)
    (ha : u.resH h a ∈ (u.punct d).range) :
    a ∈ (u.punct c).range := by
  obtain ⟨n, b, hb⟩ := Loc.clear _ a
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := ((u.visible_res h).pow n).thick.reflects b
    ⟨s, u.punct_inj d (by
      rw [← resH_punct, ← hb, map_mul, map_pow, resH_punct, map_mul, hs, map_pow, map_pow])⟩
  refine ⟨t, ((Hole.unit p (u.rad c)).pow n).mul_left_cancel ?_⟩
  exact Eq.trans (by rw [ht, map_mul, map_pow]; rfl) hb.symm

/-! ## Pulls -/

/-- Cuts on which we'll do analysis. `sep` ensures compatibility on restriction. -/
structure Access (u : Band p R) (c : Cut p) : Prop where
  extends_y : ∃ f : c.D →+* u.D c, ∀ a, f (c.of a) = u.of c (u.y a)
  sep : Sep (u.of c (u.y (z p))) ∨ u.d < c.j

variable {u}

lemma Access.exists_pull (a : u.Access c) (o : Dir) :
    ∃ f : c.D →+* u.D c, ∀ b, f (c.of b) = u.of c (u.face o b) := by
  cases o
  · exact ⟨Disc.map p _ _ u.x dvd_rfl, fun _ => Disc.map_of ..⟩
  · exact a.extends_y

namespace Access
variable (a : u.Access c) (o : Dir)

/-- Pullback from unary disk. -/
@[no_expose] def pull : c.D →+* u.D c := (a.exists_pull o).choose

lemma pull_of (b) : a.pull o (c.of b) = u.of c (u.face o b) :=
  (a.exists_pull o).choose_spec b

lemma unique_aux (b : u.Access d) (le : d.j ≤ c.j)
    {f g : c.D →+* u.D d}
    (hf : ∀ s, f (c.of s) = u.of d (u.face o s))
    (hg : ∀ s, g (c.of s) = u.of d (u.face o s)) :
    f = g := by
  have e s := (hf s).trans (hg s).symm
  rcases b.sep with hy | hd
  · apply c.visible_z.ext_sep e
    rw [hf]
    cases o
    · exact u.sep_X_of d
    · exact hy
  apply (c.visible_xi (hd.trans_le le)).ext_sep e
  rw [hf]
  exact (u.sep_xi d hd).dvd (map_dvd _ (u.link_face o le_rfl).dvd)

lemma eq_pull (f : c.D →+* u.D c)
    (hf : ∀ s, f (c.of s) = u.of c (u.face o s)) :
    f = a.pull o :=
  unique_aux o a le_rfl hf (a.pull_of o)

lemma res_pull (b : u.Access d) (h : d.a ≤ c.a) :
    (u.res h).comp (a.pull o) = (b.pull o).comp (Cut.res h) :=
  unique_aux o b (Cut.mono h)
    (fun _ => by rw [RingHom.comp_apply, pull_of, res_of])
    (fun _ => by rw [RingHom.comp_apply, Cut.res_of, pull_of])

lemma leg_pull {i} (hi : i < c.j) (f : u.D c →+* S) {x y : BDRPlus p →+* S}
    (t : u.Twin i (f.comp (u.of c)) x y) :
    f.comp (a.pull o) = (o.dest x y).comp (c.leg hi) := by
  refine RingHom.ext fun _ => (c.eval_leg hi _ _ (fun _ => ?_) ?_ _).symm
  · rw [t.leg, RingHom.comp_apply, RingHom.comp_apply, pull_of]
  · rw [RingHom.comp_apply, pull_of]
    exact t.nil o

end Access

/-! ## Stages for the horizon -/

variable (u) (n : ℕ)

def k := u.d.toNat + n
def m := u.k n + 2
def t := (p : ℕ)^(u.k n)
def q := (p : ℕ)^(u.m n)
def a := (p + 1)*u.t n

lemma le_k : u.d ≤ u.k n := by unfold k; omega
lemma t_pos : 0 < u.t n := pow_pos p.2.pos _
lemma t_lt : u.t n < u.a n :=
  (one_mul _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ p.2.pos) (u.t_pos n))
lemma a_pos : 0 < u.a n := (u.t_pos n).trans (u.t_lt n)

lemma q_eq : u.q n = p^2 * u.t n := (pow_add ..).trans (mul_comm ..)
lemma a_lt : u.a n < u.q n := by
  rw [q_eq, pow_two]
  apply Nat.mul_lt_mul_of_pos_right _ (u.t_pos n)
  have hp := p.2.two_le
  exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ hp)

lemma cofinal_k : Tendsto u.k atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id

lemma cofinal_m : Tendsto u.m atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right ..) u.cofinal_k
lemma cofinal_t : Tendsto u.t atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt m p.2.one_lt
  exact (u.cofinal_k.eventually (eventually_ge_atTop i)).mono fun _ h =>
    hi.le.trans (Nat.pow_le_pow_right p.2.pos h)
lemma cofinal_a : Tendsto u.a atTop atTop :=
  tendsto_atTop_mono (fun _ => (u.t_lt _).le) u.cofinal_t

def stage : Cut p where
  a := u.a n
  j := u.m n
  lower := by
    rw [show (↑(u.m n) : ℤ) - 1 = ↑(u.k n + 1) by unfold m; omega, zpow_natCast, pow_succ']
    exact_mod_cast Nat.mul_le_mul_right (u.t n) (Nat.le_succ _)
  upper := by rw [zpow_natCast]; exact_mod_cast u.a_lt n

lemma stage_mono {i j : ℕ} (le : i ≤ j) :
    (u.stage i).a ≤ (u.stage j).a :=
  Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p.2.pos (Nat.add_le_add_left le _)))

lemma stage_j : (u.stage n).j = u.m n := rfl

lemma d_lt : u.d < (u.stage n).j := (u.le_k n).trans_lt (by rw [stage_j]; unfold m; omega)

lemma cofinal (c : Cut p) : ∃ n, c.a ≤ (u.stage n).a := by
  obtain ⟨i, hi⟩ := exists_nat_gt c.a
  exact ((u.cofinal_a.eventually (eventually_ge_atTop i)).mono fun _ h => hi.le.trans (Nat.cast_le.mpr h)).exists

lemma rad_stage : u.rad (u.stage n) = u.X ^ u.a n := by
  change u.x (zPow _ (↑(u.a n))) = _
  rw [zPow_nat, map_pow]

abbrev horizon : Horizon p R where
  w := u.X
  z n := u.rad (u.stage n)
  approach := {
    pair := fun n => u.pair_rad (u.stage n)
    lower := fun n => ⟨_, (u.rad_stage n).dvd⟩
    upper := fun i => (u.cofinal_a.eventually (eventually_ge_atTop i)).mono fun n h =>
      (pow_dvd_pow _ h).trans (u.rad_stage n).symm.dvd
  }
  dvd n := by rw [u.rad_stage]; exact dvd_pow_self _ (u.a_pos n).ne'
  mono _ _ le := u.dvd_rad (u.stage_mono le)
  complete_p := u.completeP
  complete_w := u.completeX

variable (o : Dir)

/-- Comparison of the radials modulo p. -/
lemma radial_mod (i : ℕ) (hi : u.d ≤ i) :
    Associated (u.X ^ ((p:ℕ)^i) - p)
      ((u.face o (z p))^((p:ℕ)^i) - p) := by
  have a (f : AInf p →+* R) :
      Associated (f (xi p i)) (f (z p) ^ ((p:ℕ)^i) - p) := by
    have := (associated_xi p i).map f
    rw [zpow_natCast, ← Nat.cast_pow, zPow_nat, map_sub, map_pow, map_natCast] at this
    exact this
  exact (a u.x).symm.trans ((u.link_face o hi).trans (a _))

lemma radial_zero (i : ℕ) (hi : u.d ≤ i) (f : R →+* S) (hp : (p : S) = 0) :
    Associated (f u.X ^ ((p:ℕ)^i)) (f (u.face o (z p)) ^ ((p:ℕ)^i)) := by
  simpa only [map_sub, map_natCast, map_pow, hp, sub_zero] using (u.radial_mod o i hi).map f

lemma dvd_stage (f : R →+* S) (h : (p:S) ∣ f (u.rad (u.stage n))) :
    (p:S) ∣ f (u.face o (u.stage n).rad) := by
  let g := Ideal.Quotient.mk (Ideal.span {(p:S)})
  have dz (s : S) : (p:S) ∣ s ↔ g s = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have a := (u.radial_zero o (u.k n) (u.le_k n) (g.comp f)
    (by rw [← map_natCast g, ← dz])).pow_pow (n := p+1)
  rw [← pow_mul, ← pow_mul, mul_comm _ ((p:ℕ)+1)] at a
  rw [rad_stage, dz, map_pow, map_pow] at h
  change (p:S) ∣ f (u.face o (zPow _ (↑(u.a n))))
  rw [dz, zPow_nat, map_pow, map_pow, map_pow]
  exact a.eq_zero_iff.mp h

def ball : Ball p (u.stage n).rad →+* Ball p (u.rad (u.stage n)) :=
  Ball.lift _ _ ((Ball.of _ _).comp (u.face o))
    (u.dvd_stage n o (Ball.of _ _) (Ball.dvd_of ..))

lemma ball_of (b) :
    u.ball n o (Ball.of _ _ b) = Ball.of _ _ (u.face o b) := Ball.lift_of ..

lemma rationalBall_of (b) :
    InvertP.map p (u.ball n o) ((u.stage n).of b) =
      u.of _ (u.face o b) := by
  rw [← Disc.inc_of]
  rw [Disc.inc, InvertP.map_algebraMap, ball_of]
  rfl

lemma access : u.Access (u.stage n) :=
  ⟨⟨_, u.rationalBall_of n .toY⟩, .inr (u.d_lt n)⟩

lemma pull_stage : (u.access n).pull o = InvertP.map p (u.ball n o) :=
  ((u.access n).eq_pull o _ (u.rationalBall_of n o)).symm

/-! ## A congruence -/

lemma phi_mod (a : AInf p) (n : ℕ) :
    (p : AInf p) ∣ (phi ^ (n:ℤ)) a - a^((p:ℕ)^n) := by
  rw [← red_eq_zero, map_sub, map_pow, red_phi_zpow, sub_eq_zero, zpow_natCast]
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ n ih =>
    rw [pow_succ', RingAut.mul_apply, TiltInt.phi_apply, ih, pow_succ, pow_mul]

/-- Bootstrap a mod p congruence on A_inf. -/
lemma ainf_dvd (f g : AInf p →+* S) (h : ∀ a, (p : S) ∣ f a - g a)
    (a) (n : ℕ) : (p:S)^n ∣ f a - g a := by
  induction n generalizing a with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨a, rfl⟩ := (phi ^ (↑(1:ℕ):ℤ)).surjective a
    obtain ⟨b, e⟩ := phi_mod a 1
    rw [pow_one] at e
    rw [sub_eq_iff_eq_add.mp e, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, map_pow, map_pow,
      add_sub_add_comm, ← mul_sub]
    refine dvd_add ?_ ?_
    · rw [pow_succ']
      exact mul_dvd_mul_left _ (ih b)
    · have : (p : S)^(n+1) ∣ (f a - g a)^2 := by
        rw [pow_succ, pow_two]
        exact mul_dvd_mul (ih a) (h a)
      have hm : (p : S)^(n+1) ∣ (p : S) * (f a - g a) := by
        rw [pow_succ']
        exact mul_dvd_mul_left _ (ih _)
      simpa using p.2.dvd_add_pow_sub_pow_of_dvd _ (g a)
        (this.trans (pow_dvd_pow _ p.2.two_le)) hm


end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
