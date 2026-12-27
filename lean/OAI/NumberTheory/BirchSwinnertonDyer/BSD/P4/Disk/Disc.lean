module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Ball
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Thick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.InvertP

/-!
# Rational disk algebra

`Disc p z` is `Ball p z` with p inverted. Here R is a p-complete
ring and z an element of R forming a regular pair with p.

Passage to the disk preserves truncations along z and more generally
along z - p a, and these truncations detect elements of the disk.
This extends to other centers, see `Disc.separated`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.Common.Hodge BSD.P3 Function

/-! ## Truncations -/

variable {p : Nat.Primes} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {s t : R} {f : R →+* S}

/-- Preserves rational truncations along s. -/
structure Visible (p : Nat.Primes) (s : R) (f : R →+* S) : Prop where
  thick : Thick p s f
  reg : IsRegular (f s)
  reg_src : IsRegular s

/-- Adic separation. -/
def Sep (s : R) := ∀ b : R, (∀ n : ℕ, s^n ∣ b) → b = 0

lemma Sep.haus (h : Sep s) : IsHausdorff (Ideal.span {s}) R :=
  (isHausdorff_span_iff _).mpr h

lemma Sep.mono (h : Sep s) {n : ℕ} (d : s ∣ t^n) : Sep t :=
  fun b hb => h b fun k => (pow_dvd_pow_of_dvd d k).trans (by rw [← pow_mul]; exact hb _)

lemma Sep.dvd (h : Sep s) (d : s ∣ t) : Sep t :=
  h.mono (show s ∣ t^1 by rwa [pow_one])

lemma Sep.pull (f : R →+* S) (inj : Injective f) (h : Sep (f s)) : Sep s := by
  intro b hb; apply inj
  rw [map_zero]; exact h _ fun n => by rw [← map_pow]; exact map_dvd _ (hb n)

namespace Visible
variable (h : Visible p s f)
include h

lemma mul (k : Visible p t f) : Visible p (s*t) f :=
  ⟨h.thick.mul k.thick h.reg, by rw [map_mul]; exact h.reg.mul k.reg, h.reg_src.mul k.reg_src⟩

lemma pow (n : ℕ) : Visible p (s^n) f :=
  ⟨h.thick.pow n h.reg, by rw [map_pow]; exact h.reg.pow _, h.reg_src.pow _⟩

lemma of_dvd (d : t ∣ s) : Visible p t f := by
  refine ⟨h.thick.of_dvd h.reg_src d, ?_, ?_⟩
  · obtain ⟨_, e⟩ := map_dvd f d
    exact (e ▸ h.reg : IsRegular (_ * _)).of_mul_left
  · obtain ⟨_, rfl⟩ := d; exact h.reg_src.of_mul_left

lemma injective (hs : Sep s) : Injective f :=
  h.thick.injective h.reg hs

lemma of_comp {g : S →+* T} (k : Visible p s (g.comp f)) : Visible p (f s) g :=
  ⟨h.thick.of_comp k.thick, k.reg, h.reg⟩


lemma ext_sep {i j : S →+* T} (eq : ∀ a, i (f a) = j (f a)) (sep : Sep (i (f s))) :
    i = j :=
  letI := sep.haus
  h.thick.ext_adic h.reg eq (Ideal.span {i (f s)}) (Ideal.mem_span_singleton.mpr dvd_rfl)

end Visible

namespace Away
variable (S t) [Algebra R S] [IsLocalization.Away t S] (ht : IsRegular t)
include ht

lemma injective : Injective (algebraMap R S) := by
  intro a b e
  obtain ⟨n, d⟩ := IsLocalization.Away.exists_of_eq t e
  exact (ht.pow n).left d

lemma reflects (h : ∀ (n : ℕ) a, s ∣ t^n * a → s ∣ a) (a : R)
    (d : algebraMap R S s ∣ algebraMap R S a) : s ∣ a := by
  obtain ⟨b, e⟩ := d
  obtain ⟨n, c, eq⟩ := IsLocalization.Away.surj t b
  refine h n a ⟨c, injective S t ht ?_⟩
  rw [mul_comm, map_mul, map_pow, e, mul_assoc, eq, map_mul]

lemma regular (h : IsRegular s) : IsRegular (algebraMap R S s) := by
  rw [← IsLocalization.mk'_one (M := Submonoid.powers t)]
  exact (IsLocalization.isRegular_mk' (by rintro _ ⟨n, rfl⟩; exact ht.pow n)).mpr h

omit ht in
lemma sep (pair : Pair t s) (h : Sep s) : Sep (algebraMap R S s) := by
  intro b d
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj t b
  have : a = 0 := by
    apply h a
    intro m
    apply reflects S t pair.regular (fun k x => (((pair.pow_right m).pow_left k).cancel' x).mp)
    rw [← e, map_pow]
    exact dvd_mul_of_dvd_left (d m) _
  exact ((IsLocalization.Away.algebraMap_isUnit t).pow n).mul_right_cancel
    (by rw [e, this, map_zero, zero_mul])

end Away

/-! ## Disk -/

variable (p) (z : R)

/-- Rational disk algebra pT = z. -/
abbrev Disc := InvertP p (Ball p z)

namespace Disc

/-- Inclusion of the integral disk. -/
def inc : Ball p z →+* Disc p z := algebraMap _ _

def of : R →+* Disc p z := (inc p z).comp (Ball.of p z)

lemma inc_of (r : R) : inc p z (Ball.of p z r) = of p z r := rfl

def integral : Subring (Disc p z) := (inc p z).range

lemma of_mem (r : R) : of p z r ∈ integral p z := ⟨_, rfl⟩

lemma unit : IsUnit (p : Disc p z) := InvertP.isUnit_p ..

section
variable (h : Pair (p : R) z)
include h

lemma inj : Injective (inc p z) := InvertP.injective p (Ball.regular p z h)

omit h in
lemma associated_sub (a : R) :
    Associated (of p z (z - (p : R)*a)) (inc p z (Ball.T p z - Ball.of p z a)) := by
  rw [← inc_of, Ball.rel_sub, map_mul, map_natCast]
  exact (show Associated _ _ from ⟨(unit p z).unit, mul_comm ..⟩).symm

lemma sep_sub (a : R) : Sep (of p z (z - (p : R)*a)) :=
  (Away.sep _ _ (Ball.pair_sub p z h a) (Ball.haus_sub p z h a)).dvd
    (associated_sub p z a).symm.dvd

lemma sep : Sep (of p z z) := by simpa using sep_sub p z h 0

variable [IsAdicComplete (pIdeal p R) R]

lemma visible_sub (a : R) : Visible p (z - (p : R)*a) (of p z) := by
  have pair := Ball.pair_sub p z h a
  have ass := associated_sub p z a
  refine ⟨⟨unit p z, ?_, ?_⟩, ?_, (Ball.source_pair p z h a).regular_right⟩
  · intro b d
    rw [← Ball.dvd_sub_iff p z h]
    exact Away.reflects (Disc p z) _ pair.regular (fun n b => ((pair.pow_left n).cancel' b).mp) _
      (ass.symm.dvd.trans d)
  · intro b
    obtain ⟨n, t, e⟩ := InvertP.clear p b
    obtain ⟨r, d⟩ := Ball.surj_sub p z h a t
    refine ⟨n, r, ass.dvd.trans ?_⟩
    change _ = inc p z t at e
    rw [e, ← inc_of, ← map_sub]; exact map_dvd _ d
  · rw [← inc_of, Ball.rel_sub, map_mul, map_natCast]
    exact (unit p z).isRegular.mul (Away.regular _ _ pair.regular pair.regular_right)

lemma visible : Visible p z (of p z) := by simpa using visible_sub p z h 0

lemma of_injective (s : Sep z) : Injective (of p z) := (visible p z h).injective s

omit [IsAdicComplete (pIdeal p R) R] in
lemma dvd_T_disc_iff (b : Ball p z) :
    of p z z ∣ inc p z b ↔ Ball.T p z ∣ b := by
  have e : Associated _ _ := associated_sub p z 0
  rw [mul_zero, sub_zero, map_zero, sub_zero] at e
  rw [e.dvd_iff_dvd_left]
  have pair := Ball.pair p z h
  exact ⟨Away.reflects (Disc p z) _ pair.regular (fun n a => ((pair.pow_left n).cancel' a).mp) b,
    map_dvd _⟩

lemma approx {b : Disc p z} (hb : b ∈ integral p z) : ∃ r, of p z z ∣ b - of p z r := by
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨r, d⟩ := Ball.surj p z h b
  exact ⟨r, by rw [← inc_of p z r, ← map_sub, dvd_T_disc_iff p z h]; exact d⟩

end

section functor
variable (y : S) (i : R →+* S) (d : y ∣ i z)

/-- The integral map on balls. -/
def mapInt : Ball p z →+* Ball p y :=
  Ball.lift p z ((Ball.of p y).comp i) ((Ball.dvd_of p y).trans (map_dvd _ d))

/-- The map on disks. -/
def map : Disc p z →+* Disc p y := InvertP.map p (mapInt p z y i d)

@[simp] lemma mapInt_of (a : R) : mapInt p z y i d (Ball.of p z a) = Ball.of p y (i a) :=
  Ball.lift_of ..

lemma map_inc (b) : map p z y i d (inc p z b) = inc p y (mapInt p z y i d b) :=
  InvertP.map_algebraMap ..

@[simp] lemma map_of (a : R) : map p z y i d (of p z a) = of p y (i a) := by
  rw [← inc_of, map_inc, mapInt_of, inc_of]

lemma map_mem {b} (h : b ∈ integral p z) : map p z y i d b ∈ integral p y := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨_, (map_inc p z y i d b).symm⟩

end functor

section
variable (y : R) (d : y ∣ z)

/-- Restriction. -/
def res : Disc p z →+* Disc p y := map p z y (RingHom.id _) d

@[simp] lemma res_of (a) : res p z y d (of p z a) = of p y a := map_of ..

variable [IsAdicComplete (pIdeal p R) R] (h : Pair (p : R) z)
include h d

omit [IsAdicComplete (pIdeal p R) R] in
lemma pair_smaller : Pair (p : R) y := by
  obtain ⟨w, rfl⟩ := d
  refine ⟨h.regular, fun b db => h.mod b ?_⟩
  rw [mul_comm y, mul_assoc]
  exact dvd_mul_of_dvd_right db _

lemma visible_res : Visible p (of p z y) (res p z y d) := by
  apply ((visible p z h).of_dvd d).of_comp
  rw [show (res p z y d).comp (of p z) = of p y from RingHom.ext (res_of p z y d)]
  exact visible p y (pair_smaller p z y d h)

lemma res_injective {n : ℕ} (back : z ∣ y^n) : Injective (res p z y d) :=
  (visible_res p z y d h).injective ((sep p z h).mono (by rw [← map_pow]; exact map_dvd _ back))

lemma separated {n : ℕ} (back : z ∣ y^n) (a : R) : Sep (of p z (y - (p : R)*a)) :=
  Sep.pull _ (res_injective p z y d h back)
    (by rw [res_of]; exact sep_sub p y (pair_smaller p z y d h) a)

end

end Disc

open Filter
open Disc

variable {p} {I : Type*}

/-- A family of disks approaching the boundary. -/
structure Approaches (p : Nat.Primes) (l : Filter I) (w : R) (z : I → R) : Prop where
  pair (i) : Pair (p : R) (z i)
  lower (i) : ∃ n : ℕ, z i ∣ w^n
  upper (n : ℕ) : ∀ᶠ i in l, w^n ∣ z i

namespace Approaches
variable {l : Filter I} {w : R} {z : I → R} (h : Approaches p l w z)
include h

lemma eventually_dvd (i) : ∀ᶠ j in l, z i ∣ z j := by
  obtain ⟨n, d⟩ := h.lower i
  exact (h.upper n).mono fun _ => d.trans

lemma sep (i) : Sep (Disc.of p (z i) w) := by
  obtain ⟨n, d⟩ := h.lower i
  exact (Disc.sep p _ (h.pair i)).mono (by rw [← map_pow]; exact map_dvd _ d)

variable [l.NeBot] [IsAdicComplete (pIdeal p R) R]

lemma detects_dvd (n : ℕ) (a : R)
    (ha : ∀ᶠ i in l, Disc.of p (z i) (w^n) ∣ Disc.of p (z i) a) : w^n ∣ a := by
  obtain ⟨i, d, e⟩ := ((h.upper n).and ha).exists
  exact ((visible p _ (h.pair i)).of_dvd d).thick.reflects _ e

lemma detects [IsHausdorff (Ideal.span {w}) R] {a b : R}
    (he : ∀ᶠ i in l, Disc.of p (z i) a = Disc.of p (z i) b) : a = b :=
  adic_eq w fun n => h.detects_dvd n _ (he.mono fun i e => by rw [map_sub, e, sub_self]; exact dvd_zero _)

variable [IsPrecomplete (Ideal.span {w}) R] (x : ∀ i, Disc p (z i))

/-- Bounded compatible families descend. -/
lemma descend
    (compat : ∀ᶠ i in l, ∀ᶠ j in l, ∀ d : z i ∣ z j, res p _ _ d (x j) = x i)
    (int : ∀ᶠ i in l, x i ∈ integral p (z i)) :
    ∃ a, ∀ᶠ i in l, Disc.of p (z i) a = x i := by
  have step (n : ℕ) : ∃ a, ∀ᶠ i in l, of p (z i) (w^n) ∣ x i - of p (z i) a := by
    obtain ⟨i, d, ei, ci⟩ := ((h.upper n).and (int.and compat)).exists
    obtain ⟨a, da⟩ := Disc.approx p _ (h.pair i) ei
    refine ⟨a, ?_⟩
    filter_upwards [ci, h.eventually_dvd i] with j e d'
    apply (map_dvd _ d).trans
    apply (visible_res p _ _ d' (h.pair j)).thick.reflects
    rwa [map_sub, res_of, e, res_of]
  choose A d using step
  obtain ⟨a, da⟩ := adic_limit w A fun n => by
    apply h.detects_dvd
    filter_upwards [d n, d (n+1)] with i dn ds
    rw [map_sub]
    have := dvd_sub dn ((map_dvd _ (pow_dvd_pow _ n.le_succ)).trans ds)
    rwa [sub_sub_sub_cancel_left] at this
  refine ⟨a, compat.mono fun i ci => Eq.symm (sub_eq_zero.mp (h.sep i _ fun n => ?_))⟩
  rw [← map_pow]
  have e := map_dvd (of p (z i)) (da n)
  rw [map_sub] at e
  obtain ⟨j, d', eq, dn⟩ := ((h.eventually_dvd i).and (ci.and (d n))).exists
  have dj := map_dvd (res p _ _ d') dn
  rw [res_of, map_sub, res_of, eq] at dj
  have := dvd_sub dj e
  rwa [sub_sub_sub_cancel_right] at this

lemma descend_bounded
    (compat : ∀ᶠ i in l, ∀ᶠ j in l, ∀ d : z i ∣ z j, res p _ _ d (x j) = x i)
    (n : ℕ) (int : ∀ᶠ i in l, of p (z i) (w^n) * x i ∈ integral p (z i)) :
    ∃ a, ∀ᶠ i in l, of p (z i) a = x i := by
  obtain ⟨a, e⟩ := h.descend _ (compat.mono fun i c => c.mono fun j c d =>
    by rw [map_mul, res_of, c]) int
  obtain ⟨a, rfl⟩ := h.detects_dvd n a (e.mono fun i e => ⟨_, e⟩)
  refine ⟨a, ?_⟩
  filter_upwards [e, h.upper n] with i ei d
  rw [map_mul] at ei
  exact ((visible p _ (h.pair i)).of_dvd d).reg.left ei

end Approaches
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
