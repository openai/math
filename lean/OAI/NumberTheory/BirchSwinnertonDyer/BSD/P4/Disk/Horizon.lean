module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Rim

/-!
# Sequences approaching the boundary

A horizon is a family of disks approaching the boundary.
In the product of circles we consider sequences which, after
multiplying by some fixed power of w (think: z), are eventually
integral. We don't mod out by finite sequences.

Suppose given a compatible family of disk functions, such that its
sequence of restrictions to circle boundaries lies in this ring.
Then the family descends to R itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.Common.Hodge BSD.P3 Function Filter

/-- Disks for radial parameters `z n` approaching the boundary. -/
structure Horizon (p : Nat.Primes) (R : Type) [CommRing R] where
  w : R
  z : ℕ → R
  approach : Approaches p atTop w z
  dvd (n) : w ∣ z n
  mono : ∀ ⦃m n⦄, m ≤ n → z m ∣ z n
  complete_p : IsAdicComplete (pIdeal p R) R
  complete_w : IsAdicComplete (Ideal.span {w}) R

namespace Horizon

variable {p : Nat.Primes} {R S : Type} [CommRing R] [CommRing S]
    (h : Horizon p R)

abbrev Cir (n) := Rim p (h.z n)
abbrev D (n) := Disc p (h.z n)
abbrev rimOf (n) := Rim.of p (h.z n)
abbrev integral (n) := Rim.integral p (h.z n)

/-- Boundedness by a fixed pole. -/
def Fits (x : ∀ n, h.Cir n) : Prop :=
  ∃ d : ℕ, ∀ᶠ n in atTop, h.rimOf n h.w ^ d * x n ∈ h.integral n

lemma fits_of_mem {x} (hx : ∀ᶠ n in atTop, x n ∈ h.integral n) : h.Fits x :=
  ⟨0, by simpa using hx⟩

private def subring : Subring (∀ n, h.Cir n) where
  carrier := {x | h.Fits x}
  zero_mem' := h.fits_of_mem (.of_forall fun n => (h.integral n).zero_mem)
  one_mem' := h.fits_of_mem (.of_forall fun n => (h.integral n).one_mem)
  neg_mem' := by
    rintro x ⟨d, hd⟩
    refine ⟨d, hd.mono fun n hx => ?_⟩
    rw [Pi.neg_apply, mul_neg]
    exact (h.integral n).neg_mem hx
  mul_mem' := by
    rintro x y ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨d+e, (hd.and he).mono fun n ⟨hx, hy⟩ => ?_⟩
    rw [Pi.mul_apply, pow_add, mul_mul_mul_comm]
    exact (h.integral n).mul_mem hx hy
  add_mem' := by
    rintro x y ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨d+e, (hd.and he).mono fun n ⟨hx, hy⟩ => ?_⟩
    rw [Pi.add_apply, pow_add, mul_add]
    have ok (k : ℕ) : h.rimOf n h.w ^ k ∈ h.integral n :=
      (h.integral n).pow_mem (Rim.of_mem ..) k
    apply (h.integral n).add_mem
    · rw [mul_assoc, mul_left_comm]; exact (h.integral n).mul_mem (ok _) hx
    · rw [mul_assoc]; exact (h.integral n).mul_mem (ok _) hy

private structure Spec where
  B : Type
  [ring : CommRing B]
  proj (n) : B →+* h.Cir n
  fits (x : B) : h.Fits (fun n => proj n x)
  surj {x} : h.Fits x → ∃ b : B, ∀ n, proj n b = x n
  inj {x y : B} : (∀ n, proj n x = proj n y) → x = y

private opaque spec : Spec h := {
  B := h.subring
  proj := fun n => (Pi.evalRingHom _ n).comp h.subring.subtype
  fits := fun x => x.property
  surj := fun hx => ⟨⟨_, hx⟩, fun _ => rfl⟩
  inj := fun e => Subtype.ext (funext e)
}

/-- Sequences bounded by a fixed pole. -/
@[no_expose] def B := h.spec.B

@[no_expose] instance : CommRing h.B := h.spec.ring

@[no_expose] def proj (n) : h.B →+* h.Cir n := h.spec.proj n

lemma fits (x : h.B) : h.Fits (fun n => h.proj n x) := h.spec.fits x

lemma surj {x} (hx : h.Fits x) : ∃ b, ∀ n, h.proj n b = x n := h.spec.surj hx

lemma inj {x y : h.B} (e : ∀ n, h.proj n x = h.proj n y) : x = y :=
  h.spec.inj e

lemma regular_p : IsRegular (p : h.B) := by
  refine (Commute.isRegular_iff (fun _ => mul_comm ..)).mpr fun x y e => h.inj fun n => ?_
  change (p : h.B) * x = _ * y at e
  have := congrArg (h.proj n) e
  rw [map_mul, map_mul, map_natCast] at this
  exact (Rim.p_unit ..).mul_left_cancel this

section
variable (f : ∀ n, S →+* h.Cir n) (hf : ∀ a, h.Fits (fun n => f n a))

include hf in
lemma exists_lift :
    ∃ g : S →+* h.B, ∀ a n, h.proj n (g a) = f n a := by
  choose g hg using fun a => h.surj (hf a)
  exact ⟨{
    toFun := g
    map_zero' := h.inj fun _ => by rw [hg, map_zero, map_zero]
    map_one' := h.inj fun _ => by rw [hg, map_one, map_one]
    map_mul' := fun _ _ => h.inj fun _ => by rw [hg, map_mul, map_mul, hg, hg]
    map_add' := fun _ _ => h.inj fun _ => by rw [hg, map_add, map_add, hg, hg]
  }, hg⟩

@[no_expose] def lift : S →+* h.B := (h.exists_lift f hf).choose

lemma proj_lift (n) (a) : h.proj n (h.lift f hf a) = f n a :=
  (h.exists_lift f hf).choose_spec a n

end

def of : R →+* h.B :=
  h.lift h.rimOf fun _ => h.fits_of_mem (.of_forall fun _ => Rim.of_mem ..)

lemma proj_of (n) (a) : h.proj n (h.of a) = h.rimOf n a := h.proj_lift ..

lemma dvd_of_local {x y : h.B} (hu : ∀ n, IsUnit (h.proj n x)) (d : ℕ)
    (f : ∀ᶠ n in atTop, ∃ b ∈ h.integral n,
      h.rimOf n h.w ^ d * h.proj n y = h.proj n x * b) :
    x ∣ y := by
  choose z hz using fun n => ((hu n).dvd : _ ∣ h.proj n y)
  have fits : h.Fits z := by
    refine ⟨d, f.mono fun n ⟨b, hb, e⟩ => ?_⟩
    rw [hz, mul_left_comm] at e
    rwa [(hu n).mul_left_cancel e]
  obtain ⟨a, ha⟩ := h.surj fits
  exact ⟨a, h.inj fun _ => by rw [map_mul, ha]; exact hz _⟩

lemma unit_of_local {x : h.B} (hu : ∀ n, IsUnit (h.proj n x)) (d : ℕ)
    (f : ∀ᶠ n in atTop, ∃ b ∈ h.integral n, h.rimOf n h.w ^ d = h.proj n x * b) :
    IsUnit x :=
  isUnit_of_dvd_one (h.dvd_of_local hu d (by simpa using f))

lemma unit_w : IsUnit (h.of h.w) := by
  refine h.unit_of_local (fun n => ?_) 1 (.of_forall fun n => ?_)
  · rw [proj_of]
    exact isUnit_of_dvd_unit (map_dvd _ (h.dvd n)) (Rim.unit ..)
  · exact ⟨1, (h.integral n).one_mem, by rw [proj_of, pow_one, mul_one]⟩

lemma dvd_p_of_local (x : h.B)
    (f : ∀ᶠ n in atTop, ∃ b ∈ h.integral n, h.proj n x = (p : h.Cir n) * b) :
    (p : h.B) ∣ x :=
  h.dvd_of_local (fun n => by rw [map_natCast]; exact Rim.p_unit ..) 0 (by simpa using f)

/-! ## Descent and exactness -/

lemma descend (x : h.B) (y : ∀ n, h.D n)
    (e : ∀ n, h.proj n x = Rim.disc p _ (y n))
    (compat : ∀ ⦃m n⦄ (le : m ≤ n), Disc.res p _ _ (h.mono le) (y n) = y m) :
    ∃ a, h.of a = x ∧ ∀ n, Disc.of p _ a = y n := by
  have := h.complete_p
  have := h.complete_w
  obtain ⟨d, f⟩ := h.fits x
  obtain ⟨a, ha⟩ := h.approach.descend_bounded y
    (.of_forall fun _ => (eventually_ge_atTop _).mono fun _ le _ => compat le) d
    (f.mono fun n hx => Rim.disc_mem p _ (h.approach.pair n) (by
      rw [map_mul, Rim.disc_of, map_pow, ← e]
      exact hx))
  have hall (m) : Disc.of p _ a = y m := by
    obtain ⟨n, hn, le⟩ := (ha.and (eventually_ge_atTop m)).exists
    rw [← compat le, ← hn, Disc.res_of]
  exact ⟨a, h.inj (fun n => by rw [proj_of, e, ← hall, Rim.disc_of]), hall⟩

lemma exactP : ExactP p h.of := by
  rintro a m ⟨x, e⟩
  choose b hb using fun n =>
    (((Disc.unit p (h.z n)).pow m).dvd : _ ∣ Disc.of p _ a)
  have compat ⦃i j⦄ (le : i ≤ j) : Disc.res p _ _ (h.mono le) (b j) = b i := by
    have := congrArg (Disc.res p _ _ (h.mono le)) (hb j)
    rw [Disc.res_of, hb, map_mul, map_pow, map_natCast] at this
    exact ((Disc.unit ..).pow m).mul_left_cancel this.symm
  have proj (n) : h.proj n x = Rim.disc p _ (b n) := by
    apply ((Rim.p_unit ..).pow m).mul_left_cancel
    rw [← map_natCast (h.proj n), ← map_pow, ← map_mul, ← e, proj_of, map_pow, map_natCast,
      ← Rim.disc_of, hb, map_mul, map_pow, map_natCast]
  obtain ⟨z, -, hz⟩ := h.descend x b proj compat
  have := h.complete_p
  have := h.complete_w
  exact ⟨z, h.approach.detects (.of_forall fun _ => by rw [map_mul, map_pow, map_natCast, hz, hb])⟩

/-! ## Completion and rationalization -/

abbrev Hat := PComp p h.B
abbrev RatB := InvertP p h.B

abbrev inc : h.B →+* h.RatB := algebraMap _ _
abbrev toHat : h.B →+* h.Hat := PComp.of p

lemma hat_regular : IsRegular (p : h.Hat) := PComp.isRegular p h.regular_p

def projR (n) : h.RatB →+* h.Cir n :=
  InvertP.lift p (h.proj n) (Rim.p_unit ..)

lemma projR_inc (n x) : h.projR n (h.inc x) = h.proj n x := InvertP.lift_algebraMap ..

/-! ## Product of integral circles -/

abbrev IC (n) := Hoop p (h.z n)

def pack : (∀ n, h.IC n) →+* h.B :=
  h.lift (fun n => (Rim.inc p (h.z n)).comp (Pi.evalRingHom _ n))
    (fun x => h.fits_of_mem (.of_forall fun n => ⟨x n, rfl⟩))

lemma proj_pack (n) (x : ∀ n, h.IC n) :
    h.proj n (h.pack x) = Rim.inc p _ (x n) := (h.proj_lift _ _ n x)

lemma unit_inc_pack (x : ∀ n, h.IC n) (d : ℕ)
    (hx : ∀ n, x n ∣ (p : h.IC n)^d) :
    IsUnit (h.inc (h.pack x)) := by
  choose y hy using hx
  have e : (p : ∀ n, h.IC n)^d = x * y := funext fun n => by
    rw [Pi.pow_apply, Pi.mul_apply, Pi.natCast_apply]; exact hy n
  exact isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (show x ∣ _ from ⟨y, e⟩)))
    (by rw [map_pow, map_natCast, map_pow, map_natCast]; exact (InvertP.isUnit_p ..).pow d)

end Horizon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
