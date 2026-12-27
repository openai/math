module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.MerDisc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.IntegralLog

/-!
# The circle of a disk, and bounded logarithms

The circle is obtained (in the integral disk) by p-completed
inversion of T; the inclusion is strict. It detects p-integrality
on the disk.

Given an element of a punctured disk (here: ordinary localization
of the rational disk), near one on the circle, with all powers
of a given pole bound, we may form its log on the punctured disk,
still with that bound on all powers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.P3 BSD.Common.Hodge Function

variable (p : Nat.Primes) {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-! ## p-divisibility -/

/-- Reflects p-divisibility. -/
def ExactP (f : R →+* S) : Prop :=
  ∀ (a : R) (n : ℕ), (p : S)^n ∣ f a → (p : R)^n ∣ a

lemma map_dvd_p (f : R →+* S) {a : R} {n : ℕ}
    (d : (p : R)^n ∣ a) : (p : S)^n ∣ f a := by
  simpa using map_dvd f d

namespace ExactP

variable {p} {f : R →+* S} (h : ExactP p f)
include h

lemma comp {g : S →+* T} (k : ExactP p g) : ExactP p (g.comp f) :=
  fun a n d => h a n (k _ _ d)

lemma inj [IsHausdorff (pIdeal p R) R] : Injective f :=
  fun a b e => adic_eq (p : R) fun n => h _ n (by rw [map_sub, e, sub_self]; exact dvd_zero _)

lemma closed [IsPrecomplete (pIdeal p R) R] [IsHausdorff (pIdeal p S) S] (b : S)
    (ha : ∀ n : ℕ, ∃ a, (p : S)^n ∣ b - f a) : b ∈ f.range := by
  choose g hg using ha
  obtain ⟨a, h'⟩ := adic_limit (p : R) g fun n => h _ n (by
    rw [map_sub, ← sub_sub_sub_cancel_left _ _ b]
    exact dvd_sub (hg _) ((pow_dvd_pow _ (Nat.le_succ _)).trans (hg _)))
  refine ⟨a, adic_eq (p : S) fun n => ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (f (g n)), ← map_sub]
  exact dvd_sub (map_dvd_p p f (h' n)) (hg _)

lemma reflect_integral (hs : IsRegular (p : S)) (x : InvertP p R)
    (hx : InvertP.map p f x ∈ (algebraMap S _).range) :
    x ∈ (algebraMap R _).range := by
  obtain ⟨b, eb⟩ := hx
  obtain ⟨n, a, e⟩ := InvertP.clear p x
  obtain ⟨c, ec⟩ := h a n ⟨b, InvertP.injective p hs (by
    rw [map_mul, map_pow, map_natCast, eb, ← InvertP.map_algebraMap, ← e, map_mul, map_pow, map_natCast])⟩
  exact ⟨c, ((InvertP.isUnit_p p R).pow n).mul_left_cancel
    (by rw [e, ec, map_mul, map_pow, map_natCast])⟩

omit h in
lemma completion : ExactP p (PComp.of p (A := R)) :=
  fun _ _ => (PComp.pow_dvd_of_iff ..).mp

lemma lift [IsAdicComplete (pIdeal p S) S] : ExactP p (PComp.lift p f) := by
  intro x n d
  obtain ⟨a, ha⟩ := PComp.approx p x n
  have e := map_dvd_p p (PComp.lift p f) ha
  rw [map_sub, PComp.lift_of, dvd_sub_right d] at e
  exact (dvd_sub_left (map_dvd_p p _ (h _ _ e))).mp ha

lemma away (w : R) [Algebra R T] [IsLocalization.Away w T] (g : T →+* S)
    (e : g.comp (algebraMap _ _) = f) : ExactP p g := by
  intro x n d
  obtain ⟨m, a, ea⟩ := IsLocalization.Away.surj w x
  have d' := h a n (by rw [← e, RingHom.comp_apply, ← ea, map_mul]; exact dvd_mul_of_dvd_left d _)
  have e' := map_dvd_p p (algebraMap R T) d'
  rwa [← ea, ((IsLocalization.Away.algebraMap_isUnit w).pow _).dvd_mul_right] at e'

end ExactP

/-! ## Circle -/

variable (z : R)

private structure HoopSpec where
  C : Type
  [ring : CommRing C]
  [complete : IsAdicComplete (pIdeal p C) C]
  ball : Ball p z →+* C
  lift {S : Type} [CommRing S] [IsAdicComplete (pIdeal p S) S] (f : Ball p z →+* S)
    (hf : IsUnit (f (Ball.T p z))) : ∃ g : C →+* S, g.comp ball = f
  unit : IsUnit (ball (Ball.T p z))
  reg : Pair (p : R) z → IsRegular (p : C)
  strict : Pair (p : R) z → ExactP p ball

private opaque hoopSpec : HoopSpec p z := {
  C := PComp p (Loc (Ball.T p z))
  ball := (PComp.of p).comp (Loc.of _)
  lift := by
    intro S _ _ f hf
    refine ⟨PComp.lift p (Loc.lift _ f hf), RingHom.ext fun x => ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, PComp.lift_of, Loc.lift_of]
  unit := (Loc.unit (Ball.T p z)).map (PComp.of p)
  reg := fun h => PComp.isRegular p (by
    have b := Ball.pair p z h
    rw [← map_natCast (Loc.of _)]
    exact Away.regular _ _ b.regular_right b.regular)
  strict := fun h => by
    refine ExactP.comp ?_ .completion
    have b := Ball.pair p z h
    intro a n d
    rw [← map_natCast (Loc.of _), ← map_pow] at d
    exact Away.reflects _ _ b.regular_right
      (fun m => ((b.pow_left n).pow_right m).mod) a d
}

/-- Integral circle algebra (p-completed localization). -/
@[no_expose] def Hoop := (hoopSpec p z).C

namespace Hoop

@[no_expose] instance : CommRing (Hoop p z) := (hoopSpec p z).ring
instance : IsAdicComplete (pIdeal p (Hoop p z)) (Hoop p z) := (hoopSpec p z).complete

@[no_expose] def ball : Ball p z →+* Hoop p z := (hoopSpec p z).ball

lemma lift [IsAdicComplete (pIdeal p S) S] (f : Ball p z →+* S)
    (hf : IsUnit (f (Ball.T p z))) :
    ∃ g : Hoop p z →+* S, g.comp (ball p z) = f :=
  (hoopSpec p z).lift f hf

lemma unit : IsUnit (ball p z (Ball.T p z)) := (hoopSpec p z).unit

lemma reg (h : Pair (p : R) z) : IsRegular (p : Hoop p z) := (hoopSpec p z).reg h

lemma exactP (h : Pair (p : R) z) : ExactP p (ball p z) := (hoopSpec p z).strict h

def of : R →+* Hoop p z := (ball p z).comp (Ball.of p z)

lemma assoc : Associated (p : Hoop p z) (of p z z) :=
  ⟨(unit p z).unit, by rw [of, RingHom.comp_apply, ← Ball.rel, map_mul, map_natCast]; rfl⟩

end Hoop

/-- Rational circle. -/
abbrev Rim := InvertP p (Hoop p z)

namespace Rim

abbrev inc : Hoop p z →+* Rim p z := algebraMap _ _

def disc : Disc p z →+* Rim p z := InvertP.map p (Hoop.ball p z)

def integral := (inc p z).range

def of : R →+* Rim p z := (inc p z).comp (Hoop.of p z)

lemma of_mem (a) : of p z a ∈ integral p z := ⟨_, rfl⟩

lemma p_unit : IsUnit (p : Rim p z) := InvertP.isUnit_p ..

lemma disc_inc (b) : disc p z (Disc.inc p z b) = inc p z (Hoop.ball p z b) :=
  InvertP.map_algebraMap ..

lemma disc_of (a) : disc p z (Disc.of p z a) = of p z a := disc_inc p z _

lemma unit : IsUnit (of p z z) := by
  have h := (Hoop.assoc p z).map (inc p z)
  rw [map_natCast] at h
  exact h.isUnit_iff.mp (p_unit p z)

variable (h : Pair (p : R) z)
include h

lemma inj : Injective (inc p z) := InvertP.injective p (Hoop.reg p z h)

lemma disc_injective : Injective (disc p z) :=
  InvertP.map_injective p _ (Hoop.exactP p z h).inj

lemma disc_mem {x} (hx : disc p z x ∈ integral p z) : x ∈ Disc.integral p z :=
  (Hoop.exactP p z h).reflect_integral (Hoop.reg p z h) x hx

end Rim

/-- Punctured disk (inverting z). -/
abbrev Hole := Loc (Disc.of p z z)

namespace Hole

abbrev disc : Disc p z →+* Hole p z := Loc.of _

def of : R →+* Hole p z := (disc p z).comp (Disc.of p z)

lemma unit : IsUnit (of p z z) := Loc.unit _

lemma unit_p : IsUnit (p : Hole p z) := by
  simpa using (Disc.unit p z).map (disc p z)

def rim : Hole p z →+* Rim p z :=
  Loc.lift _ (Rim.disc p z) (by rw [Rim.disc_of]; exact Rim.unit p z)

lemma rim_disc (b) : rim p z (disc p z b) = Rim.disc p z b :=
  Loc.lift_of ..

lemma rim_of (a) : rim p z (of p z a) = Rim.of p z a :=
  (rim_disc p z _).trans (Rim.disc_of ..)

lemma disc_inj (h : Pair (p : R) z) : Injective (disc p z) := by
  intro a b e
  apply Rim.disc_injective p z h
  rw [← rim_disc, ← rim_disc, e]

lemma rim_inj (h : Pair (p : R) z) : Injective (rim p z) := by
  refine Loc.injective _ (fun _ _ e => (Rim.disc_injective p z h) ?_)
  rw [← rim_disc, ← rim_disc]
  exact e

end Hole

/-! ## Bounded logarithms -/

lemma inv_natUnits [IsAdicComplete (pIdeal p R) R] : NatUnits (InvertP p R) :=
  letI := (padicHom p R).toAlgebra
  natUnits ℚ_[p]

lemma regular_pull (f : R →+* S) (hf : Injective f) {x} (hx : IsRegular (f x)) : IsRegular x :=
  (Commute.isRegular_iff (fun _ => mul_comm ..)).mpr fun _ _ e =>
    hf (hx.left (by dsimp only at e ⊢; rw [← map_mul, ← map_mul, e]))

lemma lift_ringHom (f : R →+* T) {g : S →+* T} (hg : Injective g)
    (h : ∀ a, f a ∈ g.range) :
    ∃ i : R →+* S, ∀ a, g (i a) = f a := by
  choose i hi using h
  exact ⟨{
    toFun := i
    map_zero' := hg (by rw [hi, map_zero, map_zero])
    map_one' := hg (by rw [hi, map_one, map_one])
    map_mul' := fun _ _ => hg (by rw [hi, map_mul, map_mul, hi, hi])
    map_add' := fun _ _ => hg (by rw [hi, map_add, map_add, hi, hi])
  }, hi⟩

lemma pole_eval (f : S →+* T) (u v : T) (h : ∀ n : ℕ, u * v^n ∈ f.range)
    (P : Polynomial S) :
    u * Polynomial.eval₂RingHom f v P ∈ f.range := by
  induction P using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, mul_add]; exact f.range.add_mem h₁ h₂
  | monomial n a =>
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_left_comm]
    exact f.range.mul_mem ⟨a, rfl⟩ (h n)

namespace Hole

variable (h : Pair (p : R) z)
include h

private lemma ball_of_rim (b : Hoop p z)
    (hb : Rim.inc p z b ∈ (Rim.disc p z).range) :
    b ∈ (Hoop.ball p z).range := by
  obtain ⟨x, e⟩ := hb
  obtain ⟨a, rfl⟩ := Rim.disc_mem p z h (x := x) ⟨b, e.symm⟩
  exact ⟨a, Rim.inj p z h (by rw [← Rim.disc_inc, e])⟩

private lemma bounded_lift (w : R) (hu : IsUnit (of p z w)) (f : S →+* Hoop p z)
    (hf : ∀ a, Rim.of p z w * Rim.inc p z (f a) ∈ (Rim.disc p z).range) :
    ∃ i : PComp p S →+* Hole p z,
      (∀ b, rim p z (i b) = Rim.inc p z (PComp.lift p f b)) ∧
      ∀ b, of p z w * i b ∈ (disc p z).range := by
  have closed (b : PComp p S) :
      Hoop.of p z w * PComp.lift p f b ∈ (Hoop.ball p z).range := by
    refine (Hoop.exactP p z h).closed _ fun n => ?_
    obtain ⟨a, d⟩ := PComp.approx p b n
    obtain ⟨c, e⟩ := ball_of_rim p z h (Hoop.of p z w * f a) (by rw [map_mul]; exact hf a)
    refine ⟨c, ?_⟩
    rw [e, ← mul_sub, ← PComp.lift_of p f, ← map_sub]
    exact dvd_mul_of_dvd_right (map_dvd_p p _ d) _
  let F := (Rim.inc p z).comp (PComp.lift p f)
  have claim (b : PComp p S) :
      ∃ x, rim p z (disc p z x) = rim p z (of p z w) * F b := by
    obtain ⟨c, e⟩ := closed b
    exact ⟨Disc.inc p z c, by rw [rim_disc, Rim.disc_inc, e, map_mul, rim_of];rfl⟩
  have hall (b) : F b ∈ (rim p z).range := by
    obtain ⟨x, e⟩ := claim b
    obtain ⟨v, ev⟩ := isUnit_iff_exists_inv'.mp hu
    exact ⟨v * disc p z x, by rw [map_mul, e, ← mul_assoc, ← map_mul, ev, map_one, one_mul]⟩
  obtain ⟨i, hi⟩ := lift_ringHom _ (rim_inj p z h) hall
  refine ⟨i, hi, fun b => ?_⟩
  obtain ⟨x, e⟩ := claim b
  exact ⟨x, rim_inj p z h (by rw [e, map_mul, hi])⟩

omit h in
lemma logCongr [IsAdicComplete (pIdeal p S) S] (hs : IsRegular (p : S))
    (f : S →+* T) (ht : IsUnit (p : T)) {x : S} (hx : NearOne p x) (n : ℕ) :
    (f x - 1)^n ∣ f (iLog p x) - logJet n (f x) := by
  have d := map_dvd (InvertP.lift p f ht) (hx.isLog.dvd_sub_logJet hs n)
  rwa [map_pow, map_sub, map_one, map_sub, map_logJet (inv_natUnits p),
    InvertP.lift_algebraMap, InvertP.lift_algebraMap] at d

private lemma log_of_lift (hs : IsRegular (p : S))
    (w : R) (hu : IsUnit (of p z w)) (f : S →+* Hoop p z)
    (hf : ∀ a, Rim.of p z w * Rim.inc p z (f a) ∈ (Rim.disc p z).range)
    {x : S} (hx : NearOne p x) (v : Hole p z) (e : rim p z v = Rim.inc p z (f x)) :
    ∃ q : Hole p z, rim p z q = Rim.inc p z (iLog p (f x)) ∧
      (∀ n : ℕ, of p z w * q^n ∈ (disc p z).range) ∧
      ∀ n : ℕ, (v-1)^n ∣ q - logJet n v := by
  obtain ⟨i, hi, bnd⟩ := bounded_lift p z h w hu f hf
  have hx' := hx.map (PComp.of p)
  have : v = i (PComp.of p x) :=
    rim_inj p z h (by rw [e, hi, PComp.lift_of])
  subst v
  refine ⟨_, ?_, fun n => ?_, logCongr p (PComp.isRegular p hs) i (unit_p p z) hx'⟩
  · rw [hi, map_iLog (Hoop.reg p z h) hx', PComp.lift_of]
  · rw [← map_pow]; exact bnd _

omit h in
private lemma near_sub (f : S →+* T) (A : Subring T)
    (unit : ∃ b ∈ A, b * (p : T) = 1)
    (a : A.comap f) (ha : NearOne p a.val) : NearOne p a := by
  obtain ⟨b, hb, e⟩ := unit
  obtain ⟨c, ec⟩ := ha
  have : f c ∈ A := by
    rw [← one_mul (f c), ← e, mul_assoc, ← map_natCast f, ← map_mul, ← ec, map_sub, map_pow, map_one]
    exact A.mul_mem hb (A.sub_mem (A.pow_mem a.property _) A.one_mem)
  exact ⟨⟨c, this⟩, Subtype.ext (by simpa using ec)⟩

/-- A bounded logarithm on the punctured disk. -/
lemma log (w : R) (hu : IsUnit (of p z w)) (v : Hole p z)
    (pole : ∀ n : ℕ, of p z w * v^n ∈ (disc p z).range)
    {x : Hoop p z} (hx : NearOne p x) (e : rim p z v = Rim.inc p z x) :
    ∃ q : Hole p z, rim p z q = Rim.inc p z (iLog p x) ∧
      (∀ n : ℕ, of p z w * q^n ∈ (disc p z).range) ∧
      ∀ n : ℕ, (v-1)^n ∣ q - logJet n v := by
  let g := Polynomial.eval₂RingHom (Rim.disc p z) (rim p z v)
  let A := g.range.comap (Rim.inc p z)
  let x' : A := ⟨x, Polynomial.X, (Polynomial.eval₂_X ..).trans e⟩
  have hs : IsRegular (p : A) :=
    regular_pull A.subtype A.subtype_injective (by rw [map_natCast]; exact Hoop.reg p z h)
  have hn : NearOne p x' := near_sub p _ _ (by
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp (Disc.unit p z)
    exact ⟨Rim.disc p z b, ⟨Polynomial.C b, Polynomial.eval₂_C ..⟩,
      by rw [← map_natCast (Rim.disc p z), ← map_mul, hb, map_one]⟩) x' hx
  refine log_of_lift p z h hs w hu A.subtype ?_ hn v e
  intro a
  obtain ⟨P, hP⟩ := a.property
  rw [Subring.coe_subtype, ← hP]
  refine pole_eval _ _ _ (fun n => ?_) P
  obtain ⟨b, hb⟩ := pole n
  exact ⟨b, by rw [← rim_disc, hb, map_mul, map_pow, rim_of]⟩

end Hole
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
