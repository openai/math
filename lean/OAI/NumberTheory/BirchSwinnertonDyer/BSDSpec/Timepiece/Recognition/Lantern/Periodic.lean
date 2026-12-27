module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSDSpec.Timepiece.Recognition

namespace Lantern

open Filter Topology

variable {R S : Type*} [CommRing R] [CommRing S]

def Recur (p : Nat.Primes) (x : R) : Prop :=
  ∃ m : ℕ, 0 < m ∧ x ^ ((p : ℕ) ^ m) = x

namespace Recur

variable {p : Nat.Primes} {x y : R}

theorem map (h : Recur p x) (f : R →+* S) : Recur p (f x) := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,by rw [← map_pow,h]⟩

theorem promote {m : ℕ} (h : x ^ ((p : ℕ)^m) = x) (c : ℕ) :
    x ^ ((p : ℕ)^(m*c)) = x := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem sync (hx : Recur p x) (hy : Recur p y) :
    ∃ m : ℕ, 0 < m ∧ x ^ ((p : ℕ)^m) = x ∧ y ^ ((p : ℕ)^m) = y := by
  obtain ⟨m,hm,x⟩ := hx
  obtain ⟨n,hn,y⟩ := hy
  exact ⟨m*n,Nat.mul_pos hm hn,promote x _,mul_comm n m ▸ promote y m⟩

theorem nil (hx : Recur p x) (hn : IsNilpotent x) : x = 0 := by
  obtain ⟨m,hm,h⟩ := hx
  obtain ⟨n,hn⟩ := hn
  rw [← promote h n]
  apply pow_eq_zero_of_le _ hn
  rw [pow_mul]
  exact (Nat.lt_pow_self (one_lt_pow₀ p.2.one_lt hm.ne')).le

/-- Every element supports an idempotent, in this concrete form. -/
theorem support (hx : Recur p x) : ∃ n : ℕ, x * (x * x^n) = x := by
  obtain ⟨m,hm,h⟩ := hx
  refine ⟨(p : ℕ)^m - 2, ?_⟩
  rw [← pow_succ', ← pow_succ', add_assoc, Nat.sub_add_cancel (one_lt_pow₀ p.2.one_lt hm.ne'), h]

end Recur

def per (p : Nat.Primes) (A : Type*) [CommRing A] [CharP A p] : Subring A where
  carrier := {a | Recur p a}
  zero_mem' := ⟨1,by decide,zero_pow (pow_pos p.2.pos _).ne'⟩
  one_mem' := ⟨1,by decide,one_pow _⟩
  add_mem' hx hy := by
    let : Fact p.val.Prime := ⟨p.2⟩
    obtain ⟨m,h,a,b⟩ := Recur.sync hx hy
    exact ⟨m,h,by rw [add_pow_char_pow,a,b]⟩
  mul_mem' hx hy := by
    obtain ⟨m,h,a,b⟩ := Recur.sync hx hy
    exact ⟨m,h,by rw [mul_pow,a,b]⟩
  neg_mem' hx := by
    let : Fact p.val.Prime := ⟨p.2⟩
    obtain ⟨m,h,a⟩ := hx
    exact ⟨m,h,by rw [← iterateFrobenius_def, map_neg, iterateFrobenius_def, a]⟩

variable {p : Nat.Primes}

theorem per_recur [CharP R p] (x : per p R) : Recur p x := by
  obtain ⟨m,h,a⟩ := x.2
  exact ⟨m,h,Subtype.ext a⟩

theorem local_per [CharP R p] {f : per p R →+* S}
    (hf : Injective f) : IsLocalHom f := by
  refine ⟨fun x h => ?_⟩
  obtain ⟨n,e⟩ := (per_recur x).support
  exact isUnit_iff_exists_inv.mpr ⟨x^n, hf (h.mul_left_cancel (by rw [← map_mul,e,map_one,mul_one]))⟩

open Polynomial PrimeSpectrum

variable {k : Type*} [Field k]

theorem fixedPoly {q : ℕ} (hq : 1 < q) : (X ^ q - X : k[X]) ≠ 0 := by
  intro e
  simpa [coeff_X, hq.ne] using congrArg (fun z => z.coeff q) e

theorem Recur.scalar [IsAlgClosed k] [IsDomain S] (f : k →+* S) {x : S} (hx : Recur p x) :
    ∃ y, f y = x := by
  obtain ⟨m,hm,h⟩ := hx
  have mem : x ∈ ((X ^ ((p : ℕ)^m) - X : k[X]).map f).roots := by
    apply (mem_roots (Polynomial.map_ne_zero (fixedPoly (one_lt_pow₀ p.2.one_lt hm.ne')))).mpr
    simp [IsRoot, h]
  rw [(IsAlgClosed.splits _).roots_map] at mem
  obtain ⟨y,_,e⟩ := Multiset.mem_map.mp mem
  exact ⟨_,e⟩

theorem lift_hom {A : Type*} [CommRing A] (f : R →+* S) (hf : Injective f) (g : A →+* S)
    (h : ∀ x, ∃ y, f y = g x) : ∃ g' : A →+* R, ∀ x, f (g' x) = g x := by
  choose g' h using h
  refine ⟨{ toFun := g', map_zero' := ?_, map_add' := ?_, map_one' := ?_, map_mul' := ?_ }, h⟩
  all_goals intros; apply hf; simp [h]

variable {Z : Type*}

/-- Representation by locally constant functions. -/
structure Stone [TopologicalSpace Z] (pt : Z → R →+* k) : Prop where
  sep : ∀ x y, (∀ P, pt P x = pt P y) → x = y
  lc : ∀ x, IsLocallyConstant fun P => pt P x
  onto : ∀ g : Z → k, IsLocallyConstant g → ∃ x, ∀ P, pt P x = g P

/-- Periodic coefficients = locally constant functions on Spec R. -/
theorem spectrum (p : Nat.Primes) [CharP R p] [IsAlgClosed k] (f : k →+* R)
    (hk : ∀ x : k, Recur p x) :
    ∃ pt : PrimeSpectrum R → per p R →+* k, Stone pt := by
  classical
  -- Split each element in each residue.
  let q (P : PrimeSpectrum R) := Ideal.Quotient.mk P.asIdeal
  let c P := (q P).comp f
  have step P := lift_hom (c P) (c P).injective ((q P).comp (per p R).subtype)
    (fun x => ((per_recur x).map _).scalar _)
  choose pt h using step
  have ker P x : pt P x = 0 ↔ x.val ∈ P.asIdeal := by
    rw [← (c P).injective.eq_iff, h, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem
  let const (a : k) : per p R := ⟨f a,(hk a).map f⟩
  have constant P a : pt P (const a) = a := (c P).injective (h P (const a))
  refine ⟨pt, ⟨?_,?_,?_⟩⟩
  · intro x y e
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply Recur.nil (p := p) (x-y).2
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    apply (ker ⟨I,hI⟩ _).mp
    rw [map_sub, e, sub_self]
  · intro x
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro a
    let t := x - const a
    obtain ⟨n,en⟩ := (per_recur t).support
    let d := 1 - t * t^n
    have hd : t * d = 0 := by rw [show d = _ from rfl, mul_sub, en, mul_one, sub_self]
    have fiber P : pt P x = a ↔ P ∈ basicOpen d.val := by
      rw [mem_basicOpen, ← ker, show (pt P x = a) = (pt P t = 0) by simp [t,constant,sub_eq_zero]]
      constructor
      · intro hz
        simp [d,hz]
      · intro hn
        exact (mul_eq_zero.mp (by rw [← map_mul, hd, map_zero])).resolve_right hn
    exact (congrArg IsOpen (Set.ext fiber)).mpr (basicOpen d.val).isOpen
  · intro g hg
    have chi (a : k) : ∃ e : per p R, ∀ P, pt P e = if g P = a then 1 else 0 := by
      obtain ⟨e,he,eq⟩ := exists_idempotent_basicOpen_eq_of_isClopen (hg.isClopen_fiber a)
      let x : per p R := ⟨e,1,Nat.zero_lt_one,he.pow_eq (pow_pos p.2.pos _).ne'⟩
      refine ⟨x, fun P => ?_⟩
      have iff : g P = a ↔ pt P x ≠ 0 :=
        (Set.ext_iff.mp eq P).trans ((mem_basicOpen ..).trans (ker P x).symm.not)
      split
      · exact mul_left_cancel₀ (iff.mp ‹_›)
          (by rw [← map_mul, show x*x=x from Subtype.ext he, mul_one])
      · exact not_ne_iff.mp (iff.not.mp ‹_›)
    choose e he using chi
    refine ⟨∑ a ∈ hg.range_finite.toFinset, e a * const a, fun P => ?_⟩
    simp [he,constant]

/-- Ultralimits of points, for rings consisting of periodic elements.
(No assumption on the topology or local constancy.) -/
theorem ultralimit (p : Nat.Primes) (recur : ∀ y : S, Recur p y)
    (eval : Z → S →+* k) (u : Ultrafilter Z) :
    ∃ limit : S →+* k, ∀ y, ∀ᶠ P in u, eval P y = limit y := by
  have pick (y : S) : ∃ a, ∀ᶠ P in u, eval P y = a := by
    obtain ⟨m,hm,h⟩ := recur y
    let s := (X ^ ((p : ℕ)^m) - X : k[X]).roots
    have : Finite {z | z ∈ s} := s.finite_toSet
    have : ∃ᶠ P in u, ∃ a : {z | z ∈ s}, eval P y = a.val := by
      apply Eventually.frequently
      refine Eventually.of_forall fun P => ⟨⟨_, ?_⟩,rfl⟩
      apply (mem_roots (fixedPoly (one_lt_pow₀ p.2.one_lt hm.ne'))).mpr
      simp [IsRoot, ← map_pow, h]
    obtain ⟨a,ha⟩ := frequently_exists.mp this
    exact ⟨_,Ultrafilter.frequently_iff_eventually.mp ha⟩
  choose l hl using pick
  refine ⟨{ toFun := l, map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_ },hl⟩
  · obtain ⟨P,e⟩ := (hl 1).exists
    rw [← e,map_one]
  · intro x y
    obtain ⟨P,e,a,b⟩ := ((hl (x*y)).and ((hl x).and (hl y))).exists
    rw [← e,map_mul,a,b]
  · obtain ⟨P,e⟩ := (hl 0).exists
    rw [← e,map_zero]
  · intro x y
    obtain ⟨P,e,a,b⟩ := ((hl (x+y)).and ((hl x).and (hl y))).exists
    rw [← e,map_add,a,b]

/-- Compact-graph descent. Suppose y in S is determined pointwise over R
(its value is independent of the extension of each point). Then actually
it lies in R. S will contain solutions that aren't known a priori to vary
locally constantly in the point. -/
theorem Stone.descend [TopologicalSpace Z] {pt : Z → R →+* k}
    (stone : Stone pt) (f : R →+* S)
    (p : Nat.Primes) (recur : ∀ y : S, Recur p y)
    (eval : Z → S →+* k)
    (compat : ∀ P, (eval P).comp f = pt P)
    (sep : ∀ x y, (∀ P, eval P x = eval P y) → x = y)
    (y : S)
    (unique : ∀ P (g : S →+* k), g.comp f = pt P → g y = eval P y) :
    ∃ x, f x = y := by
  have lc : IsLocallyConstant fun P => eval P y := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro P
    apply mem_iff_ultrafilter.mpr
    intro u h
    obtain ⟨limit,hl⟩ := ultralimit p recur eval u
    suffices e : limit y = eval P y from (hl y).mono fun _ h' => h'.trans e
    apply unique
    refine RingHom.ext fun x => ?_
    have eq := ((IsLocallyConstant.iff_eventually_eq _).mp (stone.lc x) P).filter_mono h
    obtain ⟨Q,e,e'⟩ := ((hl (f x)).and eq).exists
    rw [RingHom.comp_apply, ← e, ← RingHom.comp_apply, compat, e']
  obtain ⟨x,e⟩ := stone.onto _ lc
  exact ⟨x, sep _ _ (fun P => (DFunLike.congr_fun (compat P) x).trans (e P))⟩

end Lantern

end BSDSpec.Timepiece.Recognition

end OAI.NumberTheory.BirchSwinnertonDyer
