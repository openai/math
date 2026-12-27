module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Zigzag.Tubes
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Freely adjoining a mark
-/

@[expose] public noncomputable section

/-!
## Tensor tools
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

instance (X : Tube p) : Module.IsTorsionFree ℤ X.R := by
  constructor
  intro r hr
  have ne : (r : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hr.ne_zero
  have e := congrArg (padicHom p X.R) (PadicInt.unitCoeff_spec ne)
  rw [map_intCast, map_mul, map_pow, map_natCast] at e
  have h : IsRegular (r : X.R) := e.symm ▸
    (((PadicInt.unitCoeff ne).isUnit.map (padicHom p X.R)).isRegular.mul (X.regular.pow _))
  intro x y eq
  dsimp only at eq
  rw [zsmul_eq_mul, zsmul_eq_mul] at eq
  exact h.left eq

lemma flat_reg (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S]
    {x : R} (hx : IsRegular x) :
    IsRegular (algebraMap R S x) :=
  isLeftRegular_iff_isRegular.mp
    (IsSMulRegular.of_flat (S := S) (show IsSMulRegular R x from hx.left))

open scoped TensorProduct

abbrev join (R S : Type) [CommRing R] [CommRing S] := R ⊗[ℤ] S

def inl : R →+* join R S := algebraMap R _

def inr : S →+* join R S := Algebra.TensorProduct.includeRight.toRingHom

lemma mul_lr (x : R) (y : S) : inl x * inr y = x ⊗ₜ[ℤ] y := by
  change (x ⊗ₜ[ℤ] (1 : S)) * ((1 : R) ⊗ₜ[ℤ] y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma join_reg (X Y : Tube p) : IsRegular (p : join X.R Y.R) := by
  simpa using flat_reg (join X.R Y.R) X.regular

lemma join_lift (f : R →+* T) (g : S →+* T) :
    ∃ h : join R S →+* T, h.comp inl = f ∧ h.comp inr = g := by
  let h := Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all _ _)
  refine ⟨h.toRingHom, RingHom.ext fun x => ?_, RingHom.ext fun y => ?_⟩
  · change h (x ⊗ₜ[ℤ] 1) = f x
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  · change h (1 ⊗ₜ[ℤ] y) = g y
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

lemma join_ext {f g : join R S →+* T}
    (l : f.comp inl = g.comp inl) (r : f.comp inr = g.comp inr) : f = g := by
  apply RingHom.ext
  intro x
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | tmul x y =>
    rw [← mul_lr, map_mul, map_mul]
    exact congrArg₂ _ (DFunLike.congr_fun l x) (DFunLike.congr_fun r y)

abbrev P (p : Nat.Primes) (R : Type) [CommRing R] : Ideal R := Ideal.span {(p : R)}

lemma cast_zero_qt {I : Ideal R} (hp : (p : R) ∈ I) : (p : R ⧸ I) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk I)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

lemma p_mem : (p : R) ∈ P p R := Ideal.mem_span_singleton_self _

lemma p_reg {x : R} (hx : Pair (p : R) x) :
    IsRegular (Ideal.Quotient.mk (P p R) x) := by
  refine isLeftRegular_iff_isRegular.mp ?_
  intro a b eq
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  dsimp only at eq
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub,
    Ideal.mem_span_singleton] at eq
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hx.mod _ eq))

lemma spread (hp : (p : S) = 0) (f : R →+* S) {x : R} (hx : Pair (p : R) x) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T) (g : R →+* T) (r : T →+* S),
      r.comp i = RingHom.id S ∧ r.comp g = f ∧ IsRegular (g x) := by
  let K := R ⧸ P p R
  let : Algebra (ZMod p) K := ZMod.algebra' _ _ (ringChar.dvd (cast_zero_qt p_mem))
  let : Algebra (ZMod p) S := ZMod.algebra' _ _ (ringChar.dvd hp)
  let T := K ⊗[ZMod p] S
  let F : K →+* S := Ideal.Quotient.lift _ f fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_natCast, hp, zero_mul]
  let G : K →ₐ[ZMod p] S := { F with
    commutes' := DFunLike.congr_fun
      (Subsingleton.elim (F.comp (algebraMap (ZMod p) K)) (algebraMap _ S)) }
  let r := Algebra.TensorProduct.lift G (AlgHom.id (ZMod p) S) (fun _ _ => Commute.all _ _)
  refine ⟨T, _, Algebra.TensorProduct.includeRight.toRingHom,
    (algebraMap K T).comp (Ideal.Quotient.mk _), r.toRingHom, RingHom.ext fun y => ?_,
    RingHom.ext fun a => ?_, flat_reg (R := K) T (p_reg hx)⟩
  · change r (1 ⊗ₜ[ZMod p] y) = y
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  · change r (Ideal.Quotient.mk (P p R) a ⊗ₜ[ZMod p] 1) = f a
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

lemma regular_test {I : Ideal R} (g : R →+* T) (r : T →+* R ⧸ I)
    (e : r.comp g = Ideal.Quotient.mk I) (kernel : I ≤ RingHom.ker g)
    {x : R} (reg : IsRegular (g x)) :
    RegularMod x I := by
  intro a ha
  have : g x * g a = g x * 0 := by rw [← map_mul, mul_zero]; exact kernel ha
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← e, RingHom.comp_apply, reg.left this, map_zero]

end BSD.P4.Disk.Zigzag

end

/-!
## Freely adjoining a point: equations
-/

section

open BSD.Common BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes}

@[ext] structure Ansatz (X : Tube p) (R : Type) [CommRing R] where
  a : X.R →+* R
  b : (Start p).R →+* R
  t : W p R

namespace Ansatz

variable {X : Tube p} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def map (f : R →+* S) (v : Ansatz X R) : Ansatz X S :=
  ⟨f.comp v.a, f.comp v.b, WittVector.map f v.t⟩

lemma map_map (v : Ansatz X R) (g : S →+* T) (f : R →+* S) :
    (v.map f).map g = v.map (g.comp f) := rfl

variable (v : Ansatz X R) (x : Mark X)

def d : W p R := WittVector.map v.a X.d

abbrev d₀ := gh 0 v.d

def left : W p R := WittVector.map v.a (WittVector.map x.r (eqn p))

def right : W p R := WittVector.map v.b (eqn p)

def err : W p R := v.right - v.left x * (v.t + 1)

def rel : ℕ → R := (v.err x).coeff

lemma map_d₀ (f : R →+* S) : (v.map f).d₀ = f v.d₀ := gh_map f 0 v.d

lemma map_err (f : R →+* S) : (v.map f).err x = WittVector.map f (v.err x) := by
  rw [err, err, map_sub, map_mul, map_add, map_one]; rfl

lemma map_rel (f : R →+* S) (n : ℕ) : (v.map f).rel x n = f (v.rel x n) := by
  rw [rel, map_err]; rfl

lemma d₀_eq : v.d₀ = v.a (gh 0 X.d) := gh_map _ _ _

lemma left_assoc : Associated (v.left x) v.d := x.assoc.map (WittVector.map v.a)

lemma van_left (h : v.d₀ = 0) : gh 0 (v.left x) = 0 :=
  ((v.left_assoc x).map (gh 0)).eq_zero_iff.mpr h

lemma rel_zero (h : v.d₀ = 0) : v.rel x 0 = v.b (gh 0 (eqn p)) := by
  rw [rel, ← gh0, err, map_sub, map_mul, van_left _ _ h, zero_mul, sub_zero, right, gh_map]

private lemma eqneg (hp : (p : R) = 0) (f : AInf p →+* R)
    (h : gh 0 (WittVector.map f (eqn p)) = 0) :
    WittVector.map f (eqn p) = -p := by
  rw [gh_map, gh_eqn₀, map_sub, map_natCast, hp, sub_zero] at h
  rw [eqn, map_sub, te, WittVector.map_teichmuller, h, WittVector.teichmuller_zero,
    map_natCast, zero_sub]

lemma rel_succ (hp : (p : R) = 0) (h : v.d₀ = 0) (e : v.b (gh 0 (eqn p)) = 0) (n : ℕ) :
    v.rel x (n+1) = v.t.coeff n ^ p.val := by
  have l : v.left x = -p := eqneg hp (v.a.comp x.r) (van_left _ _ h)
  have r : v.right = -p := eqneg hp v.b (by rw [gh_map, e])
  have E : v.err x = v.t * p := by rw [err, l, r]; ring
  nontriviality R
  have : CharP R p := (CharP.charP_iff_prime_eq_zero p.2).mpr hp
  rw [rel, E, WittVector.mul_charP_coeff_succ]

lemma kernel_both (f : R →+* S) :
    ideal v.d ≤ RingHom.ker f ↔ (p : S) = 0 ∧ (v.map f).d₀ = 0 := by
  rw [map_d₀, ideal, both, Ideal.span_le]
  simp [Set.insert_subset_iff]

abbrev depth (n : ℕ) := before (v.rel x) n ⊔ ideal v.d

lemma depth_zero : v.depth x 0 = ideal v.d := by rw [depth, before_zero, bot_sup_eq]

lemma kernel_depth (f : R →+* S) (n : ℕ) :
    v.depth x (n+1) ≤ RingHom.ker f ↔
      (p : S) = 0 ∧ (v.map f).d₀ = 0 ∧ (v.map f).b (gh 0 (eqn p)) = 0 ∧
        ∀ m < n, (v.map f).t.coeff m ^ p.val = 0 := by
  rw [depth, sup_le_iff, kernel_both]
  constructor
  · rintro ⟨e, hp, h⟩
    have val (m) (hm : m < n+1) : (v.map f).rel x m = 0 := by
      rw [map_rel]
      exact e (rel_before _ hm)
    have hv := val 0 (Nat.zero_lt_succ _)
    rw [rel_zero _ _ h] at hv
    refine ⟨hp, h, hv, fun m hm => ?_⟩
    rw [← rel_succ _ x hp h hv, val m.succ (Nat.succ_lt_succ hm)]
  · rintro ⟨hp, h, hv, hh⟩
    refine ⟨Ideal.span_le.mpr ?_, hp, h⟩
    rintro _ ⟨m, (hm : m < n+1), rfl⟩
    change f _ = 0
    rw [← map_rel]
    cases m with
    | zero => rwa [rel_zero _ _ h]
    | succ m => rw [rel_succ _ _ hp h hv, hh _ (Nat.lt_of_succ_lt_succ hm)]

lemma err_zero : v.err x = 0 ↔ ∀ n, v.rel x n = 0 := by
  simp [rel, WittVector.ext_iff]

lemma kernel_rel (f : R →+* S) :
    relations (v.rel x) ≤ RingHom.ker f ↔ (v.map f).err x = 0 := by
  simp [relations, Ideal.span_le, Set.range_subset_iff, err_zero, map_rel]

lemma map_ok {v : Ansatz X R} {x : Mark X} (e : v.err x = 0) (f : R →+* S) :
    (v.map f).err x = 0 := by rw [map_err, e, map_zero]

lemma right_assoc (e : v.err x = 0) [IsAdicComplete (ideal v.d) R] :
    Associated v.right v.d := by
  have j := IsAdicComplete.le_jacobson_bot (ideal v.d)
  have nil : (v.t.coeff 0)^p.val ∈ ideal v.d := by
    let f := Ideal.Quotient.mk (ideal v.d)
    have ⟨hp, h⟩ := (kernel_both v f).mp (by simp [f])
    have hv := (err_zero _ _).mp (map_ok e f)
    have hb := hv 0
    rw [rel_zero _ _ h] at hb
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact (rel_succ _ x hp h hb 0).symm.trans (hv 1)
  have u : IsUnit (v.t+1) := unit_of_coeff (j (left_mem _ _)) (by
    rw [map_add, map_one, gh0]
    simpa using Ideal.mem_jacobson_bot.mp ((Ideal.isRadical_jacobson ⊥) ⟨_, j nil⟩) 1)
  refine Associated.trans (Associated.symm ?_) (left_assoc v x)
  exact ⟨u.unit, (sub_eq_zero.mp e).symm⟩

lemma fill {Y : Tube p} (a : Hom X Y) (b : Mark Y) :
    ∃ v : Ansatz X Y.R, v.a = a.r ∧ v.b = b.r ∧ v.err x = 0 := by
  obtain ⟨c, hc⟩ := ((a.comp x).assoc.trans b.assoc.symm).dvd
  refine ⟨⟨a.r, b.r, c-1⟩, rfl, rfl, sub_eq_zero.mpr ?_⟩
  dsimp only; rw [sub_add_cancel]
  exact hc

lemma unique {Y : Tube p} {v w : Ansatz X Y.R} {x : Mark X}
    (asc : Associated v.d Y.d) (e : v.err x = 0) (e' : w.err x = 0)
    (a : v.a = w.a) (b : v.b = w.b) : v = w := by
  have reg : IsRegular (v.left x) := by
    obtain ⟨u, h⟩ := ((v.left_assoc x).trans asc).symm
    rw [← h]; exact Y.reg_d.mul u.isUnit.isRegular
  refine Ansatz.ext a b (add_right_cancel (b := 1) <| reg.left ?_)
  dsimp only
  rw [← sub_eq_zero.mp e, left, a, ← left, ← sub_eq_zero.mp e', right, right, b]

end Ansatz

end BSD.P4.Disk.Zigzag

end

/-!
## Freely adjoining a point: raw ring
-/

section

open BSD.Common BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

namespace Ansatz

variable {p : Nat.Primes} {X : Tube p} {R : Type} [CommRing R]

structure Raw (v : Ansatz X R) : Prop where
  regular : IsRegular (p : R)
  lift {S : Type} [CommRing S] (w : Ansatz X S) : ∃ f : R →+* S, v.map f = w
  ext {S : Type} [CommRing S] {f g : R →+* S} : v.map f = v.map g → f = g

lemma raw (X : Tube p) :
    ∃ (R : Type) (_ : CommRing R) (v : Ansatz X R), Raw v := by
  let S := join X.R (Start p).R
  let C : S →+* MvPolynomial ℕ S := MvPolynomial.C
  let v : Ansatz X (MvPolynomial ℕ S) :=
    ⟨C.comp inl, C.comp inr, WittVector.mk _ MvPolynomial.X⟩
  refine ⟨_, _, v, ?_, ?_, ?_⟩
  · have J : IsRegular (p : S) := join_reg X (Start p)
    have h := flat_reg (MvPolynomial ℕ S) J
    rw [map_natCast] at h; exact h
  · intro T _ w
    obtain ⟨g, ha, hb⟩ := join_lift w.a w.b
    let f := MvPolynomial.eval₂Hom g w.t.coeff
    have ec : f.comp C = g := MvPolynomial.eval₂Hom_comp_C ..
    refine ⟨f, Ansatz.ext ?_ ?_ (WittVector.ext fun n => ?_)⟩
    · rw [← ec] at ha; exact ha
    · rw [← ec] at hb; exact hb
    · change f (MvPolynomial.X n) = _
      simp [f]
  · intro T _ f g eq
    exact MvPolynomial.ringHom_ext' (join_ext (congrArg a eq) (congrArg b eq))
      (fun n => congrArg (fun w => w.t.coeff n) eq)

lemma raw_test {v : Ansatz X R} (h : Raw v) (z : R) (I : Ideal R)
    (test : ∀ {S : Type} [CommRing S] (f : R →+* S), I ≤ RingHom.ker f →
      ∃ (T : Type) (_ : CommRing T) (r : T →+* S) (w : Ansatz X T), w.map r = v.map f ∧
        ∀ g : R →+* T, v.map g = w → I ≤ RingHom.ker g ∧ IsRegular (g z)) :
    RegularMod z I := by
  obtain ⟨T, _, r, w, eq, H⟩ := test (Ideal.Quotient.mk I) (by simp)
  obtain ⟨g, e⟩ := h.lift w
  exact regular_test g r (h.ext (by rwa [← map_map, e])) (H _ e).1 (H _ e).2

variable {S T : Type} [CommRing S] [CommRing T]

lemma back (w : Ansatz X S) {i : S →+* T} {r : T →+* S} (h : r.comp i = RingHom.id S) :
    (w.map i).map r = w := by rw [map_map, h]; rfl

lemma zero_of (hp : (p : S) = 0) (i : S →+* T) : (p : T) = 0 := by simpa using congrArg i hp

lemma kernel_P (f : R →+* S) : P p R ≤ RingHom.ker f ↔ (p : S) = 0 := by
  simp [P, Ideal.span_le]

variable {v : Ansatz X R} (h : Raw v)
include h

lemma raw_pair (flat : X.Flat) : Pair (p : R) v.d₀ := by
  suffices RegularMod v.d₀ (P p R) from
    ⟨h.regular, by simpa [RegularMod, P, Ideal.mem_span_singleton] using this⟩
  apply raw_test h
  intro S _ f hp
  rw [kernel_P] at hp
  obtain ⟨T, _, i, a', r, hi, ha, hreg⟩ := spread hp (v.map f).a flat
  have hb := congrArg b (back (v.map f) hi)
  have ht := congrArg t (back (v.map f) hi)
  refine ⟨T, _, r, {(v.map f).map i with a := a'}, Ansatz.ext ha hb ht, ?_⟩
  intro g e
  rw [kernel_P, ← map_d₀, e, d₀_eq]
  exact ⟨zero_of hp i, hreg⟩

lemma raw_first (x : Mark X) : RegularMod (v.rel x 0) (v.depth x 0) := by
  rw [depth_zero]
  apply raw_test h
  intro S _ f he
  obtain ⟨hp, hd⟩ := (kernel_both v f).mp he
  obtain ⟨T, _, i, b', r, hi, hb, hreg⟩ := spread hp (v.map f).b eqn_pair
  let w := {(v.map f).map i with b := b'}
  have ha := congrArg a (back (v.map f) hi)
  have ht := congrArg t (back (v.map f) hi)
  refine ⟨T, _, r, w, Ansatz.ext ha hb ht, ?_⟩
  intro g e
  have hz : w.d₀ = 0 := ((v.map f).map_d₀ i).trans (by rw [hd, map_zero])
  rw [kernel_both, ← map_rel, e, rel_zero _ _ hz]
  exact ⟨⟨zero_of hp i, hz⟩, hreg⟩

lemma raw_step (x : Mark X) (n : ℕ) :
    RegularMod (v.rel x (n+1)) (v.depth x (n+1)) := by
  apply raw_test h
  intro S _ f he
  obtain ⟨hp, hd, hb, ht⟩ := (kernel_depth v x f n).mp he
  let i : S →+* Polynomial S := Polynomial.C
  let r := Polynomial.evalRingHom ((v.map f).t.coeff n)
  let w := {(v.map f).map i with t := WittVector.mk _ fun m =>
    if m = n then Polynomial.X else i ((v.map f).t.coeff m)}
  refine ⟨_, _, r, w, ?_, ?_⟩
  · have H := back (v.map f) (show r.comp i = RingHom.id S by ext; simp [r, i])
    have ha := congrArg a H
    have hb := congrArg b H
    refine Ansatz.ext ha hb (WittVector.ext fun m => ?_)
    change r (if m = n then _ else _) = _
    by_cases hmn : m = n <;> simp [hmn, r, i]
  · intro g e
    rw [kernel_depth, ← map_rel, e]
    have dp := zero_of hp i
    have d : w.d₀ = 0 := ((v.map f).map_d₀ i).trans (by rw [hd, map_zero])
    have b : w.b (gh 0 (eqn p)) = 0 := show i ((v.map f).b _) = 0 by rw [hb, map_zero]
    rw [rel_succ _ _ dp d b]
    have hw (m) : w.t.coeff m = if m = n then Polynomial.X else i ((v.map f).t.coeff m) := rfl
    refine ⟨⟨dp, d, b, ?_⟩, ?_⟩
    · intro m lt
      rw [hw, _root_.ite_eq_right lt.ne, ← map_pow, ht m lt, map_zero]
    · rw [hw, _root_.ite_eq_left rfl]; exact Polynomial.isRegular_X.pow _

lemma raw_kosz (flat : X.Flat) (x : Mark X) :
    KoszMod (p : R) v.d₀ (relations (v.rel x)) :=
  (kosz (raw_pair h flat)).relations fun
    | 0 => raw_first h x
    | n+1 => raw_step h x n

end Ansatz

end BSD.P4.Disk.Zigzag

end

/-!
## Freely adjoining a point: completion
-/

section

open BSD.Common BSD.Common.Hodge

namespace BSD.P4.Disk.Zigzag

variable {p : Nat.Primes} {X : Tube p}

namespace Ansatz

variable {R S : Type} [CommRing R] [CommRing S]

structure Pre (x : Mark X) (v : Ansatz X R) : Prop where
  kosz : Kosz (p : R) v.d₀
  ok : v.err x = 0
  lift {S : Type} [CommRing S] {w : Ansatz X S} : w.err x = 0 → ∃ f : R →+* S, v.map f = w
  ext {S : Type} [CommRing S] {f g : R →+* S} : v.map f = v.map g → f = g

lemma pre (flat : X.Flat) (x : Mark X) :
    ∃ (R : Type) (_ : CommRing R) (v : Ansatz X R), Pre x v := by
  obtain ⟨A, _, v, h⟩ := raw X
  let q := Ideal.Quotient.mk (relations (v.rel x))
  refine ⟨_, _, v.map q, ?_, ?_, ?_, ?_⟩
  · rw [map_d₀, ← map_natCast q]
    exact (raw_kosz h flat x).quotient
  · exact (kernel_rel ..).mp (by simp [q])
  · intro S _ w eq
    obtain ⟨f, rfl⟩ := h.lift w
    exact ⟨Ideal.Quotient.lift _ f ((kernel_rel ..).mpr eq), rfl⟩
  · intro S _ f g eq
    rw [map_map, map_map] at eq
    exact RingHom.ext fun z => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun (h.ext eq) a

lemma ideal_map (v : Ansatz X R) (f : R →+* S) :
    (ideal v.d).map f = ideal (v.map f).d := map_ideal ..

lemma map_ideal_eq (v : Ansatz X R) {Y : Tube p} {f : R →+* Y.R}
    (asc : Associated (v.map f).d Y.d) :
    (ideal v.d).map f = Y.I := by
  rw [ideal_map]
  exact both_eq (asc.map (gh 0))

lemma finish_pair (v : Ansatz X R) (kosz : Kosz (p : R) v.d₀) (f : R →+* S)
    (hf : Finish (ideal v.d) (ideal (v.map f).d) f) :
    Pair (p : S) (v.map f).d₀ := by
  have h : Finish (both (p : R) v.d₀) (both (f p) (f v.d₀)) f := by
    rw [map_natCast, ← map_d₀]
    exact hf
  rw [← map_natCast f, map_d₀]
  have := h.complete
  exact (kosz.almost.finish h).pair

end Ansatz

/-- Adjoin a marking to a flat marked tube. -/
lemma free (flat : X.Flat) (x : Mark X) :
    ∃ (Z : Tube p) (a : Hom X Z) (b : Mark Z), Z.Flat ∧
      ∀ (Y : Tube p) (f : Hom X Y) (g : Mark Y),
        ∃! h : Hom Z Y, h.comp a = f ∧ h.comp b = g := by
  obtain ⟨R, _, v, h⟩ := Ansatz.pre flat x
  obtain ⟨S, _, i, hi⟩ := finish (ideal v.d) (fg_both ..)
  let w := v.map i
  rw [v.ideal_map] at hi
  have := hi.complete
  have hp := v.finish_pair h.kosz i hi
  let Z := flatTube w.d hi.complete hp
  have ok : w.err x = 0 := Ansatz.map_ok h.ok _
  let a : Hom X Z := ⟨w.a, Associated.refl _⟩
  let b : Mark Z := ⟨w.b, w.right_assoc x ok⟩
  refine ⟨Z, a, b, hp, fun Y f g => ?_⟩
  obtain ⟨u, ua, ub, eu⟩ := Ansatz.fill x f g
  have ud : Associated u.d Y.d := by rw [Ansatz.d, ua]; exact f.assoc
  obtain ⟨t, et⟩ := h.lift eu
  obtain ⟨k, ek⟩ := hi.ring_extend (v.map_ideal_eq (f := t) (by rwa [et])).le
  have ku : w.map k = u := (v.map_map ..).trans (by rw [ek, et])
  let m : Hom Z Y := ⟨k, show Associated (w.map k).d _ from ku.symm ▸ ud⟩
  rw [← ku] at ua ub
  refine ⟨m, ⟨Hom.ext ua, Hom.ext ub⟩, ?_⟩
  rintro l ⟨la, lb⟩
  have same : w.map l.r = w.map m.r :=
    Ansatz.unique l.assoc (Ansatz.map_ok ok _) (Ansatz.map_ok ok _)
      ((congrArg Hom.r la).trans ua.symm) ((congrArg Hom.r lb).trans ub.symm)
  have eq : l.r.comp i = m.r.comp i := h.ext same
  exact Hom.ext (RingHom.ext (hi.ext (respects l.map_I.le) (respects m.map_I.le)
    (DFunLike.congr_fun eq)))

end BSD.P4.Disk.Zigzag

end

end OAI.NumberTheory.BirchSwinnertonDyer
