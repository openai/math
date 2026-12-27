module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Delta
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
import Mathlib.RingTheory.Nilpotent.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Fubini
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close
import Mathlib.Data.Nat.Choose.Factorization
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull


@[expose] public section
noncomputable section

/-!
## Disks in an integral complex, allowing an open end

Build the auxiliary subcomplex used to compute the price in
the unipotent case.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  {A H : ℤ → C} (a : ∀ n, A n ⟶ H n)

private def D (n : ℤ) : H (n-1) ⊞ A n ⟶ H (n+1-1) ⊞ A (n+1) :=
  biprod.snd ≫ a n ≫ eqToHom (by simp) ≫ biprod.inl

private abbrev disk : CochainComplex C ℤ :=
  { CochainComplex.of (fun n => H (n-1) ⊞ A n) (D a) (by intro; simp [D]) with
    X := fun n => H (n-1) ⊞ A n }

private def echo (n : ℤ) : H n ⟶ (disk a).X (n+1) :=
  eqToHom (by simp) ≫ biprod.inl

private lemma next (n : ℤ) : (disk a).d n (n+1) = biprod.snd ≫ a n ≫ echo a n :=
  CochainComplex.of_d _ (D a) n

private instance (n) : Mono (echo a n) := by unfold echo; infer_instance

private lemma exact_echo (m : ∀ n, Mono (a n)) (n : ℤ) :
    ExactPair (echo a n) ((disk a).d (n+1) (n+1+1)) := by
  rw [next,exactPair_comp_mono_iff]
  unfold echo
  rw [exactPair_epi_comp_iff]
  exact (IsSES.biprod_inl ..).toExactPair

private lemma van (m : ∀ n, Mono (a n)) (t : ∀ n ≠ 0, IsIso (a n)) (i : ℤ) (hi : i ≠ 1) :
    IsZero ((disk a).homology i) := by
  obtain ⟨n,rfl⟩ : ∃ n, i=n+1 := ⟨i-1, by omega⟩
  have := t n (by omega)
  rw [← exactAt_iff_isZero_homology, exactAt_iff' _ n _ (n+1+1) (by simp) (by simp)]
  have e : ExactPair ((disk a).d n (n+1)) ((disk a).d (n+1) (n+1+1)) := by
    rw [next,exactPair_epi_comp_iff,exactPair_epi_comp_iff]
    exact exact_echo a m n
  exact e.exact

private lemma base (m : ∀ n, Mono (a n)) (z : a 0 = 0) :
    ∃ u : H 0 ⟶ (disk a).cycles 1, IsIso (u ≫ (disk a).homologyπ 1) ∧
      u ≫ (disk a).iCycles 1 = echo a 0 := by
  have d : (disk a).d 0 (0+1) = 0 := by rw [next,z,zero_comp,comp_zero]
  have := (disk a).isIso_homologyπ 0 1 (by simp) d
  let e := (exact_echo a m 0).isKernel
  let k := (disk a).cyclesIsKernel 1 (0+1+1) (by simp)
  let u : H 0 ≅ (disk a).cycles 1 := e.conePointUniqueUpToIso k
  exact ⟨u.hom, inferInstance, e.conePointUniqueUpToIso_hom_comp k .zero⟩

variable {V : CochainComplex C ℤ}
  (x : ∀ n, A n ⟶ V.X n)
  (y : ∀ n, H n ⟶ V.X (n+1))
  (dy : ∀ n, y n ≫ V.d (n+1) (n+1+1) = 0)
  (dx : ∀ n, x n ≫ V.d n (n+1) = a n ≫ y n)

include dy dx in
private lemma motor :
    ∃ f : disk a ⟶ V,
      (∀ n, echo a n ≫ f.f (n+1) = y n) ∧ (∀ n, biprod.inr ≫ f.f n = x n) := by
  have p (m : ℤ) :
      ∃ g : (disk a).X m ⟶ V.X m, biprod.inr ≫ g = x m ∧
        ∀ n (e : n+1=m), echo a n ≫ eqToHom (congrArg _ e) ≫ g =
          y n ≫ eqToHom (congrArg _ e) := by
    obtain ⟨n,rfl⟩ : ∃ n, m=n+1 := ⟨m-1, by omega⟩
    refine ⟨biprod.desc (eqToHom (by simp) ≫ y n) (x _), by simp, ?_⟩
    intro i e
    obtain rfl : i=n := by omega
    simp [echo]
  choose f r l using p
  have s n : echo a n ≫ f (n+1) = y n := by simpa using l _ n rfl
  refine ⟨{ f := f, comm' := ?_ }, s, r⟩
  rintro m _ rfl
  obtain ⟨n,rfl⟩ : ∃ n, m=n+1 := ⟨m-1, by omega⟩
  rw [next,assoc,assoc,s]
  apply biprod.hom_ext'
  · rw [biprod.inl_snd_assoc, zero_comp]
    rw [← cancel_epi (eqToHom (show H n = H (n+1-1) by simp)), ← assoc, ← echo,
      ← assoc, s, dy, comp_zero]
  · rw [← assoc, r, biprod.inr_snd_assoc, dx]

section
variable {L X Y T U Q : C} {a : L ⟶ X} {b : X ⟶ T}
  {c : L ⟶ Y} {d : Y ⟶ U} {f : X ⟶ Y} {g : T ⟶ U}
  (e : IsSES a b) (e' : IsSES c d)
  (ca : a ≫ f = c) (bd : f ≫ d = b ≫ g)
  (mono : Mono g)
include e e' ca bd mono

private lemma mono_mid : Mono f := by
  have := e.mono
  have := e'.mono
  apply (ExactPair.kernel _).mono_iff.mpr
  have z : kernel.ι f ≫ b = 0 := by
    rw [← cancel_mono g, assoc, ← bd, kernel.condition_assoc, zero_comp, zero_comp]
  have t : e.lift _ z = 0 := by
    rw [← cancel_mono c, ← ca, ← assoc, e.lift_f, kernel.condition, zero_comp]
  rw [← e.lift_f _ z,t,zero_comp]

private lemma quo_mid {q : Y ⟶ Q} (s : IsSES f q) :
    ∃ r : U ⟶ Q, IsSES g r := by
  have := e.epi
  have := e'.epi
  have := s.epi
  let r := e'.desc q (by rw [← ca, assoc, s.zero, comp_zero])
  have w : d ≫ r = q := e'.g_desc ..
  have ep : Epi r := epi_of_epi_fac w
  have z : g ≫ r = 0 := by
    rw [← cancel_epi b, ← assoc, ← bd, assoc, w, s.zero, comp_zero]
  have desc {B} (k : U ⟶ B) (hk : g ≫ k = 0) : f ≫ d ≫ k = 0 := by
    rw [← assoc,bd,assoc,hk,comp_zero]
  have fac {B} (k : U ⟶ B) (hk : g ≫ k = 0) : r ≫ s.desc _ (desc _ hk) = k := by
    rw [← cancel_epi d, ← assoc, w, s.g_desc]
  exact ⟨r, .of_isCokernel z (CokernelCofork.IsColimit.ofπ _ _ (fun _ hk => s.desc _ (desc _ hk)) fac
    (fun _ hk _ t => (cancel_epi r).mp (t.trans (fac _ hk).symm))), mono, ep⟩
end

private def out (n : ℤ) : (disk a).X (n+1) ⟶ H n := biprod.fst ≫ eqToHom (by simp)

private lemma out_ses (n : ℤ) : IsSES biprod.inr (out a n) :=
  (IsSES.biprod_inr ..).of_iso (Iso.refl _) (Iso.refl _)
    (eqToIso (by simp)) (by simp) (by simp [out])

variable {U : ℤ → C}
  (u : ∀ n, V.X (n+1) ⟶ U n)
  (se : ∀ n, IsSES (x (n+1)) (u n))
  (pivot : ∀ n, Mono (y n ≫ u n))

private lemma col (n : ℤ) {f : (disk a).X (n+1) ⟶ V.X (n+1)}
    (l : echo a n ≫ f = y n)
    (r : biprod.inr ≫ f = x (n+1)) (z : x (n+1) ≫ u n = 0) :
    f ≫ u n = out a n ≫ y n ≫ u n := by
  apply biprod.hom_ext'
  · rw [← l]; simp [echo,out]
  · rw [← assoc,r,z]; simp [out]

include dx dy se pivot

/-- The disk subcomplex, its open end and its quotients. -/
private lemma engine
    (m : ∀ n, Mono (a n)) (t : ∀ n ≠ 0, IsIso (a n)) (z : a 0 = 0) :
    ∃ (K : CochainComplex C ℤ) (f : K ⟶ V) (w : H 0 ⟶ K.cycles 1),
      Mono f ∧ IsIso (w ≫ K.homologyπ 1) ∧
      w ≫ K.iCycles 1 ≫ f.f 1 = y 0 ∧
      (∀ n ≠ 1, IsZero (K.homology n)) ∧
      ∀ n, ∃ q : U n ⟶ (cokernel f).X (n+1), IsSES (y n ≫ u n) q := by
  obtain ⟨f,l,r⟩ := motor a x y dy dx
  have s n := col a x y u n (l n) (r (n+1)) (se n).zero
  have mf : Mono f := by
    apply mono_of_mono_f
    intro i; obtain ⟨n,rfl⟩ : ∃ n, i=n+1 := ⟨i-1, by omega⟩
    exact mono_mid (out_ses a n) (se n) (r _) (s n) (pivot n)
  obtain ⟨w,e,i⟩ := base a m z
  refine ⟨_,f,w,mf,e,?_,van a m t,fun n => ?_⟩
  · rw [← assoc,i]
    exact l 0
  · exact quo_mid (out_ses a n) (se n) (r _) (s n) (pivot n)
      ((IsSES.cokernel f).map (eval _ _ _))

end BSD.P4.Renewal


namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}

open Subobject

section iterate
variable (hp : p.Prime)
include hp

private lemma coeff (a b j : ℕ) (h : a+j ≤ b) (hj : j ≠ 0) (hk : j ≤ p^b) :
    p^a ∣ (p^b).choose j := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne',
    Nat.factorization_choose_prime_pow hp hk hj]
  have := Nat.factorization_lt p hj
  omega

omit hp
variable {X : P.RAb} {S : Subobject X} {a : ℕ}

private lemma pow_scale {f : End X} (h : MapsTo (p^a • f) S S) (k : ℕ) :
    MapsTo (p^(a*k) • f^k) S S := by
  induction k with
  | zero => simpa [End.one_def] using MapsTo.id S
  | succ k ih =>
    have t : MapsTo ((p^(a*k) • f^k) * (p^a • f)) S S := h.comp ih
    rwa [smul_mul_assoc, mul_smul_comm, ← mul_smul, ← pow_add, ← pow_succ, ← Nat.mul_succ] at t

include hp in
private lemma high (f : End X) (nil : IsNilpotent (f-1))
    (h : MapsTo (p^a • f) S S) :
    ∃ b : ℕ, MapsTo (f^(p^b)) S S := by
  have u : MapsTo (p^a • (f - 1) : End X) S S := by
    rw [smul_sub]
    exact h.sub ((MapsTo.id _).nsmul _)
  obtain ⟨k, hk⟩ := nil
  let b := a*k+k
  refine ⟨b, ?_⟩
  rw [← sub_add_cancel f 1, (Commute.one_right _).add_pow]
  refine Finset.sum_induction _ (fun g : End X => MapsTo g S S) (fun _ _ => MapsTo.add)
    (.zero ..) (fun j hj => ?_)
  rw [one_pow, mul_one, ← nsmul_eq_mul']
  rcases eq_or_ne j 0 with rfl | e
  · rw [pow_zero]; exact (MapsTo.id _).nsmul _
  rcases le_total k j with le|le
  · rw [pow_eq_zero_of_le le hk, smul_zero]; exact .zero ..
  obtain ⟨d,r⟩ := coeff hp (a*j) b j (Nat.add_le_add (Nat.mul_le_mul_left a le) le)
    e (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [r, mul_comm, mul_smul]
  exact (pow_scale u j).nsmul d

-- Alternate between End X and X ⟶ X.
set_option backward.isDefEq.respectTransparency false

private lemma sq_pow {Y : P.RAb} {f : End X} {g : End Y} {u : X ⟶ Y}
    (sq : f ≫ u = u ≫ g) (k : ℕ) :
    (f^k) ≫ u = u ≫ (g^k) := by
  induction k with
  | zero => simp [End.one_def]
  | succ k ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, assoc, ih, ← assoc, sq, assoc]

lemma uni_iso {f : End X} (nil : IsNilpotent (f-1)) : IsIso f :=
  (isUnit_iff_isIso _).mp (by simpa using nil.isUnit_one_add)

private lemma restrict {f : End X} (nil : IsNilpotent (f-1)) (k : ℕ)
    (h : MapsTo (f^k) S S) :
    IsIso h.restrict := by
  have t : IsNilpotent (f^k-1) := by
    rw [← mul_geom_sum]
    refine Commute.isNilpotent_mul_right (Commute.sum_right _ _ _ (fun i _ => ?_)) nil
    exact ((Commute.refl f).sub_left (Commute.one_left _)).pow_right _
  let g : End (S:P.RAb) := h.restrict
  have sq : (g-1 : End _) ≫ S.arrow = S.arrow ≫ (f^k-1 : End _) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, End.one_def, End.one_def,
      id_comp, comp_id, show g = h.restrict from rfl, h.restrict_arrow]
  obtain ⟨d,w⟩ := t
  apply uni_iso (f := g)
  refine ⟨d, ?_⟩
  apply (cancel_mono S.arrow).mp
  rw [sq_pow sq, w, comp_zero, zero_comp]

private lemma pow_iso (f : End X) [IsIso f] (k : ℕ) : IsIso (f^k) :=
  (isUnit_iff_isIso _).mp (((isUnit_iff_isIso f).mpr inferInstance).pow k)

private lemma maps {S T : Subobject X} {f : End X} {g : (S:P.RAb) ⟶ (T:P.RAb)}
    (sq : g ≫ T.arrow = S.arrow ≫ f) : MapsTo f S T := by
  rw [mapsTo_iff_zero, ← assoc, ← sq]
  simp

private lemma inv_maps {f : End X} [IsIso f] (h : MapsTo f S S)
    [IsIso h.restrict] : MapsTo (inv f) S S := by
  apply maps (g := inv h.restrict)
  rw [← cancel_epi h.restrict, IsIso.hom_inv_id_assoc,
    ← assoc, h.restrict_arrow, assoc, IsIso.hom_inv_id, comp_id]

private lemma back {f : End X} [IsIso f] {T : Subobject X} {k : ℕ}
    (h : MapsTo (p^a • f) S S) (clear : MapsTo (p^a • 𝟙 X) T S)
    (w : MapsTo (f^(k+1)) S S) [IsIso w.restrict] :
    MapsTo (p^(a+a*k) • inv f) T S := by
  have := pow_iso f (k+1)
  have t := (clear.comp (pow_scale h k)).comp (inv_maps w)
  have eq : (f^k) ≫ inv (f^(k+1)) = inv f := by
    rw [← cancel_epi f, ← assoc, ← End.mul_def _ f, ← pow_succ,
      IsIso.hom_inv_id, IsIso.hom_inv_id]
  rwa [Preadditive.nsmul_comp, id_comp, Preadditive.nsmul_comp, Preadditive.nsmul_comp,
    eq, ← mul_smul, ← pow_add] at t

local notation:max "♭" => CategoryTheory.Functor.map (Frac.functor (some p))
variable [P.Saturated]

private lemma translation (ad : Adm p (S:P.RAb)) (span : IsIso (♭ S.arrow))
    {f : End X} [IsIso f] {k : ℕ}
    (w : MapsTo (f^(k+1)) S S) [IsIso w.restrict] :
    logDet (♭ f) = 0 := by
  have lc := ad.rational.iso (asIso (♭ S.arrow))
  have t (n : ℕ) : logDet (♭ (f^n)) = n*logDet (♭ f) := by
    induction n with
    | zero => simp [End.one_def, lc.logDet_id]
    | succ n ih =>
      have := pow_iso f n
      rw [pow_succ', End.mul_def, Functor.map_comp, lc.logDet_comp, ih,
        Nat.cast_succ, add_mul, one_mul]
  have u := congrArg (fun g => logDet (♭ g)) w.restrict_arrow
  have := pow_iso f (k+1)
  rw [Functor.map_comp, Functor.map_comp, ad.rational.logDet_comp,
    ad.rational.logDet_comp, t] at u
  have v := ad.index_iso w.restrict
  rw [index] at v
  apply (mul_eq_zero.mp (_ : ((k+1:ℕ):ℝ)*_ = 0)).resolve_left (by positivity)
  linarith

variable {R : ℤ → P.RAb} {U V : ∀ n, Subobject (R n)}

include hp in
/-- Compare cost across one lane, if the ambient map is unipotent. -/
lemma Near.iterate (h : Near p U V) (n)
    {φ : End (R n)} (nil : IsNilpotent (φ-1))
    {Z : P.RAb} {f : jar U n ⟶ jar V n} {g : jar V n ⟶ Z} (e : IsSES f g)
    (sq : f ≫ (V n).arrow = (U n).arrow ≫ φ) :
    Quenched p Z ∧ Z.entropy ≠ ⊤ ∧ Z.entropy.toReal = value p (U n) - value p (V n) := by
  have := uni_iso nil
  obtain ⟨a,-,clear⟩ := h.close.2.big.choose_poly
  specialize clear n
  rw [Adic.scale_nat] at clear
  have b := (maps sq).comp clear
  rw [Preadditive.comp_nsmul, comp_id] at b
  obtain ⟨m,w⟩ := high hp φ nil b
  obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero m hp.ne_zero)
  rw [r] at w
  have := restrict nil _ w
  exact ⟨quenched e (twist_power sq _ (back b clear w)),
    h.twist n (translation (h.left.adm n) (h.left.span n) w) e sq⟩

end iterate
end BSD.P4.Renewal

/-!
## Paired slots with unipotent first-to-second blocks
-/

namespace BSD.P4.Renewal

open _root_.CategoryTheory CategoryTheory Category Limits
open Probe SharedCat Parity Strict P3 Vol

variable {P : Probe.{0}} {p : ℕ} {x y : ℝ}

variable {R : ℤ → P.RAb}

/-- Lattice with echoes T and heads H. -/
abbrev weave (s : Paired.Sums R) (T H : ∀ n, Subobject (R n)) : Jars s :=
  fun n => (s n).subobj (T (n-1)) (H n)

abbrev pivotMap (s : Paired.Sums R) (d : Diff s) (n : ℤ) : End (R n) :=
  (s n).inr ≫ d n ≫ Paired.πecho s n

variable {W : P.RAb}

/-- Engine input: split lattice, augmented differential landing
integrally, unipotent pivots. -/
structure Cranked (p : ℕ) (s : Paired.Sums R) (d : Diff s)
    (T H : ∀ n, Subobject (R n)) (w : W ⟶ (s 0).pt)
    (V : CochainComplex P.RAb ℤ) (k : Into s V) : Prop where
  near : Near p H T
  nil (n) : IsNilpotent (pivotMap s d n - 1)
  sq (n) : d n ≫ d (n+1) = 0
  low : IsZero (R (0-1))
  mono (n) : Mono (k n)
  comm (n) : k n ≫ d n = V.d n (n+1) ≫ k (n+1)
  blank : imageSubobject (k 0) = ⊥
  lat (n) : n ≠ 0 → imageSubobject (k n) = weave s T H n
  wire : imageSubobject w = weave s T H 0
  wire_mono : Mono w
  entry : imageSubobject (w ≫ d.column) ≤ imageSubobject (k 1)

variable {T H : ∀ n, Subobject (R n)} {s : Paired.Sums R} {d : Diff s}
  {w : W ⟶ (s 0).pt} {V : CochainComplex P.RAb ℤ} {k : Into s V}

namespace Cranked
open Subobject

private lemma slot {X Y Z : P.RAb} (b : BinSum X Y)
    (D : Subobject X) (E : Subobject Y) (f : Z ⟶ b.pt)
    [Mono f] (h : imageSubobject f = b.subobj D E) :
    ∃ (x : (E:P.RAb) ⟶ Z) (u : Z ⟶ (D:P.RAb)),
      x ≫ f = E.arrow ≫ b.inr ∧ u ≫ D.arrow = f ≫ b.fst ∧ IsSES x u := by
  obtain ⟨e,w⟩ := Near.change f h
  let m := b.subSum D E
  have se : IsSES m.inr m.fst :=
    .of_split m.snd m.inl (by simp) (by simp) (by simp)
      (by rw [add_comm]; exact m.total)
  refine ⟨m.inr ≫ e.inv, e.hom ≫ m.fst, ?_, ?_, se.of_iso (.refl _) e.symm (.refl _)
    (by simp) (by simp)⟩
  · rw [← w, assoc, e.inv_hom_id_assoc]
    exact (b.mapsTo_inr D E).restrict_arrow
  · rw [← w, assoc, assoc,
      show m.fst ≫ D.arrow = _ from (b.mapsTo_fst D E).restrict_arrow]

variable (h : Cranked p s d T H w V k)
include h

private lemma wire_iso :
    ∃ e : W ≅ jar H 0, e.inv ≫ w = (H 0).arrow ≫ (s 0).inr := by
  have := h.wire_mono
  obtain ⟨x,_,xw,-,se⟩ := slot _ _ _ w h.wire
  have := se.isIso_f_iff.mpr (h.low.of_mono (T (0-1)).arrow)
  exact ⟨(asIso x).symm, xw⟩

private lemma place (n) :
    ∃ (A : P.RAb) (a : A ⟶ jar H n) (x : A ⟶ V.X n) (u : V.X n ⟶ jar T (n-1)),
      x ≫ k n = a ≫ (H n).arrow ≫ (s n).inr ∧
      u ≫ (T (n-1)).arrow = k n ≫ (s n).fst ∧ IsSES x u ∧ Mono a ∧
      (n ≠ 0 → IsIso a) ∧ (n = 0 → a = 0) := by
  have := h.mono n
  by_cases hn : n=0
  · subst n
    have : Subsingleton (Subobject (R (0-1))) := subsingleton_of_isZero h.low
    obtain ⟨x,u,t,g,se⟩ := slot (s 0) (T (0-1)) ⊥ (k 0) (by
      rw [h.blank, Subsingleton.elim (T _) ⊥]
      exact (BinSum.subobj_bot _).symm)
    let a := ofLE ⊥ (H 0) bot_le
    exact ⟨_,a,x,u,(by rw [t, ← assoc, ofLE_arrow]),g,se,inferInstance,
      fun e => (e rfl).elim, fun _ => by rw [← cancel_mono (H 0).arrow, ofLE_arrow]; simp⟩
  · obtain ⟨x,u,t,g,se⟩ := slot _ _ _ _ (h.lat n hn)
    exact ⟨_,𝟙 _, x, u, (by rw [id_comp,t]), g,se,inferInstance,
      fun _ => inferInstance, (hn · |>.elim)⟩

private lemma blast (n : ℤ) {A : P.RAb} {a : A ⟶ jar H n} {x : A ⟶ V.X n}
    (t : x ≫ k n = a ≫ (H n).arrow ≫ (s n).inr)
    (iso : n ≠ 0 → IsIso a) :
    ∃ y : jar H n ⟶ V.X (n+1),
      y ≫ k (n+1) = (H n).arrow ≫ (s n).inr ≫ d n := by
  by_cases e : n = 0
  · subst n
    obtain ⟨i,u⟩ := h.wire_iso
    have := h.mono 1
    have q := h.entry
    rw [imageSubobject_mono (k 1), Subobject.image_le_iff] at q
    have f := factorThru_arrow _ _ q
    change ∃ y : _ ⟶ V.X 1, y ≫ k 1 = (H 0).arrow ≫ (s 0).inr ≫ d.column
    refine ⟨i.inv ≫ (Subobject.mk (k 1)).factorThru _ q ≫ (underlyingIso _).hom, ?_⟩
    rw [assoc,assoc, show (underlyingIso _).hom ≫ k 1 = (Subobject.mk (k 1)).arrow by simp, f]
    rw [← assoc,u,assoc]
  · have := iso e
    exact ⟨inv a ≫ x ≫ V.d n (n+1), by
      rw [assoc,assoc,← h.comm,← assoc x,t,assoc a, IsIso.inv_hom_id_assoc,assoc]⟩

variable [P.Saturated]

/-- Disk subcomplex and quotient cost.
Output includes wire compatibility before applying the LES. -/
lemma decomposition (hp : p.Prime) :
    ∃ (K : CochainComplex P.RAb ℤ) (f : K ⟶ V) (u : W ⟶ K.cycles 1),
      Mono f ∧ IsIso (u ≫ K.homologyπ 1) ∧
      u ≫ K.iCycles 1 ≫ f.f 1 ≫ k 1 = w ≫ d.column ∧
      (∀ n ≠ 1, IsZero (K.homology n)) ∧
      Clay p (cokernel f).X (altSum p H T) := by
  choose A a x l t g se ma iso z using h.place
  have _mf := h.mono
  choose y sy using fun n => h.blast n (t n) (iso n)
  have dy n : y n ≫ V.d (n+1) (n+1+1) = 0 := by
    rw [← cancel_mono (k (n+1+1)), assoc, ← h.comm,
      ← assoc, sy, assoc, assoc, h.sq, comp_zero, comp_zero, zero_comp]
  have dx n : x n ≫ V.d n (n+1) = a n ≫ y n := by
    rw [← cancel_mono (k (n+1)), assoc, assoc, ← h.comm,
      ← assoc, t, assoc, assoc, sy]
  let e (n : ℤ) : jar T (n+1-1) ≅ jar T n :=
    eqToIso (congrArg _ (add_sub_cancel_right ..))
  let b n := l (n+1) ≫ (e n).hom
  have seq n : IsSES (x (n+1)) (b n) :=
    (se _).of_iso (.refl _) (.refl _) (e n) (by simp) (by simp [b])
  have sq n : (y n ≫ b n) ≫ (T n).arrow = (H n).arrow ≫ pivotMap s d n := by
    have c : b n ≫ (T n).arrow = k _ ≫ Paired.πecho s n := by
      have ht : (e n).hom ≫ (T n).arrow = (T (n+1-1)).arrow ≫ eqToHom (by simp) :=
        Paired.shift_cast (fun i => (T i).arrow) (add_sub_cancel_right n 1)
      unfold b
      rw [assoc,ht,← assoc, g, assoc]
      rfl
    rw [assoc,c,← assoc,sy,assoc,assoc]
  have mp n : Mono (y n ≫ b n) :=
    have := uni_iso (h.nil n)
    mono_of_mono_fac (sq n)
  obtain ⟨K,f,u,mf,ui,inK,van,pr⟩ :=
    engine a x y dy dx b seq mp ma iso (z _ rfl)
  have cost : Clay p (fun n => (cokernel f).X (n+1)) (-altSum p H T) := by
    apply h.near.delta.clay
    intro n
    obtain ⟨_,r⟩ := pr n
    exact h.near.iterate hp n (h.nil n) r (sq n)
  obtain ⟨i,r⟩ := h.wire_iso
  refine ⟨K,f,i.hom ≫ u,mf,by rw [assoc]; infer_instance,?_,van,?_⟩
  · have z0 : y 0 ≫ k 1 = (H 0).arrow ≫ (s 0).inr ≫ d.column := sy 0
    rw [assoc, ← assoc (K.iCycles 1), ← assoc u, inK]
    erw [z0]
    rw [← assoc (H 0).arrow,
      ← r, assoc, i.hom_inv_id_assoc]
  · simpa using cost.prev

end Cranked
end BSD.P4.Renewal

end OAI.NumberTheory.BirchSwinnertonDyer
