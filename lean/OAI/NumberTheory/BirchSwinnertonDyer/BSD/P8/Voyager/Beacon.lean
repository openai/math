module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Voyager.Logbook
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.StatementsDensity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawLocal
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Conductor Polynomial _root_.Function Function Filter

namespace BSD.P8.Voyager
open Common Shoal

variable {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ}
    {s : Nat.Primes → ℕ → Set Nat.Primes} {p q : Nat.Primes}
    {n : ℕ} {χ : Character q n}

def Clear {k : Type} [Field k] (E : AV k) (n : ℕ) (f : GalAbs k) :=
  ∀ x, E.ρₙ n f x = x → x = 0

def window (E : AV ℚ) (n : ℕ) [NeZero n] : Set (GalAbs ℚ) :=
  {f | cycMod ℚ (2*n) f = 1 ∧ Clear E n f}

structure Beacon (P : Biext E.toGS E.toGS) (y : E.pts ℚ)
    (s : Nat.Primes → ℕ → Set Nat.Primes) : Prop extends Haven P y where
  exists_theta {q : Nat.Primes} {n : ℕ} (χ : Character q n) :
    E.GoodAt (ratPlace q) → ∃ Θ, χ.IsTheta E.spec Θ
  two {p q : Nat.Primes} {n : ℕ} : q ∈ s p n → 2*n ∣ q.val-1
  ready {p q : Nat.Primes} {n : ℕ} : PP p n → 1 < n → q ∈ s p n → Sea P y p q
  glass {p : Nat.Primes} {n : ℕ} [NeZero n] : PP p n → 1 < n → (window E n).Nonempty
  via_frob {p : Nat.Primes} {n : ℕ} [NeZero n] : PP p n → 1 < n → ∀ᶠ q in cofinite,
    q ∈ s p n ↔ (ratPlace q).arithFrob ∈ window E n
  full {p : Nat.Primes} {n : ℕ} [NeZero n] : PP p n → Surjective (fun σ => E.translation n σ (Modn.mk n y))

namespace Beacon

variable (h : Beacon P y s)
include h

theorem character (hq : q ∈ s p n) : Nonempty (Character q n) :=
  Character.nonempty _ _ (h.two hq)

theorem chart (hp : PP p n) (hn : 1 < n) (hq : q ∈ s p n) (χ : Character q n)
    {Θ} (ht : χ.IsTheta E.spec Θ) :
    Chart P y p χ Θ :=
  ⟨h.ready hp hn hq,hp,ht⟩

theorem exists_chart (hp : PP p n) (hn : 1 < n) (hq : q ∈ s p n) (χ : Character q n) :
    ∃ Θ, Chart P y p χ Θ :=
  let ⟨_, ht⟩ := h.exists_theta χ (h.ready hp hn hq).good
  ⟨_,h.chart hp hn hq χ ht⟩

theorem charted (hp : PP p n) (hn : 1 < n) (hq : q ∈ s p n) :
    ∃ χ : Character q n, ∃ Θ, Chart P y p χ Θ :=
  let ⟨χ⟩ := h.character hq
  ⟨χ,h.exists_chart hp hn hq χ⟩

end Beacon

theorem eventually_window (E : AV ℚ) (n : ℕ) [NeZero n] :
    ∀ᶠ q in cofinite, (ratPlace q).arithFrob ∈ window E n ↔
      2*n ∣ q.val-1 ∧ Clear E n (ratPlace q).arithFrob := by
  have big : ∀ᶠ q : Nat.Primes in cofinite, 2*n < q.val :=
    Subtype.val_injective.tendsto_cofinite.eventually (p := (2*n < ·)) (by
      rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop _)
  filter_upwards [big] with q hq
  have nd : ¬ (ratPlace q).p.val ∣ (2*n) :=
    fun hd => hq.not_ge (Nat.le_of_dvd (NeZero.pos _) hd)
  refine and_congr_left' ?_
  rw [Units.ext_iff, cycMod_arithFrob _ nd, ←ZMod.natCast_eq_zero_iff,
      Nat.cast_sub q.prop.one_lt.le, Nat.cast_one, sub_eq_zero]
  rfl

section

variable {k : Type} [Field k] {B : AV k}

theorem clear_geo {f : GalAbs k} : Clear B n f ↔
    ∀ x : B.pts (AlgebraicClosure k), n • x = 0 → f • x = x → x = 0 :=
  ⟨fun h x hx he => congrArg Subtype.val (h ⟨x,hx⟩ (Subtype.ext he)),
    fun h x he => Subtype.ext (h _ x.prop (congrArg Subtype.val he))⟩

theorem clear_pow (hp : PP p n) (hn : 1 < n) (f : GalAbs k) :
    Clear B n f ↔ Clear B p.val f := by
  rw [clear_geo,clear_geo]
  constructor
  · intro h x hx
    apply h x
    obtain ⟨a,ha⟩ := hp.prime_dvd hn
    rw [ha,mul_comm,mul_smul,hx,smul_zero]
  · intro h x hx he
    rcases hp with ⟨a,rfl⟩
    clear hn
    induction a with
    | zero => simpa using hx
    | succ a ih =>
      apply ih
      refine h _ (by rwa [←mul_smul,←pow_succ']) ?_
      rw [smul_comm,he]

end

private theorem modn_one (G : Type) [AddCommGroup G] :
    Nat.card (Modn n G) = 1 ↔ ∀ x : G, ∃ y, n • y = x := by
  rw [Nat.card_eq_one_iff_unique, and_iff_left (by infer_instance),
    subsingleton_iff_forall_eq 0, (Modn.mk_surjective n).forall]
  exact forall_congr' fun x => Modn.mk_eq_zero n x

private theorem modn_prime_one (G : Type) [AddCommGroup G] [Finite G] :
    Nat.card (Modn p.val G) = 1 ↔ ¬ p.val ∣ Nat.card G := by
  rw [Modn.card,Nat.card_eq_one_iff_unique, and_iff_left (by infer_instance),
    subsingleton_iff_forall_eq 0]
  constructor
  · intro h hd
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p.val hd
    have hz := congrArg Subtype.val (h ⟨x,ntors.mem_iff.mpr
      (by rw [←hx]; exact addOrderOf_nsmul_eq_zero x)⟩)
    rw [show x = 0 from hz, addOrderOf_zero] at hx
    exact p.prop.one_lt.ne hx
  · intro h x
    refine Subtype.ext (?_ : x.val = 0)
    by_contra hx
    exact h (addOrderOf_eq_prime (ntors.smul_val x) hx ▸ addOrderOf_dvd_natCard _)

theorem clear_local [NeZero n] (hg : E.GoodAt (ratPlace q)) (hd : n ∣ q.val-1) :
    Clear E n (ratPlace q).arithFrob ↔ ∀ x : E.pts ℚ_[q], ∃ y, n • y = x := by
  obtain ⟨e,_⟩ := E.exists_local_equiv n (ratPlace q) hg (residue_ne_of_dvd q hd)
  rw [←modn_one]
  change _ ↔ Nat.card (Modn n (E.pts (ratPlace q).Completion)) = 1
  rw [Nat.card_congr e.toEquiv,E.card_coin,Nat.card_eq_one_iff_unique,
    and_iff_left (by infer_instance), subsingleton_iff_forall_eq 0]
  exact ⟨fun h x => Subtype.ext (h _ (sub_eq_zero.mp x.prop)),
    fun h x hx => congrArg Subtype.val (h ⟨x, sub_eq_zero.mpr hx⟩)⟩

private theorem div_count_local {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (A : AV F) (hd : (p.val : LocalRes F) ≠ 0) :
    (∀ x : A.pts F, ∃ y, p.val • y = x) ↔
      ¬ p.val ∣ Nat.card (A.special.pts (LocalRes F)) := by
  have a := Modn.map_bijective p.val _ A.localNeron_spec.bijective_points
  have b := A.localNeron.scheme.short_residue p.val hd
  rw [←modn_one]
  rw [←Nat.card_congr (Equiv.ofBijective _ a.1), Nat.card_congr (Equiv.ofBijective _ b.1)]
  exact modn_prime_one (A.special.pts (LocalRes F))

theorem div_count (hd : p.val ∣ q.val-1) :
    (∀ x : E.pts ℚ_[q], ∃ y, p.val • y = x) ↔
      ¬ p.val ∣ Nat.card ((E.locAV (ratPlace q)).special.pts (LocalRes ℚ_[q])) :=
  div_count_local (E.locAV (ratPlace q)) (residue_ne_of_dvd q hd)

theorem clear_count (hp : PP p n) (hn : 1 < n)
    (hg : E.GoodAt (ratPlace q)) (hd : n ∣ q.val-1) :
    Clear E n (ratPlace q).arithFrob ↔
      ¬ p.val ∣ Nat.card ((E.locAV (ratPlace q)).special.pts (LocalRes ℚ_[q])) := by
  have h := (hp.prime_dvd hn).trans hd
  rw [clear_pow hp hn,clear_local hg h,div_count h]

end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
