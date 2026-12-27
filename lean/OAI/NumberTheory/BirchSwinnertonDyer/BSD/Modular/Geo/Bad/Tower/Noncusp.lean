module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TCard.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Tower.RawProof

/-!
# Noncusp criteria for the elliptic family

See [Results](../../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

namespace Tower
open TCard Sheet

variable {q : Nat.Primes}

private lemma obstruct {ξ : (atPrime q).B →+* Sheet q} {x : kq q} (hx : ξ (atPrime q).T = spot x) :
    Obstruct ((atPrime q).E.bc ξ) := by
  obtain ⟨S,s,l,i,h⟩ := TCard.obstruct q ((first q).comp ξ)
    (by rw [RingHom.comp_apply,hx,first_spot]; exact one_ne_zero)
  refine ⟨S,s,l,(DualNum.map i).comp (first q), ?_, ?_, h⟩
  · have : first q q.val = 0 := by rw [map_natCast]; ext <;> simp
    rw [RingHom.comp_apply,this,map_zero]
  · have : (first q (w q))^2 = 0 := by
      ext <;> simp [sq,first_fst,center_w]
    rw [RingHom.comp_apply,← map_pow,this,map_zero]

private lemma by_four (q : Nat.Primes) (n : ℕ) (x : kq q) :
    Fq q ^ n • x = x ^ (q.val ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_smul,ih,kq.smul_Fq, ← pow_mul, pow_succ]

private lemma fourth_eq (q : Nat.Primes) :
    iterateFrobenius (kq q) q 4 = fourth q :=
  RingHom.ext fun x => (iterateFrobenius_def ..).trans (by_four q 4 x).symm

variable {F : Type} [CommRing F] [Algebra ℂ F]
variable {t : Tower q (atPrime q).E (atPrime q).T F}
variable {L : Type} [CommRing L] [Algebra ℂ L] {i : L →ₐ[ℂ] F} {u : L}

private lemma scale (t : Tower q (atPrime q).E (atPrime q).T F) {ξ : (atPrime q).B →+* Sheet q}
    (hs : SS ((atPrime q).E.bc ξ)) : t.CenterScale ((center q).comp ξ) (mult q) := by
  have h := ss_frob q ((center q).comp ξ) hs
  rw [fourth_eq] at h
  obtain ⟨hc,h⟩ := h
  exact ⟨hc,fun P => Subtype.ext (h _)⟩

private lemma sheetAt {x : kq q} (hx : (atPrime q).δ x ≠ 0) :
    ∃ ξ : (atPrime q).B →+* Sheet q, ξ (atPrime q).T = spot x := by
  have hu : IsUnit ((atPrime q).δ (spot x)) := by rw [unit_iff,map_δ,center_spot]; exact hx
  exact ⟨_,(atPrime q).lift_T _ hu⟩

lemma Below.noncusp_all (s : t.Below AllRows i u) {x : kq q} (hx : (atPrime q).δ x ≠ 0) :
    Plain u x := by
  obtain ⟨ξ,hξ⟩ := sheetAt hx
  exact s.plain hξ

lemma Below.noncusp_upper (s : t.Below Upper i u) {x : kq q} (hx : (atPrime q).δ x ≠ 0)
    {a : F →+* F} (ha : t.Scaling a (mult q))
    {op : L →+* L} (hop : a.comp i.toRingHom = i.toRingHom.comp op) :
    Ordinary u x ∨ Line u x op := by
  obtain ⟨ξ,hξ⟩ := sheetAt hx
  by_cases h : SS ((atPrime q).E.bc ξ)
  · exact .inr (s.line hξ (obstruct hξ) h (scale t h) ha hop)
  · exact .inl (s.ordinary hξ (obstruct hξ) h)

private lemma noncusp_cases {R} (hop : ∀ op g, R op g → t.Operator op g)
    {x : kq q} (hx : (atPrime q).δ x ≠ 0) :
    Ordinary t.coord x ∨ x ^ (q.val ^ 4) = x ∧ Full t.coord x R := by
  obtain ⟨ξ,hξ⟩ := sheetAt hx
  by_cases h : SS ((atPrime q).E.bc ξ)
  · right
    refine ⟨?_, t.full hξ (obstruct hξ) h hop⟩
    rw [← by_four]
    have he := DFunLike.congr_fun (scale t h).compat (atPrime q).T
    rw [RingHom.comp_apply,RingHom.comp_apply,hξ,center_spot] at he
    exact he
  · exact .inl (t.ordinary hξ (obstruct hξ) h)

open Polynomial in
lemma noncusp (t : Tower q (atPrime q).E (atPrime q).T F)
    {R} (hop : ∀ op g, R op g → t.Operator op g) :
    ∃ S : Finset (kq q), (∀ x ∈ S, Full t.coord x R) ∧
      ∀ x ∉ S, (atPrime q).δ x ≠ 0 → Ordinary t.coord x := by
  classical
  let f := X^(q.val ^ 4) - X (R := kq q)
  have hf : f ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ (one_lt_pow₀ q.2.one_lt (by decide))
  refine ⟨f.roots.toFinset.filter (fun x => Full t.coord x R),
    fun x hx => (Finset.mem_filter.mp hx).2, fun x hn hx => ?_⟩
  refine (noncusp_cases hop hx).resolve_right (fun ⟨he,hf'⟩ => hn (Finset.mem_filter.mpr ⟨?_,hf'⟩))
  rw [Multiset.mem_toFinset,mem_roots hf]
  simp [f,IsRoot.def,he]

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
