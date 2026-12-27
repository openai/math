module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import Mathlib.NumberTheory.Padics.RingHoms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Char

/-!
# Crystalline columns in pinned slots

If the exponent pin of depth N kills and if a crystalline vector
has a column up to order N (`Clear`), one gets a map on the slot.
Taking a crystalline basis, multiplying by one high enough power
of p puts us in this situation; in the crystalline case, we also
get inverse rows up to this scaling. The power of p is uniform in

* the sensor (even its arity)
* the slot

since it comes from integral representatives, chosen before even
fixing the coefficient precision of the sensor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P4

open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}

open MatRep Filter

namespace Primary

/-- Crystalline periods at p. -/
abbrev DC (A : Primary) (p : Nat.Primes) := (A.obj.localRep p).DC

/-- Having integral representatives at cutoff c through order N. -/
abbrev Clear (A : Primary) (p : Nat.Primes) (c : ℝ) (N : ℕ) (v : A.DC p) : Prop :=
  (A.obj.localRep p).Clear c N v

variable (A : Primary) (p : Nat.Primes)

private lemma dr : (A.obj.localRep p).IsDR :=
  (A.height_spec.localRep p).isDR

lemma clear_zero (c) (N) : A.Clear p c N 0 := (dr A p).clear_zero

lemma eventually_clear (c) (N) (v) :
    ∀ᶠ k : ℕ in atTop, A.Clear p c N ((p : ℚ_[p])^k • v) :=
  (dr A p).eventually_clear c N v

end Primary

open LegTwist

namespace Sense

variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} {a : J ↪ I} {x y : I}
variable {ps qs : List (Cut (STw p I))} {t t' : STw p I}

/-- Scalar masks. -/
abbrev masking : S.Masking 1 := S.reel.base

/-- Masks on primary insertions. -/
abbrev maskingIns (A : Primary) (x : I) (c : ℝ) : S.Masking (A.printAt x c) :=
  S.reel.ins A x c

/-- The period column. Valid for v clear with any N for which the
slot floods. The definition does not depend on a choice of N. -/
@[no_expose]
def flash (ps : List (Cut (STw p I))) (A : Primary) (x : I) (c : ℝ) (v : A.DC p) :
    S.slot 1 ps ⟶ S.slot (A.printAt x c) ps :=
  S.reel.beam ps A x c <| Classical.epsilon fun u =>
    ∃ N, S.Flood ps x N ∧ (A.obj.localRep p).Shines c N v u

variable {A : Primary} {c : ℝ} {v w : A.DC p} {N : ℕ}

lemma flash_eq (h : S.Flood ps x N)
    {u} (hu : (A.obj.localRep p).Shines c N v u) :
    S.flash ps A x c v = S.reel.beam ps A x c u := by
  unfold flash
  let P (u) := ∃ n, S.Flood ps x n ∧ (A.obj.localRep p).Shines c n v u
  obtain ⟨n,k,hs⟩ := Classical.epsilon_spec (show ∃ u, P u from ⟨_, _, h, hu⟩)
  rcases le_total N n with l|l
  · exact S.reel.beam_congr h _ _ ((hs.mono l).unique hu)
  · exact S.reel.beam_congr k _ _ (hs.unique (hu.mono l))


@[reassoc]
lemma res_flash (k : S.Restr ps qs) (h : S.Flood ps x N) (hv : A.Clear p c N v) :
    S.res 1 k ≫ S.flash qs A x c v = S.flash ps A x c v ≫ S.res (A.printAt x c) k := by
  obtain ⟨u,hu⟩ := hv
  rw [S.flash_eq h hu, S.flash_eq (h.res k) hu]
  exact S.reel.res_beam h.moored k A c u

@[reassoc]
lemma res_flash_app (k : S.Restr ps qs) (h : S.Flood ps x N) (hv : A.Clear p c N v) (t) :
    (S.res 1 k).app t ≫ (S.flash qs A x c v).app t =
      (S.flash ps A x c v).app t ≫ (S.res (A.printAt x c) k).app t :=
  NatTrans.congr_app (S.res_flash k h hv) t

lemma twine_flash (hp : S.Lit 1 ps a) (ht : t.leg = 0)
    (h : S.Flood ps x N) (hv : A.Clear p c N v) :
    (S.masking.mask ps a t).Twine ((S.maskingIns A x c).mask ps a t)
      ((S.flash ps A x c v).app t) := by
  obtain ⟨u,hu⟩ := hv
  rw [S.flash_eq h hu]
  exact S.reel.twine_beam h.moored _ _ _ hp ht

lemma flash_zero (h : S.Moored ps x) (A : Primary) (c : ℝ) :
    S.flash ps A x c 0 = 0 := by
  obtain ⟨N,h⟩ := h
  rw [S.flash_eq h (Shines.zero (Primary.dr A p)), map_zero]

lemma flash_add (h : S.Flood ps x N) (hv : A.Clear p c N v) (hw : A.Clear p c N w) :
    S.flash ps A x c (v+w) = S.flash ps A x c v + S.flash ps A x c w := by
  obtain ⟨u,hu⟩ := hv
  obtain ⟨u',hu'⟩ := hw
  rw [S.flash_eq h hu, S.flash_eq h hu', S.flash_eq h (hu.add hu'), map_add]

lemma flash_neg (h : S.Flood ps x N) (hv : A.Clear p c N v) :
    S.flash ps A x c (-v) = -S.flash ps A x c v := by
  obtain ⟨u,hu⟩ := hv
  rw [S.flash_eq h hu, S.flash_eq h hu.neg, map_neg]

lemma flash_scale (h : S.Flood ps x N) (hv : A.Clear p c N v) (k : ℕ) :
    S.flash ps A x c ((p : ℚ_[p])^k • v) = (p.val^k : ℕ) • S.flash ps A x c v := by
  obtain ⟨u,hu⟩ := hv
  rw [S.flash_eq h hu, S.flash_eq h (hu.scale k), ← map_nsmul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

lemma beam_smul (u : A.obj.ι → Mist p) (z : ℤ_[p]) :
    S.reel.beam ps A x c (algebraMap _ (Mist p) z • u) =
      z.appr S.n • S.reel.beam ps A x c u := by
  rw [← sub_eq_zero, ← map_nsmul, ← map_sub, ← Nat.cast_smul_eq_nsmul (Mist p), ← sub_smul,
    ← map_natCast (algebraMap ℤ_[p] (Mist p)), ← map_sub]
  obtain ⟨e,he⟩ := Ideal.mem_span_singleton.mp (z.appr_spec S.n)
  rw [he,map_mul,mul_smul,map_pow,map_natCast,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul]
  exact ((S.charBoundObj.functor _).functor _).nsmul _

lemma flash_smul (h : S.Flood ps x N) (hv : A.Clear p c N v) (z : ℤ_[p]) :
    S.flash ps A x c ((z : ℚ_[p]) • v) = z.appr S.n • S.flash ps A x c v := by
  obtain ⟨u,hu⟩ := hv
  rw [S.flash_eq h hu, S.flash_eq h (hu.smul z)]
  exact S.beam_smul _ _

end Sense

namespace Primary

/-- Cleared isomorphism at all sensor windows in range. -/
lemma eventually_pan_flash {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : Primary) (p : Nat.Primes) (h : (A.obj.localRep p).IsCris)
    (c : ℝ) (N : ℕ) (b : Module.Basis κ ℚ_[p] (A.DC p)) :
    ∀ᶠ k : ℕ in atTop, (∀ i, A.Clear p c N ((p : ℚ_[p])^k • b i)) ∧
      ∀ {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
      (S : Sense R p I) {ps x} (_ : S.Flood ps x N),
        Foam.Pan (p.val^(2*k)) (fun i => S.flash ps A x c ((p : ℚ_[p])^k • b i)) := by
  filter_upwards [eventually_shines_basis N b h (dr A p) c] with k hk
  obtain ⟨M,L,m,f,g⟩ := hk
  refine ⟨fun i => (m i).clear, ?_⟩
  intro R _ I _ _ S ps x h
  simp only [fun i => S.flash_eq h (m i)]
  exact S.reel.pan_beam h A c (L := L) (by rwa [Nat.cast_pow]) (by rwa [Nat.cast_pow])

end Primary

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
