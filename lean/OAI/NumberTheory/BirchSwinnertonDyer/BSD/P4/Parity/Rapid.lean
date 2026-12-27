module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Unfold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.NoEscape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFrac
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
# Parity products of rapid families

The rapid condition is preserved by close lattice changes.
Parity products of rapid families are admissible.
See `Quote` for comparing their rationalizations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.CategoryTheory CategoryTheory Limits Category Probe SharedCat P3 Vol
open scoped ENNReal

local notation:max "F" p:max => Frac.functor (some p)
local notation:max "Q" p:max => Frac.obj (some p)

variable {P : Probe.{0}} {p : ℕ}

/-- Price of multiplication by p. -/
abbrev toll (p : ℕ) (X : P.RAb) := (cokernel (p • 𝟙 X)).entropy

section

variable {X Y : P.RAb}

lemma toll_bin (p : ℕ) (s : BinSum X Y) : toll p s.pt = toll p X + toll p Y :=
  (elen_iso ((s.image (Adic.Red.functor p)).iso (.std ..))).trans (elen_biprod ..)

lemma tf_of_mono (f : X ⟶ Y) [Mono f] (h : Mono (p • 𝟙 Y)) :
    Mono (p • 𝟙 X) := by
  apply mono_of_mono_fac (h := f ≫ (p • 𝟙 Y)) (f:=f)
  simp

lemma tf_sub (h : Frac.IsLocal (some p) X) (U : Subobject X) : Mono (p • 𝟙 (U:P.RAb)) :=
  tf_of_mono U.arrow (by have : IsIso (p • 𝟙 X) := h 0; infer_instance)

variable [P.Saturated]

lemma tf_adm (ht : Mono (p • 𝟙 X)) (hc : LCCompact X) (hf : toll p X ≠ ⊤) :
    Adm p X :=
  ⟨⟨hc, .of_isZero (isZero_kernel_of_mono _), hf⟩, hc.lc_frac hf⟩

omit [P.Saturated] in
private lemma comp_p (hX : Adm p X) :
    Comparable ((F p).map (p • 𝟙 X)) :=
  ⟨hX, hX, by simpa using invert_scale p X 1⟩

lemma toll_index (hX : Adm p X) [Mono (p • 𝟙 X)] :
    toll p X = ENNReal.ofReal (index ((F p).map (p • 𝟙 X))) := by
  rw [index_map (comp_p hX), RAb.entropy_eq_zero.mpr (isZero_kernel_of_mono _),
    ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal hX.finite_cokernel]

lemma toll_eq {f : Q p X ⟶ Q p Y} (h : Comparable f)
    (x : Mono (p • 𝟙 X)) (y : Mono (p • 𝟙 Y)) :
    toll p X = toll p Y := by
  rw [toll_index h.left, toll_index h.right]
  congr 1
  rw [← add_left_inj (index f), ← index_comp (comp_p h.left) h,
    add_comm, ← index_comp h (comp_p h.right)]
  simp

omit [P.Saturated] in
lemma tf_pow (h : Mono (p • 𝟙 X)) (n : ℕ) : Mono (p^n • 𝟙 X) := by
  induction n with
  | zero => simp; infer_instance
  | succ n ih =>
    rw [pow_succ, mul_smul, ← id_comp (p • 𝟙 X), ← Preadditive.nsmul_comp]
    infer_instance

lemma adm_of_close {U V : Subobject X} (t : Mono (p • 𝟙 X))
    (hu : Adm p (U:P.RAb)) {a b : ℕ}
    (h : Adic.scale p a U ≤ V) (k : Adic.scale p b V ≤ U) :
    Adm p (V:P.RAb) := by
  rw [Adic.scale_nat] at h k
  change Subobject.MapsTo _ _ _ at h k
  have := tf_pow t b
  refine hu.of_exact (.of_finite ?_) (ExactPair.cokernel k.restrict)
  have : (p^(b+a) • 𝟙 (U:P.RAb)) ≫ 𝟙 _ = h.restrict ≫ k.restrict := by
    rw [comp_id, ← cancel_mono U.arrow, assoc, k.restrict_arrow, ← assoc, h.restrict_arrow]
    simp [pow_add, mul_smul]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hu.finite_cokernel)
    ((price_coker_le this).trans (price_coker_power_le ..))
end

section

variable {X : ℤ → P.RAb}

lemma scale_tot (p : ℕ) (X : ℤ → P.RAb) (i : ZMod 2) :
    p • 𝟙 (tot X i) = tot.map (fun n => p • 𝟙 (X n)) i := by apply tot.ext; intros; simp

lemma tf_tot (h : ∀ n, Mono (p • 𝟙 (X n))) (i : ZMod 2) :
    Mono (p • 𝟙 (tot X i)) := by
  rw [scale_tot]
  exact tot.mono_map _ h i

variable [P.Saturated]

lemma entropy_tot_le (X : ℤ → P.RAb) (i : ZMod 2) :
    (tot X i).entropy ≤ ∑' n, (X n).entropy := by
  rw [entropy_tot]
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : Idx i => (n : ℤ)) Subtype.val_injective (fun n => (X n).entropy)

lemma toll_tot_le (p : ℕ) (X : ℤ → P.RAb) (i : ZMod 2) :
    toll p (tot X i) ≤ ∑' n, toll p (X n) := by
  have e := tot.exact_map (i:=i) (fun n => ExactPair.cokernel (p • 𝟙 (X n)))
  have := tot.epi_map (i:=i) (fun n => cokernel.π (p • 𝟙 (X n))) (by intro; infer_instance)
  rw [←scale_tot] at e
  exact le_of_eq_of_le (RAb.entropy_iso
    ((cokernelIsCokernel _).coconePointUniqueUpToIso e.isCokernel)) (entropy_tot_le _ _)

end

variable {R : ℤ → P.RAb} {U V : ∀ n, Subobject (R n)}

/-- Slot lattices. -/
def split (s : Paired.Sums R) (B : ∀ n, Subobject (R n)) : Jars s :=
  fun n => (s n).subobj (B (n-1)) (B n)

lemma Speed.summable (h : Speed p R) : ∑' n, toll p (R n) < ⊤ := by
  simpa using h (fun _ => 1) (.const ..)

lemma Speed.shift (h : Speed p R) : Speed p (fun n => R (n-1)) := by
  intro b hb
  change ∑' n, (b n:ℝ≥0∞) * toll p (R (n-1)) < ⊤
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq]
  simp
  apply h (fun n => b (n+1))
  refine Bound.Poly.trans ?_ (hb.comp (·+1))
  simp
  exact (Bound.Poly.refl _).add (.const ..)

lemma Speed.bin {S} (h : Speed p R) (g : Speed p S)
    (s : ∀ n, BinSum (R n) (S n)) :
    Speed p (fun n => (s n).pt) := by
  intro b hb
  change ∑' n, (b n:ℝ≥0∞) * toll p (s n).pt < ⊤
  simp_rw [toll_bin, mul_add, ENNReal.tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨h _ hb, g _ hb⟩

abbrev jar (U : ∀ n, Subobject (R n)) := fun n => (U n : P.RAb)

def enter (U : ∀ n, Subobject (R n)) (i : ZMod 2) :
    tot (jar U) i ⟶ tot R i :=
  tot.map (fun n => (U n).arrow) i

instance enter_mono (U : ∀ n, Subobject (R n)) (i : ZMod 2) : Mono (enter U i) :=
  tot.mono_map _ (fun _ => by infer_instance) _

namespace Rapid

lemma tf (h : Rapid p U) (n) : Mono (p • 𝟙 (jar U n)) := tf_sub (h.rational n) _

variable [P.Saturated]

lemma slot (s : Paired.Sums R) (h : Rapid p U) : Rapid p (split s U) :=
  let t n := (s n).subSum (U (n-1)) (U n)
  ⟨fun _ => local_pair _ (h.rational _) (h.rational _),
   fun n => ((h.compact _).biprod (h.compact _)).iso ((BinSum.std ..).iso (t n)),
   fun _ => span_pair _ (h.span _) (h.span _),
   h.speed.shift.bin h.speed t⟩

lemma adm (h : Rapid p U) (n) : Adm p (jar U n) :=
  tf_adm (h.tf n) (h.compact n)
    ((ENNReal.le_tsum n).trans_lt h.speed.summable).ne

lemma lc (h : Rapid p U) (n) : LC (R n) :=
  have := h.span n
  have := (h.rational n).isIso_ι
  (h.adm n).rational.iso (asIso ((F p).map (U n).arrow) ≪≫ (asIso (Frac.ι (some p) (R n))).symm)

lemma total (h : Rapid p U) (i) : Adm p (tot (jar U) i) :=
  tf_adm (tf_tot h.tf i) (.pi (fun _ => h.compact _))
    ((toll_tot_le ..).trans_lt h.speed.summable).ne

lemma replace (h : Rapid p U) (ha : ∀ n, Adm p (jar V n))
    (hs : ∀ n, IsIso ((F p).map (V n).arrow)) : Rapid p V := by
  refine ⟨h.rational, fun n => (ha n).compact, hs, fun b hb => ?_⟩
  have eq (n) : toll p (jar V n)=toll p (jar U n) :=
    have := h.span n
    toll_eq (f := (F p).map (V n).arrow ≫ inv ((F p).map (U n).arrow))
      ⟨ha n, h.adm n, by infer_instance⟩ (tf_sub (h.rational n) _) (h.tf n)
  change ∑' n, (b n:ℝ≥0∞) * toll p (jar V n) < ⊤
  simp_rw [eq]
  exact h.speed b hb
end Rapid

@[reassoc]
lemma enter_π (s : Paired.Sums R) (L : Jars s) (i : ZMod 2) (n hn) :
    enter L i ≫ tot.π _ n hn = test s L n hn :=
  tot.map_π ..

/-- Rapid lattices with polynomial distance bound (away from degree zero). -/
structure Neighbors (p : ℕ) (U V : ∀ n, Subobject (R n)) : Prop where
  left : Rapid p U
  right : Rapid p V
  cost : ∃ b : ℤ → ℕ, Bound.Poly (fun n:ℤ => (n:ℝ)) (fun n => (b n:ℝ)) ∧
    ∀ n, n ≠ 0 → Adic.scale p (b n) (U n) ≤ V n ∧ Adic.scale p (b n) (V n) ≤ U n

variable [P.Saturated]
variable {s : Paired.Sums R} {d : Diff s} {B : ∀ n, Subobject (R n)} {L : Jars s}
  {W : P.RAb} {w : W ⟶ (s 0).pt} {K : CochainComplex P.RAb ℤ} {k : Into s K}

lemma neighbors_split (r : Rapid p B) (a : Adm p W) (mono_w : Mono w)
    (span_w : IsIso ((F p).map w))
    (close : Adic.Close p (fun n : ℤ => (n:ℝ)) L (hollow s B)) :
    Neighbors p (pad s L w) (split s B) := by
  obtain ⟨b, hb, m⟩ := close.big.choose_poly
  have g : ∀ n, n ≠ 0 →
      Adic.scale p (b n) (pad s L w n) ≤ split s B n ∧
      Adic.scale p (b n) (split s B n) ≤ pad s L w n :=
    fun n hn => by simpa [pad, hollow, hn, split] using m n
  have r := r.slot s
  refine ⟨?_, r, b, hb, g⟩
  apply r.replace
  · intro n
    by_cases hn : n=0
    · subst n
      change Adm p (pad s L w 0 : P.RAb)
      rw [pad, Function.update_self, imageSubobject_mono]
      exact a.iso (Subobject.underlyingIso w).symm
    have : IsIso (p • 𝟙 (s n).pt) := r.rational n 0
    exact adm_of_close (by infer_instance) (r.adm n) (g n hn).2 (g n hn).1
  · intro n
    by_cases hn : n=0
    · subst n
      rw [pad, Function.update_self, imageSubobject_mono,
          show (Subobject.mk w).arrow = (Subobject.underlyingIso w).hom ≫ w by simp,
          Functor.map_comp]
      infer_instance
    exact span_le (g n hn).2 (r.span n)

variable (h : Dials p s d B L w K k)

namespace Dials
include h

lemma neighbors : Neighbors p (pad s L w) (split s B) :=
  neighbors_split h.rapid h.adm h.mono_w h.span_w h.close

lemma padded_total (i) : Adm p (jars_tot s (pad s L w) i) :=
  h.neighbors.left.total i

end Dials

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
