module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Frame
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Canon

/-!
# Arithmetic control of sections
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand

open AG AG.Space CategoryTheory Curve

variable {X Y : Space KB} [X.Group] [X.GalStable] [Y.Group] [Y.GalStable]

/-- Section with field control and a log bound; good primes cost nothing. -/
structure Paid (E : Curve) (ok : NF → Prop) (L : Line X) (s : X.Fn) (c : ℝ) : Prop where
  mem : s ∈ L.sects
  field {F} (hF : ok F) : s.Over F
  size {r} (v : Abs r) (x) : L.size v s x ≤ allowance E r c

namespace Paid

variable {E : Curve} {ok : NF → Prop} {L M : Line X} {s t : X.Fn} {a b : ℝ}

lemma restrict {ok' : NF → Prop} (h : Paid E ok L s a) (f : ∀ F, ok' F → ok F) :
    Paid E ok' L s a :=
  ⟨h.mem, fun hF => h.field (f _ hF), h.size⟩

lemma mul (h : Paid E ok L s a) (k : Paid E ok M t b) :
    Paid E ok (L+M) (s*t) (a+b) where
  mem := Line.mul_mem h.mem k.mem
  field hF := (h.field hF).mul (k.field hF)
  size v x := by
    rw [Line.size_mul, allowance_add]
    exact mul_le_mul (h.size v x) (k.size v x)
      (Line.size_nonneg ..) (allowance_pos ..).le

lemma pow (h : Paid E ok L s a) (n : ℕ) :
    Paid E ok (n • L) (s^n) (n*a) where
  mem := Line.pow_mem h.mem n
  field hF := (h.field hF).pow n
  size v x := by
    rw [Line.size_pow, allowance_nsmul]
    exact pow_le_pow_left₀ (Line.size_nonneg ..) (h.size v x) _

lemma prod {ι : Type*} {S : Finset ι} {L : ι → Line X} {s : ι → X.Fn} {a : ι → ℝ}
    (h : ∀ i ∈ S, Paid E ok (L i) (s i) (a i)) :
    Paid E ok (∑ i ∈ S, L i) (∏ i ∈ S, s i) (∑ i ∈ S, a i) where
  mem := Line.prod_mem _ _ (fun i hi => (h i hi).mem)
  field hF := Fn.Over.prod fun i hi => (h i hi).field hF
  size v x := by
    rw [Line.size_prod, allowance_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => Line.size_nonneg ..) (fun i hi => (h i hi).size v x)

variable [X.ProperConnected] [Y.ProperConnected] [X.ValProper] [Y.ValProper]

lemma comap (h : Paid E ok L s a) (hc : L.Canonical) {f : Y ⟶ X}
    (hf : f.Additive) (hf' : ∀ F, f.Over F) :
    Paid E ok (L.pull f) (f.comap s) a where
  mem := Line.comap_mem _ _ h.mem
  field hF := (h.field hF).comap (hf' _)
  size v x := by rw [hc.size_pull hf]; exact h.size ..

lemma convert [X.GalStableGroup] (h : Paid E ok L s a)
    (hr : (M-L).Ready 0) (ho : ∀ F, (M-L).Over F) :
    Paid E ok M ((M-L).canon 0 * s) a where
  mem := hr.canon_mul_mem_iff.mpr h.mem
  field hF := ((ho _).canon .zero).mul (h.field hF)
  size v x := by rw [hr.size_canon_mul]; exact h.size ..

lemma shift_box {ι : Type}
    {L M : Line (Box E ι)} {s} {w : HMat ι}
    (h : Paid E ok L s a) (hL : Tracks L w) (hM : Tracks M w) :
    Paid E ok M ((M-L).canon 0 * s) a :=
  h.convert (hL.ready hM) (fun _ => hM.field.sub hL.field)

lemma basic [BandBasis] [BandAPI] [WidthRank]
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) (k) :
    Paid E ok (sheet E d) ((boxFrame E d).sec k) (price E d) :=
  ⟨(equipped E d hd).spans.sec_mem k, fun _ => (equipped E d hd).field.sec_over k,
   fun v x => ((equipped E d hd).loss v).sec k x⟩

end Paid
end OAI.NumberTheory.BSD.RADCOM.Sand
