module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Basic
public import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.On
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR Arr Ob Slice

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {n : ℕ}

/-- One instance of `SpectOn`, at endpoints `a ≤ b`. -/
def SpectBetween (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (a b : C.Cut) : Prop :=
  ∀ M Z, P.full*a ≤ M → M ≤ P.full*b → (∀ j, P.full*a ≤ Z j) → (∀ j, Z j ≤ P.full*b) →
    |len (spectSlice T P D K a b M Z) - len (spectSlice T P D K' a b M Z)| ≤ r*(len b - len a)

variable [C.Ab] [C.Biexact]
variable {T P : C.Ob} {D : C.Cut} {K K' : Fin n → C.Cut} {r : ℝ}
          (d : D ≤ (T*P).full) (k : ∀ j, K j ≤ T.full) (k' : ∀ j, K' j ≤ T.full) {s : C.Slice}

include d k

omit d k [C.Length] in
private theorem pull_cyl (hs : s.Valid) {X : C.Ob} {U : C.Cut} (u : U ≤ X.full) :
    (X.whole*s).pull (U * s.obj.full) = U*s.hi ⊔ X.full*s.lo := by
  rw [X.valid_whole.pull_mul hs u le_rfl, pull_whole, hs.pull_full, hs.lo_whole_mul,
      inf_eq_left.mpr u]

private theorem spectCut_len (hs : s.Valid) {M : C.Cut} {Z : Fin n → C.Cut}
    (m : M ≤ (P*s.obj).full) (z : ∀ j, Z j ≤ (P*s.obj).full) :
    len (spectSlice T P D K s.lo s.hi ((P.whole*s).pull M) (fun j => (P.whole*s).pull (Z j))) =
    len (spectCut T P D K s.obj M Z) + len ((T*P).full * s.lo) := by
  have hs' := P.valid_whole.mul hs
  have hs'' := (T*P).valid_whole.mul hs
  have f : T.Flat := by wt
  rw [← hs.lo_whole_mul, ← hs''.len_pull (spectCut_le (K := K) (M := M) (Z := Z)
      (X := s.obj) d)]
  symm
  congr 1
  unfold spectCut spectSlice
  apply spectFold_map hs''.pull_inf
  · rw [hs''.pull_inf, pull_cyl hs d, whole_mul, mul_assoc, hs'.pull_whole_mul f m]
  · intro j
    unfold cross
    rw [hs''.pull_sup, whole_mul, mul_assoc, hs'.pull_whole_mul f (z j)]
    change (T.whole*(P.whole*s)).pull (K j * (P.whole*s).obj.full) ⊔ _ = _
    rw [pull_cyl hs' (k j), sup_assoc,
        sup_eq_right.mpr (mul_le_mul' le_rfl ((P.whole*s).lo_le_pull (Z j))),
        hi_mul, hi_whole]

include k'

theorem spectAt_iff_between (hs : s.Valid) :
    SpectAt T P D K K' r s.obj ↔ SpectBetween T P D K K' r s.lo s.hi := by
  let s' := P.whole*s
  have v : s'.Valid := P.valid_whole.mul hs
  have hi : s'.hi = P.full*s.hi := by simp only [s', hi_mul, hi_whole]
  have lo : s'.lo = P.full*s.lo := hs.lo_whole_mul P
  constructor
  · intro h M Z ml mu zl zu
    rw [← hi] at mu zu
    rw [← lo] at ml zl
    let A := s'.push M
    let B := fun j => s'.push (Z j)
    have a : A ≤ (P*s.obj).full := v.push_le M
    have b : ∀ j, B j ≤ (P*s.obj).full := fun _ => v.push_le _
    have ea : (P.whole*s).pull A = M := v.pull_push ml mu
    have eb : (fun j => (P.whole*s).pull (B j)) = Z := funext fun j => v.pull_push (zl j) (zu j)
    rw [← ea, ← eb, ← hs.rk_obj, spectCut_len d k hs a b, spectCut_len d k' hs a b,
        add_sub_add_right_eq_sub]
    exact h A B a b
  · intro h M Z m z
    have l (U) := lo.ge.trans (s'.lo_le_pull U)
    have u (U) := (s'.pull_le_hi U).trans hi.le
    have h' := h _ (fun j => s'.pull (Z j)) (l M) (u M) (fun j => l (Z j)) (fun j => u (Z j))
    unfold s' at h'
    rw [spectCut_len d k hs m z, spectCut_len d k' hs m z,
        add_sub_add_right_eq_sub, ← hs.rk_obj] at h'
    exact h'

theorem SpectOn.atSlice (hs : s.Valid) (h : SpectOn T P D K K' r s.host) :
    SpectAt T P D K K' r s.obj :=
  (spectAt_iff_between d k k' hs).mpr (h _ _ s.lo_le_hi hs.hi_le)

omit d k k' in
theorem SpectBound.on (h : SpectBound T P D K K' r) (Y : C.Ob) :
    SpectOn T P D K K' r Y := by
  intro a b ab hb
  have sb := (spectAt_iff_between h.d_le h.k_le h.k'_le (Y.valid_slice a b)).mp (h.atObj _)
  rw [lo_slice ab hb, hi_slice hb] at sb
  exact sb

theorem spectBound_of_on_slice (A : Set C.Ob)
    (cover : ∀ X, ∃ s : C.Slice, s.Valid ∧ s.host ∈ A ∧ s.obj = X)
    (h : ∀ Y ∈ A, SpectOn T P D K K' r Y) :
    SpectBound T P D K K' r := by
  refine ⟨d, k, k', fun X => ?_⟩
  obtain ⟨s, hs, hy, rfl⟩ := cover X
  exact (h _ hy).atSlice d k k' hs

theorem spectBound_of_on (A : Set C.Ob)
    (cover : ∀ X : C.Ob, ∃ Y ∈ A, ∃ lo hi f, lo ≤ hi ∧ hi ≤ Y.full ∧
              (f :ₒ Y.cell lo hi ⟶ X) ∧ f.Iso)
    (h : ∀ Y ∈ A, SpectOn T P D K K' r Y) :
    SpectBound T P D K K' r := by
  apply spectBound_of_on_slice d k k' A _ h
  intro X
  obtain ⟨Y, hy, lo, hi, f, _, _, hf, i⟩ := cover X
  let s := Y.slice lo hi
  have v : s.Valid := Y.valid_slice lo hi
  change f :ₒ s.obj ⟶ X at hf
  refine ⟨⟨s.host, s.mid, X, s.i, f ⊚ s.p⟩, ⟨v.i, ?_, v.mono, ?_⟩, hy, rfl⟩
  · exact hf.comp v.p
  · exact i.epi.comp v.epi (by wt)

end OAI.NumberTheory.BSD.RADCOM.Sheet
