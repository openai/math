module

public import OAI.NumberTheory.BSD.C14.Collision.Spec
public import OAI.NumberTheory.BSD.C14.Collision.Flags

/-!
# Thermal bounds under comparison

Including unit changes and other transfers.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v

variable {σ : Type v} {K : Bank σ} {p : Param} {R : Type} [Fintype R] {m : ℕ}

open Edge

variable {I J : Set (Addr σ)} {x x' y y' : K.X} {r d e : ℝ}

lemma bnd_add (hd : Disjoint I J)
    (hx : K.Over I x) (hy : K.Over J y) (hx' : K.Over I x') (hy' : K.Over J y')
    (h : Bnd x x' r d) (k : Bnd y y' r e) :
    Bnd (cadd x y) (cadd x' y') r (d + e) := by
  refine ⟨h.pos, ?_⟩
  rw [K.displ_add_over hd hx hy hx' hy', add_div]
  exact h.moment.conv k.moment

lemma bnd_move (h : Bnd x y r d) (u : Rename σ) :
    Bnd (K.move u x) (K.move u y) r d :=
  h.of_call_le fun _ => (K.call_move ..).le

lemma bnd_act (h : Bnd x y r d) (g : Gate) : Bnd (K.act g x) (K.act g y) r d :=
  h.of_call_le fun _ => (K.call_act ..).le

lemma bnd_external (hd : Disjoint I J)
    (hx : K.Over I x) (hy : K.Over J y) (hy' : K.Over J y')
    (h : Bnd y y' r d) : Bnd (cadd x y) (cadd x y') r d :=
  h.of_call_le fun _ => (K.call_ext_over hd hx hy hy' _).le

lemma envelope_add (hd : Disjoint I J)
    (hx : K.Over I x) (hy : K.Over J y) (hx' : K.Over I x') (hy' : K.Over J y')
    (h : Envelope x x' d) (k : Envelope y y' e) :
    Envelope (cadd x y) (cadd x' y') (d + e) := by
  constructor
  · intro t ht
    rw [add_div]
    exact bnd_add hd hx hy hx' hy' (h.up ht) (k.up ht)
  · intro t ht
    rw [add_div]
    exact bnd_add hd hx' hy' hx hy (h.down ht) (k.down ht)

lemma envelope_zero : Envelope (0 : K.X) 0 0 := by
  have h : ∀ {t}, 0 < t → Bnd (0 : K.X) 0 t (0/t) :=
    fun ht => by rw [zero_div]; exact Bnd.self K.rate_eq ht 0
  exact ⟨h,h⟩

lemma Envelope.weaken (h : Envelope x y d) (le : d ≤ e) : Envelope x y e :=
  ⟨fun ht => (h.up ht).weaken (div_le_div_of_nonneg_right le ht.le),
   fun ht => (h.down ht).weaken (div_le_div_of_nonneg_right le ht.le)⟩

lemma Envelope.move (h : Envelope x y d) (u : Rename σ) : Envelope (K.move u x) (K.move u y) d :=
  ⟨fun ht => bnd_move (h.up ht) _, fun ht => bnd_move (h.down ht) _⟩

lemma Envelope.act (h : Envelope x y d) (g : Gate) : Envelope (K.act g x) (K.act g y) d :=
  ⟨fun ht => bnd_act (h.up ht) _, fun ht => bnd_act (h.down ht) _⟩

lemma over_zero (K : Bank σ) (I) : K.Over I 0 := lives_zero _

lemma envelope_stack (hd : Disjoint I J)
    (hx : K.Over I x) (hy : K.Over J y) (h : Envelope 0 x d) (k : Envelope 0 y e) :
    Envelope 0 (cadd x y) (d + e) := by
  simpa using envelope_add hd (over_zero K _) (over_zero K _) hx hy h k

lemma envelope_external (hd : Disjoint I J)
    (hx : K.Over I x) (hy : K.Over J y) (h : Envelope 0 y d) :
    Envelope x (cadd x y) d := by
  have h' : Envelope (cadd x 0) (cadd x y) d :=
    ⟨fun ht => bnd_external hd hx (over_zero K _) hy (h.up ht),
     fun ht => bnd_external hd hx hy (over_zero K _) (h.down ht)⟩
  simpa using h'

/-! ## Transfers through the comparison -/

variable {twins : R → R → Prop} {w : Finset ℕ} {n : ℕ} {f g : R → K.X}

namespace Comparison

variable (P : Comparison K twins w n)

lemma centered (hf : Inputs K twins w f) (h : ∀ r, len (f r) = 0) :
    len (P.lam f) = 0 := by
  rw [P.trace hf]
  simp [h]

lemma call_le (hf : Inputs K twins w f) (hg : Inputs K twins w g) (s : ℝ) :
    call (P.lam f) (P.lam g) s ≤ 𝔼 t, call (f t) (g t) s := by
  simp only [call_left, gap_eq_sup, ← P.cash hg, Finset.expect_sub_distrib]
  have hj := (hg.shift (-s)).sup hf
  rw [← P.trace hf, ← P.trace hj]
  exact sub_le_sub (len_mono (sup_le
    (P.mono (hg.shift _) hj (fun _ => le_sup_left))
    (P.mono hf hj (fun _ => le_sup_right)))) le_rfl

section
variable [Nonempty R]

lemma dist_sq_le (hf : Inputs K twins w f) (hg : Inputs K twins w g)
    (h : ∀ t, dist (f t) (g t) ^ 2 ≤ d) : dist (P.lam f) (P.lam g) ^ 2 ≤ d :=
  Bnd.sqdist_le_of_avg_calls (P.call_le hf hg) (P.call_le hg hf) h

lemma bnd (hf : Inputs K twins w f) (hg : Inputs K twins w g)
    (h : ∀ t, Bnd (f t) (g t) r d) : Bnd (P.lam f) (P.lam g) r d :=
  Bnd.of_avg_calls (P.call_le hf hg) h

lemma envelope (hf : Inputs K twins w f) (hg : Inputs K twins w g)
    (h : ∀ t, Envelope (f t) (g t) d) : Envelope (P.lam f) (P.lam g) d :=
  ⟨fun hr => P.bnd hf hg fun t => (h t).up hr,
   fun hr => P.bnd hg hf fun t => (h t).down hr⟩

/-- Root-to-join cost via joins inside the sectors. -/
lemma peak_transfer {ι : Type*} [Fintype ι] [Nonempty ι] {y : ι → R → K.X}
    (hf : Inputs K twins w f) (hy : ∀ i, Inputs K twins w (y i))
    (h : ∀ t, Bnd (f t) (peak fun i => y i t) r d) :
    Bnd (P.lam f) (peak fun i => P.lam (y i)) r d := by
  have hj : Inputs K twins w (fun t => peak fun i => y i t) :=
    ⟨fun t => peak_ind (fun a b => a.sup b) (fun i => (hy i).step t),
     fun e => congrArg peak (funext fun i => (hy i).eq_of e)⟩
  exact (P.bnd hf hj h).mono_right (peak_le fun i => P.mono (hy i) hj fun s => le_peak (fun i => y i s) i)

end

/-- Change of units: multiply scores by t. -/
def scale {t : ℝ} (ht : 0 < t) : Comparison K twins w n where
  aux := P.aux
  lam f := dil t (P.lam fun s => dil t⁻¹ (f s))
  on hu hf := (P.on hu (hf.dil _)).dil _
  trace hf := by
    rw [len_dil ht.le, P.trace (hf.dil _), Finset.mul_expect]
    simp_rw [len_dil (inv_pos.mpr ht).le, mul_inv_cancel_left₀ ht.ne']
  mono hf hg h := dil_mono _ (P.mono (hf.dil _) (hg.dil _) (fun s => dil_mono _ (h s)))
  cash hf c := by
    simp_rw [dil_shift (inv_pos.mpr ht).le]
    rw [P.cash (hf.dil _), dil_shift ht.le, mul_inv_cancel_left₀ ht.ne']
  act hf hg := by
    simp_rw [← K.act_dil]
    rw [P.act (hf.dil _) hg, K.act_dil]
  add l r hd hf hb := by
    simp_rw [dil_cadd]
    rw [P.add l r hd (hf.dil _) (hb.dil _), dil_cadd, ← dil_mul ht.le (inv_pos.mpr ht).le,
      mul_inv_cancel₀ ht.ne', dil_one]

lemma scale_lam {t : ℝ} (ht : 0 < t) (f : R → K.X) :
    (P.scale ht).lam (fun s => dil t (f s)) = dil t (P.lam f) := by
  simp [scale, ← dil_mul (inv_pos.mpr ht).le ht.le, inv_mul_cancel₀ ht.ne']

end Comparison


/-! ## Symmetric caps -/

def Bound (x : K.X) (d : ℝ) : Prop := InCap (-d) d x

namespace Bound

lemma zero : Bound (0 : K.X) 0 := by simp [Bound, InCap]

lemma mono (h : Bound x d) (le : d ≤ e) : Bound x e :=
  InCap.mono h (neg_le_neg le) le

lemma dil (h : Bound x d) {t : ℝ} (ht : 0 ≤ t) : Bound (dil t x) (t*d) := by
  simpa [Bound] using InCap.dil h ht

lemma act (h : Bound x d) (g : Gate) : Bound (K.act g x) d :=
  ⟨by simpa using K.act_mono g h.1, by simpa using K.act_mono g h.2⟩

lemma cadd (h : Bound x d) (k : Bound y e) : Bound (cadd x y) (d+e) := by
  have a (s t) : HeckeWeil.AR.cadd (anchor s : K.X) (anchor t) = anchor (s+t) := by
    rw [cadd_anchor,anchor,shift_shift]; rfl
  exact ⟨by rw [neg_add, ← a]; exact cadd_mono h.1 k.1,
         by rw [← a]; exact cadd_mono h.2 k.2⟩

lemma le_shift (h : Bound x d) (k : Bound y e) {s} (hs : d+e ≤ s) : x ≤ shift y s :=
  h.2.trans ((show anchor d ≤ shift (anchor (-e) : K.X) s from by
    unfold anchor; rw [shift_shift]; exact anchor_mono (by linarith)).trans
    (shift_le_shift k.1 le_rfl))

lemma envelope (h : Bound x d) (hx : len x = 0) : Envelope 0 x (d^2) :=
  Envelope.cap K.rate_eq (by simp [hx]) (zero.le_shift h (by simp)) h.2

open MeasureTheory in
lemma size_le (h : Bound x d) (hd : 0 ≤ d) : size x ≤ d := by
  apply le_of_sq_le_sq _ hd
  rw [← dist_origin, ← displ_second (bt_tight _) (bt_tight _)]
  refine (integral_mono_ae (displ_sq ..) (integrable_const (d^2)) ?_).trans_eq
    (by rw [integral_const, displ_mass, K.rate_eq, one_smul])
  filter_upwards [Bnd.displ_bounded h.2 (zero.le_shift h (by simp))] with t ht
  exact sq_le_sq.mpr (ht.trans (le_abs_self _))

end Bound
end OAI.NumberTheory.BSD.C14.Collision
