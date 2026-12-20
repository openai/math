module
public import OAI.NumberTheory.BSD.C09.Spread.Spec
public import OAI.NumberTheory.BSD.C09.Pivot.BoxAPI
public import OAI.NumberTheory.BSD.C09.Vol.SilkAPI
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
import OAI.NumberTheory.BSD.C09.Center.Transfer
import OAI.NumberTheory.BSD.C09.Center.Properties
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.BSD.C09.Spread.Scalar
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
noncomputable section
open Filter Topology Sum
open scoped Matrix Quaternion

namespace OAI.NumberTheory.BSD.C09.Pivot

open HeckeWeil.AR ShaFiniteness Stage
open Center Numerics

/-! ## The call comparison -/

def Band (small large err : ℝ) : Prop :=
  small ≤ err ∧ large - small ≤ err

lemma Band.resolve {α : Type} {l : Filter α} [l.NeBot]
    {f g e : α → ℝ} {a b : ℝ}
    (h : ∀ i, Band (f i) (g i) (e i))
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (he : Tendsto e l (𝓝 0))
    (hb : 0 ≤ b) : a = 0 :=
  le_antisymm
    (le_of_tendsto_of_tendsto' hf he fun i => (h i).1)
    (hb.trans (sub_nonpos.mp (le_of_tendsto_of_tendsto' (hg.sub hf) he fun i => (h i).2)))

variable {A : AC} [A.Tensor]

lemma band_call [A.Ambient] [BoxAPI]
    {B C : A.Bundle} {x : B.Cut} {y : C.Cut}
    {U V : (B ⊗ᵦ C).Cut}
    (hx : B.Good x) (hy : C.Clear y)
    (hU : U ≤ x ⊗ₛ ⊤) (hV : V = U ⊓ (⊤ ⊗ₛ y))
    {s t d : ℝ} (hd : 0 ≤ d) (he : t - s = d) :
    Band
      ((B ⊗ᵦ C).D.callOn V s - d * len V)
      ((B ⊗ᵦ C).D.callOn U s - d * len U)
      (B.D.callOn x t * total C.Cut) := by
  have hst := sub_nonneg.mp (he.symm ▸ hd : 0 ≤ t - s)
  constructor
  · have hv : V ≤ x ⊗ₛ ⊤ := hV.trans_le (inf_le_left.trans hU)
    have h := BoxAPI.callOn_meet_tens_le hx hy.neutral.clear_bot hv hst
    rw [sub_le_iff_le_add]
    simpa [he] using h
  · have h := BoxAPI.callOn_meet_tens_le hx hy hU hst
    dsimp only at h
    rw [← hV, he] at h
    cash only [h, len_nonneg y, B.D.callOn_nonneg x t]

variable {G : PhaseGroup} {T : Kernel A G} {N : Numerics}
variable {I J : Type} [Fintype I] [Fintype J]

/-! ## Restoring conditions

Indices I internal, J exterior. In opposite cuts, restoring the
background means meeting with a clear cylinder from J.
-/

section

variable (a : Arena T I) (z : Arena T J) (P : WGraph J)
    (F : WGraph I) (E : WGraph J) (r : I → J → WaveSum)
    (p : I → WaveSum) (q : J → WaveSum)

lemma opp_pair :
    opp (a.pair z) (F.block E r) (Sum.elim p q) =
      (opp a F p ⊗ₛ opp z E q) ⊓
        ⨅ i, ⨅ j, (a.pair z).diag (inl i) (inr j) ((r i j).profile G) := by
  have h : oprof G (Sum.elim p q) = Sum.elim (oprof G p) (oprof G q) := by
    funext i; cases i <;> rfl
  rw [opp, Edges.profile_block, h, Arena.opp_block]
  rfl

lemma opp_internal :
    opp (a.pair z) (F.block E r) (Sum.elim p q) ≤ opp a F p ⊗ₛ ⊤ := by
  rw [opp_pair]
  exact inf_le_left.trans (Obj.Cut.tens_mono le_rfl le_top)

lemma restore_exterior :
    opp z (P + E) q =
      opp z E q ⊓ z.sec ((P + E).profile G) := by
  have h : z.sec ((P + E).profile G) ≤ z.sec (E.profile G) := by
    apply z.sec_anti
    rw [Edges.profile_add]
    intro i j
    exact le_add_self
  simp only [opp, Arena.opp]
  rw [inf_right_comm (z.sec (E.profile G)), inf_eq_right.mpr h]

lemma restore :
    opp (a.pair z) (F.block (P + E) r) (Sum.elim p q) =
      opp (a.pair z) (F.block E r) (Sum.elim p q) ⊓
        (⊤ ⊗ₛ z.sec ((P + E).profile G)) := by
  rw [opp_pair, opp_pair, restore_exterior]
  symm
  rw [inf_right_comm, ← Obj.Cut.tens_inf_inf, inf_top_eq]

variable [ArenaAPI]

lemma silk_cyl (s : Silks T) (c : J → Profile G) :
    (a.pair z).slots' s (Sum.elim 0 c) = ⊤ ⊗ₛ z.slots' s c := by
  rw [← Obj.rect_right, Arena.slots', Arena.slots', Rect.right_iInf]
  refine le_antisymm (le_iInf fun j => iInf_le _ (inr j)) (le_iInf ?_)
  rintro (i|j)
  · rw [Arena.K', elim_inl, Pi.zero_apply, s.K'_zero, (a.pair z).cyl_top]
    exact le_top
  · exact iInf_le _ j

lemma meet_eq (s : Silks T) (c : J → Profile G) :
    opp (a.pair z) (F.block (P + E) r) (Sum.elim p q) ⊓
        (a.pair z).slots' s (Sum.elim 0 c) =
      opp (a.pair z) (F.block E r) (Sum.elim p q) ⊓
        (⊤ ⊗ₛ (z.sec ((P + E).profile G) ⊓ z.slots' s c)) := by
  rw [restore, silk_cyl, inf_assoc, ← Obj.Cut.tens_inf_inf, inf_idem]

end

/-! ## Ordinary-volume comparison -/

/-- Full widths. Deduct fees for edges from exterior into
internal, keeping internal actual widths fixed. -/
def widths (r : I → J → WaveSum) (k : I → ℝ) (l : J → ℝ) :=
  Sum.elim (fun i => k i - ∑ j, (r i j).comass) l

/-- Exterior actual widths. -/
def actual (E : WGraph J) (r : I → J → WaveSum) (q : J → WaveSum) (l : J → ℝ)
    (j : J) : ℝ :=
  E.width (l + baseFee q) j + ∑ i, (r i j).mass

lemma actual_add (P E : WGraph J) (r : I → J → WaveSum) (q : J → WaveSum)
    (l : J → ℝ) :
    actual (P + E) r q (l - P.mass) = actual E r q l := by
  funext j
  simp only [actual, Edges.width_apply, Edges.mass_add, Pi.add_apply, Pi.sub_apply]
  abel

lemma fits_pair
    {a : Arena T I} {z : Arena T J}
    {F : WGraph I} {E : WGraph J} {r : I → J → WaveSum}
    {p : I → WaveSum} {q : J → WaveSum} {k : I → ℝ} {l : J → ℝ}
    (ha : Fits a F k p) (hz : z.w = actual E r q l) :
    Fits (a.pair z) (F.block E r) (widths r k l) (Sum.elim p q) := by
  rw [Fits, Arena.pair_w, ha, hz]
  funext i
  cases i with
  | inl i =>
    simp only [widths, elim_inl, Edges.width_apply, Pi.add_apply,
      baseFee, Edges.mass_block_l, EdgeMass.val_wave, WaveSum.mass_star]
    abel
  | inr j =>
    simp only [widths, actual, elim_inr, Edges.width_apply, Pi.add_apply,
      baseFee, Edges.mass_block_r, EdgeMass.val_wave]
    abel

def augVol (N : Numerics) (F : WGraph I) (k : I → ℝ)
    (p : I → WaveSum) (t : ℝ) : ℝ :=
  N.vol (F.aug p) (Sum.elim k fun _ => t)

def diff (N : Numerics)
    (F : WGraph I) (E : WGraph J) (r : I → J → WaveSum)
    (p : I → WaveSum) (q : J → WaveSum) (k : I → ℝ) (l : J → ℝ)
    (b t : ℝ) : ℝ :=
  augVol N (F.block E r) (widths r k l) (Sum.elim p q) t -
    (t - b + probeFee q) * N.vol (F.block E r) (widths r k l)

def ambient (T : Kernel A G) (w : J → ℝ) : ℝ :=
  total (Arena.std T w).X.Cut

lemma band_ordinary
    [A.Ambient] [T.Sound] [BoxAPI]
    [ArenaAPI] [SectionAPI] [VolumeAPI] [SilkAPI]
    (h : Model T N) (s : Silks T) (P : WGraph J)
    (F : WGraph I) (E : WGraph J) (r : I → J → WaveSum)
    (p : I → WaveSum) (q : J → WaveSum) (k : I → ℝ)
    {e l : J → ℝ} (hsmall : e ≤ l - P.mass)
    {b t : ℝ} (ht : b ≤ t) :
    Band
      (diff N F (P + E) r p q k e b t)
      (diff N F E r p q k l b t)
      (augVol N F k p b * ambient T (actual E r q l)) := by
  obtain ⟨a, ha⟩ := exists_fits T F k p
  let z := Arena.std T (actual E r q l)
  have hz : z.w = actual E r q l := rfl
  have hu := fits_pair ha hz
  have hv := fits_pair ha (hz.trans (actual_add P E r q l).symm)
  choose c hc hm using fun j => exists_regular_mass h (sub_nonneg.mpr (hsmall j))
  have hc' : ∀ i : I ⊕ J, T.cost.Regular (Sum.elim 0 c i) := by
    rintro (i|j)
    · exact T.cost_good.regular_zero
    · exact hc _
  have hw (i : I ⊕ J) :
      widths r k (l - P.mass) i - (Sum.elim (0 : I → Profile G) c i).mass =
        widths r k e i := by
    cases i with
    | inl i => simp [widths]
    | inr j => rw [widths, widths, elim_inr, elim_inr, elim_inr, hm, sub_sub_cancel]
  unfold diff augVol
  rw [← hv.call_inf h s hc' hw, ← hv.len_inf h s hc' hw,
    ← hu.call_eq h, ← hu.len_eq h, ← ha.call_eq h]
  have hx : a.X.Good (opp a F p) :=
    a.good_opp _ (regular_oprof h p)
  have hy := (z.clear_sec ((P + E).profile G)).inf (z.clear_slots' s c)
  refine band_call hx hy (opp_internal ..) (meet_eq ..)
    (add_nonneg (sub_nonneg.mpr ht) (probeFee_nonneg q)) ?_
  simp only [probeFee, Fintype.sum_sum_type, elim_inl, elim_inr]
  abel

/-! ## Centering

Index n.1 for waves touching exterior, n.2 for remaining waves.
-/

abbrev stages : Filter (ℕ × ℕ) :=
  (atTop : Filter ℕ).curry atTop

def cross (R : Matrix I J ℍ) (m : ℕ) (i : I) (j : J) : WaveSum :=
  longWave (star (R i j)) m

def disc (N : Numerics) (F : WGraph I) (D : QHerm I)
    (x : QCol I) (b t : ℝ) :=
  N.V (F.aug 0) (N.aug D x t) - (t - b) * N.V F D

lemma diff_tendsto [N.CenterLimit]
    {u : I → ℕ} {v : J → ℕ}
    {F : ℕ → WGraph I} {E : ℕ → WGraph J}
    {D : QHerm I} {H : QHerm J}
    (hF : N.Centering atTop u F (fun _ => N.width D) D)
    (hE : N.Centering atTop v E (fun _ => N.width H) H)
    (P : WGraph J) (R : Matrix I J ℍ) (x : QCol (I ⊕ J)) (b t : ℝ) :
    Tendsto (fun n =>
      diff N (F n.2) (P + E n.1) (cross R n.1)
        (longProbe (x.submatrix inl id) n.2)
        (longProbe (x.submatrix inr id) n.1)
        (N.width D) (N.width H) b t)
      stages
      (𝓝 (disc N ((0 : WGraph I).join P) (D.block R H) x b t)) := by
  have h1 : Tendsto Prod.fst stages atTop :=
    tendsto_fst.mono_left curry_le_prod
  have h2 : Tendsto Prod.snd stages atTop :=
    tendsto_snd.mono_left curry_le_prod
  have hc (i j) : Tendsto (fun n => (cross R n.1 i j).comass) stages (𝓝 0) :=
    (tendsto_comass_longWave (star (R i j))).comp h1
  let v' (j : J) := v j + Finset.univ.sup u + 1
  have hv (i j) : u i < v' j := by
    have := Finset.le_sup (f := u) (Finset.mem_univ i)
    dsimp [v']
    omega
  have hF' : N.Centering stages u (fun n => F n.2)
      (fun n i => N.width D i - ∑ j, (cross R n.1 i j).comass) D := by
    refine (hF.comp h2).changeWidths (tendsto_pi_nhds.mpr fun i => ?_) (by intros; rfl)
    simpa using (tendsto_finsetSum Finset.univ fun j _ => hc i j).const_sub (N.width D i)
  have herr (i j) : Tendsto (fun n => (cross R n.1 i j).err) stages (𝓝 0) :=
    (tendsto_err_longWave (star (R i j))).comp h1
  have hb := hF'.block (ord' := v')
    (p := fun n : ℕ × ℕ => cross R n.1) (x := R)
    ((hE.comp h1).monoOrder (by simp [v']))
    (by intro i j; simp only [cross, q_longWave]; exact tendsto_const_nhds)
    herr
    (fun i j _ => hc i j)
    (fun i j hij => ((hv i j).not_ge hij).elim)
  let p := longProbe (x.submatrix inl id)
  let q := longProbe (x.submatrix inr id)
  have hm (j) : Tendsto (fun n => (q n.1 j).mass) stages (𝓝 0) :=
    (tendsto_mass_longProbe (x.submatrix inr id) j).comp h1
  have hp := (hb.monoOrder (ord' := fun i => Sum.elim u v' i + 1) (by simp)).withProbe
    (p := fun n : ℕ × ℕ => Sum.elim (p n.2) (q n.1)) (x := x) t 0
    (by rintro (i|j) <;> simp [p, q, tendsto_const_nhds])
    (by
      rintro (i|j)
      · exact (tendsto_err_longProbe (x.submatrix inl id) i).comp h2
      · exact (tendsto_err_longProbe (x.submatrix inr id) j).comp h1)
    (by simp)
    (by
      rintro (i|j) _
      · exact (tendsto_mass_longProbe (x.submatrix inl id) i).comp h2
      · exact hm j)
  have hd : Tendsto (fun n => t - b + probeFee (q n.1)) stages (𝓝 (t - b)) := by
    simpa [probeFee] using (tendsto_finsetSum Finset.univ fun j _ => hm j).const_add (t - b)
  have h := (N.V_tendsto_aug ((0 : WGraph I).join P) hp).sub
    (hd.mul (N.V_tendsto ((0 : WGraph I).join P) hb))
  simpa only [diff, disc, augVol, widths, Edges.join, ← Edges.block_add, zero_add] using h

lemma internal_tendsto [N.CenterLimit]
    {u : I → ℕ} {F : ℕ → WGraph I} {D : QHerm I}
    (hF : N.Centering atTop u F (fun _ => N.width D) D)
    {x : QCol I} {b : ℝ}
    (h0 : N.V 0 (N.aug D x b) = 0)
    (m : ℕ → ℝ) :
    Tendsto (fun n => augVol N (F n.2) (N.width D)
      (longProbe x n.2) b * m n.1) stages (𝓝 0) := by
  refine Tendsto.curry
    (f := fun i j => augVol N (F j) (N.width D) (longProbe x j) b * m i)
    (.of_forall fun i => ?_)
  simpa only [zero_add, h0, zero_mul, augVol] using
    (N.V_tendsto 0 (hF.plusProbe x b)).mul_const (m i)

lemma disc_nonneg [N.CenterBasic] [N.Rigid]
    {D : QHerm I} {x : QCol I} {b t : ℝ}
    (h : 0 ≤ N.aug D x b) (ht : b ≤ t) :
    0 ≤ disc N 0 D x b t := by
  have eq := N.V_zero_aug_affine h (sub_nonneg.mpr ht)
  rw [add_sub_cancel] at eq
  rw [disc, Edges.aug_zero, Edges.join_zero_zero, eq, add_sub_cancel_right]
  exact N.V_nonneg ..

section

variable [A.Ambient] [T.Sound] [BoxAPI]
    [ArenaAPI] [SectionAPI] [VolumeAPI] [SilkAPI]
    [N.Centered] [N.Rigid]

lemma disc_zero [DecidableEq J] (h : Model T N) (s : Silks T)
    {P : WGraph J}
    {D : QHerm I} {H : QHerm J}
    {R : Matrix I J ℍ} {x : QCol (I ⊕ J)} {b t : ℝ} {d : J → ℝ}
    (hsmall : N.width H ≤ N.width (H + .diagonal d) - P.mass)
    (hpos : 0 ≤ N.aug (D.block R (H + .diagonal d)) x b)
    (h0 : N.V 0 (N.aug D (x.submatrix inl id) b) = 0)
    (ht : b ≤ t) :
    disc N ((0 : WGraph I).join P) (D.block R H) x b t = 0 := by
  obtain ⟨u, F, hF⟩ := N.exists_centering D
  obtain ⟨v, E, hE⟩ := N.exists_centering H
  have small := diff_tendsto hF hE P R x b t
  have large := diff_tendsto hF (hE.add_diagonal d).fixed 0 R x b t
  simp only [zero_add, Edges.join_zero_zero] at large
  have err := internal_tendsto hF h0 (fun i => ambient T
    (actual (E i) (cross R i) (longProbe (x.submatrix inr id) i) (N.width (H + .diagonal d))))
  have : stages.NeBot := by
    refine ⟨fun he => ?_⟩
    have he' : ∀ᶠ n in stages, False := by simp [he]
    exact (eventually_curry_iff.mp he').exists.choose_spec.exists.choose_spec
  refine Band.resolve ?_ small large err (disc_nonneg hpos ht)
  exact fun _ => band_ordinary h s P _ _ _ _ _ _ hsmall ht

end

/-! ## Concluding Critical after swapping block order -/

omit [Fintype I] [Fintype J] in
lemma sub_aug (N : Numerics) (D : QHerm J) (x : QCol J)
    (t : ℝ) (e : I ≃ J) :
    (N.aug D x t).submatrix (e.sumCongr (.refl Unit)) =
      N.aug (D.submatrix e) (x.submatrix e id) t := by
  refine QHerm.ext (Matrix.ext ?_)
  rintro (i|i) (j|j) <;> rfl

lemma disc_sub [N.CenterBasic] (F : WGraph J) (D : QHerm J) (x : QCol J)
    (b t : ℝ) (e : I ≃ J) :
    disc N (F.sub e) (D.submatrix e) (x.submatrix e id) b t =
      disc N F D x b t := by
  have eq : (F.aug 0).sub (e.sumCongr (.refl Unit)) = (F.sub e).aug 0 := by
    apply Edges.ext
    rintro (i|i) (j|j) <;> rfl
  rw [disc, disc, ← eq, ← sub_aug, N.V_reindex, N.V_reindex]

omit [Fintype I] [Fintype J] in
lemma swap (Y : QHerm (J ⊕ I)) (H : QHerm J) :
    (Y + H.block 0 0).submatrix (Equiv.sumComm I J) =
      (Y.submatrix inr).block (Y.m.submatrix inr inl) (Y.submatrix inl + H) := by
  refine QHerm.ext (Matrix.ext ?_)
  rintro (i|i) (j|j) <;> simp

omit [Fintype I] [Fintype J] in
lemma swap_zero (Y : QHerm (J ⊕ I)) :
    Y.submatrix (Equiv.sumComm I J) =
      (Y.submatrix inr).block (Y.m.submatrix inr inl) (Y.submatrix inl) := by
  refine QHerm.ext (Matrix.ext ?_)
  rintro (i|i) (j|j) <;> simp

lemma eventually_high (N : Numerics) [DecidableEq J]
    (P : WGraph J) (H : QHerm J) :
    ∀ᶠ r : ℝ in atTop,
      N.width H ≤ N.width (H + .diagonal (r • 1)) - P.mass := by
  simp only [Pi.le_def]
  rw [eventually_all]
  intro j
  filter_upwards [eventually_ge_atTop (P.mass j / N.a)] with r hr
  simp only [Pi.sub_apply, width_add, Pi.add_apply, width_diagonal, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one]
  cash only [hr, N.a_pos]

theorem critical [A.Ambient] [T.Sound] [BoxAPI]
    [ArenaAPI] [SectionAPI] [VolumeAPI] [SilkAPI]
    [N.Centered] [N.Rigid]
    (h : Model T N) (s : Silks T) : Critical N := by
  constructor
  intro J I _ _ _ P Y x _ b _ h0 hpos t ht
  obtain ⟨r, hr, high⟩ := (hpos.and (eventually_high N P (Y.submatrix inl))).exists
  let e := Equiv.sumComm I J
  have eq : (P.join (0 : WGraph I)).sub e = (0 : WGraph I).join P := by
    apply Edges.ext
    rintro (i|i) (j|j) <;> simp [e, Edges.join]
  apply sub_eq_zero.mp
  change disc N (P.join 0) Y x b t = 0
  rw [← disc_sub _ _ _ _ _ e, swap_zero, eq]
  refine disc_zero h s high ?_ h0 ht
  rw [QHerm.diagonal_smul, QHerm.diagonal_one, ← swap, ← sub_aug]
  exact QHerm.submatrix_nonneg hr _

public theorem proofAPI [BoxAPI]
    [ArenaAPI] [SectionAPI] [VolumeAPI] [SilkAPI] : Spread.API where
  spread h s := by
    have := critical h s
    exact Sprinkle.spread _

end OAI.NumberTheory.BSD.C09.Pivot
