module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.TailEnergy
public import OAI.NumberTheory.BSD.C05.Energy.Limit.StaticAPI
public import OAI.NumberTheory.BSD.C05.Energy.Limit.LimitAPI

/-!
# Energy in closures and limits

For static closures energy is unchanged, including with fees.

For ultralimits (`IsLimit`) we have lower semicontinuity, and
`Keeps` (exact energy limit) at a PSD test iff safe there.
No stability under decreasing the test is asserted. But exact limits
are preserved by addition of tests (the tail densities for a sum can be
bounded by those of its terms). And exact limits give exact limits
with fixed fee weights, and for moving tests.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints

open HeckeWeil.AR Filter Topology

variable {P : Paint} {X Y : P.Swatch}

section Static
variable {L K : Type*} [RankLat L] [Lattice K] [BoundedOrder K]
    {A : MDraft P L K} {D E : MatrixDegree P L} {e : P.Euler}
    {J : Type*} [Fintype J]

namespace MDraft.IsClose

variable (h : A.IsClose D)
include h

lemma put (hx : 0 ≤ X) : (A.view X).put = (D.view X).put := by
  ext s
  rw [Degree.put_eq, Degree.put_eq, h.call hx, h.view_top hx]

lemma put_fee (hx : 0 ≤ X) (V : J → L) (a : J → ℝ) :
    ((A.view X).fee V a).put = ((D.view X).fee V a).put := by
  ext s
  rw [Degree.put_eq, Degree.put_eq, h.call_fee hx, Degree.d_fee_eq _ _ _ (Degree.reg_top _),
    Degree.d_fee_eq _ _ _ (Degree.reg_top _), h.view_top hx]

lemma finite_view_iff (hx : 0 ≤ X) : (A.view X).Finite ↔ (D.view X).Finite :=
  Degree.finite_iff_of_call_put (h.call hx) (h.put hx)

lemma energy_view (hx : 0 ≤ X) : (A.view X).energy = (D.view X).energy :=
  Degree.energy_eq_of_call_put (h.call hx) (h.put hx)

lemma energy_fee (hx : 0 ≤ X) (V : J → L) (a : J → ℝ) :
    ((A.view X).fee V a).energy = ((D.view X).fee V a).energy :=
  Degree.energy_eq_of_call_put (h.call_fee hx V a) (h.put_fee hx V a)

lemma finite (g : A.Good e) : D.Finite :=
  fun _ hx => (h.finite_view_iff hx).mp (g.finite hx)

end MDraft.IsClose

namespace MatrixDegree.IsClose

variable (h : D.IsClose E)
include h

lemma put (hx : 0 ≤ X) : (D.view X).put = (E.view X).put := by
  simpa using h.draft.put hx

lemma put_fee (hx : 0 ≤ X) (V : J → L) (a : J → ℝ) :
    ((D.view X).fee V a).put = ((E.view X).fee V a).put := by
  simpa using h.draft.put_fee hx V a

lemma finite_view_iff (hx : 0 ≤ X) : (D.view X).Finite ↔ (E.view X).Finite :=
  Degree.finite_iff_of_call_put (h.call hx) (h.put hx)

lemma energy_view (hx : 0 ≤ X) : (D.view X).energy = (E.view X).energy :=
  Degree.energy_eq_of_call_put (h.call hx) (h.put hx)

lemma energy_fee (hx : 0 ≤ X) (V : J → L) (a : J → ℝ) :
    ((D.view X).fee V a).energy = ((E.view X).fee V a).energy :=
  Degree.energy_eq_of_call_put (h.call_fee hx V a) (h.put_fee hx V a)

lemma finite_iff : D.Finite ↔ E.Finite :=
  ⟨fun g _ hx => (h.finite_view_iff hx).mp (g hx), fun g _ hx => (h.finite_view_iff hx).mpr (g hx)⟩

end MatrixDegree.IsClose
end Static

namespace MatrixDegree

section Add
variable {L : Type*} [RankLat L] (D : MatrixDegree P L)

lemma d_view_add (hx : 0 ≤ X) (hy : 0 ≤ Y) (x : L) :
    (D.view (X+Y)).d x = (D.view X).d x + (D.view Y).d x := by
  rw [D.d_view (add_nonneg hx hy), D.d_view hx, D.d_view hy, P.dot_add_left]

set_option maxHeartbeats 800000 in
lemma call_view_add_le (hx : 0 ≤ X) (hy : 0 ≤ Y) (s t : ℝ) :
    (D.view (X+Y)).call (s+t) ≤ (D.view X).call s + (D.view Y).call t := by
  apply Degree.call_le
  intro x hr
  rw [D.d_view_add hx hy, add_mul, add_sub_add_comm]
  exact add_le_add ((D.view X).le_call hr _) ((D.view Y).le_call hr _)

lemma put_view_add_le (hx : 0 ≤ X) (hy : 0 ≤ Y) (s t : ℝ) :
    (D.view (X+Y)).put (s+t) ≤ (D.view X).put s + (D.view Y).put t := by
  rw [Degree.put_eq, Degree.put_eq, Degree.put_eq, D.d_view_add hx hy, add_mul,
    add_add_add_comm (_ - _) (s * _) (_ - _) (t * _), ← add_sub_add_comm]
  gcongr
  exact D.call_view_add_le hx hy s t

lemma tailDensity_view_add_le (hx : 0 ≤ X) (hy : 0 ≤ Y) (s t : ℝ) :
    (D.view (X+Y)).tailDensity (s+t) ≤ (D.view X).tailDensity s + (D.view Y).tailDensity t := by
  unfold Degree.tailDensity
  rw [neg_add]
  exact (add_le_add (D.call_view_add_le hx hy _ _) (D.put_view_add_le hx hy _ _)).trans_eq
    (add_add_add_comm ..)

end Add

variable {ι : Type*} {L : ι → Type*} [∀ i, RankLat (L i)]
    {D : ∀ i, MatrixDegree P (L i)}

lemma safe_view_add {l : Filter ι} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (a : Degree.Safe l fun i => (D i).view X) (b : Degree.Safe l fun i => (D i).view Y) :
    Degree.Safe l fun i => (D i).view (X+Y) :=
  a.of_le_add b zero_lt_two (.of_forall fun i s _ => by
    rw [two_mul]; exact (D i).tailDensity_view_add_le hx hy s s)

lemma safe_of_probe {l : Filter ι}
    (h : ∀ j x, Degree.Safe l fun i => (D i).view (P.probe j x)) (hx : 0 ≤ X) :
    Degree.Safe l fun i => (D i).view X := by
  induction X, hx using P.test_induction with
  | probe => apply h
  | add _ _ hx hy a b => exact safe_view_add hx hy a b

namespace IsLimit

variable {U : Ultrafilter ι} {K : Type*} [RankLat K]
    {R : RLim U 1 L K} {E : MatrixDegree P K}
    (h : IsLimit R D E)
include h

section
variable {T : ι → P.Swatch} (ht : Tendsto T U (𝓝 X))
    (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
include ht hp

lemma tailLimit_moving : Degree.TailLimit U (fun i => (D i).view (T i)) (E.view X) :=
  .of_call_put (fun _ => h.tendsto_call ht hp tendsto_const_nhds)
    (fun _ => h.tendsto_put ht hp tendsto_const_nhds)

lemma keeps_iff_energy_moving :
    Keeps U D E X ↔ Tendsto (fun i => ((D i).view (T i)).energy) U (𝓝 (E.view X).energy) := by
  refine ⟨h.tendsto_energy ht hp, fun g => ?_⟩
  unfold Keeps
  simpa using g.sub (h.drift_energy ht hp)

lemma keeps_iff_safe_moving : Keeps U D E X ↔ Degree.Safe U (fun i => (D i).view (T i)) :=
  (h.keeps_iff_energy_moving ht hp).trans
    ((h.tailLimit_moving ht hp).tendsto_energy_iff (h.eventually_finite hp))

variable {J : Type} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
    (hv : ∀ j, Rec R D E (fun i => V i j) (W j)) (a : J → ℝ)
include hv

lemma tailLimit_fee :
    Degree.TailLimit U (fun i => ((D i).view (T i)).fee (V i) a) ((E.view X).fee W a) :=
  .of_call_put (fun _ => h.tendsto_call_fee ht hp hv a tendsto_const_nhds)
    (fun _ => h.tendsto_put_fee ht hp hv a tendsto_const_nhds)

lemma keeps_iff_fee :
    Keeps U D E X ↔ Tendsto (fun i => (((D i).view (T i)).fee (V i) a).energy) U
      (𝓝 ((E.view X).fee W a).energy) := by
  have hf := (h.eventually_finite hp).mono fun i hi => hi.fee (V i) a
  rw [(h.tailLimit_fee ht hp hv a).tendsto_energy_iff hf, Degree.safe_fee,
    h.keeps_iff_safe_moving ht hp]

end

lemma tailLimit (hx : 0 ≤ X) : Degree.TailLimit U (fun i => (D i).view X) (E.view X) :=
  h.tailLimit_moving tendsto_const_nhds (.of_forall fun _ => hx)

lemma keeps_iff_safe (hx : 0 ≤ X) : Keeps U D E X ↔ Degree.Safe U (fun i => (D i).view X) :=
  h.keeps_iff_safe_moving tendsto_const_nhds (.of_forall fun _ => hx)

lemma keeps_add (hx : 0 ≤ X) (hy : 0 ≤ Y) (a : Keeps U D E X) (b : Keeps U D E Y) :
    Keeps U D E (X+Y) :=
  (h.keeps_iff_safe (add_nonneg hx hy)).mpr
    (safe_view_add hx hy ((h.keeps_iff_safe hx).mp a) ((h.keeps_iff_safe hy).mp b))

lemma keeps_of_probe (g : ∀ j x, Keeps U D E (P.probe j x)) (hx : 0 ≤ X) :
    Keeps U D E X := by
  induction X, hx using P.test_induction with
  | probe => apply g
  | add _ _ hx hy a b => exact h.keeps_add hx hy a b

lemma energy_lsc (hx : 0 ≤ X) {r : ℝ} (hr : r < (E.view X).energy) :
    ∀ᶠ i in (U : Filter ι), r < ((D i).view X).energy :=
  (h.tailLimit hx).energy_lsc (h.eventually_finite (.of_forall fun _ => hx))
    (h.finite_view hx) hr

lemma energy_le_limit (hx : 0 ≤ X) {r : ℝ}
    (he : Tendsto (fun i => ((D i).view X).energy) U (𝓝 r)) :
    (E.view X).energy ≤ r :=
  ((h.tailLimit hx).energy_le_limit (h.eventually_finite (.of_forall fun _ => hx)) he).2

lemma keeps_of_upper (hx : 0 ≤ X)
    (he : ∀ r, (E.view X).energy < r → ∀ᶠ i in (U : Filter ι), ((D i).view X).energy ≤ r) :
    Keeps U D E X :=
  (h.keeps_iff_safe hx).mpr ((h.tailLimit hx).safe_of_energy_upper
    (h.eventually_finite (.of_forall fun _ => hx)) he)

lemma energy_zero (hx : 0 ≤ X)
    (he : Tendsto (fun i => ((D i).view X).energy) U (𝓝 0)) :
    (E.view X).energy = 0 :=
  (h.energy_le_limit hx he).antisymm (h.finite_view hx).energy_nonneg

lemma keeps_of_zero (hx : 0 ≤ X)
    (he : Tendsto (fun i => ((D i).view X).energy) U (𝓝 0)) :
    Keeps U D E X := by rwa [Keeps, h.energy_zero hx he]

lemma tendsto_energy_fee (hx : 0 ≤ X) (k : Keeps U D E X)
    {J : Type} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
    (hv : ∀ j, Rec R D E (fun i => V i j) (W j)) (a : J → ℝ) :
    Tendsto (fun i => (((D i).view X).fee (V i) a).energy) U
      (𝓝 ((E.view X).fee W a).energy) :=
  (h.keeps_iff_fee tendsto_const_nhds (.of_forall fun _ => hx) hv a).mp k

end IsLimit

/-! ### EI transfer -/

/-- Approximating charge cuts, such that degrees and pairings converge. -/
structure Tracks (l : Filter ι) (D : ∀ i, MatrixDegree P (L i))
    {K : Type*} [RankLat K] (E : MatrixDegree P K)
    {J : Type*} (V : ∀ i, J → L i) (W : J → K) : Prop where
  reg : ∀ᶠ i in l, ∀ j, (D i).reg (V i j)
  d (j) : Tendsto (fun i => (D i).d (V i j)) l (𝓝 (E.d (W j)))
  inf (j k) : Tendsto (fun i => len (V i j ⊓ V i k)) l (𝓝 (len (W j ⊓ W k)))

variable {K : Type*} [RankLat K] {E : MatrixDegree P K}
    {l : Filter ι} {f : ι → P.Euler} {e : P.Euler}

namespace Tracks

variable {J : Type*} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
    (h : Tracks l D E V W)
include h

lemma pay (hf : Tendsto f l (𝓝 e)) (X Y : P.Swatch) (a b : J → ℝ) :
    Tendsto (fun i => (D i).pay (f i) (bid X (V i) a) (bid Y (V i) b)) l
      (𝓝 (E.pay e (bid X W a) (bid Y W b))) := by
  simp only [pay_bid]
  refine Tendsto.add (Tendsto.add (Tendsto.add
    (Biform.tendsto hf tendsto_const_nhds tendsto_const_nhds) ?_) ?_) ?_
  · exact tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul (P.tendsto_dot tendsto_const_nhds (h.d j))
  · exact tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul (P.tendsto_dot tendsto_const_nhds (h.d j))
  · exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
      tendsto_const_nhds.mul (h.inf j k)

lemma tax (X : P.Swatch) (a : J → ℝ) :
    Tendsto (fun i => (D i).tax (bid X (V i) a)) l
      (𝓝 (E.tax (bid X W a))) :=
  h.pay (e := 0) tendsto_const_nhds X X a a

end Tracks

lemma ei_of_transfer [l.NeBot] (fin : E.Finite)
    (hf : Tendsto f l (𝓝 e)) (hei : ∀ᶠ i in l, (D i).EI (f i))
    (g : ∀ {J : Type} [Fintype J] (W : J → K), (∀ j, E.reg (W j)) →
      ∃ V, Tracks l D E V W ∧
        ∀ {X}, 0 ≤ X → ∀ {a : J → ℝ}, 0 ≤ a →
          Tendsto (fun i => (D i).energy (bid X (V i) a)) l (𝓝 (E.energy (bid X W a)))) :
    E.EI e where
  finite := fin
  symm X Y :=
    tendsto_nhds_unique_of_eventuallyEq
      (Biform.tendsto hf tendsto_const_nhds tendsto_const_nhds)
      (Biform.tendsto hf tendsto_const_nhds tendsto_const_nhds)
      (hei.mono fun _ hi => hi.symm X Y)
  dec hw _ _ hx hy _ _ ha hb := by
    obtain ⟨V,h,b⟩ := g _ hw
    rw [← bid_add]
    apply le_of_tendsto_of_tendsto ((b hx ha).add (h.pay hf ..))
      (b (add_nonneg hx hy) (add_nonneg ha hb))
    filter_upwards [h.reg, hei] with i r hi
    rw [bid_add]
    exact hi.dec r hx hy ha hb
  mix hw j x y _ _ _ ha hb hc := by
    obtain ⟨V,h,b⟩ := g _ hw
    rw [← bid_add]
    apply le_of_tendsto_of_tendsto
      ((b (P.probe_nonneg j x) ha).add ((h.pay hf ..).sub (tendsto_const_nhds.mul (h.tax ..))))
      (b (add_nonneg (P.probe_nonneg j x) (P.probe_nonneg j y)) (add_nonneg ha hb))
    filter_upwards [h.reg, hei] with i r hi
    rw [bid_add]
    exact hi.mix r j x y ha hb hc

variable {U : Ultrafilter ι} {R : RLim U 1 L K}

lemma tracks_of_rec {J : Type*} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
    (hv : ∀ j, Rec R D E (fun i => V i j) (W j)) :
    Tracks (U : Filter ι) D E V W where
  reg := eventually_all.mpr fun j => (hv j).eventually_reg
  d j := (hv j).d
  inf j k := by
    simpa [R.lim_inf, (hv j).lim, (hv k).lim] using
      R.tendsto_len (fun i => V i j ⊓ V i k)

lemma IsLimit.ei_of_keeps (h : IsLimit R D E) (fit : Fit U D e)
    (ks : ∀ X, 0 ≤ X → Keeps U D E X) : E.EI e := by
  obtain ⟨f,hf,hei⟩ := fit.ei
  apply ei_of_transfer h.finite hf hei
  intro J _ W hw
  choose v hv using fun j => h.recover (hw j)
  refine ⟨fun i j => v j i, tracks_of_rec hv, ?_⟩
  intro X hx a ha
  simp only [energy_bid _ _ hx ha]
  exact h.tendsto_energy_fee hx (ks X hx) hv a

end MatrixDegree

/-! ### Fees with varying cuts -/

end OAI.NumberTheory.BSD.Paints

namespace OAI.NumberTheory.BSD.Degree

open HeckeWeil.AR Filter Topology

variable {L : Type*} [RankLat L] (D : Degree L) {J : Type*} [Fintype J]

lemma receipt_change_le (V W : J → L) (a : J → ℝ) (x : L) :
    receipt V a x - receipt W a x ≤ ∑ j, max (a j) 0 * dist (V j) (W j) := by
  rw [receipt, receipt, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub, ← dist_bot, ← dist_bot]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_iff_le_add.mpr (dist_triangle ..)).trans (dist_inf_left_le ..)) (le_max_right ..)

lemma call_fee_change_le (V W : J → L) (a : J → ℝ) (s : ℝ) :
    (D.fee V a).call s - (D.fee W a).call s ≤ ∑ j, max (a j) 0 * dist (V j) (W j) := by
  rw [sub_le_iff_le_add]
  apply call_le
  intro x hx
  apply le_trans _ (add_le_add le_rfl ((D.fee W a).le_call hx s))
  rw [D.d_fee_eq _ _ hx, D.d_fee_eq _ _ hx]
  linarith only [receipt_change_le V W a x]

variable {ι : Type*} {l : Filter ι} {V : ι → J → L} {W : J → L}
    (hv : ∀ j, Tendsto (fun i => V i j) l (𝓝 (W j)))
include hv

lemma tendsto_call_fee (a : J → ℝ) (s : ℝ) :
    Tendsto (fun i => (D.fee (V i) a).call s) l (𝓝 ((D.fee W a).call s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun i => norm_nonneg _)
    (g := fun i => ∑ j, max (a j) 0 * dist (V i j) (W j))
  · intro i
    rw [Real.norm_eq_abs]
    apply abs_sub_le_iff.mpr
    exact ⟨D.call_fee_change_le .., by simpa only [dist_comm] using D.call_fee_change_le W (V i) a s⟩
  · simpa using tendsto_finsetSum Finset.univ (fun j _ =>
      ((hv j).dist (tendsto_const_nhds (x := W j))).const_mul (max (a j) 0))

lemma tendsto_put_fee (a : J → ℝ) (s : ℝ) :
    Tendsto (fun i => (D.fee (V i) a).put s) l (𝓝 ((D.fee W a).put s)) := by
  simp only [put_eq, D.d_fee_eq _ _ D.reg_top, receipt, top_inf_eq]
  exact ((D.tendsto_call_fee hv a s).sub (tendsto_const_nhds.add
    (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hv j).len))).add tendsto_const_nhds

omit hv in
lemma Finite.tendsto_energy_fee [l.NeBot] {D : Degree L} (h : D.Finite)
    (hv : ∀ j, Tendsto (fun i => V i j) l (𝓝 (W j))) (a : J → ℝ) :
    Tendsto (fun i => (D.fee (V i) a).energy) l (𝓝 (D.fee W a).energy) :=
  (TailLimit.of_call_put (D.tendsto_call_fee hv a) (D.tendsto_put_fee hv a)).tendsto_energy
    (h.safe.fee V a)

end OAI.NumberTheory.BSD.Degree

/-! ### EI passes to closure -/

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

open Filter Topology HeckeWeil.AR
variable {P : Paint} {e : P.Euler}

lemma IsClose.ei {L : Type*} [RankLat L] {D E : MatrixDegree P L}
    (h : D.IsClose E) (hei : D.EI e) :
    E.EI e := by
  apply ei_of_transfer (D := fun _ : ℕ => D)
    (h.finite_iff.mp hei.finite) (tendsto_const_nhds (f := atTop)) (.of_forall fun _ => hei)
  intro J _ W hw
  choose v r hv d using fun j => h.recover (hw j)
  refine ⟨fun i j => v j i, ⟨.of_forall fun i j => r j i, d,
    fun j k => ((hv j).inf_nhds (hv k)).len⟩, ?_⟩
  intro X hx a ha
  simp only [energy_bid _ _ hx ha, ← h.energy_fee hx]
  exact (hei.finite hx).tendsto_energy_fee hv a

lemma EI.close [DraftAPI] {L : Type 1} [RankLat L] {D : MatrixDegree P L}
    (h : D.EI e) : D.close.EI e :=
  h.isClose.ei h

end OAI.NumberTheory.BSD.Paints.MatrixDegree
