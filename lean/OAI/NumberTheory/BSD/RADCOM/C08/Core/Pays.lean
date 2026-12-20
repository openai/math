module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.AtlasAPI
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist

/-!
# Lower bounds for relaxed objectives

`Pays` at target s along ultrafilter u and sequence x means: s can
asymptotically be earned on regular representatives arbitrarily close
to x. For visible sequences x, by closedness of the objective hypograph, we can choose **one**
representative sequence, at vanishing distance from x, with lower
limit of objective at least s. Conversely such a sequence suffices
to witness Pays. This lets us use relaxed degree arguments with only
real targets, and avoids any countable-incompleteness hypotheses.
-/

public section
set_option maxHeartbeats 60000
namespace OAI.NumberTheory.BSD.RADCOM.Rotor
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology Metric

variable {W : Coh} {A : W.C.Ob} {u : Ultrafilter ℝ}
variable {x y x' y' : ℝ → W.G.Cut} {q s : ℝ}

/-- Approximating sequence at vanishing distance. -/
structure Approximant (W : Coh) (u : Ultrafilter ℝ) (A : W.C.Ob)
    (x x' : ℝ → W.G.Cut) : Prop where
  visible : W.VisibleSeq A x
  reg (n) : W.Reg A (x' n)
  close : Tendsto (fun n => dist (x n) (x' n)) u.toFilter (𝓝 0)

namespace Approximant
variable (hx : Approximant W u A x x')
include hx

lemma seq : W.VisibleSeq A x' :=
  fun n => (hx.reg n).visible

lemma tendsto_len : Tendsto (fun n => len (x' n)) u.toFilter (𝓝 (ulen u x)) :=
  (hx.visible.tendsto_ulen _).congr_dist <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_sub_le_d1 ..) hx.close

lemma inf (hy : Approximant W u A y y') :
    Approximant W u A (x ⊓ y) (x' ⊓ y') where
  visible := hx.visible.inf hy.visible
  reg n := (hx.reg n).inf (hy.reg n)
  close := squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_inf_le (x n) (y n) (x' n) (y' n)) (by simpa using hx.close.add hy.close)

lemma disc {G : QGroup} {R : Rotor W G} [R.Atlas] (hy : Approximant W u A y y')
    {g : R.rotation.Germ} (e : g.U = u) {b : ℝ} (hb : 0 < b) :
    R.disc g b A x y = R.disc g b A x' y' := by
  subst u
  exact Atlas.disc_eq_of_close g hb hx.visible hy.visible hx.seq hy.seq hx.close hy.close

omit hx in
lemma of_cheap [W.Metric] (a : W.Neutral A) (vx : W.VisibleSeq A x)
    (cx : W.Cheap A u x) :
    ∃ x', Approximant W u A x x' ∧ Tendsto (fun n => W.deg A (x' n)) u.toFilter (𝓝 0) := by
  obtain ⟨_,h,e,l⟩ := cx.approx a
  exact ⟨_, ⟨vx,h,e⟩, l⟩

end Approximant

namespace Pays
variable {l : Filter ℝ}

lemma of_approx (h : ∀ ε : ℝ, 0 < ε → ∃ y t, Pays W l A q y t ∧
    (∀ n, dist (x n) (y n) ≤ ε) ∧ s ≤ t + ε) : Pays W l A q x s := by
  intro ε hε
  obtain ⟨y,t,ht,hd,hst⟩ := h _ (half_pos hε)
  filter_upwards [ht _ (half_pos hε)] with n ⟨Y,r,d,e⟩
  exact ⟨Y,r,(dist_triangle _ _ _).trans ((add_le_add (hd n) d).trans_eq (add_halves ε)),
    by linarith only [e,hst]⟩

lemma of_tendsto {ι : Type*} {m : Filter ι} [m.NeBot] {f : ι → ℝ}
    (h : ∀ i, Pays W l A q x (f i)) (ht : Tendsto f m (𝓝 s)) :
    Pays W l A q x s := by
  apply of_approx
  intro ε hε
  obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds (sub_lt_self s hε))).exists
  exact ⟨_, _, h i, fun n => (dist_self _).trans_le hε.le,
    sub_le_iff_le_add.mp hi.le⟩

lemma const {X} (hx : W.Reg A X) (l : Filter ℝ) (q : ℝ) :
    Pays W l A q (fun _ => X) (W.deg A X + q * len X) :=
  fun _ hε => .of_forall fun _ => ⟨X,hx,(dist_self _).trans_le hε.le,
    le_add_of_nonneg_right hε.le⟩

lemma of_witness (hx : Approximant W u A x x') {d : ℝ → ℝ}
    (ht : Tendsto d u.toFilter (𝓝 (s - q * ulen u x)))
    (he : ∀ n, d n ≤ W.deg A (x' n)) : Pays W u A q x s := by
  have hs := ht.add (hx.tendsto_len.const_mul q)
  rw [sub_add_cancel] at hs
  intro ε hε
  filter_upwards [hx.close.eventually (ge_mem_nhds hε),
    hs.eventually (le_mem_nhds (sub_lt_self s hε))] with n hn hn'
  exact ⟨_, hx.reg n, hn, sub_le_iff_le_add.mp (hn'.trans (add_le_add (he n) le_rfl))⟩

private lemma approx_point {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hc : IsClosed S) (hne : S.Nonempty) (x : α) :
    ∃ y ∈ S, dist x y ≤ 2 * infDist x S := by
  by_cases h : x ∈ S
  · exact ⟨x,h,(dist_self _).trans_le (mul_nonneg zero_le_two infDist_nonneg)⟩
  obtain ⟨y,hy,e⟩ := (infDist_lt_iff hne).mp
    (lt_two_mul_self ((hc.notMem_iff_infDist_pos hne).mp h))
  exact ⟨y,hy,e.le⟩

variable [W.Metric]

lemma witness (h : Pays W u A q x s) (vx : W.VisibleSeq A x) :
    ∃ x', Approximant W u A x x' ∧
      ∃ d : ℝ → ℝ, Tendsto d u.toFilter (𝓝 (s - q * ulen u x)) ∧
      ∀ n, d n ≤ W.deg A (x' n) := by
  let S : Set (W.G.Cut × ℝ) :=
    {p | W.Reg A p.1 ∧ p.2 - q * len p.1 ≤ W.deg A p.1}
  have hc : IsClosed S :=
    (W.isClosed_deg A).preimage (continuous_fst.prodMk
      (continuous_snd.sub (continuous_const.mul (continuous_len.comp continuous_fst))))
  have hne : S.Nonempty :=
    ⟨(⊥, W.deg A ⊥ + q * len (⊥ : W.G.Cut)), vx.bundle.reg_bot, (sub_le_iff_le_add.mpr le_rfl)⟩
  choose y hy he using fun n => approx_point hc hne (x n, s)
  have ht : Tendsto (fun n => infDist (x n, s) S) u.toFilter (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ ha => .of_forall fun _ => ha.trans_le infDist_nonneg, fun ε hε => ?_⟩
    filter_upwards [h _ (half_pos hε)] with n ⟨Y,r,d,e⟩
    rw [infDist_lt_iff hne]
    refine ⟨(Y, s - ε/2), ⟨r, sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr e)⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, sub_sub_cancel, abs_of_pos (half_pos hε)]
    exact max_lt (d.trans_lt (half_lt_self hε)) (half_lt_self hε)
  have h2 := ht.const_mul 2
  rw [mul_zero] at h2
  simp only [Prod.dist_eq, max_le_iff] at he
  have ax : Approximant W u A x (fun n => (y n).1) :=
    ⟨vx, fun n => (hy n).1,
      squeeze_zero (fun _ => dist_nonneg) (fun n => (he n).1) h2⟩
  have hd : Tendsto (fun n => (y n).2) u.toFilter (𝓝 s) :=
    tendsto_const_nhds.congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (he n).2) h2)
  exact ⟨_, ax, _, hd.sub (ax.tendsto_len.const_mul q), fun n => (hy n).2⟩

lemma switch (h : Pays W u A q x s) (vx : W.VisibleSeq A x) (p : ℝ) :
    Pays W u A p x (s + (p-q) * ulen u x) := by
  obtain ⟨_,ax,_,ht,he⟩ := h.witness vx
  refine of_witness ax ?_ he
  rw [sub_mul, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right]
  exact ht

lemma bound (h : Pays W u A q x s) (vx : W.VisibleSeq A x) (a : W.Neutral A) :
    s ≤ q * ulen u x := by
  obtain ⟨_,ax,_,ht,he⟩ := h.witness vx
  exact sub_nonpos.mp <| le_of_tendsto' ht fun n => (he n).trans (a.le (ax.reg n))

lemma bound_const {X} (h : Pays W u A q (fun _ => X) s) (vx : W.Visible A X) :
    s ≤ W.deg A X + q * len X := by
  obtain ⟨x',ax,_,ht,he⟩ := h.witness vx.seq
  rw [ulen_const] at ht
  have hx : Tendsto x' u.toFilter (𝓝 X) := tendsto_const_nhds.congr_dist ax.close
  exact sub_le_iff_le_add.mp
    ((W.isClosed_deg A).mem_of_tendsto (hx.prodMk_nhds ht)
      (.of_forall fun n => ⟨ax.reg n, he n⟩)).2

end Pays
end OAI.NumberTheory.BSD.RADCOM.Rotor
