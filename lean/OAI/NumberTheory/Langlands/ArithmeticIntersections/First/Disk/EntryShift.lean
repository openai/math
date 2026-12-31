module

public import OAI.NumberTheory.Langlands.EntryDepth
public import OAI.NumberTheory.Langlands.CRT

/-! # Radices and general matrix operations on entries -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk

open ArithmeticGeometry.Langlands

open OrdFrame Mixed Filter

variable [Fire] {o : OrdFrame} {p : Nat.Primes}
  {F K : GField}
  {L : Disk o p} {r : Header p F} {s : Header p K}
  {a b : ℝ} {m l : Axes o}
  {U V W : Width o}

lemma length (h : L.Valid) (F : GField) (m : Axes o) (W : Width o) (hab : a ≤ b) :
    len _ (L.seg a b (tape F m W)) = (b-a) * (m.r F * W.w) := by
  refine ((L.W.lens a b).len_wire (wire F m W)).trans ?_
  rw [max_eq_right hab, h.rate, one_mul, vec_rate, Axes.r]

namespace Works
variable [BoxBranchAPI] (er : L.Works r) (es : L.Works s)

/-- Commute a bounded operation through a high enough read. -/
lemma op_lift (er : L.Works r)
    {f : Op K l F m}
    (hf : First.Fits f V.w U.w)
    (hab : a ≤ b) (hw : r.Exact W (b-a)) (le : V.w ≤ W.w) :
    ((L.seg a b).map (arrow V U f)).push (L.entry r m U a b) =
      ((L.seg a b).map (rad K l W V 0)).push
        (((L.seg a b).map (arrow W W f)).push (L.entry r m W a b)) := by
  rw [← er.send m U hw hab, ← Mor.seq_push, ← Mor.seq_push, ← AF.map_seq, ← AF.map_seq,
    rad_zero,rad_zero, arrow_comp _ _ _ _ _ hf, arrow_comp _ _ _ _ _ (First.Fits.id le)]
  rfl

include er es

variable {f : Op K l F m}
  (hf : First.Fits f V.w U.w)
  (hab : a ≤ b)

/-- Coverage in ink propagates to every pair of widths. -/
lemma op_send (hf : First.Fits f V.w U.w) (hab : a ≤ b) (k : Typebar p f)
    (h : ∀ᶠ i in o.U.f, ∀ u ∈ Digit.slit p, ∀ z : blot p K l i,
      (∀ j, z j ∈ s.I (b-a) i u) → ∀ n, k.map i z n ∈ r.I (b-a) i u) :
    ((L.seg a b).map (arrow V U f)).push (L.entry r m U a b) ≤ L.entry s l V a b := by
  have ha := sub_nonneg.mpr hab
  obtain ⟨W,hr,hs,le⟩ := ((er.good.larger ha).and ((es.good.larger ha).and
    (larger_tendsto.eventually (eventually_ge_atTop V.w)))).exists
  rw [er.op_lift hf hab hr le, ← es.send l V hs hab]
  exact Mor.push_mono _ (k.sends (Divides.refl _) (es.tag l hs hab) (er.tag m hr hab) h)

/-- The amount killed at the larger precision is a lower bound
(assuming exact source fit), attained if also the target fits and
the operation steers. -/
def loss (L : Disk o p) (r : Header p F) (f : Op K l F m)
    (U V : Width o) (a b : ℝ) : ℝ :=
  rk (L.entry r m U a b ⊓ ((L.seg a b).map (arrow V U f)).ker)

include hf hab
variable (fit : L.Fits r m U a b) (hr : r.Exact W (b-a)) (le : V.w ≤ W.w)
include fit hr le

omit es
private lemma loss_iff :
    let x := ((L.seg a b).map (arrow W W f)).push (L.entry r m W a b)
    loss L r f U V a b - loss L r f W W a b =
      rk x - rk (((L.seg a b).map (rad K l W V 0)).push x) := by
  have add (U V : Width o) :
      rk (((L.seg a b).map (arrow V U f)).push (L.entry r m U a b)) + loss L r f U V a b =
        rk (L.entry r m U a b) :=
    (len _).sb_push_add ..
  have h := (add U V).trans fit
  have j := (add W W).trans (er.fit m hr hab)
  rw [er.op_lift hf hab hr le] at h
  dsimp only
  linarith

lemma loss_ge : loss L r f W W a b ≤ loss L r f U V a b := by
  rw [← sub_nonneg, er.loss_iff hf hab fit hr le, sub_nonneg]
  exact (len _).sb_push_le ..

include es
lemma loss_exact (hs : s.Exact W (b-a)) (fits : L.Fits s l V a b)
    (h : ((L.seg a b).map (arrow W W f)).push (L.entry r m W a b) ≤ L.entry s l W a b) :
    loss L r f U V a b = loss L r f W W a b := by
  rw [← sub_eq_zero, er.loss_iff hf hab fit hr le, ((es.monic l hs hab fits).mono h).rk_push,
    sub_self]

end Works

variable (hab : a ≤ b)
include hab

lemma rad_ker (h : L.Valid) (F : GField) (m : Axes o) {i : Ix}
    (hop : Hop U.w V.w i) :
    rk (((L.seg a b).map (rad F m U V i)).ker) = (b-a)*(m.r F * i.degree) := by
  obtain ⟨g,hg⟩ := rad_split F m hop
  have he : ((L.seg a b).map (rad F m U V i)).Epic := by
    apply Mor.Epic.of_seq (f := (L.seg a b).map g)
    rw [← AF.map_seq, hg, AF.map_aid]
    exact (IsoA.refl _).hom_epic
  have hs := (len _).sb_pull ((L.seg a b).map (rad F m U V i)) ⊤
  rw [Mor.pull_top,he.range,top_inf_eq,Length.sb_top,Length.sb_top,
    length h _ _ _ hab,length h _ _ _ hab,← hop.sub_degree] at hs
  change (len _).sb _ = _
  linarith

namespace Works
variable [BoxBranchAPI] (er : L.Works r) (m)
include er

lemma rad_send {i : Ix} (hi : 0 ≤ i) (hw : V.w + i.degree ≤ U.w) :
    ((L.seg a b).map (rad F m U V i)).push (L.entry r m U a b) ≤ L.entry r m V a b := by
  refine er.op_send er (factor_fits F m hi hw) hab (weightBar ..) ?_
  exact .of_forall fun _ _ _ _ h n => by
    simp only [weightBar,LinearMap.smul_apply, LinearMap.id_coe,id_eq,Pi.smul_apply]
    exact Submodule.smul_of_tower_mem _ _ (h n)

lemma wider (hw : V.w ≤ U.w) :
    rk (L.entry r m U a b) ≤ rk (L.entry r m V a b) + (b-a)*(m.r F * (U.w - V.w)) := by
  let i : Ix := Finsupp.single p (U.w - V.w)
  have he : i.degree = U.w-V.w := Finsupp.degree_single ..
  have hi : 0 ≤ i := Finsupp.single_nonneg.mpr (by linarith)
  have hop : Hop U.w V.w i := ⟨hi,V.nonneg,by linarith⟩
  rw [← he, ← rad_ker hab er.ready F m hop]
  apply le_trans ((len _).sb_push_add ((L.seg a b).map (rad F m U V i)) _).ge
  exact add_le_add (rk_mono (er.rad_send m hab hi (by linarith)))
    ((len L.W.D).sb_mono inf_le_right)

open Topology

lemma close (h : ∀ ε : ℝ, 0 < ε → L.Fits r m (o.ppow p (U.w+ε)) a b) :
    L.Fits r m U a b := by
  refine le_antisymm (er.size_le m U hab) ?_
  have ht : Tendsto (fun ε => rk (L.entry r m U a b) + (b-a)*(m.r F * ε))
      (𝓝[>] 0) (𝓝 (rk (L.entry r m U a b))) := by
    simpa using tendsto_const_nhds (x := rk (L.entry r m U a b)) |>.add
      (((tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto (fun ε => ε) (𝓝[>] 0) (𝓝 (0:ℝ))).const_mul
      (m.r F)).const_mul (b-a))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  have hu := ppow_w (o:=o) p (add_nonneg U.nonneg he.le)
  have g := er.wider m hab (U:=o.ppow p (U.w+ε)) (V:=U) (by linarith)
  unfold Fits at h
  rwa [h ε he,hu,add_sub_cancel_left] at g

lemma active (h : Active p r.f (U.w - r.t)) : L.Fits r m U a b := by
  obtain ⟨C,hC⟩ := h
  apply er.close m hab
  intro ε he
  have hx := Real.exp_pos C.x
  refine er.fits_chain_all m _ (half_pos (mul_pos he hx)) ?_ hab
  intro c d k hk
  refine er.fit m ⟨ppow_pure p _, C.preciseV _ er.good.trend (ppow_pure p _)
    (sub_nonneg.mpr k) ?_⟩ k
  rw [ppow_w _ (add_nonneg U.nonneg he.le)]
  exact (hk.trans_lt (half_lt_self (mul_pos he hx))).trans_le
    (mul_le_mul_of_nonneg_right (by linarith) hx.le)

end Works
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk
