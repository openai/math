module
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Draft
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Select
public import OAI.NumberTheory.BSD.C05.Energy.PaintNorm
public import OAI.NumberTheory.BSD.C05.Energy.Hypograph

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints
open Filter Topology HeckeWeil.AR

variable {P : Paint} {L K : Type*} [RankLat L] [Lattice K] [BoundedOrder K]
  {ι : Type*}

namespace MDraft

/-- The family of presentations p recovers x: x regular, and cuts and
degrees converge along l to x and its degree. -/
structure Recover (A : MDraft P L K) (D : MatrixDegree P L) (l : Filter ι)
    (p : ι → K) (x : L) : Prop where
  reg : D.reg x
  cut : Tendsto (fun i => A.cut (p i)) l (𝓝 x)
  d : Tendsto (fun i => A.d (p i)) l (𝓝 (D.d x))

/-- D is the closure of A. -/
structure IsClose (A : MDraft P L K) (D : MatrixDegree P L) : Prop where
  closed : D.Closed
  rusc : D.RUSC
  reg (p) : D.reg (A.cut p)
  le (p) : A.d p ≤ D.d (A.cut p)
  top : A.d ⊤ = D.d ⊤
  recover {x} : D.reg x → ∃ p : ℕ → K, A.Recover D atTop p x

variable {A : MDraft P L K} {D : MatrixDegree P L} {x y : L} {l : Filter ι}
    {p q : ι → K}

lemma recover_const (p : K) (hp : D.reg (A.cut p)) (hd : A.d p = D.d (A.cut p)) :
    A.Recover D l (fun _ => p) (A.cut p) :=
  ⟨hp, tendsto_const_nhds, by rw [← hd]; exact tendsto_const_nhds⟩

lemma recover_bot (A : MDraft P L K) (D : MatrixDegree P L) :
    A.Recover D l (fun _ => ⊥) ⊥ := by
  rw [← map_bot A.cut]
  exact recover_const _ (by simp) (by simp)

lemma Recover.comp (h : A.Recover D l p x) {κ : Type*} {k : Filter κ} {f : κ → ι}
    (hf : Tendsto f k l) : A.Recover D k (fun j => p (f j)) x :=
  ⟨h.reg, h.cut.comp hf, h.d.comp hf⟩

namespace IsClose
variable (h : A.IsClose D)
include h

lemma recover_top : A.Recover D l (fun _ => ⊤) ⊤ := by
  rw [← TopHomClass.map_top A.cut]
  exact recover_const _ (by simp) (by simpa using h.top)

/-- Even presentations of unbounded negative degree near a regular
cut cannot improve its degree in the order (up to a small error). -/
lemma cap (hx : D.reg x) (hp : Tendsto (fun i => A.cut (p i)) l (𝓝 x)) :
    Paint.Cap (fun i => A.d (p i)) l (D.d x) := by
  intro ε hε
  filter_upwards [hp.eventually (h.rusc hx ε hε)] with i hi
  exact (h.le _).trans (hi (h.reg _))

lemma sort (hp : A.Recover D l p x) (hq : A.Recover D l q y) (hxy : x ≤ y) :
    A.Recover D l (p ⊓ q) x ∧ A.Recover D l (p ⊔ q) y := by
  have hlo : Tendsto (fun i => A.cut ((p ⊓ q) i)) l (𝓝 x) := by
    simpa [inf_eq_left.mpr hxy] using hp.cut.inf_nhds hq.cut
  have hhi : Tendsto (fun i => A.cut ((p ⊔ q) i)) l (𝓝 y) := by
    simpa [sup_eq_right.mpr hxy] using hp.cut.sup_nhds hq.cut
  have pair := (h.cap hp.reg hlo).tendsto_pair (h.cap hq.reg hhi)
    (hp.d.add hq.d) (Eventually.of_forall fun i => A.supermod _ _)
  exact ⟨⟨hp.reg, hlo, pair.1⟩, hq.reg, hhi, pair.2⟩

variable {J : Type*} [Preorder J]

lemma canSelect (x : J → L) (hr : ∀ j, D.reg (x j)) (hm : Monotone x) :
    CanSelect (fun j (p : ℕ → K) => A.Recover D atTop p (x j)) :=
  ⟨fun j => h.recover (hr j), fun hij hp hq => h.sort hp hq (hm hij)⟩

/-- Joint recovery of a monotone family. Force literal endpoints at
indices a and b. (Use `.canSelect … |>.select` without this requirement.) -/
lemma recover_pair [Finite J] (x : J → L) (hr : ∀ j, D.reg (x j)) (hm : Monotone x)
    {a b : J} (hab : a < b) (ha : x a = ⊥) (hb : x b = ⊤) :
    ∃ p : J → ℕ → K, (∀ j, A.Recover D atTop (p j) (x j)) ∧ Monotone p ∧ p a = ⊥ ∧ p b = ⊤ :=
  (h.canSelect x hr hm).select_pair hab (ha.symm ▸ A.recover_bot D)
    (hb.symm ▸ h.recover_top) bot_le

lemma tendsto_closed_d (hp : A.Recover D l p x) :
    Tendsto (fun i => D.d (A.cut (p i))) l (𝓝 (D.d x)) := by
  apply Paint.Cap.tendsto
  · intro ε hε
    filter_upwards [hp.cut.eventually (h.rusc hp.reg ε hε)] with i hi using hi (h.reg _)
  · exact hp.d.neg.swatch_cap.mono (Eventually.of_forall fun _ => neg_le_neg (h.le _))

variable {E : MatrixDegree P L}

lemma least (hc : E.Closed) (hr : ∀ p, E.reg (A.cut p)) (hd : ∀ p, A.d p ≤ E.d (A.cut p))
    (hx : D.reg x) : E.reg x ∧ D.d x ≤ E.d x := by
  obtain ⟨p, hp⟩ := h.recover hx
  exact (show IsClosed E.hypograph from hc).mem_of_tendsto (hp.cut.prodMk_nhds hp.d)
    (Eventually.of_forall fun i => ⟨hr _, hd _⟩)

lemma unique (g : A.IsClose E) : D = E := by
  have f x := h.least (x := x) g.closed g.reg g.le
  have k x := g.least (x := x) h.closed h.reg h.le
  exact D.ext E (fun _ => ⟨fun hx => (f _ hx).1, fun hx => (k _ hx).1⟩) (fun _ hx =>
    (f _ hx).2.antisymm (k _ (f _ hx).1).2)

variable {X : P.Swatch}

lemma view_top (hX : 0 ≤ X) : (A.view X).d ⊤ = (D.view X).d ⊤ := by
  rw [A.view_top hX, h.top, D.d_view hX]

lemma call_fee (hX : 0 ≤ X) {I : Type*} [Fintype I] (V : I → L) (a : I → ℝ) :
    ((A.view X).fee V a).call = ((D.view X).fee V a).call := by
  ext s
  apply le_antisymm
  · apply A.call_fee_le _ _ hX
    intro p
    apply le_trans _ (Degree.le_call _ (h.reg p) _)
    rw [Degree.d_fee_eq _ _ _ (h.reg p), D.d_view hX]
    exact sub_le_sub (add_le_add (P.dot_mono_right hX (h.le p)) le_rfl) le_rfl
  · apply Degree.call_le
    intro x hx
    rw [(D.view X).d_fee_eq _ _ hx, D.d_view hX]
    obtain ⟨p, hp⟩ := h.recover hx
    have td := P.tendsto_dot (tendsto_const_nhds (x := X)) hp.d
    have tf := ((Degree.continuous_receipt V a).tendsto x).comp hp.cut
    exact le_of_tendsto ((td.add tf).sub (hp.cut.len.const_mul s))
      (Eventually.of_forall fun i => A.le_call_fee _ _ hX (p i) s)

lemma call (hX : 0 ≤ X) : (A.view X).call = (D.view X).call := by
  simpa using h.call_fee hX (fun _ : Unit => ⊥) 0

end IsClose

/-- Closure if it exists (unambiguous). -/
def close (A : MDraft P L K) : MatrixDegree P L :=
  haveI : Nonempty (MatrixDegree P L) := ⟨0⟩
  Classical.epsilon A.IsClose

lemma isClose_of_exists (h : ∃ D, A.IsClose D) : A.IsClose A.close :=
  Classical.epsilon_spec h

lemma IsClose.close_eq (h : A.IsClose D) : A.close = D :=
  (isClose_of_exists ⟨_, h⟩).unique h

end MDraft

namespace MatrixDegree

def IsClose (D E : MatrixDegree P L) := D.draft.IsClose E

def close (D : MatrixDegree P L) := D.draft.close

namespace IsClose
variable {D E : MatrixDegree P L} (h : D.IsClose E) {x : L} {X : P.Swatch}
include h

lemma draft : D.draft.IsClose E := h

lemma closed : E.Closed := h.draft.closed

lemma rusc : E.RUSC := h.draft.rusc

lemma reg (hx : D.reg x) : E.reg x := h.draft.reg ⟨_, hx⟩

lemma le (hx : D.reg x) : D.d x ≤ E.d x := h.draft.le ⟨_, hx⟩

lemma top : D.d ⊤ = E.d ⊤ := h.draft.top

lemma unique {F : MatrixDegree P L} (g : D.IsClose F) : E = F :=
  h.draft.unique g.draft

lemma close_eq : D.close = E := h.draft.close_eq

lemma recover (hx : E.reg x) :
    ∃ p : ℕ → L, (∀ i, D.reg (p i)) ∧ Tendsto p atTop (𝓝 x) ∧
      Tendsto (fun i => D.d (p i)) atTop (𝓝 (E.d x)) := by
  obtain ⟨p, hp⟩ := h.draft.recover hx
  exact ⟨fun i => (p i).1, fun i => (p i).2, hp.cut, hp.d⟩

lemma d_eq (rusc : D.RUSC) (hx : D.reg x) : D.d x = E.d x := by
  obtain ⟨p, r, c, d⟩ := h.recover (h.reg hx)
  have cap : Paint.Cap (fun i => D.d (p i)) atTop (D.d x) := by
    intro ε hε
    filter_upwards [c.eventually (rusc hx ε hε)] with i hi using hi (r i)
  exact (h.le hx).antisymm (cap.limit_le d (Eventually.of_forall fun _ => le_rfl))

lemma eq_of_closed (hc : D.Closed) : D = E := by
  have k x := h.draft.least (x := x) hc (fun p => p.2) (fun _ => le_rfl)
  exact D.ext E (fun _ => ⟨h.reg, fun hx => (k _ hx).1⟩)
    (fun _ hx => (h.le hx).antisymm (k _ (h.reg hx)).2)

lemma view_top (hX : 0 ≤ X) : (D.view X).d ⊤ = (E.view X).d ⊤ := by
  rw [D.d_view hX, E.d_view hX, h.top]

lemma call_fee (hX : 0 ≤ X) {I : Type*} [Fintype I] (V : I → L) (a : I → ℝ) :
    ((D.view X).fee V a).call = ((E.view X).fee V a).call := by
  simpa using h.draft.call_fee hX V a

lemma call (hX : 0 ≤ X) : (D.view X).call = (E.view X).call := by
  simpa using h.draft.call hX

end IsClose
end MatrixDegree

/-! ## Calls on intervals

Approximate interval calls on recovering endpoints, uniformly
for bounded tests and strikes. Clamping to both presentations'
bounds costs endpoint errors. Even when nearby degrees are very
negative, the one-sided form of the error bound suffices.
-/

namespace MDraft

variable (A : MDraft P L K)
  {X : P.Swatch} {s : ℝ} {p q r : K}

private def val (X : P.Swatch) (s : ℝ) (x : L) (d : P.Swatch) : ℝ :=
  X ⬝ₘ d - s * len x

private def v (X : P.Swatch) (s : ℝ) (p : K) :=
  val X s (A.cut p) (A.d p)

private lemma v_mod (hX : 0 ≤ X) (s : ℝ) (p q : K) :
    A.v X s p + A.v X s q ≤ A.v X s (p ⊓ q) + A.v X s (p ⊔ q) := by
  unfold v val
  rw [sub_add_sub_comm, sub_add_sub_comm _ _ (_ ⬝ₘ A.d (_ ⊔ _)), map_inf A.cut, map_sup A.cut,
    ← mul_add, ← mul_add, len_val, ← Paint.dot_add_right, ← Paint.dot_add_right]
  exact sub_le_sub (P.dot_mono_right hX (A.supermod p q)) le_rfl

private lemma v_le (hX : 0 ≤ X) (hpr : p ≤ r) (hrq : r ≤ q) (s : ℝ) :
    A.v X s r ≤ A.callBetween X p q s + A.v X s p := by
  unfold v val
  linarith only [A.le_callBetween hX hpr hrq s]

private lemma v_call_le (hpq : p ≤ q) {b : ℝ}
    (h : ∀ r, p ≤ r → r ≤ q → A.v X s r ≤ b + A.v X s p) :
    A.callBetween X p q s ≤ b := by
  apply A.callBetween_le hpq
  intro r hpr hrq
  specialize h r hpr hrq
  unfold v val at h
  linarith only [h]

private lemma clamp (hX : 0 ≤ X) (hpq : p ≤ q) (s : ℝ) (r : K) :
    A.v X s r ≤ A.callBetween X p q s + A.v X s (r ⊓ p) + A.v X s (r ⊔ q) - A.v X s q := by
  have u := A.v_mod hX s (r ⊔ p) q
  rw [sup_assoc, sup_eq_right.mpr hpq] at u
  have hcl : p ≤ (r ⊔ p) ⊓ q := le_inf le_sup_right hpq
  linarith only [u, A.v_mod hX s r p, A.v_le hX hcl inf_le_right s]

variable {A}

/-- A common one-sided bound for the excess valuation whenever
cut distance and upper-order degree error are small enough. -/
private lemma bound (P : Paint) (L : Type*) [RankLat L] (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ (X : P.Swatch), 0 ≤ X → ‖X‖ ≤ B → ∀ s, |s| ≤ B →
      ∀ (x y : L) (d e : P.Swatch), dist x y ≤ t → d ≤ e + t • 1 →
      val X s x d ≤ val X s y e + ε := by
  let C := (B • (1 : P.Swatch)) ⬝ₘ 1
  have tpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ct : Tendsto (fun t => t * (C+B)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (C+B)
  obtain ⟨t, ht, hc⟩ := (tpos.and (ct.eventually (gt_mem_nhds he))).exists
  change t * (C+B) < ε at hc
  refine ⟨t, ht, ?_⟩
  intro X hX hB s hs x y d e hxy hde
  have dm := P.dot_mono_right hX hde
  rw [Paint.dot_add_right, Paint.dot_smul_right] at dm
  have tr : X ⬝ₘ 1 ≤ C := P.dot_one_mono (P.le_smul_one hB)
  have lk : s * (len y - len x) ≤ B * t := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    rw [dist_comm, dist_eq_d1] at hxy
    exact mul_le_mul hs ((abs_sub_le_d1 ..).trans hxy) (abs_nonneg _) ((abs_nonneg _).trans hs)
  unfold val
  linarith only [hc, dm, lk, mul_le_mul_of_nonneg_left tr ht.le]

namespace IsClose

variable {D : MatrixDegree P L} (h : A.IsClose D) {x y : D.Presentation} {ε : ℝ}

/-- Error hypothesis for one endpoint. -/
private def endBound (A : MDraft P L K) (p : K) (x : D.Presentation)
    (X : P.Swatch) (s ε : ℝ) : Prop :=
  D.draft.v X s x ≤ A.v X s p + ε ∧
  ∃ δ, dist (A.cut p) x.1 < δ ∧
    ∀ z : D.Presentation, dist z.1 x.1 < δ → D.draft.v X s z ≤ D.draft.v X s x + ε

include h

private lemma end_evt (B : ℝ) (he : 0 < ε)
    {l : Filter ι} {f : ι → K} (hf : A.Recover D l f x.1) :
    ∀ᶠ i in l, ∀ X : P.Swatch, 0 ≤ X → ‖X‖ ≤ B → ∀ s, |s| ≤ B →
      endBound A (f i) x X s ε := by
  obtain ⟨t, ht, k⟩ := bound P L B he
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (h.rusc x.2 t ht)
  filter_upwards [Metric.tendsto_nhds.mp hf.cut _ (lt_min ht hδ), hf.d.eventually_swatch_ge ht]
    with i hc hi X hX hB s hs
  refine ⟨?_, min t δ, hc, ?_⟩
  · exact k X hX hB s hs _ _ _ _ ((dist_comm ..).trans_le ((lt_min_iff.mp hc).1.le)) hi
  · intro z hz
    exact k X hX hB s hs _ _ _ _ (lt_min_iff.mp hz).1.le (hd (lt_min_iff.mp hz).2 z.2)

private lemma v_dom (hX : 0 ≤ X) (s : ℝ) (r : K) :
    A.v X s r ≤ D.draft.v X s ⟨_, h.reg r⟩ :=
  sub_le_sub (P.dot_mono_right hX (h.le r)) le_rfl

private lemma upper (hX : 0 ≤ X) (hpq : p ≤ q) (hxy : x ≤ y)
    (hp : endBound A p x X s ε) (hq : endBound A q y X s ε) :
    A.callBetween X p q s ≤ D.draft.callBetween X x y s + 3*ε := by
  obtain ⟨kp, δ, hδ, lo⟩ := hp
  obtain ⟨-, d, hd, hi⟩ := hq
  apply A.v_call_le hpq
  intro r hpr hrq
  let z : D.Presentation := ⟨_, h.reg r⟩
  have h1 : dist (z.1 ⊓ x.1) x.1 < δ := by
    rw [dist_rank_of_le inf_le_right, inf_comm, ← gap_eq]
    rw [dist_comm, dist_eq_d1] at hδ
    exact (gap_anti_right _ (OrderHomClass.mono A.cut hpr)).trans_lt
      ((gap_le_d1 ..).trans_lt hδ)
  have h2 : dist (z.1 ⊔ y.1) y.1 < d := by
    rw [dist_comm, dist_rank_of_le le_sup_right, ← gap_eq_sup]
    rw [dist_eq_d1] at hd
    exact (gap_mono_left (OrderHomClass.mono A.cut hrq) _).trans_lt
      ((gap_le_d1 ..).trans_lt hd)
  apply (h.v_dom hX s r).trans
  change D.draft.v X s z ≤ _
  linarith only [kp, lo (z ⊓ x) h1, hi (z ⊔ y) h2, D.draft.clamp hX hxy s z]

private lemma lower (hX : 0 ≤ X) (hpq : p ≤ q) (hxy : x ≤ y)
    (hp : endBound A p x X s ε) (hq : endBound A q y X s ε) :
    D.draft.callBetween X x y s ≤ A.callBetween X p q s + 3*ε := by
  obtain ⟨-, δ, hδ, lo⟩ := hp
  obtain ⟨kq, d, hd, hi⟩ := hq
  apply D.draft.v_call_le hxy
  intro z hxz hzy
  obtain ⟨f, hf⟩ := h.recover z.2
  have hv : Tendsto (fun i => A.v X s (f i)) atTop (𝓝 (D.draft.v X s z)) :=
    (P.tendsto_dot (tendsto_const_nhds (x := X)) hf.d).sub (hf.cut.len.const_mul _)
  apply le_of_tendsto hv
  have h1 : dist (z.1 ⊓ A.cut p) x.1 < δ := by
    refine lt_of_le_of_lt ?_ hδ
    rw [dist_eq_d1, dist_eq_d1]
    simpa [inf_eq_right.mpr (show x.1 ≤ z.1 from hxz)] using
      d1_inf_left_le z.1 (A.cut p) x.1
  have h2 : dist (z.1 ⊔ A.cut q) y.1 < d := by
    refine lt_of_le_of_lt ?_ hd
    rw [dist_eq_d1, dist_eq_d1]
    simpa [sup_eq_right.mpr (show z.1 ≤ y.1 from hzy)] using
      d1_sup_left_le z.1 (A.cut q) y.1
  filter_upwards [
    ((hf.cut.inf_nhds tendsto_const_nhds).dist tendsto_const_nhds).eventually (gt_mem_nhds h1),
    ((hf.cut.sup_nhds tendsto_const_nhds).dist tendsto_const_nhds).eventually (gt_mem_nhds h2)]
    with i h1 h2
  have low := (h.v_dom hX s (f i ⊓ p)).trans (lo _ (by
    change dist (A.cut _) x.1 < δ; rw [map_inf A.cut]; exact h1))
  have high := (h.v_dom hX s (f i ⊔ q)).trans (hi _ (by
    change dist (A.cut _) y.1 < d; rw [map_sup A.cut]; exact h2))
  linarith only [kq, low, high, A.clamp hX hpq s (f i)]

/-- Uniform interval-call recovery: given approximants recovering the two
endpoints, the calls on the approximating *literal* interval approximate
those on the target interval, for all bounded tests and bounded strikes
simultaneously. -/
lemma approx_callBetween {l : Filter ι} {p q : ι → K} {x y : L}
    (hp : A.Recover D l p x) (hq : A.Recover D l q y)
    (hpq : ∀ᶠ i in l, p i ≤ q i) (hxy : x ≤ y) (B : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ X : P.Swatch, 0 ≤ X → ‖X‖ ≤ B → ∀ s, |s| ≤ B →
      |A.callBetween X (p i) (q i) s - (D.view X).callBetween x y s| ≤ ε := by
  have he' : 0 < ε/3 := by positivity
  let a : D.Presentation := ⟨x, hp.reg⟩
  let b : D.Presentation := ⟨y, hq.reg⟩
  have hab : a ≤ b := hxy
  filter_upwards [h.end_evt (x := a) B he' hp, h.end_evt (x := b) B he' hq, hpq]
    with i k t u X hX hB s hs
  specialize k X hX hB s hs
  specialize t X hX hB s hs
  have e := D.draft_callBetween hX hab
  change _ = (D.view X).callBetween x y at e
  rw [← e, abs_sub_le_iff]
  constructor
  · linarith only [h.upper hX u hab k t]
  · linarith only [h.lower hX u hab k t]

lemma tendsto_callBetween {l : Filter ι} {p q : ι → K} {x y : L}
    (hp : A.Recover D l p x) (hq : A.Recover D l q y)
    (hpq : ∀ᶠ i in l, p i ≤ q i) (hxy : x ≤ y) (hX : 0 ≤ X) (s : ℝ) :
    Tendsto (fun i => A.callBetween X (p i) (q i) s) l (𝓝 ((D.view X).callBetween x y s)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.approx_callBetween hp hq hpq hxy (max ‖X‖ |s|) (half_pos he)] with i k
  rw [Real.dist_eq]
  exact (k _ hX (le_max_left ..) _ (le_max_right ..)).trans_lt (half_lt_self he)

lemma callBetween (hpq : p ≤ q) (hp : A.d p = D.d (A.cut p)) (hq : A.d q = D.d (A.cut q))
    (hX : 0 ≤ X) :
    A.callBetween X p q = (D.view X).callBetween (A.cut p) (A.cut q) := by
  ext s
  have t := h.tendsto_callBetween (l := pure ()) (recover_const p (h.reg p) hp)
    (recover_const q (h.reg q) hq) (Eventually.of_forall fun _ => hpq)
    (OrderHomClass.mono A.cut hpq) hX s
  exact tendsto_nhds_unique tendsto_const_nhds t

end IsClose
end MDraft

lemma MatrixDegree.IsClose.callBetween {D E : MatrixDegree P L} (h : D.IsClose E)
    {x y : L} (hxy : x ≤ y) (hx : D.reg x) (hy : D.reg y)
    (hdx : D.d x = E.d x) (hdy : D.d y = E.d y) {X : P.Swatch} (hX : 0 ≤ X) :
    (D.view X).callBetween x y = (E.view X).callBetween x y :=
  let p : D.Presentation := ⟨x, hx⟩
  let q : D.Presentation := ⟨y, hy⟩
  have hpq : p ≤ q := hxy
  (D.draft_callBetween hX hpq).symm.trans (h.draft.callBetween hpq hdx hdy hX)

/-! ## Sufficient condition -/

structure MDraft.Good (A : MDraft P L K) (e : P.Euler) : Prop where
  finite {X} : 0 ≤ X → (A.view X).Finite
  gain {X} (hx : P.PD X) (i : P.I) (y : P.axis i → ℝ) (p : K) :
    ((A.view X).feeOne (A.cut p)).energy + e X (P.probe i y) + P.probe i y ⬝ₘ A.d p ≤
      ((A.view (X + P.probe i y)).feeOne (A.cut p)).energy

class DraftAPI : Prop where
  close {P : Paint} {L K : Type 1} [RankLat L] [Lattice K] [BoundedOrder K]
      {A : MDraft P L K} {e} : A.Good e → A.IsClose A.close

lemma MDraft.Good.isClose [DraftAPI] {L K : Type 1} [RankLat L] [Lattice K] [BoundedOrder K]
    {A : MDraft P L K} {e} (h : A.Good e) : A.IsClose A.close :=
  DraftAPI.close h

end OAI.NumberTheory.BSD.Paints
