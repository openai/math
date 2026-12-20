module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Starting
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay

/-!
# Intermediate panels on a route

These panels, used after the initial advance, have
* only positive axes remaining, with full grid of torsion points there;
* one fixed label on each processed axis;
* a test on the whole band spanning the clusters, with thickness `1 / N`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR

variable {E : Curve} {g : ℕ} {s : Play E g}

/-- Test-sized shape. -/
def roadTest (s : Play E g) (c : Cluster E g) (a : Fin g → ℝ) : Sim E g :=
  ⟨region c.x (2*s.radius) (1/N s.n),s.color,c.P,a⟩

/-- Membership in a road deck. -/
def Member (s : Play E g) (c : Cluster E g) (todo : Finset (Axis g))
    (b : Cluster E g) : Prop :=
  b.x = c.x ∧ ∀ i, if i.succ ∈ todo then b.P i ∈ s.tor else b.P i = c.P i

lemma Member.legal {c todo b} (m : s.Member c todo b) (hc : s.Legal c) :
    s.Legal b := by
  intro i
  have t := m.2 i
  split at t
  · exact s.tor_rational t
  · rw [t]; exact hc i

lemma road_deck (s : Play E g) (c : Cluster E g) (todo : Finset (Axis g)) :
    ∃ deck : Finset (Cluster E g), deck.card ≤ ∏ i ∈ todo, cnt g s.n i ∧
      ∀ b, b ∈ deck ↔ s.Member c todo b := by
  classical
  let I := (i : todo) → Fin (cnt g s.n i.val)
  let p (l : I) : Cluster E g :=
    ⟨c.x, fun i => if h : i.succ ∈ todo then
      (s.torEquiv i (l ⟨_,h⟩)).val else c.P i⟩
  refine ⟨Finset.univ.image p, Finset.card_image_le.trans ?_, fun b => ?_⟩
  · rw [← Finset.prod_attach]
    simp [I,Fintype.card_pi]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨l,_,rfl⟩
    refine ⟨rfl, fun i => ?_⟩
    dsimp only [p]
    split
    · exact Subtype.property _
    · rfl
  intro m
  let k (i : Axis g) : i ∈ todo → Fin (cnt g s.n i) :=
    Fin.cases (fun _ => ⟨0,cnt_pos ..⟩)
      (fun i h => (s.torEquiv i).symm ⟨b.P i, by simpa [h] using m.2 i⟩) i
  refine ⟨fun i => k _ i.property,Finset.mem_univ _,Cluster.ext m.1.symm (funext fun i => ?_)⟩
  dsimp only [p]
  split
  · simp [k]
  next h => exact (by simpa [h] using m.2 i : b.P i = c.P i).symm

def roadDeck (s : Play E g) (c : Cluster E g) (todo : Finset (Axis g)) :=
  (road_deck s c todo).choose

lemma road_member {c todo b} :
    b ∈ s.roadDeck c todo ↔ s.Member c todo b :=
  (road_deck s c todo).choose_spec.2 b

lemma road_usable {c} (hc : s.Legal c) (todo) :
    s.Usable todo (s.roadDeck c todo) :=
  ⟨fun _ hb => (road_member.mp hb).legal hc, (road_deck s c todo).choose_spec.1⟩

/-- Intermediate coefficient at each axis, slightly under budget. -/
def via (s : Play E g) (β : Axis g → ℝ) (i : Fin g) :=
  β i.succ - 1 / (2 * s.n)

/-- Intermediate panel: c prescribes starting band and test labels.
The clusters of the deck have torsion labels on remaining axes,
labels agreeing with c on the other axes. -/
def road (s : Play E g) (β : Axis g → ℝ) (c : Cluster E g)
    (todo : Finset (Axis g)) : s.Panel :=
  ⟨todo,s.roadDeck c todo,s.S.sim (s.roadTest c (s.via β))⟩

def Fares (s : Play E g) (β : Axis g → ℝ) : Prop :=
  ∀ i, β i ∈ Set.Icc (1 / (s.n:ℝ)) (2*s.n)

def rest (g : ℕ) : Finset (Axis g) := Finset.univ.erase 0

lemma member_rest {c b} :
    s.Member c (rest g) b ↔ b.x = c.x ∧ s.Tor b := by
  simp [rest,Member,Stage.Tor]

namespace Ready
variable (h : s.Ready)
include h

lemma road_dims (c a) : Dimensions (s.roadTest c a).box c.x (2*s.radius) (1/N s.n) :=
  dimensions_region _ (by pmoney h only) (by pmoney h only)

lemma span_road (c a) : s.span c.x ≤ (s.roadTest c a).box := by
  rw [Box.le_def,Band.le_def,(h.road_dims ..).lo,(h.road_dims ..).hi,
    (h.road_dims ..).height,(h.span _).lo,(h.span _).hi,(h.span _).height]
  exact ⟨⟨le_rfl,le_rfl⟩,by pmoney h only⟩

variable {c : Cluster E g} {β : Axis g → ℝ}

lemma road_valid (hc : s.Legal c) {a} (nn : ∀ i, 0 ≤ a i) :
    (s.roadTest c a).Valid s.W s.k :=
  ⟨by rw [(h.road_dims ..).height]; pmoney h only,
   by rw [(h.road_dims ..).mass]; pmoney h only,
   h.depth_le,hc,nn⟩

lemma via_ok (hb : s.Fares β) (i) :
    s.via β i ∈ Set.Ioc (0:ℝ) (2*s.n) := by
  rw [via]
  pmoney h only [hb i.succ]

lemma via_valid (hc : s.Legal c) (hb : s.Fares β) :
    (s.roadTest c (s.via β)).Valid s.W s.k :=
  h.road_valid hc (fun _ => (h.via_ok hb _).1.le)

lemma road_sound (hc : s.Legal c) (hb : s.Fares β) (todo) :
    s.Sound (s.road β c todo) :=
  ⟨road_usable hc _, h.prices.sim_cap _ (h.via_valid hc hb),
    h.prices.sim_split _ (h.via_valid hc hb)⟩

end Ready

/-! ## Predictions

* Test containing a card (and sufficiently mild) gives high prediction.
* Two mechanisms for zero prediction: unrelated bands; distinct labels
  with small combined aperture.
-/

private lemma y_strict {f : Sim E g} {R W : ℝ} {k} (hf : f.Valid W k)
    {i} (ci : 0 < f.c i) {t} (p : 0 < f.score R t) :
    t.y i / R < (f.c i)⁻¹ := by
  have mem := f.score_pos p
  have Rp := (mem.2.2 i).1.trans_le (mem.2.2 i).2
  rw [Sim.score, Set.indicator_of_mem mem, Age.normScore] at p
  have lt := sub_pos.mp ((lt_max_iff.mp p).resolve_right (lt_irrefl _))
  rw [inv_eq_one_div, lt_div_iff₀' ci]
  apply lt_of_le_of_lt _ (lt.trans_le (sub_le_self _
    (div_pos mem.2.1.1 hf.pos).le))
  exact Finset.single_le_sum (f := fun j => f.c j * (t.y j / R))
    (fun j _ => mul_nonneg (hf.coeff j) (div_pos (mem.2.2 j).1 Rp).le)
    (Finset.mem_univ i)

namespace Ready
variable (h : s.Ready)
include h

/-- Containment plus sufficiently mild thickness and coefficients. -/
lemma pred_high {c} (hc : s.Legal c) {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    {f : Sim E g} (valid : f.Valid s.W s.k)
    (box : s.span c.x ≤ f.box) (thick : 1 / N s.n ≤ f.box.h)
    (color : s.color.colors ⊆ f.color.colors)
    (labels : ∀ i, 0 < f.c i → f.P i = c.P i)
    (bound : ∀ i, f.c i ≤ 2*s.n) :
    1 - slack s.n ≤ s.pred (s.S.sim f) (s.small c r) := by
  rw [pred,le_div_iff₀ h.mp,← h.small_len hc r]
  have v := h.valid hc r
  have le := (h.le_span c hr).trans box
  apply h.plateau v valid le color labels
  intro t p
  have mem := Sim.score_pos _ p
  have age : t.u ≤ s.radius := mem.2.1.2.trans_eq (h.shape ..).height
  have fee (i : Fin g) : f.c i * (t.y i / s.R) ≤ N s.n ^ (-0.8:ℝ) := by
    have ax : t.y i / s.R < Find.v s.n s.j i.succ :=
      (y_strict v (inv_pos.mpr (h.vp i.succ)) p).trans_eq (inv_inv _)
    apply (mul_le_mul_of_nonneg_left ax.le (valid.coeff i)).trans
    pmoney h only [bound i]
  rw [Sim.score,Set.indicator_of_mem (rect_mono le _ mem),Age.normScore]
  apply le_max_of_le_left
  rw [sub_sub,sub_le_sub_iff_left]
  apply (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => fee i))).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  pmoney h only [age,thick]

lemma road_high {c} (hc : s.Legal c) (todo : Finset (Axis g))
    {f : Sim E g} (valid : f.Valid s.W s.k)
    (box : s.span c.x ≤ f.box) (thick : 1 / N s.n ≤ f.box.h)
    (color : s.color.colors ⊆ f.color.colors)
    (labels : ∀ i, 0 < f.c i → f.P i = c.P i ∧ i.succ ∉ todo)
    (bound : ∀ i, f.c i ≤ 2*s.n) :
    ∀ a ∈ s.pool (s.roadDeck c todo), 1 - slack s.n ≤ s.pred (s.S.sim f) a := by
  intro a ha
  obtain ⟨b,hb,_,_,hr,_,rfl⟩ := pool_mem_small h ha
  have m := road_member.mp hb
  apply h.pred_high (m.legal hc) hr valid (m.1.symm ▸ box) thick color _ bound
  intro i hi
  obtain ⟨eq,out⟩ := labels i hi
  simp only [eq]
  exact (by simpa [out] using m.2 i : b.P i = c.P i).symm

lemma finish {c} (hc : s.Legal c) {β} (hb : s.Fares β) :
    s.Route β (s.road β c ∅) :=
  .finish (h.road_sound hc hb _) rfl
    (h.road_high hc ∅ (h.via_valid hc hb) (h.span_road ..) (h.road_dims ..).height.ge
      (fun _ hi => hi) (fun _ _ => ⟨rfl,Finset.notMem_empty _⟩)
      (fun i => (h.via_ok hb i).2))

variable {f g' : Sim E g}

private lemma dominated (vf : f.Valid s.W s.k)
    {B} {D : EventChart s.A.L (Age.law B (fun _ : Fin g => s.R))}
    (score : D.Score (f.score s.R) (s.S.sim f)) {e u} (has : D.Has e u)
    (hit : ∀ t, 0 < f.score s.R t → t ∈ e) :
    s.S.sim f ≤ ind u := by
  rw [le_iff_cut]
  intro t
  rw [cut_ind]
  split_ifs with np le
  · exact le_top
  · have p := not_le.mp np
    exact (score.has_cut p).le has (.of_forall fun r hr => hit r (p.trans_le hr))
  · simpa [cut_anchor,le] using le_iff_cut.mp (h.prices.sim_cap _ vf).2 t

private lemma zero_of_dom (vf : f.Valid s.W s.k) (vg : g'.Valid s.W s.k)
    {u v} (p : s.S.sim f ≤ ind u) (q : s.S.sim g' ≤ ind v)
    (d : len (u ⊓ v) = 0) :
    s.pred (s.S.sim f) (s.S.sim g') = 0 := by
  have n : 0 ≤ s.S.sim f := by rw [← anchor_zero]; exact (h.prices.sim_cap _ vf).1
  have m : 0 ≤ s.S.sim g' := by rw [← anchor_zero]; exact (h.prices.sim_cap _ vg).1
  have le := (pair_mono_left p m).trans (pair_mono_right (n.trans p) q)
  rw [pair_ind,d] at le
  rw [pred,le.antisymm (pair_nonneg n m),zero_div]

variable {U : Controls E g s.A.L}

private lemma frame (charts : Charts s.S U s.R s.W s.k) (vf : f.Valid s.W s.k) :
    s.S.sim f ≤ ind (U.frame f.color f.box) := by
  obtain ⟨D,d⟩ := charts.chart _ vf.mass vf.pos _ vf.depth _ _ vf.rational vf.rational
  exact h.dominated vf (d.score _ vf rfl le_rfl (fun _ _ => rfl)) (d.frame _ le_rfl)
    (fun _ => Sim.score_pos _)

lemma zero_bands (vf : f.Valid s.W s.k) (vg : g'.Valid s.W s.k)
    (disj : f.box.Disj g'.box.band) (small : f.prob s.W + g'.prob s.W ≤ 1) :
    s.pred (s.S.sim f) (s.S.sim g') = 0 := by
  obtain ⟨u,c⟩ := h.charts
  let a : Bool → Sim E g := fun i => if i then f else g'
  have v (i) : (a i).Valid s.W s.k := by unfold a; split <;> assumption
  have e := c.frame_free (fun i => (a i).box) (fun i => (a i).color)
    (fun i => (v i).mass) (fun i => (v i).depth)
    (by
      intro i j ne
      cases i <;> cases j
      · contradiction
      · exact disj.symm
      · exact disj
      · contradiction)
    (by rw [Fintype.sum_bool]; exact small)
  rw [iSup_bool_eq,Fintype.sum_bool] at e
  apply h.zero_of_dom vf vg (h.frame c vf) (h.frame c vg)
  have eq := len_val (u.frame f.color f.box) (u.frame g'.color g'.box)
  simp [a] at e
  linear_combination eq - e

lemma zero_opposite (vf : f.Valid s.W s.k) (vg : g'.Valid s.W s.k)
    (box : g'.box ≤ f.box) (color : g'.color = f.color)
    {i} (cf : 0 < f.c i) (cg : 0 < g'.c i) (ne : g'.P i ≠ f.P i)
    (split : (f.c i)⁻¹ + (g'.c i)⁻¹ ≤ 1) :
    s.pred (s.S.sim f) (s.S.sim g') = 0 := by
  obtain ⟨u,c⟩ := h.charts
  obtain ⟨D,d⟩ := c.chart _ vf.mass vf.pos _ vf.depth _ _ vf.rational vg.rational
  obtain ⟨D',d'⟩ := c.chart _ vf.mass vf.pos _ vf.depth _ _ vg.rational vg.rational
  let t := s.R * (f.c i)⁻¹
  let v := s.R * (g'.c i)⁻¹
  have sum : t + v ≤ s.R := by
    rw [← mul_add]; exact mul_le_of_le_one_right h.Rp.le split
  have nn := mul_nonneg h.Rp.le (inv_pos.mpr cf).le
  have nn' := mul_nonneg h.Rp.le (inv_pos.mpr cg).le
  have left := d.front i t ⟨nn,(le_add_of_nonneg_right nn').trans sum⟩
  have right := d.rear i ne v ⟨nn',(le_add_of_nonneg_left nn).trans sum⟩
  have fwd := d'.front i v ⟨nn',(le_add_of_nonneg_left nn).trans sum⟩
  apply h.zero_of_dom vf vg
    (h.dominated vf (d.score _ vf rfl le_rfl (fun _ _ => rfl)) left (fun _ p =>
      (div_le_iff₀' h.Rp).mp (y_strict vf cf p).le))
    (h.dominated vg (d'.score _ vg color box (fun _ _ => rfl)) fwd (fun _ p =>
      (div_le_iff₀' h.Rp).mp (y_strict vg cg p).le))
  rw [(left.inter right).eq D.empty, d.lo, len_bot]
  exact .of_forall fun _ => iff_of_false
    (fun ⟨a,b⟩ => (le_trans a (le_sub_iff_add_le.mpr sum)).not_gt b) id

end Ready
end OAI.NumberTheory.BSD.RADCOM.Find.Play
