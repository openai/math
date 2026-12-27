module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Samples
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Radius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Comb

/-!
The mean load; switching and assembly.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

/-!
The mean load estimate and the actual leaf bodies.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Apex
open Filter P3.Vol MeasureTheory Ban
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
variable {d l : ℕ} {B : Ballet W d} {K : Zone d → W.Space} {D : Set (Zone d)}

namespace Book

variable (b : Book B K D) (fw : W.Finite) (s t : Watch D) (R T : W.Space)

/-- Borel upper bound used with iid samples: source and target volume charges,
at the unmodified bodies. -/
def bill (r : Row) (x : Pack d l) :=
  R.dim + b.ceiling s (Crop.inside fw R) true r x +
    b.ceiling t (Crop.project fw T) false r x

lemma bill_measurable (r : Row) :
    Measurable (b.bill (l := l) fw s t R T r) :=
  (measurable_const.add (b.ceiling_measurable _ _ _ _)).add (b.ceiling_measurable _ _ _ _)

lemma bill_bound (r : Row) (x : Pack d l) :
    |b.bill fw s t R T r x| ≤ |R.dim| + R.dim * (2*l+3) + T.quot.dim * (2*l+3) :=
  (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add le_rfl (b.ceiling_bound _ _ _ (R.finite fw) r x)))
    (b.ceiling_bound _ _ _ (T.finite_quot fw) r x))

lemma bill_integrable (μ : Measure (Zone d)) [IsProbabilityMeasure μ] (r : Row) :
    Integrable (fun x => b.bill fw s t R T r (take l x)) (iid μ) :=
  bounded_integrable _ ((b.bill_measurable _ _ _ _ _ _).comp (measurable_take _))
    (fun _ => b.bill_bound _ _ _ _ _ _ _)

lemma bill_limit (x : Pack d l) (hs : ∀ i, gate s.set K (x i) ≤ R)
    (ht : ∀ i, gate t.set K (x i) ≤ T) :
    Tendsto (fun r => b.bill fw s t R T r x) season
      (𝓝 (R.dim - dimension (gate s.set K) x)) := by
  have us := b.ceiling_limit s (Crop.inside fw R) true fw (R.finite fw) x
    (dimension (gate s.set K) x) (Body.score_inside_limit R fw _ hs)
  have ut := b.ceiling_limit t (Crop.project fw T) false fw (T.finite_quot fw) x
    0 (Body.score_project_limit T fw _ ht)
  rw [sub_eq_add_neg, ← add_zero (R.dim + _)]
  exact (us.const_add R.dim).add ut

lemma low_mean (v : Valid B K) (hd : D ⊆ B.region)
    (μ : Measure (Zone d)) [IsProbabilityMeasure μ]
    (hs : R = essentialSup (ae μ) (gate s.set K))
    (ht : T = essentialSup (ae μ) (gate t.set K))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ r in season,
      (∫ x, b.bill fw s t R T r (take l x) ∂iid μ) < ε := by
  let F := gate s.set K
  have a := v.expected_dim μ fw s.set s.meas (s.sub.trans hd)
  rw [← hs] at a
  filter_upwards [a.eventually (lt_mem_nhds (sub_lt_self _ he))] with l hl
  let f (x : Draw d) := dimension F (take l x)
  have m : Measurable f :=
    (v.measurable fw s.set s.meas (s.sub.trans hd)).comp (measurable_take l)
  have i := bounded_integrable (iid μ) m (take_bound fw F l)
  refine reverse_fatou (iid μ)
    (fun r => (b.bill_measurable fw s t R T r).comp (measurable_take l))
    (fun _ _ => b.bill_bound _ _ _ _ _ _ _) (fun x => R.dim - f x) ?_ ?_
  · filter_upwards [drawn_le μ fw F, drawn_le μ fw (gate t.set K)] with x hx hx'
    exact b.bill_limit fw s t R T (take l x)
      (fun i => (hx i).trans_eq hs.symm) (fun i => (hx' i).trans_eq ht.symm)
  · rw [integral_sub (integrable_const _) i, integral_const, probReal_univ, one_smul]
    exact sub_lt_comm.mp hl

end Book

/-! ## Leaf satchels -/

open _root_.CategoryTheory CategoryTheory Probe BanSlice _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Crop an operator on a slice. -/
def focus (R T : W.Space) {U : P.C} (m : W.over U ⟶ W.over U) :=
  R.ι.over U ≫ m ≫ T.π.over U

namespace Stage

variable {G : Growth} {J n : ℕ} {A : D → Body W} {ε : ℝ}
  (p : Stage B G n J A ε)
  (s t : Watch D) (R T : W.Space) (a : ℝ)

def left (x : Zone d) := (s.slot n p.minus x).inside R

def right (x : Zone d) := (t.slot n p.plus x).project T

def leaf (x : Pack d l) : Satchel R.obj T.quot where
  src := Body.heap (fun i => p.left s R (x i))
  tgt := (Body.heap (fun i => p.right t T (x i))).swell (charge G n J a)

lemma leaf_width (x : Pack d l) : (p.leaf s t R T a x).Width n (2*l+2) := by
  constructor
  · exact (Body.heap_frame_of_size (fun i => p.left s R (x i))
      (fun _ => (s.slot_size p.small _).inside R)).hi
  · exact (Body.heap_project_frame T _ (fun i => t.slot_size p.big (x i))).low.trans
      (Body.swell_le _ (charge_nn ..))

private lemma hop {U : P.C} {m : W.over U ⟶ W.over U} {g}
    (step : B.step J m g) (ha : 1 ≤ a)
    {x y : Zone d} (h : x ∈ s.set → y ∈ t.set ∧ Edge J g x y) :
    fee (focus R T m) (p.left s R x).part
      ((p.right t T y).swell (charge G n J a)).part ≤ 4*rate a := by
  let z := charge G n J a
  refine (fee_in R.ι (m ≫ T.π.over U) (s.slot n p.minus x).part _).trans ?_
  refine (fee_post m T.π _ ((t.slot n p.plus y).swell z).part _ ?_).trans ?_
  · rw [Body.swell_part,Body.swell_part, ← dilate_image]
    exact le_rfl
  by_cases hx : x ∈ s.set
  · obtain ⟨hy,e⟩ := h hx
    simpa only [Watch.slot,hx,hy,dite_true] using
      p.move a ha step ⟨x,s.sub hx⟩ ⟨y,t.sub hy⟩ e
  · have le : orb W (z + -n) ≤ ((t.slot n p.plus y).swell z).part := by
      rw [← orb_swell]
      exact W.dilate_mono _ (t.slot_size p.big y).low
    rw [Watch.slot,_root_.dite_eq_right hx]
    exact (fee_mono m le_rfl le).trans
      (((fee_orb ..).trans (p.base a ha step)).trans
        (le_mul_of_one_le_left' (by norm_num)))

omit [P.Saturated] in
private lemma heap_swell (f : Fin (l+1) → Body Y) (z) :
    (Body.heap f).swell z = Body.heap (fun i => (f i).swell z) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Body.heap, Body.heap]
    apply Body.ext
    rw [Body.swell_part, Body.add_part, dilate_add, Body.add_part,
      ← Body.swell_part, ← Body.swell_part, ih]

lemma leaf_fee {U : P.C} {m : W.over U ⟶ W.over U} {g}
    (step : B.step J m g) (ha : 1 ≤ a)
    (x y : Pack d l) (h : ∀ i, x i ∈ s.set → y i ∈ t.set ∧ Edge J g (x i) (y i)) :
    fee (focus R T m) (p.leaf s t R T a x).src.part
      (p.leaf s t R T a y).tgt.part ≤ (l+1)*(4*rate a) := by
  simp only [leaf,heap_swell,Body.heap_part]
  refine (fee_sum_sum ..).trans ?_
  exact (Finset.sum_le_sum (fun i _ => p.hop s t R T a step ha (h i))).trans (by simp)

omit [P.Saturated] in
private lemma slot_step {C H : D → Body W} (h : ∀ x, (C x).tax (H x) ≤ ε*n)
    (he : 0 ≤ ε) (hn : 0 < n) (x) :
    (s.slot n C x).tax (s.slot n H x) / n ≤ ε := by
  unfold Watch.slot
  split
  · exact (div_le_iff₀ (by positivity)).mpr (h _)
  · simpa [Body.tax] using he

private lemma score_swell (fy : Y.Finite) (u : Body Y) (z : ℝ) :
    (u.swell z).score n = u.score n + Y.dim*z/n := by
  rw [Body.score, Body.swell_v _ fy, Body.score, add_div, add_assoc]

end Stage

lemma Book.leaf_load (b : Book B K D) (fw : W.Finite)
    {G : Growth} {J k n : ℕ} {ε : ℝ} (p : Stage B G n J (b.A (k,n)) ε)
    (s t : Watch D) (R T : W.Space)
    (he : 0 ≤ ε) (hn : 0 < n) (a : ℝ) (x : Pack d l) :
    (p.leaf s t R T a x).load n ≤ b.bill fw s t R T (k,n) x +
      2*(l+1)*ε + T.quot.dim * charge G n J a / n := by
  let r := (k,n)
  let C := Crop.inside fw R
  let H := Crop.project fw T
  let lhs i := s.slot n p.minus (x i)
  let rhs i := t.slot n p.plus (x i)
  have fc := R.finite fw
  have fh := T.finite_quot fw
  have c₀ : -b.score s C r x ≤ b.ceiling s C true r x := b.ceiling_ge _ _ true fc _ _
  have h₀ : b.score t H r x ≤ b.ceiling t H false r x := b.ceiling_ge _ _ false fh _ _
  have c : b.score s C r x ≤ C.score n lhs + (l+1)*ε :=
    C.compare fc _ _ (fun i => Stage.slot_step s p.cut he hn _)
  have h : H.score n rhs ≤ b.score t H r x + (l+1)*ε :=
    H.compare fh _ _ (fun i => Stage.slot_step t p.relax he hn _)
  simp only [Satchel.load,Stage.leaf,Stage.score_swell fh,bill]
  change R.dim - C.score n lhs +
    (H.score n rhs + T.quot.dim * charge G n J a / n) ≤ _
  linarith only [c₀,h₀,c,h]

end BSD.P6.Motion.Apex

/-!
Passing from leaves to root.
-/

namespace BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Ban Probe RAb P3.Precision BanSlice _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal Topology

variable {P : Probe} {W X Y : Ban ℝ P}
variable {d l : ℕ}
variable {J n : ℕ} {U : P.C}

/-- Index the mask-motion pairs at this level. -/
structure Turn [P.Saturated] (B : Ballet W d) (J : ℕ) where
  V : P.C
  mask : W.over V ⟶ W.over V
  g : Zone d → Zone d
  step : B.step J mask g

namespace Satchel

def merge : Bool → Satchel X Y → Satchel X Y → Satchel X Y
| false, p, q => ⟨p.src + q.src, p.tgt + q.tgt⟩
| true, p, q => ⟨p.src ⊓ q.src, p.tgt ⊓ q.tgt⟩

lemma merge_comm (s) (p q : Satchel X Y) : merge s p q = merge s q p := by
  cases s <;> simp only [merge, Satchel.mk.injEq]
  · exact ⟨Body.ext (add_comm _ _), Body.ext (add_comm _ _)⟩
  · exact ⟨Body.ext (inf_comm _ _), Body.ext (inf_comm _ _)⟩

lemma Width.mono {p : Satchel X Y} {w z : ℝ} (hp : p.Width n w) (h : w ≤ z) :
    p.Width n z :=
  ⟨hp.hi.trans (orb_le h), hp.low⟩

lemma merge_width (s) (p q : Satchel X Y) (w)
    (hp : p.Width n w) (hq : q.Width n w) : (merge s p q).Width n (w+1) := by
  cases s
  · exact ⟨(add_le_add hp.hi hq.hi).trans (orb_add le_rfl le_rfl),
      hp.low.trans (Part.le_add_l ..)⟩
  · exact ⟨inf_le_left.trans (hp.mono (by linarith)).hi, le_inf hp.low hq.low⟩

lemma merge_load [P.Saturated] (fx : X.Finite) (fy : Y.Finite)
    (p q : Satchel X Y) :
    (merge false p q).load n + (merge true p q).load n ≤
      p.load n + q.load n + 2 * (Y.dim * Real.log 2 / n) := by
  have a := div_le_div_of_nonneg_right (p.src.switch_low q.src fx) (show (0:ℝ) ≤ n by positivity)
  have b := div_le_div_of_nonneg_right (p.tgt.switch_high q.tgt fy) (show (0:ℝ) ≤ n by positivity)
  simp only [add_div, mul_div_assoc (2:ℝ)] at a b
  simp only [merge,load,Body.score]
  linarith only [a,b]

def price (f : X.over U ⟶ Y.over U) (p q : Satchel X Y) : ℝ≥0∞ :=
  fee f p.src.part q.tgt.part

lemma merge_price (f : X.over U ⟶ Y.over U) (s) (x y z t : Satchel X Y) :
    price f (merge s x y) (merge s z t) ≤ price f x z + price f y t := by
  cases s
  · exact fee_add_add ..
  · exact fee_inf_inf ..

def swell (p : Satchel X Y) (z : ℝ) : Satchel X Y :=
  ⟨p.src,p.tgt.swell z⟩

lemma Width.swell {p : Satchel X Y} {w z : ℝ} (h : p.Width n w) (hz : 0 ≤ z) :
    (p.swell z).Width n w :=
  ⟨h.hi,h.low.trans (p.tgt.swell_le hz)⟩

lemma load_swell [P.Saturated] (fy : Y.Finite) (p : Satchel X Y) (z : ℝ) :
    (p.swell z).load n = p.load n + Y.dim*z/n := by
  simp [load,swell,Body.score,p.tgt.swell_v fy,add_div,add_assoc]

private lemma price_sum {I : Type} [Fintype I] (f : I → (X.over U ⟶ Y.over U))
    (p : Satchel X Y) {z : ℝ} (hz : (Fintype.card I : ℝ) ≤ Real.exp z)
    {b : ℝ≥0∞} (h : ∀ i, price (f i) p p ≤ b) :
    price (∑ i, f i) (p.swell z) (p.swell z) ≤ ENNReal.ofReal (Real.exp z) * b := by
  have ht : ∑ _ : I, p.tgt.part ≤ (p.swell z).tgt.part := by
    rw [Finset.sum_const, Finset.card_univ, ← p.tgt.disk.dilate_natCast]
    exact p.tgt.disk.dilate_mono (Nat.cast_nonneg _) hz
  refine (fee_mono _ le_rfl ht).trans ((fee_sum ..).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal hz) le_rfl

variable [P.Saturated] {B : Ballet W d}

private lemma res_focus (R T : W.Space) (m : W.over U ⟶ W.over U) {V} (a : V ⟶ U) :
    (focus R T m).res a = focus R T (m.res a) := by
  unfold focus; rw [comp_res,comp_res]
  rfl

/-- Assembly after passing to the root. -/
private lemma price_split (R T : W.Space) {m : W.over U ⟶ W.over U} {z δ : ℝ}
    (split : Split B J z δ m) (p : Satchel R.obj T.quot) {b : ℝ≥0∞}
    (h : ∀ i : Turn B J, price (focus R T i.mask) p p ≤ b) :
    price (focus R T m) (p.swell z) (p.swell z) ≤
      ENNReal.ofReal δ + ENNReal.ofReal (Real.exp z) * b := by
  apply fee_of_res
  intro V a
  obtain ⟨Z,c,hc,I,inst,f,hz,e,t⟩ := split a
  refine (cost_le c ?_).trans hc
  rw [res_focus,e]
  unfold focus
  rw [Preadditive.sum_comp,Preadditive.comp_sum]
  refine price_sum _ p hz ?_
  intro i
  obtain ⟨N,d,n,g,step,eq⟩ := t i
  change price (focus R T (f i)) p p ≤ _
  rw [eq,← res_focus]
  exact (fee_res ..).trans (h ⟨N,n,g,step⟩)

end Satchel

/-! ## From representatives to the root -/

/-- Leaf accuracy parameter for depth h, at most exp(z) terms in assembly,
with r setting the desired fee scale at the end. -/
def accuracy (l h : ℕ) (z r : ℝ) : ℝ := Real.log (4*(l+1)) + h*Real.log 2 + z + r

lemma accuracy_ge (l h : ℕ) {z r : ℝ} (hz : 0 ≤ z) (hr : 1 ≤ r) :
    1 ≤ accuracy l h z r := by
  unfold accuracy
  have : 0 ≤ h*Real.log 2 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  linarith [Real.log_nonneg (show 1 ≤ 4*((l:ℝ)+1) by linarith)]

private lemma accuracy_bill (l h : ℕ) (z r : ℝ) :
    ENNReal.ofReal (Real.exp z) * (2^h * ((l+1)*(4*rate (accuracy l h z r)))) = rate r := by
  have e : Real.exp z * (2^h * ((l+1)*(4*Real.exp (-accuracy l h z r)))) =
      Real.exp (-r) := by
    rw [Real.exp_neg, accuracy, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_neg]
    field_simp
  rw [rate, rate, ← e]
  simp (disch := positivity) [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_pow]

/-- Total log dilation budget on the target side. -/
def budget (G : Growth) (n J l h : ℕ) (z r : ℝ) :=
  charge G n J (accuracy l h z r) + h*Real.log 2 + z

open Satchel

variable [P.Saturated] {B : Ballet W d} {K : Zone d → W.Space} {D : Set (Zone d)}

private lemma total {L : Type} [Fintype L] {v w : L → ℝ} {a c M : ℝ}
    (h : ∑ i, w i ≤ Fintype.card L * M) (hv : ∀ i, v i ≤ w i + a + c) :
    ∑ i, v i ≤ Fintype.card L * (M+a+c) := by
  refine (Finset.sum_le_sum (fun i _ => hv i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_add,mul_add]
  exact add_le_add (add_le_add h le_rfl) le_rfl

private lemma bookkeep (M d n c h z : ℝ) :
    M + d*c/n + h*(d*Real.log 2/n) + d*z/n = M + d*(c + h*Real.log 2 + z)/n := by ring

lemma Book.root (b : Book B K D) (fw : W.Finite) (s t : Watch D) (R T : W.Space)
    {G : Growth} {k : ℕ} {ε : ℝ} (p : Stage B G n J (b.A (k,n)) ε)
    (he : 0 ≤ ε) (hn : 0 < n)
    {L : Type} [Fintype L] {h : ℕ} {f : Turn B J → L → L}
    (tree : Comb h f) (x : L → Pack d l) {M : ℝ}
    (rep : ∑ i, b.bill fw s t R T (k,n) (x i) ≤ Fintype.card L * M)
    (link : ∀ j i r, x i r ∈ s.set →
      x (f j i) r ∈ t.set ∧ Edge J j.g (x i r) (x (f j i) r))
    {m : W.over U ⟶ W.over U} {z δ r : ℝ}
    (split : Split B J z δ m) (hz : 0 ≤ z) (hr : 1 ≤ r) :
    ∃ q : Satchel R.obj T.quot,
      q.load n ≤ M + 2*(l+1)*ε + T.quot.dim * budget G n J l h z r / n ∧
      q.Width n (2*l+2+h) ∧
      fee (focus R T m) q.src.part q.tgt.part ≤ ENNReal.ofReal δ + rate r := by
  let a := accuracy l h z r
  let F i := p.leaf s t R T a (x i)
  have tot : ∑ i, (F i).load n ≤
      Fintype.card L * (M + 2*(l+1)*ε + T.quot.dim * charge G n J a / n) := by
    exact total rep (fun i => b.leaf_load fw p s t R T he hn a (x i))
  have fr := R.finite fw
  have ft := T.finite_quot fw
  obtain ⟨q,load,width,price⟩ := Comb.switch merge (fun q => q.load n)
    (fun j : Turn B J => price (focus R T j.mask)) merge_comm (merge_load fr ft)
    (fun j => merge_price (focus R T j.mask)) (fun q => q.Width n) merge_width
    tree F (b := (l+1)*(4*rate a)) tot
    (fun j i => p.leaf_fee s t R T a j.step (accuracy_ge l h hz hr) (x i) (x (f j i)) (link j i))
    (g := 2*l+2) (fun i => p.leaf_width s t R T a (x i))
  refine ⟨q.swell z, ?_, width.swell hz, ?_⟩
  · rw [load_swell ft]
    refine (add_le_add load le_rfl).trans_eq ?_
    exact bookkeep ..
  · rw [← accuracy_bill l h z r]
    exact price_split R T split q price

end BSD.P6.Motion.Apex

end OAI.NumberTheory.BirchSwinnertonDyer
