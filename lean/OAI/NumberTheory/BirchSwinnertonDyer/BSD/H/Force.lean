module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Etch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Ink.Len
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Fee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.OutputMask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open MeasureTheory Filter Topology

variable {ι L D E : Type} [Finite L] [Nonempty L]

/-! ## Paying by probing finitely many requirements

One can raise the system so as to pass each finite subcollection of
requirements, with cost at most a fixed budget. Then any detector that is
free when all requirements are met costs at most the budget.

We suppose these raises are safe even after already adding the detector.
-/
section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

lemma Detector.pay_finite {P : Gaze K D} {X : Reel Temp K D} (hx : Detector P X)
    {I : Type} (Q : I → Gaze K D)
    (closed : ∀ i, ClosedTest (fun l => Q i _ l))
    (entails : ∀ {A : BandAlg K} (m : Listener D A), (∀ i, Q i A m) → P A m)
    {l : Lens ι K} {c : ι → Base} {z : L → D} (lo a b : ℝ)
    (pay : ∀ S : Finset I, ∃ G : Reel ι K L,
      l.Good G ∧ l.Holds G (locs c) z ∧
      a ≤ l.press G ∧ l.press G ≤ b ∧
      lo ≤ l.press (G * l.play c z X) ∧
      ∀ i ∈ S, Q i _ (l.mic G c z)) :
    lo ≤ b := by
  choose G good hold low high plus ok using pay
  let u : Ultrafilter (Finset I) := .of atTop
  obtain ⟨h,t⟩ := Lens.good_product (u := u) (.of_forall good)
    (.of_forall fun S => ⟨low S,high S⟩)
  have hh : (l.product u).Holds (fun x => G x.1 x.2) (locs (fun x => c x.2)) z :=
    (Zoom.eventually_product (z := l.toZoom) (v := u)).mpr (.of_forall hold)
  have p : P _ ((l.product u).mic (fun x => G x.1 x.2) (fun x => c x.2) z) := by
    refine entails _ fun i => (closed i).product (u := u) (F := G)
      (s := z) (z := l.toZoom) (c := fun _ => c) ?_
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [eventually_finset_mem_atTop i] with S m
    exact ⟨(good S).live,hold S,ok S i m⟩
  refine le_trans ?_ ((hx.free h hh p).trans (le_of_tendsto t (.of_forall high)))
  exact ge_of_tendsto (Lens.limit_of_product (l := l) (F := fun S => G S * l.play c z X)
    (u := u) (.of_forall fun S => hx.good (good S) (hold S)) (hx.good h hh)) (.of_forall plus)

end

variable {p : Nat.Primes}

/-! ## Deficit of germ digit depth -/

lemma BandAlg.exists_deficit (A : BandAlg (CPlus p)) (P : Page) (x : Font p A)
    (k : ℕ) (b : ℝ) :
    ∃ g : Plane → ℝ, Measurable g ∧
      ∀ q a, g q ≤ a ↔ 0 ≤ a ∧ A.GDepth P q k (b - a) x := by
  let S (q : Plane) := {a : ℝ | 0 ≤ a ∧ A.GDepth P q k (b - a) x}
  have bd q : BddBelow (S q) := ⟨0, fun _ h => h.1⟩
  have ne q : (S q).Nonempty :=
    ⟨max b 0, le_max_right .., .nonpos (sub_nonpos.mpr (le_max_left ..))⟩
  refine ⟨fun q => sInf (S q), UpperSemicontinuous.measurable ?_, ?_⟩
  · intro q a ha
    obtain ⟨r,h,lt⟩ := (csInf_lt_iff (bd q) (ne q)).mp ha
    obtain ⟨t,l,u⟩ := exists_between lt
    exact (h.2.near (sub_lt_sub_left l b)).mono fun q' h' =>
      lt_of_le_of_lt (csInf_le (bd q') ⟨h.1.trans l.le,h'⟩) u
  · intro q a
    refine ⟨fun h => ⟨(le_csInf (ne q) fun _ h => h.1).trans h, .of_forall_lt ?_⟩,
      fun h => csInf_le (bd q) h⟩
    intro t lt
    obtain ⟨r,hr,l⟩ := (csInf_lt_iff (bd q) (ne q)).mp (h.trans_lt (lt_sub_comm.mp lt))
    exact hr.2.mono le_rfl (by linarith)

variable {P : Page} {s : Shell p}
  {l : Lens ι (CPlus p)} {F : Reel ι (CPlus p) L} {c : ι → Base}

lemma DigitProbe.fee_shell
    {x : E → Ink p} {U : Cell} {i : ℕ} {b : ℝ}
    (d : DigitProbe x P U i b) {z : L → E}
    (good : l.Good F) (held : l.Holds F (locs c) z)
    (sub : (U : Set Plane) ⊆ s.region)
    (depth : Font.Depth i b ((l.alg F c).fontProj P U ((l.mic F c z).font x)))
    {g : Plane → ℝ} (int : Integrable g s.μ)
    (nn : ∀ q, 0 ≤ g q)
    (ge : ∀ q ∈ U, (l.alg F c).GDepth P q (i+1) (b - g q) ((l.mic F c z).font x)) :
    l.Range F (Reel.attach c z (l.probe d.test (d.w*b))) 0 (∫ q, g q ∂s.μ) := by
  let f := s.region.indicator g
  have fi : Integrable f (ENNReal.ofReal d.w⁻¹ • Lam) :=
    (((integrable_indicator_iff s.measurableSet).mpr int)).smul_measure ENNReal.ofReal_ne_top
  have mp := Lam_dilate (E := Plane) (inv_pos.mpr d.pos)
  have eq : (∫ q, d.w * f (d.w⁻¹ • q) ∂Lam) = ∫ q, g q ∂s.μ := by
    rw [integral_const_mul, ← integral_map mp.measurable.aemeasurable
      (by rw [mp.map_eq]; exact fi.1), mp.map_eq, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.mpr d.pos).le, smul_eq_mul, mul_inv_cancel_left₀ d.pos.ne',
      integral_indicator s.measurableSet]
    rfl
  rw [← eq]
  have aw : 0 ∉ U.dilate d.w := by simpa using fun h => s.zero_notMem (sub h)
  unfold DigitProbe.test
  refine good.probe_fee held aw ((mp.integrable_comp fi.1 |>.mpr fi).const_mul d.w)
    (.of_forall fun q => ⟨mul_nonneg d.pos.le (Set.indicator_nonneg (fun x _ => nn x) _), ?_⟩)
  intro m
  replace m := Cell.mem_dilate.mp m
  have lt : b - g (d.w⁻¹ • q) ≤ b := sub_le_self _ (nn _)
  have h := d.germ m lt (depth.mono le_rfl lt) (ge _ m)
  rw [smul_inv_smul₀ d.pos.ne', mul_sub] at h
  simpa only [f, Function.comp_apply, Set.indicator_of_mem (sub m)] using h

namespace EtchFee

variable [AddCommGroup E] {e : Etch p E}

def Budget (e : Etch p E) (P : Page) (s : Shell p) {A : BandAlg (CPlus p)}
    (m : Listener E A) (g : Plane → ℝ) : Prop :=
  ∀ᵐ q ∂s.μ, ∃ o : Etch p E, o.Pass P q m ∧ Ink.len (o.kernel q) (e.kernel q) ≤ g q

lemma Budget.spend {A B : BandAlg (CPlus p)} {m : Listener E A} {n : Listener E B}
    {g : Plane → ℝ} (bud : Budget e P s m g) (refn : n.Refines m)
    (U : Cell) (r : DRow p E) (b : ℝ) (le : ∀ q ∈ U, e.kernel q ≤ r.ker b)
    (dep : ∀ q ∈ U, B.GDepth P q r.k b (n.font r.read))
    (d : Plane → ℝ)
    (deficit : ∀ q a, 0 ≤ a →
      A.GDepth P q r.k (b - a) (m.font r.read) → d q ≤ a) :
    Budget e P s n (g - (U : Set Plane).indicator d) := by
  filter_upwards [bud] with q h
  obtain ⟨o,old,h⟩ := h
  by_cases hu : q ∈ (U : Set Plane)
  · refine ⟨o.concat (.single r fun _ => b), ?_, ?_⟩
    · rw [Tests.pass_concat, Tests.pass_single]
      exact ⟨old.refine_listener refn, dep q hu⟩
    rw [Tests.kernel_concat, Tests.kernel_single, Pi.sub_apply, Set.indicator_of_mem hu]
    have th : Ink.Thin (e.kernel q) := .iInf fun i => (e.row i).ker_thin _
    have eq := Ink.len_inf_add (o.kernel q) (r.ker_thin b) th
    rw [inf_eq_right.mpr (le q hu)] at eq
    have t : d q ≤ Ink.len (o.kernel q) (r.ker b) :=
      deficit q _ (Ink.len_nonneg ..) (m.force_fee o.row _ old r b)
    linarith
  · exact ⟨o, old.refine_listener refn, by simpa [hu]⟩

/-- Invariant for state G. Maintain lower bounds a and a' on price
(before / after adding the detector), and an upper bound on price plus
remaining budget. -/
structure Inv (l : Lens ι (CPlus p)) (c : ι → Base) (z : L → D)
    (f : D → E) (e : Etch p E) (P : Page) (s : Shell p)
    (a a' b : ℝ) (Y G : Reel ι (CPlus p) L) : Prop where
  good : l.Good G
  hold : l.Holds G (locs c) z
  low : a ≤ l.press G
  good' : l.Good (G*Y)
  low' : a' ≤ l.press (G*Y)
  high : ∃ g, Integrable g s.μ ∧ Budget e P s ((l.mic G c z).comp f) g ∧
    l.press G + (∫ q, g q ∂s.μ) ≤ b

variable {z : L → D} {f : D → E} {a a' b : ℝ} {Y : Reel ι (CPlus p) L}

lemma Inv.upper (h : Inv l c z f e P s a a' b Y F) : l.press F ≤ b := by
  obtain ⟨g,_,bud,le⟩ := h.high
  refine (le_add_of_nonneg_right (integral_nonneg_of_ae ?_)).trans le
  filter_upwards [bud]
  rintro q ⟨o,_,lt⟩
  exact (Ink.len_nonneg ..).trans lt

lemma Inv.step (h : Inv l c z f e P s a a' b Y F)
    (U : Cell) (sub : (U : Set Plane) ⊆ s.region)
    (r : DRow p E) (i : ℕ) (rk : r.k = i+1) (t : ℝ)
    (le : ∀ q ∈ U, e.kernel q ≤ r.ker t)
    (dep : Font.Depth i t
      ((l.alg F c).fontProj P U (((l.mic F c z).comp f).font r.read))) :
    ∃ G, Inv l c z f e P s a a' b Y G ∧
      (l.mic G c z).Refines (l.mic F c z) ∧
      Font.Depth (i+1) t
        ((l.alg G c).fontProj P U (((l.mic G c z).comp f).font r.read)) := by
  -- amount to spend
  obtain ⟨d,dm,ds⟩ := (l.alg F c).exists_deficit P
    (((l.mic F c z).comp f).font r.read) (i+1) t
  have dn q := ((ds q _).mp le_rfl).1
  have di : Integrable d s.μ := (integrable_const (max t 0)).mono' dm.aestronglyMeasurable
    (.of_forall fun q => by
      rw [Real.norm_of_nonneg (dn q)]
      exact (ds q _).mpr ⟨le_max_right ..,.nonpos (sub_nonpos.mpr (le_max_left ..))⟩)
  -- probe
  let w := digitProbe r.read P U i t
  have zi := h.hold.comp f
  have fee := w.fee_shell h.good zi sub dep (di.indicator U.measurableSet)
    (Set.indicator_nonneg (fun q _ => dn q))
    (fun q m => by rw [Set.indicator_of_mem m]; exact ((ds q _).mp le_rfl).2)
  let G := F * Reel.attach c (fun i => f (z i)) (l.probe w.test (w.w*t))
  have re : (l.mic G c z).Refines (l.mic F c z) :=
    h.good.live.refines_dvd fee.good.live h.hold (.of_forall fun _ => dvd_mul_right ..)
  -- effect
  have effect := w.force le_rfl ((re.comp f).depth dep)
    (fee.good.live.force_probe (zi.mul _) (.of_forall fun _ => dvd_mul_left ..))
  -- safety after detector
  have safe : l.Good (G*Y) ∧ a' ≤ l.press (G*Y) := by
    unfold G; rw [mul_right_comm]
    have aw : 0 ∉ U.dilate w.w := by simpa using fun m => s.zero_notMem (sub m)
    have k := h.good'.probe (P := P) (w := w.word) (zi.mul _) aw (.of_log _) (w.w*t)
    exact ⟨k.good,h.low'.trans (sub_nonneg.mp k.lo)⟩
  -- update invariant
  refine ⟨G, ⟨fee.good,h.hold.mul _, h.low.trans (sub_nonneg.mp fee.lo),
    safe.1,safe.2,?_⟩, re, effect⟩
  obtain ⟨g,gi,bud,hi⟩ := h.high
  refine ⟨_, gi.sub (di.indicator U.measurableSet), bud.spend (re.comp f) U r t le
    (fun q m => by rw [rk]; exact .of m effect)
    d (fun q a nn ge => (ds q a).mpr ⟨nn, by rwa [← rk]⟩), ?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub gi (di.indicator U.measurableSet)]
  rw [← add_sub_assoc, sub_le_iff_le_add]
  exact (add_le_add_left (sub_le_iff_le_add'.mp fee.hi) _).trans (by linarith)

/-- A requirement on one cell. -/
structure Ticket (e : Etch p E) (s : Shell p) where
  U : Cell
  sub : (U : Set Plane) ⊆ s.region
  r : DRow p E
  t : ℝ
  le : ∀ q ∈ U, e.kernel q ≤ r.ker t

def req (P : Page) (f : D → E) (u : Ticket e s) : Gaze (CPlus p) D :=
  fun A m => Font.Depth u.r.k u.t (A.fontProj P u.U ((m.comp f).font u.r.read))

lemma closed (u : Ticket e s) : ClosedTest (fun m => req P f u _ m) := by
  simp only [req, Listener.comp_font]
  exact .depth ..

lemma Inv.force_one (h : Inv l c z f e P s a a' b Y F)
    (u : Ticket e s) (k : ℕ) (le : k ≤ u.r.k) :
    ∃ G, Inv l c z f e P s a a' b Y G ∧
      (l.mic G c z).Refines (l.mic F c z) ∧
      Font.Depth k u.t
        ((l.alg G c).fontProj P u.U (((l.mic G c z).comp f).font u.r.read)) := by
  induction k with
  | zero => exact ⟨F,h,.refl _, .zero_count⟩
  | succ k ih =>
    obtain ⟨G,hg,re,dep⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨G',hg',re',dep'⟩ := hg.step u.U u.sub (u.r.take (k+1)) k
      (min_eq_left le) u.t (fun q m => (u.le q m).trans (u.r.ker_le_take _)) dep
    exact ⟨G',hg',re'.trans re,dep'⟩

lemma Inv.force (h : Inv l c z f e P s a a' b Y F)
    (S : Finset (Ticket e s)) :
    ∃ G, Inv l c z f e P s a a' b Y G ∧
      ∀ u ∈ S, req P f u _ (l.mic G c z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨F,h,by simp⟩
  | insert u s _ ih =>
    obtain ⟨G,hg,ok⟩ := ih
    obtain ⟨G',hg',re,dep⟩ := hg.force_one u u.r.k le_rfl
    refine ⟨G',hg',?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨dep,fun u m => (re.comp f).depth (ok u m)⟩

lemma entails (low : ∀ i, LowerSemicontinuousOn (e.threshold i) s.region)
    {A : BandAlg (CPlus p)} (m : Listener D A)
    (h : ∀ u : Ticket e s, req P f u _ m) :
    (e.gaze P s).pull f _ m := by
  filter_upwards [s.ae_region] with q qmem
  intro i t lt
  have ev := low i q qmem _ lt
  rw [nhdsWithin_eq_nhds.mpr (s.isOpen.mem_nhds qmem)] at ev
  obtain ⟨U,qu,sub⟩ := Cell.exists_mem_subset
    (inter_mem (s.isOpen.mem_nhds qmem) ev)
  refine ⟨U,qu,h ⟨U, fun _ m => (sub m).1, e.row i, t, fun q m => ?_⟩⟩
  exact iInf_le_of_le i ((e.row i).ker_anti (le_of_lt (sub m).2))

end EtchFee

open EtchFee in
/-- Charging a detector of lower semicontinuous tests by a budget
for the length loss at each frequency. -/
public lemma Detector.fee [AddCommGroup E]
    {z : L → D} {f : D → E} {e : Etch p E} {X : Reel Temp (CPlus p) D}
    (det : Detector ((e.gaze P s).pull f) X)
    (low : ∀ i, LowerSemicontinuousOn (e.threshold i) s.region)
    (good : l.Good F) (held : l.Holds F (locs c) z)
    {g : Plane → ℝ} (int : Integrable g s.μ)
    (bud : ∀ᵐ q ∂s.μ, ∃ o : Etch p E, o.Pass P q ((l.mic F c z).comp f) ∧
      Ink.len (o.kernel q) (e.kernel q) ≤ g q) :
    l.inc F (l.play c z X) ≤ ∫ q, g q ∂s.μ := by
  have init : Inv l c z f e P s (l.press F) (l.press (F * l.play c z X))
      (l.press F + ∫ q, g q ∂s.μ) (l.play c z X) F :=
    ⟨good,held,le_rfl,det.good good held,le_rfl,g,int,bud,le_rfl⟩
  rw [Lens.inc, sub_le_iff_le_add']
  refine det.pay_finite (req P f) closed (entails low)
    (l := l) (c := c) (z := z) _ (l.press F) _ fun S => ?_
  obtain ⟨G,i,ok⟩ := init.force S
  exact ⟨G,i.good,i.hold,i.low,i.upper,i.low',ok⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
