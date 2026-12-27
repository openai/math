module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.EpochBudget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Opens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftFee

/-!
# Controls for families of short stars

The geometry needed for defining all restrictions and switches, uniformly.
Delays measure time in the **nominal** star: i.e., we shift the origin of
time in the actual geometry according to the docking. The PCat depth is
measured with the analogous rescaling.

`Epoch.Good` is the main condition at a family budget, on a family of
dockings, cutoffs, short stars. Its sharp estimates `Epoch.Bill` are
insensitive to the cutoff. The condition inherits along a change of budget.

`Bgt.Orb.good` is the installer in all the `Orb` cases: constant dockings
or pure placements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open BSD.Bound P3.Stars P4

variable {I J : Type} {s : Finset ℝ}

namespace Bgt

/-- Docking controlled on a block (zone). -/
def On (b : Bgt I) (s : Finset ℝ) (k : I → Docking) : Prop :=
  ∀ x ∈ s, Lin b.u (fun i => (k i).logLen x)

/-- Log cutoff bound. -/
structure Cut (b : Bgt I) (q : I → ℝ) : Prop where
  lin : Lin b.u q
  bound : ∃ c, 0 < c ∧ ∀ i, Real.exp (q i) ≤ c * b.rate i

variable {b : Bgt I} {c : Bgt J} {r : J → I} {k : I → Docking} {q : I → ℝ}

lemma Orb.on (h : b.Orb k) (s) : b.On s k :=
  fun _ _ => h.logLen _

lemma On.reindex (h : b.On s k) (hr : b.Change c r) : c.On s (fun j => k (r j)) :=
  fun _ hx => hr.param.trans ((h _ hx).comp r)

lemma On.logLen (h : b.On s k) {x : I → ℝ} (hx : ∀ i, x i ∈ s) :
    Lin b.u (fun i => (k i).logLen (x i)) := by
  suffices Lin b.u (fun i => if x i ∈ s then (k i).logLen (x i) else 0) from
    this.congr (fun i => ite_eq_left (hx i))
  clear hx
  induction s using Finset.induction_on with
  | empty => simpa using Lin.const b.u 0
  | @insert y s _ ih =>
    refine ((h y (by simp)).ite (fun i => x i = y) (ih (fun z hz => h z (by simp [hz])))).congr
      (fun i => ?_)
    by_cases g : x i = y <;> simp [g]

lemma On.scale (h : b.On s k) {x : I → ℝ} (hx : ∀ i, x i ∈ s) :
    ExpLin b.u (fun i => (k i).scale (x i)) :=
  (h.logLen hx).exp.congr fun _ => Docking.exp_logLen ..

lemma On.inv_scale (h : b.On s k) {x : I → ℝ} (hx : ∀ i, x i ∈ s) :
    ExpLin b.u (fun i => ((k i).scale (x i))⁻¹) := by
  simpa only [Real.exp_neg,Docking.exp_logLen] using (h.logLen hx).neg.exp

lemma cut_const (b : Bgt I) (q : ℝ) : b.Cut (fun _ => q) :=
  ⟨.const ..,_,Real.exp_pos q,fun i => le_mul_of_one_le_right (Real.exp_pos _).le (b.one_le_rate i)⟩

lemma Cut.reindex (h : b.Cut q) (hr : b.Change c r) :
    c.Cut (fun j => q (r j)) where
  lin := hr.param.trans (h.lin.comp r)
  bound := by
    obtain ⟨C,hC,p⟩ := h.bound
    obtain ⟨K,hK,e⟩ := hr.rate
    refine ⟨_,mul_pos hC hK,fun j => (p _).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (e j) hC.le

lemma Cut.max {q' : I → ℝ} (h : b.Cut q) (g : b.Cut q') :
    b.Cut (fun i => max (q i) (q' i)) where
  lin := h.lin.max g.lin
  bound := by
    obtain ⟨C,hC,p⟩ := h.bound
    obtain ⟨C',_,p'⟩ := g.bound
    refine ⟨C ⊔ C', hC.trans_le (le_max_left ..), fun i => ?_⟩
    rw [max_mul_of_nonneg _ _ (b.rate_pos i).le]
    rcases max_choice (q i) (q' i) with h|h <;> rw [h]
    · exact le_max_of_le_left (p i)
    · exact le_max_of_le_right (p' i)

end Bgt

namespace Docking

open Real

/-- Physical leaf-spoke. -/
abbrev spoke (k : Docking) (A : Aster ℝ Unit) (x : ℝ) : Spoke :=
  (k.physical A).uniform.spoke x

lemma spoke_valid (k : Docking) (A : Aster ℝ Unit) (x) : (k.spoke A x).Valid :=
  ⟨Classical.ofNonempty, fun _ _ _ => rfl⟩

lemma zoom_plate (p : Motion.Place) (A : Aster ℝ Unit) (x) :
    Spoke.Zoom p.len (spoke none A x) ((plate p).spoke A x) :=
  ⟨p.len_pos,fun _ => wind_plate p A x⟩

lemma spoke_apply (k : Docking) (A : Aster ℝ Unit) (x g t) :
    k.spoke A x g t =
      k.scale x * A.wind x () (t + (k.logLen x - k.logLen A.root)) := by
  rw [scale_eq]; exact k.physical_wind ..

lemma exp_shift (k : Docking) (t x y) :
    exp (t + (k.logLen x - k.logLen y)) * k.scale y = exp t * k.scale x := by
  rw [← k.exp_logLen,← k.exp_logLen,← exp_add,← exp_add]; congr 1; ring

lemma height (k : Docking) (A : Aster ℝ Unit) (x) :
    (k.spoke A x).height = k.scale A.root * (spoke none A x).height := by
  apply le_antisymm
  · refine Spoke.height_le fun g t => ?_
    rw [spoke_apply, ← mul_assoc, ← k.exp_shift _ x A.root, mul_comm _ (k.scale A.root),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((spoke_valid none A x).le_height 1 _) (k.scale_pos _).le
  rw [mul_comm, ← le_div_iff₀ (k.scale_pos _)]
  refine Spoke.height_le fun g t => (le_div_iff₀ (k.scale_pos _)).mpr ?_
  apply le_trans _ ((spoke_valid k A x).le_height g (t + (k.logLen A.root - k.logLen x)))
  rw [spoke_apply k, ← mul_assoc (exp (t+_)), exp_shift, show
      t + (k.logLen A.root - k.logLen x) + (k.logLen x - k.logLen A.root) = t by ring,
      mul_right_comm]
  exact le_rfl

open P2 Motion in
lemma controlled (u : I → ℝ) (R : Realization) (s : Finset ℝ) (k : I → Docking)
    (x : I → ℝ) :
    Controlled u (fun i => (k i).pole R s (x i)) := by
  let d (i : I) := (k i).dock (x i)
  have hl : ExpLin u (fun i => (d i).len) :=
    (ExpLin.const u 1).of_le' fun i => (abs_of_pos (d i).len_pos).le.trans (d i).len_le
  have hs : ExpLin u (fun i => (d i).left) :=
    (ExpLin.const u 1).of_le' fun i => (abs_of_nonneg (d i).nonneg).le.trans (d i).left_lt.le
  have hp : Controlled u (fun i => (d i).pole R) :=
    ((Controlled.const u R.ref).pole_smul hl).add
      ((Controlled.const u (R.ref - Dock.F R)).pole_smul hs)
  refine (hp.ite (.const u R.ref) (fun i => x i ∈ s)).congr fun i => ?_
  split
  · exact ((k i).pole_in _ ‹_›).symm
  · exact ((k i).pole_out _ ‹_›).symm

end Docking

namespace Epoch

/-- Leaf costs in nominal root units. Usage: `C=c*rate` and `T=c*roof`. -/
structure Bill (e : Epoch) (C T : ℝ) (k : Docking) (A : Aster ℝ Unit) (x : ℝ) : Prop where
  time (t) : 0 < A.wind x () t → |t| ≤ T
  exp (t) : 0 < A.wind x () t → Real.exp t ≤ C
  high : (Docking.spoke none A x).height ≤ C
  overhead (v) : v ∈ opens e.S → (k.spoke A x).overhead v ≤ C * k.scale A.root
  cash : (k.spoke A x).cash (k.scale A.root) (k.scale x * e.R.b) ≤ C * k.scale A.root

namespace Bill

open Docking

variable {e : Epoch} {k : Docking} {A : Aster ℝ Unit} {C T x : ℝ}

lemma mono (h : e.Bill C T k A x) {C' T'} (hc : C ≤ C') (ht : T ≤ T') :
    e.Bill C' T' k A x where
  time t p := (h.time t p).trans ht
  exp t p := (h.exp t p).trans hc
  high := h.high.trans hc
  overhead v hv := (h.overhead v hv).trans (mul_le_mul_of_nonneg_right hc (k.scale_pos _).le)
  cash := h.cash.trans (mul_le_mul_of_nonneg_right hc (k.scale_pos _).le)

lemma height (h : e.Bill C T k A x) : (k.spoke A x).height ≤ C * k.scale A.root := by
  rw [k.height,mul_comm]
  exact mul_le_mul_of_nonneg_right h.high (k.scale_pos _).le

lemma plate (h : e.Bill C T none A x) (p : Motion.Place) : e.Bill C T (plate p) A x := by
  refine ⟨h.time,h.exp,h.high,fun v hv => ?_,?_⟩
  · rw [(zoom_plate p A x).overhead,scale_plate,mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using h.overhead v hv) p.len_pos.le
  · simp only [scale_plate]
    have he := (zoom_plate p A x).cash 1 e.R.b
    rw [mul_one] at he
    rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using h.cash) p.len_pos.le

open Filter

lemma eventually (e : Epoch) (k : Docking) (A : Aster ℝ Unit) (x : ℝ) :
    ∀ᶠ c in atTop, e.Bill c c k A x := by
  let w := spoke none A x
  have tail (z : ℝ) : ∀ᶠ c in atTop, z ≤ c * k.scale A.root :=
    (eventually_ge_atTop _).mono fun _ h => (div_le_iff₀ (k.scale_pos _)).mp h
  have overhead : ∀ᶠ c in atTop, ∀ v ∈ opens e.S,
      (k.spoke A x).overhead v ≤ c * k.scale A.root :=
    (eventually_all_finset _).mpr fun _ _ => tail _
  filter_upwards [eventually_ge_atTop (-w.lo), eventually_ge_atTop w.hi,
    eventually_ge_atTop (Real.exp w.hi),eventually_ge_atTop w.height,overhead,
    tail ((k.spoke A x).cash (k.scale A.root) (k.scale x * e.R.b))]
    with c hlo hhi hex hh ho hc
  refine ⟨fun t p => ?_,fun t p => ?_,hh,ho,hc⟩
  · obtain ⟨l,r⟩ := (spoke_valid none A x).times_subset (show t ∈ w.times from ⟨1,p⟩)
    exact abs_le.mpr ⟨(neg_le.mp hlo).trans l,r.trans hhi⟩
  · obtain ⟨_,r⟩ := (spoke_valid none A x).times_subset (show t ∈ w.times from ⟨1,p⟩)
    exact (Real.exp_le_exp.mpr r).trans hex

end Bill

namespace Short

variable (A : Short s)

lemma face_subset : A.val.face ⊆ s := fun _ hx => A.property.1.1 hx

lemma root_mem : A.val.root ∈ s := A.face_subset A.val.root_mem

end Short

/-- Star family geometry and billing. -/
structure Good (e : Epoch) (b : Bgt I) {s : Finset ℝ} (k : I → Docking) (q : I → ℝ)
    (A : I → Short s) : Prop where
  layout : b.On s k
  cut : b.Cut q
  edges : Spoke.Ctrl (fun p : I × ℝ => b.u p.1)
    (fun p => (e.ribbon s (k p.1) (q p.1) (A p.1)).edge p.2)
  charge : ∃ c, 0 < c ∧ ∀ i x, (A i).val.Leaf x →
    e.Bill (c * b.rate i) (c * b.roof i) (k i) (A i) x

namespace Good

variable {e : Epoch} {b : Bgt I} {k : I → Docking} {q : I → ℝ} {A : I → Short s}

lemma change (h : e.Good b k q A) {q' : I → ℝ} (hq' : b.Cut q') : e.Good b k q' A :=
  ⟨h.layout,hq',h.edges,h.charge⟩

lemma reindex (h : e.Good b k q A) {c : Bgt J} {r : J → I} (hr : b.Change c r) :
    e.Good c (fun j => k (r j)) (fun j => q (r j)) (fun j => A (r j)) where
  layout := h.layout.reindex hr
  cut := h.cut.reindex hr
  edges := h.edges.reindex (fun p : J × ℝ => (r p.1,p.2)) (hr.param.comp Prod.fst)
  charge := by
    obtain ⟨K,hK,h⟩ := h.charge
    obtain ⟨R,hR,hr'⟩ := hr.rate
    obtain ⟨T,_,ht⟩ := hr.roof
    refine ⟨K * max R T,mul_pos hK (hR.trans_le (le_max_left ..)), fun j x hx =>
      (h _ x hx).mono ?_ ?_⟩ <;> rw [mul_assoc] <;> apply mul_le_mul_of_nonneg_left _ hK.le
    · exact (hr' j).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (c.rate_pos _).le)
    · exact (ht j).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (c.roof_pos _).le)

lemma logLen (h : e.Good b k q A) :
    Lin b.u (fun i => (k i).logLen (A i).val.root) :=
  h.layout.logLen (fun i => (A i).root_mem)

lemma physical_cut (h : e.Good b k q A) :
    Lin b.u (fun i => (k i).cut (A i).val.root (q i)) :=
  (h.cut.lin.add h.logLen).congr fun _ => (Docking.cut_eq ..).symm

lemma geo (h : e.Good b k q A) :
    Ribbon.Geo b.u (fun i => e.ribbon s (k i) (q i) (A i)) where
  bases := Docking.controlled _ _ _ _ _
  edges := h.edges
  coeff := WrdCtrl.ins _ _ h.physical_cut
  scale := h.layout.scale (fun i => (A i).root_mem)
  inv_scale := h.layout.inv_scale (fun i => (A i).root_mem)

lemma ctrl (h : e.Good b k q A) (hs : e.Zone s) :
    Ribbon.Ctrl e.toContext b.u (fun i => e.ribbon s (k i) (q i) (A i)) where
  toGeo := h.geo
  valid _ := e.ribbon_valid hs _ _ _
  card := by
    refine (Poly.const b.u s.card).of_le' fun i => ?_
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    apply Finset.card_le_card
    rw [←Finset.coe_subset, (e.ribbon_valid hs _ _ _).coe_support]
    exact e.axes_ribbon (A i).face_subset _ _

open Real in
/-- Raise the cutoff to allow admittance **into** this family, uniformly
from any source whose log cutoff has a constant upper bound. -/
lemma raise (h : e.Good b k q A) (u : ℝ) :
    ∃ r, b.Cut r ∧ q ≤ r ∧ ∀ i (X : Aster ℝ Unit), X ≤ (A i).val →
      X.CanSwitch (A i).val u (r i) := by
  obtain ⟨c,hc,pay⟩ := h.charge
  let v := max 0 u
  have v0 : 0 ≤ v := le_max_left ..
  let t i := v + ell (c * b.rate i)
  have ht : b.Cut t := by
    refine ⟨(Lin.const _ v).add (((ExpLin.const _ c).mul b.rate_bound).ell),
      exp v * (1 + c), by positivity, fun i => ?_⟩
    unfold t
    rw [exp_add, exp_ell, abs_of_pos (mul_pos hc (b.rate_pos _)),
      mul_assoc, add_mul, one_mul]
    gcongr; exact b.one_le_rate _
  refine ⟨_,h.cut.max ht,fun i => le_max_left ..,fun i X hX => ?_⟩
  constructor
  · exact fun _ => le_max_of_le_right
      ((le_max_right 0 u).trans (le_add_of_nonneg_right (ell_nonneg _)))
  rintro ne ⟨⟩ z pz
  have p := pay i X.root ⟨hX.1 X.root_mem,ne⟩
  have le : c * b.rate i ≤ exp (ell (c * b.rate i)) := by
    rw [exp_ell]
    exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  constructor
  · apply le_trans ((Docking.spoke_valid none (A i) X.root).le_height 1 z)
    exact (p.high.trans le).trans (exp_le_exp.mpr
      (le_max_of_le_right (le_add_of_nonneg_left v0)))
  exact le_max_of_le_right (add_le_add (le_max_right ..)
    (exp_le_exp.mp ((p.exp z pz).trans le)))

end Good

lemma ribbon_good (e : Epoch) (k : Docking) (q) (A : Short s) :
    (e.ribbon s k q A).Good e.R.ref (s : Set ℝ) :=
  ⟨s.finite_toSet.subset (e.axes_ribbon A.face_subset k q), e.axes_ribbon A.face_subset k q,
    (k.physical _).arithmetic_uniform, fun _ _ => (e.width_ribbon_pos ..).le,
    k.scale_pos _⟩

end Epoch

namespace Bgt.Orb

open Epoch Filter
variable {b : Bgt I} {k : I → Docking}

lemma eventually (hk : b.Orb k) (e : Epoch) (A : Aster ℝ Unit) (x : ℝ) :
    ∀ᶠ c in atTop, ∀ i, e.Bill c c (k i) A x := by
  rcases hk with ⟨k,rfl⟩ | ⟨p,_,rfl⟩
  · exact (Bill.eventually e k A x).mono fun _ h _ => h
  exact (Bill.eventually e none A x).mono fun _ h _ => h.plate _

lemma good (hk : b.Orb k) (e : Epoch) (q : ℝ) (A : Short s) :
    e.Good b k (fun _ => q) (fun _ => A) where
  layout := hk.on _
  cut := b.cut_const q
  edges := by
    rcases hk with ⟨k,rfl⟩ | ⟨p,hp,rfl⟩
    · exact (Ribbon.Geo.const b.u (e.ribbon_good k q A)).edges
    have hp' : ExpLin b.u (fun i => (p i).len) :=
      (ExpLin.const _ 1).of_le' fun i =>
        (abs_of_pos (p i).len_pos).le.trans (p i).len_le
    refine ((Ribbon.Geo.const b.u (e.ribbon_good none q A)).edges).zoom
      (hp'.comp Prod.fst) ?_
    rintro ⟨i,x⟩
    simp only [Ribbon.edge, leaves_ribbon]
    split
    · exact Docking.zoom_plate (p i) A x
    exact ⟨(p i).len_pos, by simp⟩
  charge := by
    have h : ∀ᶠ c in atTop, ∀ x ∈ s, ∀ i, e.Bill c c (k i) A x :=
      (eventually_all_finset _).mpr fun _ _ => hk.eventually e A _
    obtain ⟨c,hc,h⟩ := ((eventually_gt_atTop 0).and h).exists
    exact ⟨c,hc,fun i x hx => (h x (A.face_subset hx.1) i).mono
      (le_mul_of_one_le_right hc.le (b.one_le_rate i))
      (le_mul_of_one_le_right hc.le (b.one_le_roof i))⟩

end Bgt.Orb

lemma Epoch.good_const (e : Epoch) (b : Bgt I) (k : Docking) (q : ℝ) (A : Short s) :
    e.Good b (fun _ => k) (fun _ => q) (fun _ => A) :=
  (b.orb_const k).good e q A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
