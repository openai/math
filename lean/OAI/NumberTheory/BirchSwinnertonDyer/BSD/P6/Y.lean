module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.Ports
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.RescaleTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame

/-!
# Nominal coordinates of stars

Signal at an epoch. The rescaled wide systems, in particular their
positive ports `y`, and the sharp head bound for a good family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Stars P4 Cable
open P4.Wide (Dilation)


namespace Cable
open P3.Vol

variable {V I : Type} {R : Type*} [Ring R]

abbrev Oval.rescale (x : Oval V R) (d : Dilation) : Oval V R :=
  ⟨x.wide.rescale d, x.frame.rescale d⟩

namespace Signal

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}
    {s : Signal V R W} {b : PBase W I} {d e : I → Dilation}

private lemma soft (d : Dilation) : Dilation.Soft (fun _ : Unit => 0) (fun _ => d) :=
  ⟨.const ..,.const ..⟩

lemma Good.rescale {X : I → Oval V R} (h : s.Good b X) (hd : Dilation.Soft b.u d) :
    s.Good b (fun i => (X i).rescale (d i)) where
  tame := h.tame.rescale hd
  support i U g := (h.support i U g).rescale (soft _)

lemma GoodMap.rescale [Nonempty V] {X Y : I → Wide V (Raw R)} {f : ∀ i, X i ⟶ Y i}
    (h : s.GoodMap b f) (hd : Dilation.Soft b.u d) (he : Dilation.Soft b.u e) :
    s.GoodMap b (fun i => (f i).rescale (d i) (e i)) where
  tame := h.tame.rescale hd he
  support i U g := (h.support i U g).rescale (soft _) (soft _)

end Signal

end Cable

namespace Epoch

variable (e : Epoch)

@[instance_reducible]
def station : Station (Place ℚ) where
  S := opens e.S
  h := Place.sizeR
  p := .two
  q := .three
  z := .infinite default
  p_mem := e.hs.two_mem_opens
  q_mem := e.hs.three_mem_opens
  ne := Place.two_ne_three
  pz := (Place.infinite_ne_two _).symm
  qz := (Place.infinite_ne_three _).symm

@[instance_reducible]
def signal : Signal (Place ℚ) e.R.A e.R.W.arch where
  D := e.station
  L := e.R.plot
  ρ := .of e.R.W.actArchA fun h => e.R.W.plotA_tame_iff_weight.mp h

/-- Underlying physical coordinates. -/
@[instance_reducible]
def physicalCable (s : Finset ℝ) (k : Docking) (q : ℝ) (A : Aster ℝ Unit) :
    Oval (Place ℚ) e.R.A :=
  ⟨(e.ribbon s k q A).wide e.toContext,(e.ribbon s k q A).frame e.toContext⟩

/-- Wide system in nominal coordinates. -/
@[instance_reducible]
def cable (s : Finset ℝ) (k : Docking) (q : ℝ) (A : Aster ℝ Unit) :
    Oval (Place ℚ) e.R.A :=
  (e.physicalCable s k q A).rescale (k.dil A.root)

variable {I : Type}

lemma supp_eq (b : Bgt I) (s : Finset ℝ) (i : I) :
    e.signal.supp (e.base s b) i = e.inBlock s := rfl

variable {e} {s : Finset ℝ} {b : Bgt I} {k : I → Docking} {q : I → ℝ}
    {A : I → Short s}

/-- Ready for cabling (physical family). -/
lemma signal_good {X : I → Oval (Place ℚ) e.R.A}
    (ht : Wide.Frame.Tame e.tame Place.sizeR b.u
      (X := fun i => (X i).wide) (fun i => (X i).frame))
    (ho : ∀ i, (X i).frame.Over (e.inBlock s)) :
    e.signal.Good (e.base s b) X where
  tame := ht
  support i _ h := ((ho i).mono h).tame

lemma signal_goodMap {X Y : I → Wide (Place ℚ) (Raw e.R.A)} {f : ∀ i, X i ⟶ Y i}
    (ht : Wide.MapTame e.tame Place.sizeR b.u f)
    (ho : ∀ i, (f i).Over (e.inBlock s)) :
    e.signal.GoodMap (e.base s b) f where
  tame := ht
  support i _ h := ((ho i).mono h).tame



lemma margin_eq (e : Epoch) (s : Finset ℝ) (k : Docking) (q : ℝ) (A : Aster ℝ Unit) :
    (e.ribbon s k q A).margin e.toContext =
      e.model.cost (.plus e.V) * Real.exp q * k.scale A.root := by
  rw [Ribbon.margin, coeff_ribbon,WW.margin_ins,ite_eq_left rfl, Docking.exp_cut,mul_assoc,k.scale_eq]

lemma buffer_le {A : Short s} {C T : ℝ} {k : Docking}
    (h : ∀ x, A.val.Leaf x → e.Bill C T k A x) (hC : 0 ≤ C) (q : ℝ) :
    (e.ribbon s k q A).buffer ≤ s.card * C * k.scale A.val.root := by
  refine (Finset.sum_le_card_nsmul _ _ (C * k.scale A.val.root) ?_).trans ?_
  · intro x hx
    have g : A.val.Leaf x := (Ribbon.mem_leaves _).mp hx
    rw [width_ribbon _ _ _ _ _ (A.face_subset g.1)]
    exact (h x g).cash
  rw [leaves_ribbon,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
    ((Finset.erase_subset ..).trans A.face_subset))) (mul_nonneg hC (k.scale_pos _).le)

namespace Good

lemma threshold_bound (h : e.Good b k q A) :
    ∃ c, 0 < c ∧ ∀ i, let r := e.ribbon s (k i) (q i) (A i)
      |r.ceil e.toContext| ≤ c * b.rate i * (k i).scale (A i).val.root ∧
      |r.floor e.toContext| ≤ c * b.rate i * (k i).scale (A i).val.root := by
  obtain ⟨B,hB,hb⟩ := h.charge
  obtain ⟨D,hD,hd⟩ := h.cut.bound
  have hk := e.model.cost_nonneg (.plus e.V)
  have hw := e.R.b_pos
  refine ⟨e.model.cost (.plus e.V) * D + s.card * B + e.R.b, by positivity, ?_⟩
  intro i r
  set R := b.rate i
  set L := (k i).scale (A i).val.root
  have hL : 0 < L := (k i).scale_pos _
  have hR : 0 < R := b.rate_pos _
  have hb' : r.buffer ≤ (s.card * B) * R * L := by
    rw [mul_assoc _ B]
    exact buffer_le (hb i) (mul_nonneg hB.le hR.le) _
  have hm : r.margin e.toContext ≤ e.model.cost (.plus e.V) * D * R * L := by
    unfold r
    rw [margin_eq,mul_assoc _ D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i) hk) hL.le
  have hp : 0 < r.width r.star.root := e.width_ribbon_pos ..
  have ht : r.width r.star.root ≤ e.R.b * R * L := by
    apply le_trans (e.width_ribbon _ _ _ _ (A i).root_mem).le
    rw [mul_comm _ e.R.b]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hw.le (b.one_le_rate i)) hL.le
  have ha := add_nonneg (r.margin_nonneg e.toContext) r.buffer_nonneg
  constructor
  · apply le_trans (abs_sub _ _)
    rw [abs_of_nonneg ha,abs_of_pos hp]
    exact (add_le_add (add_le_add hm hb') ht).trans_eq (by ring)
  apply le_trans (abs_sub _ _)
  rw [abs_neg,abs_of_nonneg ha,abs_of_pos hp]
  exact (add_le_add (add_le_add hm hb') ht).trans_eq (by ring)

lemma head_bound (h : e.Good b k q A) :
    ∃ c, 0 < c ∧ ∀ i, ((e.cable s (k i) (q i) (A i)).head : ℝ) ≤ c * b.rate i := by
  obtain ⟨c,hc,p⟩ := h.threshold_bound
  refine ⟨3 + (c + c), by positivity, fun i => ?_⟩
  refine (Oval.head_bounds _).2.le.trans ?_
  dsimp only [cable, Oval.rescale, physicalCable]
  rw [Wide.rescale_ceil, Wide.rescale_floor,Dilation.down_eq,Dilation.down_eq,abs_div,abs_div,
    abs_of_pos (Dilation.pos _),add_mul,add_mul]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) (b.one_le_rate _)) (add_le_add
    ((div_le_iff₀ (Dilation.pos _)).mpr (p i).1) ((div_le_iff₀ (Dilation.pos _)).mpr (p i).2))

lemma soft (h : e.Good b k q A) :
    Dilation.Soft b.u (fun i => (k i).dil (A i).val.root) :=
  ⟨h.geo.scale.moderate,h.geo.inv_scale.moderate⟩

lemma physical (h : e.Good b k q A) (hs : e.Zone s) :
    e.signal.Good (e.base s b) (fun i => e.physicalCable s (k i) (q i) (A i)) :=
  signal_good (h.ctrl hs).frame_tame fun i => ((e.ribbon_valid hs _ _ _).frame_over).mono
    (e.inBlock_mono (e.axes_ribbon (A i).face_subset _ _))

lemma ready (h : e.Good b k q A) (hs : e.Zone s) :
    e.signal.Ready (e.base s b) (fun i => e.cable s (k i) (q i) (A i)) where
  toGood := (h.physical hs).rescale h.soft
  bill := by
    obtain ⟨c,_,p⟩ := h.head_bound
    refine ((PBase.Bill.rate _).mul (.const _ c)).of_le fun i => ?_
    rw [abs_of_nonneg (by positivity),mul_comm]
    exact p i

/-- Static coordinates of a family of stars in PCat. -/
@[instance_reducible]
def y (h : e.Good b k q A) (hs : e.Zone s) : PCat (e.base s b) :=
  (h.ready hs).y

lemma thin_y (h : e.Good b k q A) (hs : e.Zone s) (i : I) : ((h.y hs).l i).Thin :=
  (h.ready hs).thin_y i

lemma reindex_y (h : e.Good b k q A) (hs : e.Zone s)
    {J : Type} {c : Bgt J} {r : J → I} (hr : b.Change c r) :
    (PCat.reindex (hr.can e s)).obj (h.y hs) = (h.reindex hr).y hs := rfl

end Good

end Epoch

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
