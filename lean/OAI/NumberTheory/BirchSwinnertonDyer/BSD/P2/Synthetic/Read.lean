module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Apron
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance

/-! # Pair reading

We use contact squares and guard incidence in a frame, transported back
through a pair chart. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

namespace PairChart

open Subobject

variable {C : Type*} [Category* C] [Abelian C]
variable {I : Type*} {W : PairSheet C}
variable {R : ChDiagram (Divisor I) (Ind C)} {e : Bool ≃ I}
variable (K : PairChart W R e)
variable (p : Pole × Pole) (b : Cut (Divisor I))

/-- Read sections as a subobject of a rectangle (via the pair chart).
Under our hypotheses the image subobject does indeed exist in C. -/
def read : Subobject (W.obj p) :=
  Function.invFun (fmap Ind.yoneda) (imageSubobject (K.arrow p b))

lemma read_eq {S : Subobject (W.obj p)}
    (h : fmap Ind.yoneda S = imageSubobject (K.arrow p b)) :
    K.read p b = S := by
  rw [read, ← h]
  exact Function.leftInverse_invFun (fmap_injective _) _

lemma read_rectangle {q} (h : q ≤ p)
    (eq : (pairRect e).obj q = (pairRect e).obj p - b.val) :
    K.read p b = imageSubobject (W.incl h) := by
  apply K.read_eq
  let u := (H0 R).mapIso (eqToIso eq)
  have hu : (K.atPair q).inv ≫ Ind.yoneda.map (W.incl h) = u.hom ≫ K.arrow p b := by
    rw [← atPair_inv_naturality]
    unfold arrow
    rw [show u.hom = (H0 R).map (eqToHom eq) from rfl, ← (H0 R).map_comp_assoc]
    congr 2
  rw [fmap_image, ← image_comp_epi (K.atPair q).inv, hu, image_comp_epi]

variable [Length C] [Fintype I] {c : ℝ}
variable (st : Stat R c)
include st

lemma mono (p) (b) : Mono (K.arrow p b) := by
  unfold arrow
  have := st.frame.mono_H0 (backStep ((pairRect e).obj p) b)
  change Mono ((H0 R).map (backStep _ _) ≫ _)
  infer_instance

lemma read_spec (p) (b) :
    fmap Ind.yoneda (K.read p b) = imageSubobject (K.arrow p b) ∧
    size (K.read p b) = hLength R ((pairRect e).obj p - b.val) 0 := by
  obtain ⟨X,⟨i⟩⟩ := st.representable ((pairRect e).obj p - b.val) 0
  change _ ≅ (H0 R).obj _ at i
  let f := Ind.yoneda.preimage (i.hom ≫ K.arrow p b)
  have eq := Ind.yoneda.map_preimage (i.hom ≫ K.arrow p b)
  have : Mono f := Ind.yoneda.mono_of_mono_map (eq.symm ▸ by
    have := K.mono st p b
    infer_instance)
  have h : fmap Ind.yoneda (imageSubobject f) = imageSubobject (K.arrow p b) := by
    rw [fmap_image, eq, image_comp_epi]
  rw [K.read_eq p b h]
  exact ⟨h, by rw [size_imageSubobject, rk_of_mono, hLength_eq i]⟩

lemma fmap_read (p) (b) :
    fmap Ind.yoneda (K.read p b) = imageSubobject (K.arrow p b) :=
  (K.read_spec st p b).1

lemma size_read (p) (b) :
    size (K.read p b) = hLength R ((pairRect e).obj p - b.val) 0 :=
  (K.read_spec st p b).2

lemma read_anti (p) {b d} (h : b ≤ d) : K.read p d ≤ K.read p b := by
  rw [← fmap_le_fmap_iff Ind.yoneda, K.fmap_read st, K.fmap_read st]
  let k := homOfLE (sub_le_sub_left (show b.val ≤ d.val from h) ((pairRect e).obj p))
  have eq : K.arrow p d = (H0 R).map k ≫ K.arrow p b := by
    rw [arrow,arrow, ← (H0 R).map_comp_assoc]
    congr 2
  rw [eq]
  exact imageSubobject_comp_le ..

lemma push_read {p q} (h : p ≤ q) (b d)
    (eq : (pairRect e).obj p - b.val = (pairRect e).obj q - d.val) :
    (K.read p b).push (W.incl h) = K.read q d := by
  have : IsIso (homOfLE eq.le) := (eqToIso eq).isIso_hom
  apply fmap_injective Ind.yoneda
  rw [fmap_push,K.fmap_read st,K.fmap_read st,← Subobject.image_comp,
    K.arrow_naturality h eq.le,image_comp_epi]

lemma pull_read {p q} (h : p ≤ q) (b d) (sq : CartSq (H0 R) d b)
    (eq : (pairRect e).obj p + d.val = (pairRect e).obj q) :
    (K.read q b).pull (W.incl h) = K.read p b := by
  let hD := pairRect_mono e h
  let l := homOfLE (sub_le_sub_right hD b.val)
  have hd : (pairRect e).obj p - b.val + d.val = (pairRect e).obj q - b.val := by
    rw [← eq]
    abel
  have pb : IsPullback ((H0 R).map l) (K.arrow p b) (K.arrow q b)
      (Ind.yoneda.map (W.incl h)) :=
    (sq.at' hd (sub_add_cancel _ _) (sub_add_cancel _ _)
      l (homOfLE (sub_le_self _ b.2)) (homOfLE (sub_le_self _ b.2)) (homOfLE hD)).of_iso
      (Iso.refl _) (Iso.refl _) (K.atPair p).symm (K.atPair q).symm
      (by simp) (by simp [arrow]) (by simp [arrow]) (K.atPair_inv_naturality _)
  apply fmap_injective Ind.yoneda
  rw [fmap_pull,K.fmap_read st,K.fmap_read st, ← push_top (K.arrow q b),
    ← push_pull_of_isPullback pb,pull_top,push_top]

lemma incidence {x y b} (h : FrameRule x y b) (p)
    (hz : IsZero ((R.obj ((pairRect e).obj p - x.val - y.val)).homology 1)) :
    K.read p b ≤ K.read p x ⊔ K.read p y := by
  have eq t : fmap Ind.yoneda (K.read p t) =
      (incImage (cohom R 0) ((pairRect e).obj p) t).push (K.atPair p).inv := by
    rw [K.fmap_read st,arrow,image_comp,incImage_eq]
    rfl
  rw [← fmap_le_fmap_iff Ind.yoneda,fmap_sup,eq,eq,eq,← push_sup]
  exact push_mono _ ((st.frame.guard h).incidence _ 0 hz)

end PairChart

/-! ## Pair geometry -/

open Filter

variable {I : Type*} (e : Bool ≃ I)

abbrev xCut (x : Cut Pole) : Cut (Divisor I) := unaryCut (e false) x
abbrev yCut (y : Cut Pole) : Cut (Divisor I) := unaryCut (e true) y
abbrev box (x y : Cut Pole) := xCut e x + yCut e y

lemma contact_x (s : Cut Seam) (x) : Contact (pairCut e s) (xCut e x) :=
  .seam (axes_ne e) s x

lemma contact_y (s : Cut Seam) (y) : Contact (pairCut e s) (yCut e y) := by
  unfold pairCut
  rw [← seamCut_rev]
  exact .seam (axes_ne e).symm _ y

lemma box_sub (p) (x y) :
    (pairRect e).obj p - (box e x y).val =
      (pairRect e).obj (p - (x.val,y.val)) := by
  apply Twist.ext
  · funext i
    rcases axes e i with rfl|rfl <;> simp [box,xCut,yCut,axes_ne e,(axes_ne e).symm]
  · simp [box,xCut,yCut]

lemma width_pair_x [Finite I] (p) (s : Cut Seam) :
    ((pairRect e).obj p - (pairCut e s).val).width (e false) = p.1.width - s.val.mu := by
  simp [pairCut,axes_ne e,Seam.mass_eq]

lemma width_pair_y [Finite I] (p) (s : Cut Seam) :
    ((pairRect e).obj p - (pairCut e s).val).width (e true) = p.2.width - s.val.nu := by
  simp [pairCut,axes_ne e,Seam.mass_eq]

variable {C : Type*} [Category* C] [Abelian C]
variable {W : PairSheet C} {R : ChDiagram (Divisor I) (Ind C)} {c : ℝ}
variable {e}

namespace PairChart
variable (K : PairChart W R e)

lemma read_box (p) (x y : Cut Pole) :
    K.read p (box e x y) = W.lower p (x.val,y.val) := by
  rw [PairSheet.lower_eq_cut _ _ _ ⟨x.2,y.2⟩]
  exact K.read_rectangle _ _ _ (box_sub e p x y).symm

lemma read_x (p) (x : Cut Pole) :
    K.read p (xCut e x) = W.lower p (x.val,0) := by
  simpa [box, show yCut e 0 = 0 by apply Subtype.ext; simp [yCut]] using K.read_box p x 0

lemma read_y (p) (y : Cut Pole) :
    K.read p (yCut e y) = W.lower p (0,y.val) := by
  simpa [box, show xCut e 0 = 0 by apply Subtype.ext; simp [xCut]] using K.read_box p 0 y

variable [Length C] [Fintype I] (st : Stat R c)
include st

lemma null_size (p) (s : Cut Seam) (hn : s.val.IsNull) :
    size (K.read p (pairCut e s)) =
      c * ((p.1.width - s.val.mu)⁺ * (p.2.width - s.val.nu)⁺) := by
  classical
  have h : ((pairRect e).obj p - (pairCut e s).val).Null :=
    .sub (.rectangle _) (.pair _ _ hn)
  rw [K.size_read st, st.null_sections h, ← univ_axes_finset e,
    Finset.prod_insert (by simp [axes_ne e]),Finset.prod_singleton,width_pair_x,width_pair_y]

/-- Cartesian transition to any smaller rectangle, after imposing a seam. -/
lemma pull_pair {p q} (h : p ≤ q) (s : Cut Seam) :
    (K.read q (pairCut e s)).pull (W.incl h) = K.read p (pairCut e s) := by
  let x : Cut Pole := ⟨q.1 - p.1,sub_nonneg.mpr h.1⟩
  let y : Cut Pole := ⟨q.2 - p.2,sub_nonneg.mpr h.2⟩
  refine K.pull_read st h _ (box e x y) ?_ ?_
  · have sq {b} (hc : Contact (pairCut e s) b) :
        CartSq (H0 R) b (pairCut e s) := by
      exact (st.frame.cartSq_H0 hc).symm
    exact (sq (contact_x ..)).add_left (sq (contact_y ..))
  · rw [← eq_sub_iff_add_eq, box_sub, show (x.val, y.val) = q - p from rfl, sub_sub_cancel]

variable [Length.Complete C]

omit st in
/-- Exact identification of the joint kernel with the seam reading.
Restricted to compact seams. -/
def Correct : Prop :=
  ∀ p (s : Cut Seam), s.val.Compact → K.read p (pairCut e s) = W.vanish p s.val

theorem Correct.realizes {K : PairChart W R e} (h : K.Correct) : K.Realizes where
  mono p s := K.mono st p _
  image p s hc := by rw [← K.fmap_read st,h p s hc]; rfl

/-! ## Reading identifies sections -/

omit st in
lemma cover_cut (s : Cut Seam) {x y : Tick} (h : s.val.Covers x.pole y.pole) :
    ∃ z : Cut Seam, z ≤ s ∧ z.val.Compact ∧ z.val.Covers x.pole y.pole := by
  let A := max (x.cell.b - y.cell.a) (y.cell.b - x.cell.a)
  refine ⟨⟨s.val.cut A, Seam.cut_nonneg s.2 A⟩, Seam.cut_le s.2 A, Seam.cut_compact ..,
    h.left,h.right, fun u v hu hv => ?_⟩
  have hA : |(u/v).t| ≤ A := by
    simp only [Tick.thick_pos,TimeCell.mem_set,Set.mem_Ico] at hu hv
    rw [TimeType.div_t, abs_le, neg_le,neg_sub]
    exact ⟨(sub_le_sub hv.1.2.le hu.1.1).trans (le_max_right ..),
      (sub_le_sub hu.1.2.le hv.1.1).trans (le_max_left ..)⟩
  refine (h.bound u v hu hv).trans_eq ?_
  exact congrArg (u.R * ·) (Seam.cut_eq _ hA).symm

omit st in
private lemma fit {x x' : Tick} (hr : x'.Refines x) {F δ} (hf : x'.Fine F δ)
    {a : ℝ} (ha : δ ≤ a / x.depth) : x'.pole.width ≤ a := by
  rw [x'.width,hr.depth, mul_comm]
  refine (le_div_iff₀ x.pos).mp (le_trans ?_ (hf.2.trans ha))
  exact div_le_self x'.cell.dur_pos.le (by exact_mod_cast x'.cell.F.degree_pos)

lemma read_le_vanish (hl : W.HasLengths c) (p) (s : Cut Seam) (hc : s.val.Compact) :
    K.read p (pairCut e s) ≤ W.vanish p s.val := by
  by_cases hp : 0 < p.1.width ∧ 0 < p.2.width
  case neg =>
    have z : size (⊤ : Subobject (W.obj p)) = 0 := by
      rw [size_top,hl p]
      rcases not_and_or.mp hp with h|h <;> simp [posPart_eq_zero.mpr (le_of_not_gt h)]
    exact le_top.trans ((size_eq_zero.mp z).le.trans bot_le)
  rw [PairSheet.le_vanish]
  intro x y test
  apply (hl.law p).le_test_subdivides (by rw [PairSheet.model_self]; exact le_top)
  refine ⟨x.cell.F,_,lt_min (div_pos hp.1 x.pos) (div_pos hp.2 y.pos), ?_⟩
  intro a b ha hb af bf
  have cov := test.covers.mono le_rfl ha.le hb.le a.isAnchor b.isAnchor
  let X : Cut Pole := ⟨a.pole,a.nonneg⟩
  let Y : Cut Pole := ⟨b.pole,b.nonneg⟩
  have hg : FrameRule (xCut e X) (yCut e Y) (pairCut e s) :=
    .covers (axes_ne e) hc ((Seam.covers_pole ..).mpr ⟨X.2,Y.2,cov⟩)
  have wide : ((pairRect e).obj p - (box e X Y).val).Wide := by
    rw [box_sub,pairRect_obj,Twist.wide_rectangle]
    intro i
    rcases axes e i with rfl|rfl
    · simpa using sub_nonneg.mpr (fit ha af (min_le_left ..))
    · simpa using sub_nonneg.mpr (fit hb bf (min_le_right ..))
  change _ ≤ W.lower p (X.val,0) ⊔ W.lower p (0,Y.val)
  rw [← K.read_x, ← K.read_y]
  apply K.incidence st hg
  rw [sub_sub]
  exact (st.pair_wide e wide).vanish one_ne_zero

omit st in
lemma wide_apron (e : Bool ≃ I) (p : Pole × Pole) (s : Cut Seam)
    (ha : (Rx.ofSeam s.val).Apron p) : ((pairRect e).obj p - (pairCut e s).val).Wide := by
  obtain ⟨_,a,b,h,hx,hy⟩ := ha
  refine wide_pair e (a := a) (b := b) ?_ ?_ ?_
  · simpa [pairCut,axes_ne e] using h.neg
  · rw [width_pair_x]
    exact le_sub_iff_add_le'.mpr (by simpa using hx.le)
  · rw [width_pair_y]
    exact le_sub_iff_add_le'.mpr (by simpa using hy.le)

omit [Length.Complete C] in
lemma apron_size (p) (s : Cut Seam) (ha : (Rx.ofSeam s.val).Apron p) :
    size (K.read p (pairCut e s)) = c * (Rx.ofSeam s.val).B p := by
  rw [K.size_read st,(st.pair_wide e (wide_apron e p s ha)).len,
    Rx.B_ofSeam,width_pair_x,width_pair_y]
  simp [pairCut,axes_ne e]

theorem correct (h : W.IsTight c) : K.Correct := by
  intro p s hc
  have pass q := K.read_le_vanish st h.lengths q s hc
  have large : ∀ᶠ q in wideRects, K.read q (pairCut e s) = W.vanish q s.val := by
    filter_upwards [Rx.eventually_apron (Rx.ofSeam s.val) s.val.smooth,
      h.eventualLength s.2 s.val.smooth hc] with q ha size
    exact eq_of_le_of_size_eq (pass q) ((K.apron_size st q s ha).trans size.symm)
  obtain ⟨q,g,e⟩ := exists_anchorRise p large
  rw [← K.pull_pair st g.le, e, h.pullback s.2 s.val.smooth g.le]

end PairChart

/-! ## Inheritance of tightness from correctness plus all-seam pullback -/

variable {P : Rx} {p : Pole × Pole}

abbrev partS (h : P.Good) : Cut Seam := ⟨⟨P.seam,h.smooth⟩,((Rx.nonneg_iff _).mp h.nonneg).1⟩
abbrev partX (h : P.Good) : Cut Pole := ⟨P.x,((Rx.nonneg_iff _).mp h.nonneg).2.1⟩
abbrev partY (h : P.Good) : Cut Pole := ⟨P.y,((Rx.nonneg_iff _).mp h.nonneg).2.2⟩

def rxCut (e : Bool ≃ I) (h : P.Good) : Cut (Divisor I) :=
  pairCut e (partS h) + box e (partX h) (partY h)

lemma rx_absorb (e : Bool ≃ I) (h : P.Good) :
    (pairRect e).obj p - (rxCut e h).val =
      (pairRect e).obj (p - P.pins) - (pairCut e (partS h)).val := by
  change _ = (pairRect e).obj (p - ((partX h).val,(partY h).val)) - _
  rw [← box_sub,sub_sub,add_comm]
  rfl

lemma apron_absorb (ha : P.Apron p) : (Rx.ofSeam P.seam).Apron (p - P.pins) := by
  obtain ⟨hs,a,b,h,hx,hy⟩ := ha
  refine ⟨hs,a,b,h,?_,?_⟩
  · simpa [Rx.mu,Rx.pins,lt_sub_iff_add_lt,add_right_comm _ a] using hx
  · simpa [Rx.nu,Rx.pins,lt_sub_iff_add_lt,add_right_comm _ b] using hy

variable [Fintype I]

lemma wide_rx (e : Bool ≃ I) (h : P.Good) (ha : P.Apron p) :
    ((pairRect e).obj p - (rxCut e h).val).Wide := by
  rw [rx_absorb]
  exact PairChart.wide_apron e _ _ (apron_absorb ha)

namespace PairChart.Correct

variable [Length C] [Length.Complete C] {K : PairChart W R e}
variable (hc : K.Correct) (st : Stat R c) (hl : W.HasLengths c)

include hc st hl

lemma read_rxCut (p) (h : P.Good) : K.read p (rxCut e h) = W.kernel p P := by
  rw [hl.kernel_absorb p h.nonneg.2 h.pinned]
  change _ = Subobject.push _ (W.vanish _ (partS h).val)
  rw [← hc _ _ h.compact]
  exact (K.push_read st _ _ _ (rx_absorb _ h).symm).symm

lemma length (h : P.Good) (ha : P.Apron p) : size (W.kernel p P) = c * P.B p := by
  rw [hl.size_kernel_absorb p h.nonneg.2 h.pinned, Rx.B_absorb]
  change size (W.vanish _ (partS h).val) = _
  rw [← hc _ _ h.compact]
  exact K.apron_size st _ _ (apron_absorb ha)

/-- Extend the inclusion to arbitrary seams, using compact cutoffs. -/
lemma pass (p) (s : Cut Seam) : K.read p (pairCut e s) ≤ W.vanish p s.val := by
  rw [PairSheet.le_vanish]
  intro x y test
  obtain ⟨z,le,compact,cov⟩ := cover_cut s test.covers
  have lb : pairCut e z ≤ pairCut e s := Twist.pair_mono _ _ (show z.val ≤ s.val from le)
  refine (K.read_anti st _ lb).trans ?_
  rw [hc _ _ compact]
  exact hl.vanish_le_testOn p z.val.smooth.continuous x.nonneg y.nonneg cov

theorem tight (hp : ∀ (s : Cut Seam) {p q} (h : p ≤ q),
      (W.vanish q s.val).pull (W.incl h) = W.vanish p s.val) :
    W.IsTight c where
  lengths := hl
  pullback {p} h hs := hp ⟨⟨p,hs⟩,h⟩
  nullLength {p} h hs hn D := by
    let s : Cut Seam := ⟨⟨p,hs⟩,h⟩
    refine (hl.vanish_upper D h hs).antisymm ?_
    exact (K.null_size st D s hn).ge.trans (size_mono (hc.pass st hl D s))
  eventualLength {p} h hs compact := by
    filter_upwards [Rx.eventually_apron (Rx.ofSeam p) hs] with D ha
    rw [← W.kernel_ofSeam]
    exact hc.length st hl (Rx.good_ofSeam h hs compact) ha

end PairChart.Correct
end Synthetic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
