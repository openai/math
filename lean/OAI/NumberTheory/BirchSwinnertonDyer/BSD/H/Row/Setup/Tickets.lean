module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Sampling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Rate
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# Normalizing a site; tickets for finite approximations of scrolls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Topology Filter
open scoped Classical

variable {J K : Type} [NormedField K] {A B : Shape J}

namespace Setup

variable (s : Setup J K)

/-- Position expansion from base units to site. -/
def place (j : J) (p : Base) : Point := Base.place (s.L j • p)

theorem dist_place (j) (x y) :
    dist (s.place j x) (s.place j y) = s.L j * dist x y := by
  unfold place Base.place
  rw [Space.isometry_ofBase.dist_eq,dist_smul₀, Real.norm_of_nonneg (s.L_pos j).le]

theorem place_zero (j) : s.place j 0 = 0 := by rw [place,smul_zero]; rfl

/-- The normalized base tensor functional. -/
def base (j : J) : TF Base K :=
  ((s.p j).pull (s.place j)).scale (s.L j)⁻¹ (inv_pos.mpr (s.L_pos j))

theorem real_base (j) : (s.base j).Realizes := by
  intro x y
  rw [base,TF.scale_dist,TF.pull_dist,s.realizes j,s.dist_place,
    inv_mul_cancel_left₀ (s.L_pos j).ne']

theorem temp_base (j) : (s.base j).AtTemp (s.L j * s.t j) := by
  intro r hr
  rw [base,TF.scale_logVal, TF.pull_logVal, LogVal.scale_apply, s.temp _ r hr]
  rw [wbScale_coe]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]; ring


theorem large_base (j) : (s.base j).Large := by
  obtain ⟨f,h,g⟩ := s.large j
  refine ⟨f,fun i => ?_,fun i k e => ?_⟩
  · simpa [base] using wbScale_mono (inv_pos.mpr (s.L_pos j)).le (h i)
  · simp [base,g i k e]

theorem temp_pos (j) : 0 < s.L j * s.t j := mul_pos (s.L_pos j) (s.t_pos j)

theorem issue_base (j) (c : ℝ) : ∃ k, (s.base j).logVal k = ↑c := by
  obtain ⟨k,hk⟩ := s.norm_surj (Real.exp_pos (c * (s.L j * s.t j))).le
  refine ⟨k, ?_⟩
  have h : k ≠ 0 := norm_pos_iff.mp (by rw [hk]; exact Real.exp_pos _)
  rw [s.temp_base _ _ h,hk,Real.log_exp,mul_div_cancel_right₀ _ (s.temp_pos j).ne']

variable {Λ : Type}

def printFac (j : J) : Factor Base K Λ →* Factor Point K Λ :=
  (Factor.map (s.place j)).comp (Factor.scale (s.L j))

theorem price_printFac [Finite Λ] (j) (x : Factor Base K Λ) :
    (s.printFac j x).price (s.p j) / (s.L j : EReal) = x.price (s.base j) := by
  rw [div_eq_mul_inv,mul_comm,← EReal.coe_inv,printFac,MonoidHom.comp_apply,
    Factor.price_map,← Factor.price_scale _ _ (inv_pos.mpr (s.L_pos j)),
    Factor.scale_scale, inv_mul_cancel₀ (s.L_pos j).ne', Factor.scale_one]
  rfl


theorem offset_print (d : ℝ) (j) (x : Factor Base K Λ) :
    Factor.map (s.offset d j) (s.printFac j x) =
      s.printFac j (Factor.map (· + pos (rev s.e) d) x) := by
  simp only [printFac,MonoidHom.comp_apply, Factor.scale_map,Factor.map_map]
  congr 2
  funext p
  rw [offset,place,place,pos_rev,smul_add,smul_neg,pos,smul_smul,neg_smul]
  rfl

@[instance_reducible] def Sample (_ : Setup J K) := J × Leaf.Sample Base K

@[instance_reducible] def hub : Hub s.Sample K where
  u := s.u.bind (fun j => (Leaf.net Base K).map (Prod.mk j))
  p i := s.base i.1
  real_dist i := s.real_base i.1
  large i := s.large_base i.1
  issue i c := (s.issue_base i.1 c).choose
  log_issue i c := (s.issue_base i.1 c).choose_spec

instance : Nonempty s.Sample := (eventually_mem_set.mpr (univ_mem (f:=s.hub.u.toFilter))).exists.nonempty

def first (i : s.Sample) : J := i.1

theorem ev_hub {P : s.Sample → Prop} :
    (∀ᶠ i in s.hub.u, P i) ↔ ∀ᶠ j in s.u, ∀ᶠ t in Leaf.net Base K, P (j,t) := Iff.rfl

theorem map_first : s.hub.u.toFilter.map s.first = s.u := by
  ext
  rw [mem_map,← eventually_mem_set,s.ev_hub]
  simp [first]


theorem outer : Tendsto s.first s.hub.u s.u := s.map_first.le

theorem nested {T : Type*} [TopologicalSpace T] {f : s.Sample → T} {g : J → T} {x : T}
    (h : Tendsto g s.u (𝓝 x))
    (k : ∀ᶠ j in s.u, Tendsto (fun t => f (j,t)) (Leaf.net Base K) (𝓝 (g j))) :
    Tendsto f s.hub.u (𝓝 x) := by
  intro U hU
  apply s.ev_hub.mpr
  filter_upwards [h (eventually_eventually_nhds.mpr hU),k] with j hj kj
  exact kj hj

/-- A ticket for an approximating net of finite columns. -/
structure Ticket (A : Shape J) where
  page (j : J) : Leaf Base K (A j)
  close (ε : ℝ) (he : 0 < ε) : ∀ᶠ j in s.u, (page j).L.fmt.On (tube {0} ε)
  cut (i : s.Sample) : Leaf Base K (A i.1)
  capture (j) : Leaf.Captures (Leaf.net Base K).toFilter (page j) (fun t => cut (j,t))
  ft (i) : Fintype (cut i).col
  payment (i) : (cut i).col → K
  funded (i) : Leaf.Fund (s.hub.p i).logVal (cut i) (payment i)

namespace Ticket

variable {s} (X : s.Ticket A)

/-- Issues a particular scroll. -/
def Prints (x : Scroll A K) : Prop :=
  ∀ᶠ j in s.u, s.printFac j (X.page j).fac = x j


private theorem pages {x : Scroll A K} (h : s.Near x) :
    ∃ P : ∀ j, Leaf Base K (A j),
      (∀ ε > 0, ∀ᶠ j in s.u, (P j).L.fmt.On (tube {0} ε)) ∧
      (∀ᶠ j in s.u, s.printFac j (P j).fac = x j) := by
  choose L hL e using fun j => Leaf.exists_leaf (x j).on_support
  let g j (p : Point) := (s.L j)⁻¹ • p.fst
  have eg j p : s.place j (g j (Base.place p)) = Base.place p := by
    rw [place]
    exact congrArg _ (smul_inv_smul₀ (s.L_pos j).ne' p)
  refine ⟨fun j => ((L j).map (g j)).scale (s.L j)⁻¹, ?_, ?_⟩
  · intro ε he
    filter_upwards [h ε he] with j hj
    apply (hL j).map
    intro p hp
    obtain ⟨⟨q,rfl⟩,d⟩ := hj hp
    refine ⟨0,rfl,?_⟩
    rw [← mul_le_mul_iff_right₀ (s.L_pos j), ← s.dist_place,eg,s.place_zero,mul_comm]
    exact d
  · filter_upwards [h 1 one_pos] with j hj
    rw [Leaf.fac_scale,Leaf.fac_map,e,printFac,MonoidHom.comp_apply,Factor.scale_scale,
      mul_inv_cancel₀ (s.L_pos j).ne',Factor.scale_one,Factor.map_map]
    refine (hj.map_eq (g:=id) ?_).trans (Factor.map_id _)
    rintro _ ⟨⟨p,rfl⟩,-⟩
    exact eg ..


theorem exists_prints {x : Scroll A K} (h : s.Near x) :
    ∃ X : s.Ticket A, X.Prints x := by
  obtain ⟨P,hp,e⟩ := pages h
  choose c hc using fun j => (P j).exists_capture
  let C (i : s.Sample) := c i.1 i.2
  have hfin (i) : Finite (C i).col := (hc i.1).finite i.2
  choose r hr using fun i => (C i).exists_fund _ _ (s.hub.log_issue i)
  exact ⟨⟨P,hp,C,hc,fun _ => Fintype.ofFinite _,r,hr⟩,e⟩

@[instance_reducible] def shape : Shape s.Sample :=
  @Shape.mk _ (fun i => (X.cut i).col) X.ft

@[instance_reducible] def deck : Deck Base X.shape :=
  Deck.full (fun i => (X.cut i).L.fmt)

@[instance_reducible] def col : Col s.hub X.shape where
  deck := X.deck
  inhabited_env i := (X.cut i).ne
  near := fun ε he => s.ev_hub.mpr ((X.close ε he).mono fun j hj =>
    .of_forall fun t => (X.capture j).on hj t)
  plain := s.hub.plain_full (A:=X.shape) (fun i => (X.cut i).L.fmt)

def mat : Mat (A.pull s.first) X.shape K :=
  fun i => Matrix.of (fun a b => (X.cut i).a a b * X.payment i b)

/-- Plane of the ticket. -/
def plane : Plane s.hub (A.pull s.first) := Plane.span X.col X.mat


variable {x : Scroll A K}

def act (m : Mat B A K) : s.Ticket B where
  page j := (X.page j).act (m j)
  close := X.close
  cut i := (X.cut i).act (m i.1)
  capture j := (X.capture j).act _
  ft := X.ft
  payment := X.payment
  funded i := (X.funded i).act _

theorem plane_act (m : Mat B A K) :
    (X.act m).plane = Plane.act (m.pull s.first) X.plane := by
  rw [plane,plane,Plane.act_span]
  change Plane.span X.col (X.act m).mat = _
  congr 1
  ext i a b
  change (∑ z, _ * _) * X.payment i b = ∑ z, _ * (_ * _)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

theorem Prints.act {X : s.Ticket A} (h : X.Prints x) (m : Mat B A K) :
    (X.act m).Prints (x.act m) := by
  filter_upwards [h] with j hj
  change s.printFac j ((X.page j).act _).fac = _
  rw [Scroll.act_apply, ← hj, Leaf.fac_act, printFac,MonoidHom.comp_apply,
    Factor.scale_matmul, Factor.map_matmul]; rfl

def shift (c : ℝ) : s.Ticket A where
  page j := (X.page j).shift c
  close := X.close
  cut i := (X.cut i).shift c
  capture j := (X.capture j).shift _
  ft := X.ft
  payment i a := X.payment i a * s.hub.cash c i
  funded i := (X.funded i).shift (s.hub.pays_cash c i)


theorem plane_shift (c : ℝ) :
    (X.shift c).plane = Plane.shift c X.plane := by
  rw [plane,plane,Plane.shift_span]
  change Plane.span X.col (X.shift c).mat = _
  congr 1
  ext i a b
  exact (mul_assoc _ _ (s.hub.cash c i)).symm.trans (mul_comm ..)

theorem Prints.shift {X : s.Ticket A} (h : X.Prints x) (c : ℝ) :
    (X.shift c).Prints (x.shift (fun j => s.L j * c)) := by
  filter_upwards [h] with j hj
  change s.printFac j ((X.page j).shift _).fac = _
  rw [Scroll.shift_apply, Leaf.fac_shift,map_mul,hj]
  simp [printFac]

def tensor (Y : s.Ticket B) : s.Ticket (A*B) where
  page j := (X.page j).tensor (Y.page j)
  close ε he := ((X.close ε he).and (Y.close ε he)).mono fun _ hj => hj.1.prod hj.2
  cut i := (X.cut i).tensor (Y.cut i)
  capture j := (X.capture j).tensor (Y.capture j)
  ft := (X.shape * Y.shape).finite
  payment i a := X.payment i a.1 * Y.payment i a.2
  funded i := (X.funded i).tensor (Y.funded i)

theorem plane_tensor (Y : s.Ticket B) :
    (X.tensor Y).plane = X.plane.ten Y.plane := by
  rw [plane,plane,plane,Plane.ten_span]
  change Plane.span (X.col.prod Y.col) (X.tensor Y).mat = _
  congr 1
  ext i a b
  exact mul_mul_mul_comm ..


theorem Prints.tensor {X : s.Ticket A} {Y : s.Ticket B} {y : Scroll B K}
    (h : X.Prints x) (k : Y.Prints y) :
    (X.tensor Y).Prints (x.tensor y) := by
  filter_upwards [h,k] with j hj kj
  change s.printFac j ((X.page j).tensor _).fac = _
  rw [Scroll.tensor_apply, Leaf.fac_tensor,map_mul, ← hj, ← kj]
  simp [printFac,Factor.pull_map,Factor.pull_scale]


variable (Y : s.Ticket A)

private def sticker (p : Base) : s.Sample → WithBot ℝ :=
  X.deck.cost (Y.deck.atPos p) s.hub.p (X.mat.tr ◆ Y.mat)

private theorem sticker_eq (p : Base) (i) :
    wbIncl (X.sticker Y p i) =
      (((X.cut i).prod ((Y.cut i).map (· + p))).fac.price (s.hub.p i)) := by
  have xin := X.ft i
  have yin := Y.ft i
  have : Finite ((X.cut i).prod ((Y.cut i).map (· + p))).col :=
    inferInstanceAs (Finite ((X.cut i).col × (Y.cut i).col))
  rw [((X.funded i).prod ((Y.funded i).map (· + p))).price]
  have e : Y.deck.atPos p = Deck.full (fun i => ((Y.cut i).map (· + p)).L.fmt) := rfl
  rw [sticker,e,deck,Deck.cost,Deck.tensor,Deck.pad_full]
  congr 1
  refine congrArg (fun a => (s.hub.p i).on _ a) ?_
  funext z
  rw [Mat.mm_apply,Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..


variable {X Y} {y : Scroll A K}

private theorem sample_lim (h : X.Prints x) (k : Y.Prints y) (d) :
    Tendsto (fun i => wbIncl (X.sticker Y (pos (rev s.e) d) i + ↑(-tariff A.card d i.1)))
      s.hub.u (𝓝 (s.quote y x d)) := by
  apply s.nested (s.tendsto_quote ..)
  filter_upwards [h,k] with j hj kj
  rw [bill,test, ← hj, ← kj, s.offset_print,mul_comm (s.printFac j _),← map_mul,s.price_printFac]
  simp only [wbIncl_add,sticker_eq,wbIncl_coe]
  have hp := ((X.capture j).prod ((Y.capture j).map (· + pos (rev s.e) d))).price (s.base j)
  rw [sub_eq_add_neg,← EReal.coe_neg]
  exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))).tendsto.comp
    (hp.prodMk_nhds (tendsto_const_nhds (x:=((-tariff A.card d j : ℝ):EReal))))


private theorem log_fire {d : ℝ} (hd : 0 < d) (a) :
    (d:EReal) * ENNReal.log (fire d a) = wbIncl a := by
  induction a with
  | bot => rw [fire_bot, ENNReal.log_zero,EReal.coe_mul_bot_of_pos hd,wbIncl_bot]
  | coe a =>
    rw [fire_coe,ENNReal.log_ofReal,_root_.ite_eq_right (Real.exp_pos _).not_ge,
      Real.log_exp,← EReal.coe_mul,mul_div_cancel₀ _ hd.ne',wbIncl_coe]

/-- All quotes exactly reproduced by the tickets. -/
theorem Prints.quote (h : X.Prints x) (k : Y.Prints y) {d} (hd : 0 < d) :
    s.quote y x d = (d:EReal) * ENNReal.log
      (rate (rev s.e) (A.pull s.first).card d X.plane Y.plane) := by
  have ht := weight_lim s.hub.u d (fun i => tariff A.card d i.1)
    (X.sticker Y (pos (rev s.e) d))
  have hg := EReal.Tendsto.mul (tendsto_const_nhds (x:=(d:EReal)))
    ((ENNReal.continuous_log.tendsto _).comp ht) (by simp [hd.ne']) (by simp [hd.ne'])
    (by simp) (by simp)
  rw [plane,plane,rate_span hd]
  exact tendsto_nhds_unique (sample_lim h k d) (hg.congr (fun _ => log_fire hd _))

end Ticket
end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
