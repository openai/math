module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ThinSeq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankGeom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Series


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P4.Graph

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {P : Probe.{0}} [P.Saturated]

local notation "n" => (fun i : ℤ => (i : ℝ))
local notation "T" => TameSys.integral (Lat.tameSys P)

structure Rudder where
  X : ℤ → DSeq (Lat P)
  f : ∀ i, Mat (X i) (X i)
  l : Label
  delay : 1 ≤ l.a
  rw : RWt T .H n (fun _ => l) f
  warm : ∀ i x, 0 ≤ (X i).d x

namespace Rudder

variable (r : Rudder (P := P))

/-! ## Doubling section -/

/-- Negative of the doubling part. -/
def tilt (i) : Mat (r.X i) (r.X i) :=
  ⟨fun y x => if 2 * (r.X i).d x < (r.X i).d y then -r.f i y x else 0⟩

lemma tilt_cost : RWt T .H n (fun _ => r.l) r.tilt := by
  apply r.rw.neg.mask
  intro i y x
  change (if _ then _ else _) = _ ∨ _
  split
  · exact .inl rfl
  · rename_i h
    exact .inr (_root_.ite_eq_right h)

lemma tilt_jump {i y x} (h : r.tilt i y x ≠ 0) :
    2 * (r.X i).d x < (r.X i).d y :=
  not_not.mp fun h' => h (_root_.ite_eq_right h')

lemma raises (i) :
    (r.tilt i).Raises (fun x => (Real.log 2)⁻¹ * ell ((r.X i).d x)) where
  nondec := by
    intro y x h
    have := r.tilt_jump h
    have := r.warm i x
    omega
  step := by
    intro y x h
    have h₄ : _ + 1 ≤ (r.X i).d y := r.tilt_jump h
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← mul_le_mul_iff_right₀ hlog, mul_add, mul_inv_cancel_left₀ hlog.ne',
      mul_one, mul_inv_cancel_left₀ hlog.ne', ← Real.exp_le_exp, Real.exp_add,
      Real.exp_log (by norm_num), exp_ell, exp_ell,
      abs_of_nonneg (by exact_mod_cast r.warm i x), abs_of_nonneg (by exact_mod_cast r.warm i y)]
    exact_mod_cast (show (_ : ℤ) ≤ _ from by omega)

lemma level_back : RWt T .H n (fun _ => Label.basic) (fun i => (r.tilt i).geom) :=
  r.tilt_cost.geom r.raises ((LowRise.scaled_ell ..).mono (Entry.poly_rparam_param ..))


/-! ## Decay on the remaining entries -/

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.charged_iff_stretched_rank
    {C : Type*} [Category* C] [Preadditive C] [RankCat C] {I : Type}
    {u w : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i} :
    Charged u w f ↔ Stretched u (fun i => -w i) (fun i => .ofReal (RankCat.rk (f i))) := by
  simp only [charged_iff_stretched, ← ofReal_norm, RankCat.norm_eq_rk]


abbrev I := Σ i, (r.X i).ι
abbrev key (p : r.I) : ℝ := p.1
abbrev depth (p : r.I) : ℝ := (r.X p.1).d p.2
abbrev fee (p : r.I) := |r.key p| + ell (r.depth p)

abbrev span (p : r.I) := 2 * ((r.X p.1).d p.2).natAbs

abbrev Target (p : r.I) := (r.X p.1).Ball (r.span p)

lemma target_iff (p : r.I) (y : (r.X p.1).ι) :
    ((r.X p.1).d y).natAbs ≤ r.span p ↔
    (r.X p.1).d y ≤ 2 * (r.X p.1).d p.2 := by
  have := r.warm _ y
  have := r.warm _ p.2
  unfold span
  omega

abbrev Wing := Σ p, r.Target p
abbrev entry (a : r.Wing) : MEntry r.X r.X := ⟨a.1.1, a.1.2, a.2⟩

lemma key_poly : Poly r.fee r.key :=
  (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)

lemma depth_mod : Moderate r.fee r.depth :=
  (Poly.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (abs_nonneg _)

lemma span_mod : Moderate r.fee (fun p => r.span p) := by
  simp only [span, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs]
  exact (Moderate.const _ _).mul r.depth_mod.abs

lemma count_mod : Moderate r.fee (fun p => Nat.card (r.Target p)) :=
  (r.rw.source.format.reindex Sigma.fst r.key_poly).moderate _ r.span_mod


abbrev toY (a : r.Wing) : r.I := ⟨a.1.1, a.2⟩
abbrev fee' (a : r.Wing) := r.fee a.1

lemma y_mod : Moderate r.fee' (fun a => r.depth (r.toY a)) :=
  (r.span_mod.comp Sigma.fst).of_le' fun a => by
    change |((r.X _).d _ : ℝ)| ≤ _
    rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
    exact a.2.property

lemma fee_poly : Poly r.fee' (fun a => r.fee (r.toY a)) :=
  (r.key_poly.comp Sigma.fst).abs.add r.y_mod.ell

lemma param_poly : Poly r.fee' (fun a => (r.entry a).param n) :=
  (Poly.refl _).add r.y_mod.ell

lemma cheap (a : r.Wing) : r.depth a.1 ≤
    (9 * r.l.K) * (-r.l.phi (r.entry a).dx (r.entry a).dy) := by
  have hy : 0 ≤ r.depth (r.toY a) := by unfold depth; exact_mod_cast r.warm _ _
  have hy' : r.depth (r.toY a) ≤ 2 * r.depth a.1 := by
    unfold depth
    exact_mod_cast (r.target_iff _ _).mp a.2.property
  have hs : Real.exp (-r.l.a) ≤ 4/9 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ (Real.exp_le_exp.mpr r.delay)
    rw [show (1:ℝ) = 2⁻¹ + 2⁻¹ by norm_num, Real.exp_add]
    have := Real.add_one_le_exp (2⁻¹)
    nlinarith
  change _ ≤ _ * (-r.l.phi (r.depth a.1) (r.depth (r.toY a)))
  rw [Label.phi, Label.s_of_nonneg _ hy, neg_neg, mul_assoc, mul_div_cancel₀ _ r.l.pos.ne']
  have h := mul_le_mul_of_nonneg_right hs hy
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

abbrev piece (a : r.Wing) := r.f a.1.1 a.2 a.1.2

lemma piece_decay : Stretched (fun a => r.key a.1) (fun a => r.depth a.1)
    (fun a => .ofReal (r.piece a).rank) := by
  have h := ((charged_iff_stretched_rank.mp r.rw.charge).reindex r.entry).mono r.param_poly
  refine Stretched.unpad (h.lower_poly (Growth.const (9*r.l.K) * Growth.id) ?_)
  intro a
  have hd : 0 ≤ 9*r.l.K := mul_nonneg (by norm_num) r.l.pos.le
  rw [Growth.mul_apply, Growth.const_apply, abs_of_nonneg hd, Growth.id_apply]
  exact (r.cheap a).trans (mul_le_mul_of_nonneg_left
    ((le_max_right ..).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_max_right ..))) hd)


abbrev A (p : r.I) := (r.X p.1).obj p.2

lemma ctrl : Lat.Controlled r.fee r.A := r.rw.source.obj.1

lemma piece_int (a : r.Wing) : (r.piece a).Integral :=
  r.rw.entries.2 (r.entry a)

lemma piece_tame : Lat.Tame r.fee' r.piece := by
  refine ((r.rw.entries.reindex r.entry).mono ?_).1
  exact r.param_poly.add ((Poly.const _ (0:ℝ)).congr fun a => (max_eq_right
    (neg_nonpos.mpr (by exact_mod_cast r.warm _ _))).symm)

/-! ## Factor through images -/

abbrev B (p : r.I) (y : r.Target p) := r.A (r.toY ⟨p,y⟩)

def head (p : r.I) : r.A p ⟶ Lat.pi (r.B p) :=
  Lat.liftPi (fun y => r.piece ⟨p,y⟩)

lemma head_int (p : r.I) : (r.head p).Integral :=
  (Lat.integral_liftPi _).mpr fun y => r.piece_int ⟨p,y⟩

lemma comb_ctrl : Lat.Controlled r.fee (fun p => Lat.pi (r.B p)) := by
  let : ∀ p, Fintype (r.Target p) := fun _ => Fintype.ofFinite _
  exact Lat.Controlled.pi (by simpa [Nat.card_eq_fintype_card] using r.count_mod)
    ((r.ctrl.reindex r.toY).mono r.fee_poly)

lemma head_tame : Lat.Tame r.fee r.head := by
  let : ∀ p, Fintype (r.Target p) := fun _ => Fintype.ofFinite _
  apply (Lat.tame_liftPi_iff _).mpr
  · exact r.piece_tame
  · simpa [Nat.card_eq_fintype_card] using r.count_mod

abbrev spoke (p : r.I) := (r.head p).image

/-- Auxiliary lattice per input component. -/
abbrev aux (p : r.I) := (r.spoke p).lat

lemma aux_decay : Stretched r.key r.depth (fun p => .ofReal (r.aux p).dim) := by
  refine (r.piece_decay.sum_fiber r.count_mod).of_le fun p => ?_
  let := Fintype.ofFinite (r.Target p)
  rw [aux, Lat.Image.dim_lat, head, Lat.liftPi_eq_sum, tsum_fintype,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Lat.Hom.rank_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((Lat.rank_sum ..).trans
    (Finset.sum_le_sum fun _ _ => Lat.rank_comp_le_left ..))

lemma aux_ctrl : Lat.Controlled r.fee r.aux :=
  r.ctrl.image r.comb_ctrl r.head_tame r.spoke


abbrev win (p : r.I) := (r.spoke p).proj

lemma win_int (p : r.I) : (r.win p).Integral :=
  (r.spoke p).integral_proj.mpr (r.head_int p)

lemma win_tame : Lat.Tame r.fee r.win := .image_proj _ r.head_tame

def run (p : r.I) (y : (r.X p.1).ι) : r.aux p ⟶ (r.X p.1).obj y :=
  if h : ((r.X _).d y).natAbs ≤ r.span p then
    (r.spoke p).incl ≫ Lat.π (r.B p) ⟨y,h⟩
  else 0

lemma run_int (p : r.I) (y : (r.X p.1).ι) : (r.run p y).Integral := by
  rw [run]
  split
  · exact (r.spoke p).integral_incl.comp (Lat.integral_π ..)
  · exact Lat.integral_zero ..

lemma run_tame {J : Type} (u : J → ℝ) (p : J → r.I) (y : ∀ j, (r.X (p j).1).ι) :
    Lat.Tame u (fun j => r.run (p j) (y j)) := by
  let L := fun j => ((r.X _).d (y j)).natAbs ≤ r.span (p j)
  refine Lat.Tame.cases L ?_ ?_
  · exact ((Lat.Tame.image_incl (fun j : Subtype L => r.spoke (p j))).comp
      (Lat.tame_π (X := fun j : Subtype L => r.B (p j)) (fun j => ⟨y j,j.property⟩))).congr
      (fun j => by rw [run, _root_.dite_eq_left])
  · exact Lat.Tame.zero.congr (fun j => by rw [run, _root_.dite_eq_right]; exact j.property)


lemma win_run (p : r.I) (y : (r.X p.1).ι) :
    r.win p ≫ r.run p y = r.f p.1 y p.2 + r.tilt p.1 y p.2 := by
  change _ = _ + if _ then _ else _
  rw [run]
  split
  · rename_i h
    rw [win, (r.spoke p).fac_assoc, _root_.ite_eq_right (not_lt_of_ge ((r.target_iff ..).mp h)), add_zero]
    exact Lat.liftPi_π ..
  · rename_i h
    rw [target_iff, not_le] at h
    rw [comp_zero, _root_.ite_eq_left h, add_neg_cancel]

/-! ## Boxing -/

def grade : Grading n (fun i => (r.X i).ι) :=
  ⟨fun i x => ((r.X i).d x).natAbs, fun i => (r.X i).finite, r.rw.source.format⟩

lemma grade_eq (p : r.I) : (r.grade.deg p.1 p.2 : ℝ) = r.depth p := by
  simp [grade, depth, abs_of_nonneg (r.warm _ _)]


lemma aux_decays : r.grade.Decays (fun p => .ofReal (r.aux p).dim) :=
  r.aux_decay.lower fun p => (r.grade_eq p).le

abbrev wheel (i) (x : (r.X i).ι) := r.aux ⟨i,x⟩

lemma good : Lat.GoodBox r.grade r.wheel := by
  refine ⟨r.aux_ctrl.mono ?_,r.aux_decays⟩
  exact r.grade.cost_base.abs.add (r.grade.cost_deg.congr r.grade_eq).moderate.ell

/-- The auxiliary lattice. -/
abbrev Z := r.good.box

lemma z_ctrl : Lat.Controlled n r.Z := r.good.controlled_box

lemma dim_z (i) :
    ENNReal.ofReal (r.Z i).dim = ∑' x, ENNReal.ofReal (r.wheel i x).dim :=
  (congrArg ENNReal.ofReal (Lat.dim_box _ _)).trans (ENNReal.ofReal_tsum_of_nonneg
    (fun x => by rw [← Lat.rank_id]; exact Lat.Hom.rank_nonneg _) (r.good.single i).sum_dim)

lemma thin (h : ThinLanes (fun X => .ofReal X.dim) r.X) :
    LaneDecay (fun i => .ofReal (r.Z i).dim) :=
  (h.stretched_total r.rw.source.format r.aux_decays (fun p =>
    ENNReal.ofReal_le_ofReal ((r.spoke p).dim_lat.le.trans (r.head p).rank_le_source))).of_le
    (fun i => (r.dim_z i).le)

/-- Empty over empty. -/
lemma vacant (i) (h : Mat.id (r.X i) = 0) : IsZero (r.Z i) := by
  rw [IsZero.iff_id_eq_zero]
  apply Lat.boxι_ext
  intro x
  have h' : IsZero (r.A ⟨i,x⟩) := by
    rw [IsZero.iff_id_eq_zero]
    simpa [A] using congrArg (fun m => Mat.ent m x x) h
  apply (cancel_epi (r.spoke ⟨i,x⟩).proj).mp
  exact h'.eq_of_src _ _


/-! ## Matrix factorization -/

def u (i) : Mat (r.X i) (DSeq.core (r.Z i)) :=
  ⟨fun _ x => r.win ⟨i,x⟩ ≫ r.good.ι i x⟩

lemma u_int (i x) : (r.u i () x).Integral :=
  (r.win_int _).comp (Lat.integral_boxι ..)

/-- Choose the outgoing arrows. -/
lemma v_exists : ∃ g : ∀ p, r.Z p.1 ⟶ r.A p, Lat.Tame r.key g ∧
    ∀ p x, r.good.ι p.1 x ≫ g p = r.run ⟨p.1,x⟩ p.2 :=
  (r.good.reindex Sigma.fst).exists_desc _ (r.run_tame ..)


def v (i) : Mat (DSeq.core (r.Z i)) (r.X i) :=
  ⟨fun y _ => r.v_exists.choose ⟨i,y⟩⟩

lemma iota_v (i x y) : r.good.ι i x ≫ r.v i y () = r.run ⟨i,x⟩ y :=
  r.v_exists.choose_spec.2 ⟨i,y⟩ x

lemma v_int (i y) : (r.v i y ()).Integral :=
  (Lat.integral_box_iff' _).mpr fun x =>
    (r.iota_v i x y).symm ▸ r.run_int ⟨i,x⟩ y

lemma factor (i) : (r.u i).comp (r.v i) = r.f i + r.tilt i := by
  apply Mat.ext
  intro y x
  rw [Mat.comp_apply, tsum_eq_single () (fun _ ne => False.elim (ne rfl))]
  change (r.win ⟨i,x⟩ ≫ _) ≫ _ = _
  rw [Category.assoc, r.iota_v, r.win_run]
  rfl

lemma ease : RTame T n (fun i => DSeq.core (r.Z i)) :=
  RTame.core ⟨r.z_ctrl, fun _ => Lat.intObj _⟩


lemma u_rw : RWt T .H n (fun _ => Label.single 1 1 one_pos) r.u := by
  let q : MEntry r.X (fun i => DSeq.core (r.Z i)) → r.I := fun e => ⟨e.i,e.x⟩
  refine ⟨r.rw.source,r.ease,⟨?_,fun _ => r.u_int ..⟩,?_⟩
  · have hb : Lat.Tame r.fee (fun p => r.good.ι p.1 p.2) :=
      Lat.tame_boxι (fun p : r.I => r.wheel p.1) (fun p => r.good.single p.1) Sigma.snd
    exact ((r.win_tame.comp hb).reindex q).mono
      (((Entry.poly n).abs.add (Entry.moderate_x n).ell).mono (Entry.poly_rparam_param ..))
  · refine charged_iff_stretched_rank.mpr
      ((((r.aux_decay.reindex q).mono (Entry.poly n)).of_le ?_).lower ?_)
    · intro e
      exact ENNReal.ofReal_le_ofReal
        ((Lat.rank_comp_le_left ..).trans (Lat.Hom.rank_le_target _))
    · intro e
      have hh : 0 ≤ (e.dx : ℝ) := by exact_mod_cast r.warm _ _
      change -(Label.single _ _ _).phi e.dx (0:ℤ) ≤ e.dx
      simp [hh]

lemma v_rw : RWt T .H n (fun _ => Label.single 1 1 one_pos) r.v := by
  refine ⟨r.ease,r.rw.source,⟨?_,fun _ => r.v_int ..⟩,?_⟩
  · let q : MEntry (fun i => DSeq.core (r.Z i)) r.X → r.I := fun e => ⟨e.i,e.y⟩
    exact (r.v_exists.choose_spec.1.reindex q).mono
      ((Entry.poly n).mono (Entry.poly_rparam_param ..))
  · apply Charged.of_literal (Poly.const _ 0)
    intro e _
    have hh : 0 ≤ (e.dy : ℝ) := by exact_mod_cast r.warm _ _
    rw [Label.phi_eq_zero, neg_zero]
    rw [Label.s_of_nonneg _ hh, show e.dx = 0 from rfl, Int.cast_zero]
    positivity

end Rudder

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
