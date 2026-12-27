module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Column
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Model

/-! # Multiplication on polynomials -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Germ.Impl
open Vol Vol.Ban
variable {S : Probe} [S.Saturated] {n m : ℕ}

open TopologicalSpace ArcCat

variable {U : Opens ℂ} {A B : ArcCat U S} (P : Idx) (f : A ⟶ B)

structure Guard : Prop where
  local_disk : P.disk.set ⊆ U
  column : Column f

open Classical in
/-- The column, with a convenience extension by zero on charts
outside the open set. -/
def col : A.base ⟶ box B.base :=
  if h : Guard P f then h.column.col _ h.local_disk else 0

abbrev jetCol (n : ℕ) : JetObj n A.base ⟶ JetObj n B.base :=
  (Jensen.jet n).map (seq (col P f))

variable {P f} in
lemma Guard.expansion (g : Guard P f) :
    seq (col P f) = (expands _ g.local_disk).map f :=
  by rw [col,_root_.dite_eq_left g,g.column.seq_col]

/-- Action on polynomials (of length n). -/
def poly (n : ℕ) : JetObj n A.base ⟶ box B.base :=
  descPi fun i => col P f ≫ shift i _

@[reassoc] lemma ι_poly (i : Fin n) :
    Ban.ι _ i ≫ poly P f n = col P f ≫ shift i B.base :=
  ι_descPi _ _

lemma seq_poly (n : ℕ) :
    seq (poly P f n) = basePoly n A.base ≫ seq (col P f) := by
  apply Formal.ext
  intro k
  apply pi_ext'
  intro i
  rw [← Formal.const_comp_apply, ← Formal.const_comp_apply, ← seq_pre,
    ← Category.assoc, ι_basePoly, ι_poly, seq_shift]

@[reassoc] lemma poly_boxEval (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    poly P f n ≫ boxEval _ z =
    enter n A.base ≫ boxEval _ z ≫ col P f ≫ boxEval _ z := by
  apply pi_ext'
  intro i
  rw [ι_poly_assoc, ι_enter_assoc, shift_boxEval _ hz, unit_boxEval_assoc _ hz]
  simp

@[reassoc] lemma poly_cut (m n : ℕ) :
    poly P f m ≫ cut n B.base = enter m A.base ≫ cut n A.base ≫ jetCol P f n := by
  rw [pre_cut, seq_poly, jCut_comp, ← Category.assoc, pre_cut, seq_enter]

@[reassoc (attr := simp)] lemma poly_cut_self (n : ℕ) :
    poly P f n ≫ cut n B.base = jetCol P f n := by rw [poly_cut, enter_cut_assoc]

variable {P f} {Q : Idx}

lemma poly_zero (hp : ¬Guard P f) (n : ℕ) : poly P f n = 0 := by
  apply pi_ext'; intro i
  simp [ι_poly,col,hp]

lemma Into.subset (h : Into P Q) : Q.disk.set ⊆ P.disk.set := by
  rcases h with rfl | h
  · exact Set.Subset.rfl
  · exact Disk.le_iff_subset.mp h.le

lemma Guard.into (hp : Guard P f) (h : Into P Q) : Guard Q f :=
  ⟨h.subset.trans hp.local_disk,hp.column⟩

@[reassoc] lemma Guard.col_move (hp : Guard P f) (h : Into P Q) :
    col P f ≫ move P Q _ = col Q f := by
  rw [col,col,_root_.dite_eq_left hp,_root_.dite_eq_left (hp.into h)]
  exact hp.column.col_move h _ _

@[reassoc] lemma Guard.poly_move (hp : Guard P f) (h : Into P Q) (hle : n ≤ m) :
    poly P f n ≫ move P Q _ = jump P Q n m A.base ≫ poly Q f m := by
  refine boxEval_ext fun z hz => ?_
  rw [Category.assoc, Category.assoc, move_boxEval h _ hz,
    poly_boxEval _ _ _ (h.rel_lt hz), poly_boxEval _ _ _ hz,
    ← move_boxEval h A.base hz, ← move_boxEval h B.base hz,
    hp.col_move_assoc h, Category.assoc, enter_move_assoc h hle]

@[reassoc] lemma Guard.poly_move_cut (hp : Guard P f) (h : Into P Q) (n m : ℕ) :
    poly P f n ≫ move P Q _ ≫ cut m _ =
      jump P Q n m A.base ≫ jetCol Q f m := by
  rw [hp.poly_move_assoc h le_rfl, poly_cut]
  rw [← Category.assoc, ← enter_move h le_rfl, Category.assoc, enter_move_cut_assoc h]

@[reassoc] lemma Guard.jet_concentric (hp : Guard P f) (h : Con P Q) (n : ℕ) :
    jetCol P f n ≫ jump P Q n n B.base = jump P Q n n A.base ≫ jetCol Q f n := by
  rw [← hp.poly_move_cut h.into, h.move_cut, poly_cut_self_assoc]


/-!
## Changing the source ball
-/

variable {X Y : Ban ℂ S}

abbrev pre (a : X ⟶ A.base) (f : A ⟶ B) : of X ⟶ B := (const U).map a ≫ f

lemma pre_column (hf : Column f) (a : X ⟶ A.base) : Column (pre a f) := by
  refine column_iff.mpr ⟨?_,?_⟩
  · intro D h
    refine ⟨a ≫ hf.col D h,?_⟩
    rw [seq_pre,hf.seq_col,Functor.map_comp,expands_const]
  · intro D h z hz
    simpa [pre] using! ((hf.hasSum_eval D h hz.le).pre a)

lemma Guard.pre_of (hp : Guard P f) (a : X ⟶ A.base) : Guard P (pre a f) :=
  ⟨hp.local_disk,pre_column hp.column a⟩

lemma Guard.col_pre (hp : Guard P f) (a : X ⟶ A.base) :
    col P (pre a f) = a ≫ col P f := by
  apply seq_inj
  rw [(hp.pre_of a).expansion,seq_pre,hp.expansion,Functor.map_comp,expands_const]

lemma Guard.poly_pre (hp : Guard P f) (a : X ⟶ A.base) (n : ℕ) :
    poly P (pre a f) n = mapPi (fun _ => a) ≫ poly P f n := by
  apply pi_ext'; intro i
  rw [ι_mapPi_assoc,ι_poly,ι_poly,hp.col_pre,Category.assoc]

/-- Ready for ordinary multiplication. -/
structure Ready (f : A ⟶ B) : Prop where
  column : Column f
  bounded : ∀ P, Guard P f → ∃ t, ocost (col P f) t = 0

theorem smaller_source (hf : Column f) :
    ∃ X, ∃ e : X ≅ A.base, ocost e.hom 0 = 0 ∧ Ready (pre e.hom f) := by
  obtain ⟨m,hm⟩ := hf.covered.model
  refine ⟨_,m.e,hm,pre_column hf _,fun P hp => ?_⟩
  have hp' : Guard P f := ⟨hp.local_disk,hf⟩
  have hpM : Guard P m.arc := ⟨hp.local_disk,m.column⟩
  have eq : col P f = col P m.arc :=
    congrArg (col P) (hf.eq_arc m)
  rw [hp'.col_pre,eq,col,_root_.dite_eq_left hpM]
  exact m.bound_col _ hp.local_disk

open Real

lemma bigger (hc : P.disk.c = Q.disk.c) (hlt : Q.disk.r < P.disk.r) :
    Con P Q ∧ P.relR Q < 1 := by
  refine ⟨⟨hc,.inr ?_⟩,(div_lt_one P.pos).mpr hlt⟩
  simpa [Disk.Inside,hc]

def resize (P : Idx) (t : ℝ) (ht : 0 < t) : Idx :=
  ⟨⟨P.disk.c,t,ht.le⟩,ht,P.k,P.k_pos⟩

lemma enlarge_idx (hp : P.disk.set ⊆ U) :
    ∃ Q : Idx, Q.disk.set ⊆ U ∧ Con Q P ∧ Q.relR P < 1 := by
  obtain ⟨t,ht,i⟩ := enlarge_radius hp
  exact ⟨resize P t (P.pos.trans ht),i,bigger rfl ht⟩

lemma Ready.summable (g : Ready f) (hp : Guard P f) :
    ∃ w : ℕ → ℝ, Summable (exp ∘ w) ∧ ∀ k, ocost (seq (col P f) k) (w k) = 0 := by
  obtain ⟨Q,i,h,hlt⟩ := enlarge_idx hp.local_disk
  have hq : Guard Q f := ⟨i,g.column⟩
  obtain ⟨t,ht⟩ := g.bounded _ hq
  have h0 := Q.relR_pos P
  refine ⟨fun k => k*log (Q.relR P)+t, ?_, fun k => ?_⟩
  · simpa only [Function.comp_def,exp_add,exp_nat_mul,exp_log h0] using
      (summable_geometric_of_lt_one h0.le hlt).mul_right (exp t)
  · change ocost (col P f ≫ coeff _ k) _ = 0
    rw [← hq.col_move h.into,Category.assoc,h.move_coeff,Linear.comp_smul]
    refine le_bot_iff.mp ((ocost_smul _ _ (s := t) ?_).trans ?_)
    · simp [exp_add,exp_nat_mul,exp_log h0,norm_pow,abs_of_pos h0]
    simpa [ht] using ocost_comp (col Q f) (coeff _ k) t 0

/-!
## Bounded multiplication
-/

private def cauchy (P : Idx) (f : A ⟶ B) : Series (box A.base) B.base :=
  seq (𝟙 (box A.base)) ≫ seq (col P f)

private lemma cauchy_unit (P : Idx) (f : A ⟶ B) (m k : ℕ) :
    unit A.base m ≫ cauchy P f k =
    (col P f ≫ shift m _) ≫ coeff _ k := by
  rw [← Formal.const_comp_apply,cauchy,← Category.assoc,← seq_pre,Category.comp_id,
    seq_unit,← seq_shift]
  rfl

private lemma cauchy_bound (g : Ready f) (hp : Guard P f) :
    ∃ t : ℝ, ∀ k, ocost (cauchy P f k) t = 0 := by
  obtain ⟨w,s,h⟩ := g.summable hp
  refine ⟨log (∑' k, exp (w k)),fun k => ?_⟩
  rw [cauchy,Formal.comp_apply,← nonpos_iff_eq_zero]
  refine (ocost_sum _ _ (fun i => w i.2) ?_).trans ?_
  · rw [← Finset.Nat.sum_antidiagonal_swap,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact (s.sum_le_tsum _ (fun i _ => (exp_pos _).le)).trans (le_exp_log _)
  · refine le_of_eq (Finset.sum_eq_zero ?_)
    intro i _
    change ocost ((𝟙 _ ≫ coeff _ _) ≫ _) _ = 0
    simpa [h] using ocost_comp (coeff _ i.1) (seq (col P f) i.2) 0 (w i.2)

structure Mult (P : Idx) (f : A ⟶ B) where
  map : box A.base ⟶ box B.base
  unit_map (m : ℕ) : unit A.base m ≫ map = col P f ≫ shift m B.base
  bounded : ∃ t : ℝ, ocost map t = 0

lemma Ready.exists_mult (g : Ready f) (hp : Guard P f) : Nonempty (Mult P f) := by
  obtain ⟨t,h⟩ := cauchy_bound g hp
  let v := bliftPi _ (canLiftPi_of_ocost_zero h)
  have eq (m : ℕ) : unit A.base m ≫ v = (col P f ≫ shift m _) ≫ (boxSpace B.base).ι :=
    bpi_ext (by intro; rw [Category.assoc,bliftPi_bπ,cauchy_unit]; simp [coeff])
  have vr : range v ≤ boxSpace B.base := unit_range_le fun m => by
    rw [eq,range_comp]
    exact (boxSpace B.base).push_ι_le _
  refine ⟨(boxSpace B.base).lift v vr,fun m => ?_,t,?_⟩
  · rw [← cancel_mono (boxSpace B.base).ι,Category.assoc,Space.lift_ι,eq]
  simp [v,h]

def Ready.mult (g : Ready f) (hp : Guard P f) : Mult P f :=
  (g.exists_mult hp).some

namespace Mult

variable (u : Mult P f)
attribute [reassoc] unit_map

@[reassoc] lemma enter_map (n : ℕ) : enter n A.base ≫ u.map = poly P f n := by
  apply pi_ext'
  intro i
  rw [ι_enter_assoc,unit_map,ι_poly]

lemma enter_ext {a b : box X ⟶ Y} (h : ∀ n, enter n X ≫ a = enter n X ≫ b) : a = b := by
  refine unit_ext fun m => ?_
  simpa using (Ban.ι _ (Fin.last m) ≫= h (m+1))

@[reassoc] lemma map_cut (n : ℕ) :
    u.map ≫ cut n _ = cut n _ ≫ jetCol P f n :=
  enter_ext (by intro m; rw [enter_map_assoc,poly_cut])

@[reassoc] lemma shift_map (n : ℕ) :
    shift n _ ≫ u.map = u.map ≫ shift n _ :=
  unit_ext (by intro m; rw [unit_shift_assoc,unit_map,unit_map_assoc,shift_shift])

@[reassoc] lemma map_move (v : Mult Q f) (hp : Guard P f) (h : Into P Q) :
    u.map ≫ move P Q _ = move P Q _ ≫ v.map :=
  enter_ext (by intro n; rw [enter_map_assoc,hp.poly_move h le_rfl,
    enter_move_assoc h le_rfl, enter_map])

end Mult

end BSD.P3.Germ.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
