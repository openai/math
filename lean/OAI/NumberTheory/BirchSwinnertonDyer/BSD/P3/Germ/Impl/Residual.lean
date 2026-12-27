module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Parallel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Nuclear

/-!
# Ordinary quotient and residual operator

We model the germ cokernel by ordinary Banach quotients on each
disk. Here we set up the quotient and its shifts and restriction
maps. At a regular center, we construct the inverse shift via
the residual operator on the box: subtract a polynomial multiple
to clear the low-degree terms, then divide by a power of the variable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Germ.Impl
open Vol Vol.Ban TopologicalSpace ArcCat

/-! ## Formal inversion -/

section
variable {C : Type*} [Category C] [Preadditive C] {X Y : C}

private def ginv (f : Series X Y) (a : Y ⟶ X) : ℕ → (Y ⟶ X)
  | 0 => a
  | n+1 => -(∑ i : Fin (n+1), ginv f a i ≫ f (n+1-i)) ≫ a
termination_by n => n

private lemma ginv_spec (f : Series X Y) (a : Y ⟶ X) (h : a ≫ f 0 = 𝟙 _) :
    (ginv f a : Series Y X) ≫ f = 𝟙 _ := by
  apply Formal.ext
  intro k
  rw [Formal.comp_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases k with
  | zero => simp [ginv,h]; rfl
  | succ k =>
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, ginv]
    simp [h]
    rfl

lemma invert (f : Series X Y) (h : IsIso (f 0)) : IsIso f := by
  let g : Series Y X := ginv f (inv (f 0))
  have hg : g ≫ f = 𝟙 _ := ginv_spec _ _ (IsIso.inv_hom_id _)
  let b : Series X Y := ginv g (f 0)
  have hb : b ≫ g = 𝟙 _ := ginv_spec _ _ (by simp [g, ginv])
  have e : b = f := by rw [← Category.id_comp f, ← hb, Category.assoc, hg, Category.comp_id]
  exact ⟨g, e ▸ hb, hg⟩
end

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S} {U : Opens ℂ} {A B : ArcCat U S}
  (P : Idx) (f : A ⟶ B)

/-! ## Closed image and quotient -/

/-- Closure of images on all polynomials. -/
def K : (box B.base).Space := ⨆ n, range (poly P f n)

abbrev M : Ban ℂ S := (K P f).quot

lemma poly_le (n : ℕ) : range (poly P f n) ≤ K P f :=
  le_iSup (fun n => range (poly P f n)) _

@[reassoc (attr := simp)] lemma poly_π (n : ℕ) :
    poly P f n ≫ (K P f).π = 0 :=
  (Space.comp_π_eq_zero_iff ..).mpr (poly_le ..)

/-- To check on the closure it suffices to check on each monomial. -/
lemma K_push (g : box B.base ⟶ X) (D : X.Space)
    (h : ∀ m, col P f ≫ shift m B.base ≫ g ≫ D.π = 0) :
    (K P f).push g ≤ D := by
  rw [K, Space.push_iSup]
  refine iSup_le fun n => ?_
  rw [← range_comp, ← Space.comp_π_eq_zero_iff]
  apply pi_ext'
  intro i
  rw [Category.assoc, ι_poly_assoc, h, Limits.comp_zero]

@[reassoc] lemma col_shift_π (m : ℕ) :
    col P f ≫ shift m B.base ≫ (K P f).π = 0 := by
  simpa only [ι_poly_assoc, Fin.val_last, Limits.comp_zero] using
    (Ban.ι _ (Fin.last m) ≫= poly_π P f (m+1))

lemma K_shift (n : ℕ) : (K P f).push (shift n B.base) ≤ K P f :=
  K_push _ _ _ _ fun m => by rw [shift_shift_assoc, col_shift_π]

def forward (n : ℕ) : M P f ⟶ M P f :=
  Space.quotMap _ (K_shift P f n)

@[reassoc] lemma π_forward (n : ℕ) :
    (K P f).π ≫ forward P f n = shift n B.base ≫ (K P f).π :=
  Space.π_quotMap ..

lemma ocost_forward (n : ℕ) : ocost (forward P f n) 0 = 0 :=
  Space.ocost_quotMap_eq_zero _ _ (ocost_shift ..)

def polyK (n : ℕ) : JetObj n A.base ⟶ (K P f).obj :=
  (K P f).lift _ (poly_le P f n)

@[reassoc (attr := simp)] lemma polyK_ι (n : ℕ) :
    polyK P f n ≫ (K P f).ι = poly P f n :=
  Space.lift_ι ..

variable {P} {Q R : Idx}

lemma K_move (h : Into P Q) :
    (K P f).push (move P Q B.base) ≤ K Q f := by
  rw [K, Space.push_iSup]
  refine iSup_le fun n => ?_
  rw [← range_comp]
  by_cases hp : Guard P f
  · rw [hp.poly_move h le_rfl, range_comp]
    exact (Space.push_le_range ..).trans (poly_le ..)
  · rw [poly_zero hp,Limits.zero_comp,← Space.comp_π_eq_zero_iff,Limits.zero_comp]

def kmove (h : Into P Q) : (K P f).obj ⟶ (K Q f).obj :=
  Space.restrict _ (K_move f h)

def mmove (h : Into P Q) : M P f ⟶ M Q f :=
  Space.quotMap _ (K_move f h)

@[reassoc] lemma kmove_ι (h : Into P Q) :
    kmove f h ≫ (K Q f).ι = (K P f).ι ≫ move P Q B.base :=
  Space.restrict_ι ..

@[reassoc] lemma π_mmove (h : Into P Q) :
    (K P f).π ≫ mmove f h = move P Q B.base ≫ (K Q f).π :=
  Space.π_quotMap ..

@[simp] lemma kmove_self (h : Into P P) : kmove f h = 𝟙 _ := by
  rw [← cancel_mono (K P f).ι, kmove_ι]
  simp

@[simp] lemma mmove_self (h : Into P P) : mmove f h = 𝟙 _ := by
  rw [← cancel_epi (K P f).π, π_mmove]
  simp

@[reassoc] lemma kmove_trans (h : Into P Q) (k : Into Q R) :
    kmove f h ≫ kmove f k = kmove f (h.trans k) := by
  rw [← cancel_mono (K R f).ι]
  simp [kmove_ι, kmove_ι_assoc, move_trans h k]

@[reassoc] lemma mmove_trans (h : Into P Q) (k : Into Q R) :
    mmove f h ≫ mmove f k = mmove f (h.trans k) := by
  rw [← cancel_epi (K P f).π]
  simp [π_mmove, π_mmove_assoc, move_trans_assoc h k]

lemma dense_mmove (h : Into P Q) : range (mmove f h) = ⊤ := by
  have e : range ((K P f).π ≫ mmove f h) = ⊤ := by
    rw [π_mmove, range_comp, dense_move h, Space.push_top, range_eq_top_of_epi]
  rwa [range_comp, range_eq_top_of_epi, Space.push_top] at e

@[reassoc] lemma polyK_kmove (hp : Guard P f) (h : Into P Q) {n m : ℕ} (hle : n ≤ m) :
    polyK P f n ≫ kmove f h = jump P Q n m A.base ≫ polyK Q f m := by
  rw [← cancel_mono (K Q f).ι]
  simp [kmove_ι, hp.poly_move h hle]

/-! ## Regular chart -/

/-- A chart is regular (for a column) if it lies in U
and evaluation at its center is invertible. -/
structure Reg (f : A ⟶ B) (P : Idx) : Prop where
  guard : Guard P f
  val_iso : IsIso (value f P.disk.c)

namespace Reg
variable {f} (r : Reg f P)

lemma transfer (r : Reg f P) (hc : P.disk.c = Q.disk.c)
    (hq : Q.disk.set ⊆ U) : Reg f Q :=
  ⟨⟨hq,r.guard.column⟩, by rw [← hc]; exact r.val_iso⟩

lemma iso (r : Reg f P) (n : ℕ) : IsIso (jetCol P f n) := by
  have : IsIso (seq (col P f)) := invert _ (by
    rw [r.guard.expansion, expands_head, ← value_mem]
    exact r.val_iso)
  unfold jetCol
  infer_instance

def jinv (r : Reg f P) (n : ℕ) : JetObj n B.base ⟶ JetObj n A.base :=
  have := r.iso n
  inv (jetCol P f n)

@[reassoc (attr := simp)] lemma jinv_jetCol (n : ℕ) :
    r.jinv n ≫ jetCol P f n = 𝟙 _ :=
  have := r.iso n
  IsIso.inv_hom_id _

@[reassoc (attr := simp)] lemma jetCol_jinv (n : ℕ) :
    jetCol P f n ≫ r.jinv n = 𝟙 _ :=
  have := r.iso n
  IsIso.hom_inv_id _

/-- Lift the n-jet uniquely. -/
def p (r : Reg f P) (n : ℕ) : box B.base ⟶ JetObj n A.base :=
  cut n B.base ≫ r.jinv n

@[reassoc (attr := simp)] lemma p_jetCol (n : ℕ) :
    r.p n ≫ jetCol P f n = cut n B.base := by simp [p]

@[reassoc] lemma poly_p (m n : ℕ) :
    poly P f m ≫ r.p n = enter m A.base ≫ cut n A.base := by
  rw [p, poly_cut_assoc, jetCol_jinv, Category.comp_id]

@[reassoc (attr := simp)] lemma poly_p_self (n : ℕ) :
    poly P f n ≫ r.p n = 𝟙 _ := by rw [poly_p, enter_cut]

@[reassoc] lemma move_p (s : Reg f Q) (h : Con P Q) (n : ℕ) :
    move P Q B.base ≫ s.p n = r.p n ≫ jump P Q n n A.base := by
  have := s.iso n
  rw [← cancel_mono (jetCol Q f n), Category.assoc, p_jetCol, h.move_cut,
    Category.assoc, ← r.guard.jet_concentric h, p_jetCol_assoc]

@[reassoc (attr := simp)] lemma shift_p (n : ℕ) :
    shift n B.base ≫ r.p n = 0 := by rw [p, shift_cut_assoc le_rfl, Limits.zero_comp]

/-- The residual: after matching n coefficients, shift down. -/
def err (r : Reg f P) (n : ℕ) : box B.base ⟶ box B.base :=
  (𝟙 _ - r.p n ≫ poly P f n) ≫ drop n B.base

@[reassoc] lemma err_shift (n : ℕ) :
    r.err n ≫ shift n B.base = 𝟙 _ - r.p n ≫ poly P f n := by
  have e : (𝟙 _ - r.p n ≫ poly P f n) ≫ cut n B.base = 0 := by simp
  have := (𝟙 _ - r.p n ≫ poly P f n) ≫= cut_enter_add n B.base
  rwa [Preadditive.comp_add, ← Category.assoc, e, Limits.zero_comp, zero_add,
    Category.comp_id, ← Category.assoc] at this

@[reassoc (attr := simp)] lemma shift_err (n : ℕ) :
    shift n B.base ≫ r.err n = 𝟙 _ := by simp [err]

@[reassoc (attr := simp)] lemma poly_err (n : ℕ) :
    poly P f n ≫ r.err n = 0 := by simp [err]

@[reassoc] lemma move_err (s : Reg f Q) (h : Con P Q) (n : ℕ) :
    move P Q B.base ≫ s.err n = (P.relR Q)^n • (r.err n ≫ move P Q B.base) := by
  rw [err, err, Category.assoc, ← Linear.comp_smul, ← h.move_drop]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    r.move_p_assoc s h, r.guard.poly_move_assoc h.into (le_refl n)]

lemma err_push (n : ℕ) : (K P f).push (r.err n) ≤ K P f := by
  refine K_push _ _ _ _ fun m => ?_
  rcases lt_or_ge m n with h | h
  · exact (ι_poly_assoc P f ⟨m,h⟩ _).symm.trans (by simp)
  · rw [← Nat.sub_add_cancel h, ← shift_shift, Category.assoc, shift_err_assoc, col_shift_π]

/-- Backward shift on quotient. -/
def back (r : Reg f P) (n : ℕ) : M P f ⟶ M P f :=
  Space.quotMap _ (r.err_push n)

@[reassoc] lemma π_back (n : ℕ) :
    (K P f).π ≫ r.back n = r.err n ≫ (K P f).π :=
  Space.π_quotMap ..

@[reassoc] lemma back_forward (n : ℕ) :
    r.back n ≫ forward P f n = 𝟙 _ := by
  rw [← cancel_epi (K P f).π]
  simp [π_back_assoc, π_forward, err_shift_assoc]

@[reassoc] lemma forward_back (n : ℕ) :
    forward P f n ≫ r.back n = 𝟙 _ := by
  rw [← cancel_epi (K P f).π]
  simp [π_forward_assoc, π_back]

end Reg

lemma Mult.range_map {f : A ⟶ B} (u : Mult P f) : range u.map = K P f := by
  apply le_antisymm
  · rw [← Space.comp_π_eq_zero_iff]
    refine enter_ext ?_
    simp [u.enter_map_assoc]
  · refine iSup_le fun n => ?_
    rw [← u.enter_map,range_comp]
    exact Space.push_le_range ..

end BSD.P3.Germ.Impl

/-! ## Asymptotic estimates for jets -/

namespace BSD.P3.Germ.Impl
open Vol Vol.Ban TopologicalSpace ArcCat Filter Precision Real Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S} {U : Opens ℂ} {A B : ArcCat U S}
  {f : A ⟶ B} {P Q : Idx}

lemma good_contract {U V : ℕ → Ban ℂ S} {g : ∀ n, U n ⟶ V n}
    (h : ∀ n, ocost (g n) 0 = 0) : IsGood g :=
  HasRate.of_bound 0 (by simpa [h] using Negl.const ENNReal.zero_ne_top)

lemma good_cut (P : Idx) (X : Ban ℂ S) : IsGood (fun N => cut (P.n N) X) :=
  good_contract (fun _ => ocost_cut ..)

lemma good_enter (P : Idx) (X : Ban ℂ S) : IsGood (fun N => enter (P.n N) X) :=
  good_contract (fun _ => ocost_enter ..)

lemma good_poly (P : Idx) (f : A ⟶ B) : IsGood (fun N => poly P f (P.n N)) := by
  by_cases hp : Guard P f
  · obtain ⟨X,e,_,g⟩ := smaller_source hp.column
    let u := g.mult (hp.pre_of e.hom)
    refine ((good_diag P e.inv).comp_right
      ((good_enter P X).comp_right (HasRate.const u.map))).congr
      (.of_forall fun _ => ?_)
    rw [u.enter_map,hp.poly_pre,← Category.assoc,← mapPi_comp]
    simp
  · simpa [poly_zero hp] using good_contract
      (g := (fun N => (0 : JetObj (P.n N) A.base ⟶ box B.base))) (by simp)

lemma good_polyK (P : Idx) (f : A ⟶ B) : IsGood (fun N => polyK P f (P.n N)) :=
  by simpa [IsGood,HasRate,polyK] using good_poly P f

lemma bounded_move (h : Into P Q) (X : Ban ℂ S) :
    ∃ c, ocost (move P Q X) c = 0 := by
  rcases h with rfl | h
  · exact ⟨0,by simp [ocost_id]⟩
  have summ := summable_geometric_of_lt_one (P.rad_pos Q).le (Idx.rad_lt_one h)
  let t := log (∑' i : ℕ, P.rad Q ^ i)
  refine ⟨t+1,le_bot_iff.mp (ocost_le_of_tendsto (hasSum_move h X)
    (show t < _ by linarith) (.of_forall fun s => ?_))⟩
  refine (ocost_sum _ _ (fun i => log (P.rad Q ^ i)) ?_).trans ?_
  · simp_rw [exp_log (pow_pos (P.rad_pos Q) _)]
    exact (summ.sum_le_tsum _ (fun i _ => pow_nonneg (P.rad_pos Q).le _)).trans (le_exp_log _)
  · simp [-log_pow,ocost_affineTerm]

lemma tiny_tail (h : P.Over Q.disk) (X : Ban ℂ S) :
    IsTiny (fun N => shift (P.n N) X ≫ move P Q X) := by
  obtain ⟨c,hc⟩ := bounded_move (into_of_over h) X
  refine HasRate.of_bound c (Negl.mono (Negl.const (by rw [hc]; simp)) (Eventually.of_forall fun N =>
    le_trans (ocost_mono _ ?_) (ocost_shift_move (into_of_over h) X _ c)))
  rw [neg_one_mul, add_comm, add_le_add_iff_right, ← exp_le_exp,
    exp_nat_mul, exp_log (P.rad_pos Q)]
  exact h.rad_pow N

lemma tiny_trunc (h : P.Over Q.disk) (X : Ban ℂ S) :
    IsTiny (fun N => cut (P.n N) X ≫ enter (P.n N) X ≫ move P Q X - move P Q X) := by
  have gd : IsGood (fun N => drop (P.n N) X) := good_contract (by simp)
  refine ((tiny_tail h X).comp_left gd).neg.congr (Eventually.of_forall fun N => ?_)
  rw [eq_sub_iff_add_eq, neg_add_eq_sub, sub_eq_iff_eq_add]
  simpa using (cut_enter_add (P.n N) X =≫ move P Q X).symm

lemma tiny_cut (h : P.Over Q.disk) (X : Ban ℂ S) :
    IsTiny (fun N => cut (P.n N) X ≫ jump P Q (P.n N) (Q.n N) X -
      move P Q X ≫ cut (Q.n N) X) := by
  simpa [enter_move_cut (into_of_over h)] using
    (tiny_trunc h X).comp_right (good_cut Q X)

theorem fact_jump (h : P.Over Q.disk) (X : Ban ℂ S) :
    IsGood (fun N => jump P Q (P.n N) (Q.n N) X) := by
  simpa [enter_move_cut (into_of_over h)] using
    (good_enter P X).comp_right ((HasRate.const (move P Q X)).comp_right (good_cut Q X))

theorem fact_trans {R : Idx} (h : P.Over Q.disk) (k : Q.Over R.disk) (X : Ban ℂ S) :
    IsTiny (fun N => (jump P Q (P.n N) (Q.n N) X ≫ jump Q R _ (R.n N) X) -
      jump P R _ _ X) := by
  have h' := into_of_over h
  have k' := into_of_over k
  simpa [enter_move_cut_assoc h', move_trans_assoc h' k',
    enter_move_cut (h'.trans k')] using
    (tiny_cut k X).comp_left ((good_enter P X).comp_right (HasRate.const (move P Q X)))

/-- The jet action `PV.aj`. -/
abbrev jetArc (hp : P.disk.set ⊆ U) (f : A ⟶ B) (N : ℕ) :
    JetObj (P.n N) A.base ⟶ JetObj (P.n N) B.base :=
  (Jensen.jet _).map ((expands _ hp).map f)

lemma arc_eq (hp : P.disk.set ⊆ U) (hf : Column f) (N) :
    jetArc hp f N = jetCol P f (P.n N) := by
  rw [jetArc,jetCol,(Guard.mk hp hf).expansion]

theorem arc_good (hp : P.disk.set ⊆ U) (f : A ⟶ B) :
    IsGood (jetArc hp f) := by
  induction A,B,f using ArcCat.induction with
  | column A B f hf =>
    rw [funext (arc_eq hp hf)]
    simpa using (good_poly P f).comp_right (good_cut P _)
  | add _ _ _ _ h k =>
    exact (h.add k).congr (.of_forall fun _ => by simp [jetArc])
  | comp _ _ _ _ _ h k =>
    exact (h.comp_right k).congr (.of_forall fun _ => by simp [jetArc])

theorem arc_tiny (h : P.Over Q.disk) (hp : P.disk.set ⊆ U) (hq : Q.disk.set ⊆ U) (f : A ⟶ B) :
    IsTiny (fun N =>
      (jetArc hp f N ≫ jump P Q _ (Q.n N) _) -
      (jump P Q _ _ _ ≫ jetArc hq f N)) := by
  induction A,B,f using ArcCat.induction with
  | column A B f hf =>
    simp_rw [arc_eq hp hf, arc_eq hq hf]
    simpa [(Guard.mk hp hf).poly_move_cut (into_of_over h)] using
      (tiny_cut h B.base).comp_left (good_poly P f)
  | add _ _ _ _ a b =>
    refine (a.add b).congr (.of_forall fun _ => ?_)
    simp only [jetArc,Functor.map_add,Preadditive.comp_add,Preadditive.add_comp]
    abel
  | comp _ _ _ f g a b =>
    refine ((b.comp_left (arc_good hp f)).add (a.comp_right (arc_good hq g))).congr
      (.of_forall fun _ => ?_)
    simp only [jetArc,Functor.map_comp,Preadditive.comp_sub,Preadditive.sub_comp,
      Category.assoc]
    abel

section
variable {A B : Entire (Ban ℂ S)}

lemma onTop (D : Disk) : D.set ⊆ (⊤ : Opens ℂ) := Set.subset_univ _

lemma jetArc_ofEntire (P : Idx) (f : A ⟶ B) :
    jetArc (onTop P.disk) ((ofEntire ⊤).map f) = fun N => jAt P (P.n N) f := by
  funext N
  rw [jetArc,expands_ofEntire]
  rfl

theorem fact_jAt (P : Idx) (f : A ⟶ B) :
    IsGood (fun N => jAt P (P.n N) f) := by
  rw [← jetArc_ofEntire]
  exact arc_good (onTop P.disk) ((ofEntire ⊤).map f)

theorem fact_nat (h : P.Over Q.disk) (f : A ⟶ B) :
    IsTiny (fun N =>
      (jAt P (P.n N) f ≫ jump P Q _ (Q.n N) _) -
      (jump P Q _ _ _ ≫ jAt Q (Q.n N) f)) := by
  have := arc_tiny h (onTop _) (onTop _) ((ofEntire ⊤).map f)
  rw [jetArc_ofEntire,jetArc_ofEntire] at this
  exact this

end
end BSD.P3.Germ.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
