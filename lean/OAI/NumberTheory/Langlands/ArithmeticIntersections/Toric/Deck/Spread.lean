module
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Slip
public import OAI.NumberTheory.Langlands.Union
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Seal

/-! # Interpolation independent flags -/

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open Langlands
open Axis First _root_.NumberField
open scoped Langlands.Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
open Filter

def notch (a : Vec g) (i : Fin g) (d : ℝ) : Vec g := Function.update a i d

variable {i : Fin g} {x y : ℝ} {p : Apple}

lemma notch_mono (h : x ≤ y) : notch a i x ≤ notch a i y := by
  intro j
  by_cases e : j = i <;> simp [notch,e,h]

@[simp] lemma notch_self : notch a i (a i) = a :=
  Function.update_eq_self ..

lemma notch_le (h : x ≤ a i) : notch a i x ≤ a :=
  (notch_mono h).trans_eq notch_self

lemma notch_pos (ha : Pos a) (hx : 0 < x) : Pos (notch a i x) := by
  intro j
  by_cases e : j = i <;> simp [notch,e,hx,ha j]

lemma area_notch (ha : Pos a) (hx : 0 ≤ x) :
    area (notch a i x) = area a * (x / a i) := by
  unfold area
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),mul_right_comm _ _ (_ / _)]
  congr 1
  · simp [notch,hx,(ha i).le]; rw [mul_div_cancel₀ _ (ha i).ne']
  · exact Finset.prod_congr rfl (fun j hj => by simp [notch, (Finset.mem_erase.mp hj).1])

def strip (M : Press g τ) (W : Width g) (a : Vec g) (c : F.G) (I : Band)
    (h : ℝ) (i : Fin g) (p : Apple) (x : ℝ) :=
  tile M W a c I (flag i p) h (notch a i x)

lemma flag_over (hp : p.Over F) : Over F (flag i p) := by
  intro j
  by_cases e : j = i
  · simpa [flag,e]
  simpa [flag,e] using zeroMark_over F j

lemma actual_flag : actual c (flag i p) = flag i (twist c p) := by
  ext j
  by_cases e : j = i <;> simp [actual,flag,e,zeroMark]

section
variable [Powered M]

lemma strip_rank (ha : Pos a) (hp : p.Over F) (e : Fits W F I h)
    (hx : 0 ≤ x) (le : x ≤ a i) :
    rk (strip M W a c I h i p x) = rk (rect M W a c I h) * (x / a i) := by
  rw [strip,tile_rank (flag_over hp) (notch_le le) e,rect_rank e,area_notch ha hx]
  ring

lemma strip_le : strip M W a c I h i p x ≤ rect M W a c I h := tile_le_rect

lemma strip_mono (hp : p.Over F) (e : Fits W F I h) (le : x ≤ y) (hy : y ≤ a i) :
    strip M W a c I h i p x ≤ strip M W a c I h i p y :=
  tile_mono (flag_over hp) e (notch_mono le) (notch_le hy)

end

variable {α : Type} [Fintype α] {p : α → Apple} {d : α → ℝ}

lemma stack (r : Port τ F) (ha : Pos a) (hp : ∀ j, (p j).Over F)
    (sep : Pairwise (fun j k => Apple.dist r.place (p j) (p k) = 1))
    (hd : 0 ≤ d) (sum : ∑ j, d j = a i) :
    ∃ B : α → Coeff F a a, (∀ j, Safe (B j)) ∧
      (∀ j, ∀ᶠ n in U.f, On (actual c (flag i (p j))) (notch a i (d j)) (B j n)) ∧
      ∀ᶠ n in U.f, Rich (r.tinted c) 1 ((∑ j, B j) n) := by
  classical
  let D j := actual c (flag i (p j))
  let Tj j : ∀ n, Matrix (Slot a n) (Slot a n) (𝓞 F) := Tmat F (D j) a
  have e := stack_flag (r.tinted c) ha i (fun j => twist_over (hp j) c)
    (fun j k ne => (r.twist_dist (hp j) (hp k)).trans (sep ne)) hd sum
  have sel : ∀ᶠ n in U.f, ∃ C : α → Matrix (Slot a n) (Slot a n) (𝓞 F),
      (∀ j x y, C j x y = 0 ∨ C j x y = 1 ∧ Low y (notch a i (d j))) ∧
      Rich (r.tinted c) 1 (∑ j, C j * Tj j n) := by
    refine e.mono ?_
    rintro n ⟨A,rA,h⟩
    choose k z low eq using h
    let C (j : α) : Matrix _ _ (𝓞 F) := Matrix.of fun x y =>
      if j = k x then if y = z x then 1 else 0 else 0
    refine ⟨C,?_,?_⟩
    · intro j x y
      simp only [C,Matrix.of_apply]
      split_ifs with hj hy
      · subst j; subst y
        refine Or.inr ⟨rfl,fun s => ?_⟩
        by_cases e : s = i
        · subst s; simpa [notch] using low x
        · simpa [notch,e] using Nat.lt_succ_iff.mp (z x s).isLt
      · exact .inl rfl
      · exact .inl rfl
    · suffices s : ∑ j, C j * Tj j n = A from s.symm ▸ rA
      apply Matrix.ext; intro x y
      rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (k x) (Finset.mem_univ _)]
      · rw [Matrix.mul_apply,eq x]
        simp [C,Tj,D,actual_flag]
      · intro j _ ne
        simp [Matrix.mul_apply,C,ne]
  obtain ⟨c₀,hc⟩ := eventually_get sel
  let C : α → Coeff F a a := fun j n => c₀ n j
  have over (j) := actual_over (flag_over (i:=i) (hp j)) c
  refine ⟨fun j => C j *ₜ Tj j, ?_, ?_, ?_⟩
  · intro j
    refine Safe.mul ?_ (safe_T (over j) ha)
    refine ⟨0,Bound.of_uniform 1 (hc.mono fun n hn x y => ?_)⟩
    change house (c₀ n j x y : F) ≤ 1
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
    rcases hn.1 j x y with eq|⟨eq,_⟩ <;> simp [eq]
  · intro j
    refine hc.mono fun n hn x y nz => ?_
    simp only [Tj,D] at nz
    rw [cmul_apply, Matrix.mul_assoc, TD (over j), Matrix.mul_one] at nz
    exact ((hn.1 j x y).resolve_left nz).2
  · refine hc.mono fun n hn => ?_
    rw [Finset.sum_apply]
    exact hn.2

omit [Fintype α] in
lemma Glass.push_sum {b : Vec g} {V : Width g}
    (B : α → Coeff F a b) (s : Finset α)
    (r : Glass τ F) (X : Cut M V a F) {Y : Sb ((M.win r.n r.v) (Page W b F) r.l r.u)}
    (e : ∀ j, (r.seg M (row V W (B j))).push (r.sp X) ≤ Y) :
    (r.seg M (row V W (∑ j ∈ s, B j))).push (r.sp X) ≤ Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r.seg_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, map_add,r.seg_add]
    exact (add_push ..).trans (sup_le (e j) ih)

omit [Fintype α] in
lemma safe_sum {b : Vec g} {B : α → Coeff F a b} (s : Finset α)
    (e : ∀ j, Safe (B j)) :
    Safe (∑ j ∈ s, B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using safe_zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]; exact (e j).add ih

variable [BoxBranchAPI] [Powered M]

lemma sp_stack_pos (r : Glass τ F) (ha : Pos a)
    (hp : ∀ j, (p j).Over F)
    (sep : Pairwise (fun j k => Apple.dist r.place (p j) (p k) = 1))
    (hd : ∀ j, 0 < d j) (sum : ∑ j, d j = a i)
    (hh : 0 ≤ h) (e : Fits W F I h) :
    r.sp (rect M W a c I h) ≤ ⨆ j, r.sp (strip M W a c I h i (p j) (d j)) := by
  obtain ⟨B,safe,onB,rich⟩ := stack (c:=c) r.toPort ha hp sep (fun j => (hd j).le) sum
  obtain ⟨V,t,s⟩ := (((safe_sum Finset.univ safe).tall W).and
    (eventually_all.mpr fun j => (safe j).tall W)).exists
  let X := rect M V a c I h
  have eq : (r.seg M (row V W (∑ j, B j))).push (r.sp X) = r.sp (rect M W a c I h) := by
    have sh : Sharp (r.seg M (row V W (∑ j, B j))) (r.sp X) :=
      local_sharp r e.loaded t (r.plenty_unit hh rich)
    refine eq_rank (r.push_le (push_slot profile_step t)) ?_
    unfold X
    rw [sh.rk_push, r.rk_sp,r.rk_sp,rect_rank e,rect_rank (e.wider t.1)]
  rw [← eq]
  apply r.push_sum
  intro j
  refine le_iSup_of_le j (r.push_le (le_trans (send_span (s j)) ?_))
  have le : d j ≤ a i := (Finset.single_le_sum (f:=d) (fun k _ => (hd k).le)
    (Finset.mem_univ j)).trans_eq sum
  exact span_le_tile (flag_over (hp j)) ⟨notch_pos ha (hd j),notch_le le⟩ e (safe j) (onB j)

lemma sp_stack (r : Glass τ F) (ha : Pos a)
    (hp : ∀ j, (p j).Over F)
    (sep : Pairwise (fun j k => Apple.dist r.place (p j) (p k) = 1))
    (hd : 0 ≤ d) (sum : ∑ j, d j = a i)
    (e : Fits W F I h) :
    (⨆ j, r.sp (strip M W a c I h i (p j) (d j))) = r.sp (rect M W a c I h) := by
  classical
  apply le_antisymm (iSup_le fun _ => r.mono strip_le)
  rcases le_total h 0 with hh|hh
  · rw [rect_bot hh,r.sp_bot]; exact bot_le
  have s : ∑ j : {j // 0 < d j}, d j.val = a i := by
    refine Eq.trans ?_ sum
    have z : ∑ j : {j // ¬ 0 < d j}, d j.val = 0 := Finset.sum_eq_zero fun j _ =>
      le_antisymm (not_lt.mp j.property) (hd j)
    simpa only [z, add_zero] using Fintype.sum_subtype_add_sum_subtype (fun j => 0 < d j) d
  refine (sp_stack_pos r ha (p:=fun j : {j // 0 < d j} => p j)
    (fun j => hp j) (fun _ _ ne => sep (Subtype.coe_injective.ne ne))
    (fun j => j.property) s hh e).trans (iSup_mono' fun j => ⟨j, le_rfl⟩)



lemma sp_indep (r : Glass τ F) (ha : Pos a)
    (hp : ∀ j, (p j).Over F)
    (sep : Pairwise (fun j k => Apple.dist r.place (p j) (p k) = 1))
    (hd : 0 ≤ d) (sum : ∑ j, d j ≤ a i)
    (e : Fits W F I h) :
    iSupIndep fun j => r.sp (strip M W a c I h i (p j) (d j)) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl hh => intro j; exact isEmptyElim j
  | inr hh =>
    let d' (j) := d j + (a i - ∑ k, d k) / Fintype.card α
    have le : d ≤ d' := fun _ => le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr sum) (by positivity))
    have s : ∑ j, d' j = a i := by
      simp [d', Finset.sum_add_distrib, mul_div_cancel₀ _ (show (Fintype.card α:ℝ) ≠ 0 by positivity)]
    have h' := hd.trans le
    have net j := (Finset.single_le_sum (f:=d') (fun k _ => h' k) (Finset.mem_univ j)).trans_eq s
    refine iSupIndep.mono ?_ (fun j => r.mono (strip_mono (hp j) e (le j) (net j)))
    apply iSupIndep_of_sum_le
    rw [sp_stack r ha hp sep h' s e]
    simp_rw [r.rk_sp]
    simp_rw [show ∀ j, rk (strip M W a c I h i (p j) (d' j)) = _ from
      fun j => strip_rank ha (hp j) e (h' j) (net j)]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, s, div_self (ha i).ne', mul_one]

omit [BoxBranchAPI] in
lemma eventual_sep {p : α → Apple} (hp : ∀ j, (p j).Over F) (inj : Function.Injective p)
    {K : GField} (s : F →+* K) :
    ∀ᶠ v : FinPlace K in cofinite,
      Pairwise fun j k => Apple.dist (v.restrict s) (p j) (p k) = 1 := by
  unfold Pairwise
  simp only [eventually_all]
  intro j k ne
  have nz : Apple.det' F (p j) (p k) ≠ 0 :=
    mt ((hp j).det'_eq_zero (hp k)).mp (inj.ne ne)
  have ns : s (Apple.det' F (p j) (p k)) ≠ 0 := by simpa using nz
  filter_upwards [Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one ns)] with v hv
  rw [Apple.dist,FinPlace.abv_restrict]
  exact hv

lemma strip_indep (ha : Pos a)
    (hp : ∀ j, (p j).Over F) (inj : Function.Injective p)
    (hd : 0 ≤ d) (sum : ∑ j, d j ≤ a i)
    (e : Fits W F I h) :
    iSupIndep fun j => strip M W a c I h i (p j) (d j) := by
  obtain ⟨n,inc⟩ := τ.cofinal F
  obtain ⟨v,hv⟩ := (eventual_sep hp inj (GField.incl inc)).exists
  let r : Glass τ F := ⟨⟨n,inc,v⟩,0,1,zero_le_one⟩
  have eq := (sp_indep (M:=M) (c:=c) r ha hp hv hd sum e).rk_iSup
  have rank (x : Cut M W a F) : rk (r.sp x) = rk x := by rw [r.rk_sp]; simp [Glass.dur,r]
  apply iSupIndep_of_sum_le
  simp_rw [rank] at eq
  rw [← eq, ← rank (iSup _)]
  exact rk_mono (iSup_le fun j => r.mono (le_iSup_of_le j le_rfl))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

/-! # Sharp toll for a tile -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac
variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

lemma tile_quote [BoxBranchAPI] [Issued M] {y : Vec g}
    (hp : Over F P) (dy : Depth a y) (e : Fits W F I h) (hh : 0 ≤ h) :
    Paid M (tile M W a c I P h y) ∧
    fee M (tile M W a c I P h y) ≤ rk (tile M W a c I P h y) *
      (ν I * (W.w + total toll P a y + h * Price.rate F I.len)) := by
  have ov := actual_over hp c
  let B : Coeff F y a := jets F (actual c P) a y
  have bd : Bound B (total toll P a y) :=
    toll_actual y ▸ bound_rate (jets_rate ov dy.pos dy.le)
  have nn : 0 ≤ total toll P a y :=
    Finset.sum_nonneg fun i _ => toll_nonneg _ (dy.pos i).le (dy.le i)
  obtain ⟨V,ht,w⟩ := tall_widen W nn bd
  let r := (Classical.ofNonempty : Port τ F).look zero_le_one
  have ev := e.wider ht.1
  have sh : Sharp (M.gen.map (row V W B)) (rect M V y c I h) :=
    r.sharp (local_sharp r e.loaded ht
      (r.plenty_fraction hh (jets_rich ov dy.pos.le dy.le)))
      (show 0 < (1:ℝ) - 0 by norm_num)
  have eq : (M.gen.map (row V W B)).push (rect M V y c I h) = tile M W a c I P h y :=
    eq_rank ((send_span ht).trans
      (span_le_tile hp dy e ht.safe (jets_on ov dy.pos.le dy.le)))
      (by rw [sh.rk_push,tile_rank hp dy.le e,rect_rank ev])
  rw [← eq,sh.rk_push, ← w]
  exact ⟨rect_paid.push _,(fee_push _ rect_paid sh).trans (rect_fee_le ev le_rfl)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
