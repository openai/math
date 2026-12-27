module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern.LanternPole
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern.Sweep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Interp136.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern

open Common BSDSpec.P8.VII


open CategoryTheory LineBundle

abbrev dbl : J.toGS ⟶ J.toGS := (2 : ℕ) • 𝟙 _

abbrev bank := (L * L) * (L * L)
def wax : bank.Section := (candle.mul candle).mul (candle.mul candle)
theorem wax_burn : Burn (2 * 4) wax := candle_burn.sq.sq

section
open GS GS.Var

theorem dbl_iso : Nonempty ((L.pull dbl.space).Iso bank) := by
  let a := gen J.toGS
  have e : (-a).pullCls L.cl = L.cl := (Fold.symmetry J.pol.L).iso.symm.cl
  apply cl_eq.mp
  change ((2 : ℕ) • a).pullCls L.cl = (L.cl + L.cl) + (L.cl + L.cl)
  rw [two_smul]
  have h := (J.cubical L.cl).parallelogram a a
  rw [e,sub_self,zero_pullCls_local,add_zero,smul_zero,sub_zero,gen_pullCls,two_smul] at h
  rw [h]; abel

variable (i : ℕ)

abbrev P (K : Type) [Field K] [CharZero K] := onePt (Cpt.seed K)

def Lit {K : Type} [Field K] [CharZero K] (x : J.pts K) : Prop :=
  κ (i • P K + x) 0 ≠ 0 ∧ κ (i • P K + -x) 0 ≠ 0

theorem lamp :
    ∃ n : L.Section, Safe n ∧
      ∀ {K : Type} [Field K] [CharZero K] (x : J.pts K), n.app x ≠ 0 ↔ Lit i x := by
  let a := gen J.toGS
  let b : J.toGS.Var J.space := Var.const (i • P ℚ)
  let t := (b+a).mor
  have e : (fold (J.pol.L.pull t)).cl = L.cl := by
    change (b+a).pullCls J.pol.L.cl + (b+ -a).pullCls J.pol.L.cl =
      J.pol.L.cl + (-a).pullCls J.pol.L.cl
    rw [← sub_eq_add_neg, (J.cubical _).parallelogram, zero_pullCls_local, const_pullCls,
        gen_pullCls,smul_zero,zero_add,sub_zero]
  obtain ⟨u⟩ := cl_eq.mp e
  refine ⟨u.sections (folded (J.θ.pull t)), (safe_fold _).via u, ?_⟩
  intro K _ _ x
  have tr (y : J.pts K) : t.app _ y = i • P K + y := by
    rw [show t.app _ y = J.toGS.map _ _ (i • P ℚ) + y from rfl,
      map_nsmul,map_onePt]
    congr 3
    ext <;> simp
  rw [Iso.sections_app,Ne,map_eq_zero_iff _ (u.app x).injective]
  change LineMod.tmul (J.θ.app (t.app _ x)) (J.θ.app (t.app _ (-x))) ≠ 0 ↔ _
  rw [Ne,LineMod.tmul_eq_zero,not_or,← ne_eq,← ne_eq,
    theta_iff, theta_iff, tr, tr]
  rfl

end

variable {K : Type} [Field K] [CharZero K]

def Fire := κ ((4 : ℕ) • P ℚ) 0 ≠ 0

theorem transport_four {F : Type} [Field F] [CharZero F] (i : F →+* K)
    (f : κ ((4 : ℕ) • P F) 0 ≠ 0) : κ ((4 : ℕ) • P K) 0 ≠ 0 := by
  have hi : i.comp (algebraMap ℚ _) = algebraMap ℚ K := Subsingleton.elim _ _
  have h : J.toGS.map i hi (P F) = P K := by
    rw [map_onePt]
    congr 1
    ext <;> simp
  rw [← h, ← map_nsmul, κ_map, Function.comp_apply]
  exact (map_ne_zero i).mpr f

theorem pair_ne (p : PairPt K) : κ (rep p) 0 ≠ 0 := (theta_iff _).mp (theta_rep _)

theorem twice : κ ((2 : ℕ) • P K) 0 ≠ 0 := by
  obtain ⟨p,e⟩ := pair_seed (Cpt.seed K) (.inr rfl)
  rw [two_smul, ← e]
  exact pair_ne _

def Lowest (i : Fin 4) (x : J.pts K) : Prop := Lit i.val x ∧ ∀ j : Fin 4, j < i → ¬ Lit j.val x

theorem low0 (x : J.pts K) (h : κ x 0 ≠ 0) : Lowest 0 x :=
  ⟨by simpa [Lit,κ_neg] using h, fun j hj => by simp at hj⟩

theorem low1 (q : Cpt K) (h : q.x ≠ 0) : Lowest 1 (onePt q) := by
  obtain ⟨p,e⟩ := pair_seed q (.inl h)
  obtain ⟨r,e'⟩ := pair_seed q.flip (.inl h)
  rw [onePt_flip] at e'
  constructor
  · rw [Lit,Fin.val_one,one_smul,← e, ← e']
    exact ⟨pair_ne _,pair_ne _⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [Lit,κ_onePt,rim]

theorem low2 : Lowest 2 (0 : J.pts K) := by
  constructor
  · simpa [Lit] using twice (K := K)
  · intro j hj
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;>
      simp [Lit,P,κ_onePt,rim,κ_zero,ori]

theorem low3 (f : Fire) : Lowest 3 (P K) := by
  constructor
  · constructor
    · rw [← succ_nsmul]
      exact transport_four (algebraMap ℚ K) f
    · rw [show (3 : Fin 4).val = 2+1 from rfl,succ_nsmul,add_neg_cancel_right]
      exact twice
  · intro j hj h
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact h.1 (by simp [P,κ_onePt,rim])
    · exact h.2 (by simp [κ_zero,ori])
    · exact h.2 (by simp [two_smul,P,κ_onePt,rim])

theorem lit_exists (f : Fire) (x : J.pts K) : ∃ i : Fin 4, Lit i.val x := by
  rcases cases_J x with rfl|⟨q,rfl⟩|⟨p,rfl⟩
  · exact ⟨_, low2.1⟩
  · by_cases h : q.x ≠ 0
    · exact ⟨_, (low1 q h).1⟩
    replace h := not_ne_iff.mp h
    have s : q.y ^ 2 = (1 : K) ^ 2 := by rw [q.eqn,h]; simp [quintic]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with e | e
    · obtain rfl : q = Cpt.seed K := by ext <;> assumption
      exact ⟨_,(low3 f).1⟩
    · obtain rfl : q = (Cpt.seed K).flip := by ext <;> assumption
      refine ⟨3, ?_⟩
      rw [onePt_flip,Lit,neg_neg,and_comm]
      exact (low3 f).1
  · exact ⟨_, (low0 _ (pair_ne p)).1⟩

theorem low_all (f : Fire) (q : Cpt K) (hq : q.x ≠ 0) (i : Fin 4) :
    ∃ x : J.pts K, Lowest i x := by
  fin_cases i
  · exact ⟨_, low0 _ twice⟩
  · exact ⟨_, low1 q hq⟩
  · exact ⟨_, low2⟩
  · exact ⟨_, low3 f⟩

theorem shines (f : Fire) : ∃ s, Shine s := by
  choose n safe test using fun i : Fin 4 => lamp i.val
  apply shine_of n safe
  · intro k _ _ x
    obtain ⟨i,hi⟩ := lit_exists f x
    exact ⟨i,(test i x).mpr hi⟩
  intro d hd
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by by_contra! a; exact h (funext a)
  let s := Finset.univ.filter fun i => d i ≠ 0
  obtain ⟨i,hi,top⟩ := s.exists_max_image id ⟨j, by simp [s,hj]⟩
  apply test_generic
  intro k _ _ _ _ q _ hq _
  obtain ⟨x,lit,low⟩ := low_all f q hq i
  specialize hd x
  rw [section_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hd
  · exact smul_ne_zero ((map_ne_zero _).mpr (Finset.mem_filter.mp hi).2)
      ((test i _).mpr lit) hd
  intro a _ hai
  by_cases ha : d a = 0
  · simp [ha]
  · have lt := lt_of_le_of_ne (top a (by simp [s,ha])) hai
    have hz := not_ne_iff.mp (mt (test a x).mp (low a lt))
    simp [hz]

section

abbrev Face := Fin 4 × Fin 4 × Fin 4 × Fin 4
variable {A : Type} [Fintype A] (index : A → Face)

def face {R : Type} [CommRing R] (y : Fin 4 → R) (a : A) : R :=
  let (i,j,k,l) := index a
  y i * y j * y k * y l

def form (q : A → ℚ) {R : Type} [CommRing R] [Algebra ℚ R] (y : Fin 4 → R) :=
  ∑ a, algebraMap ℚ R (q a) * face index y a

def RangeOK : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra ℚ R] (p : PairPt R) (l : List (Fin 4)),
    l.length = 4 → l.Pairwise (· ≤ ·) →
    (l.map (mainVec p)).prod ∈ Submodule.span ℚ (Set.range (face index (mainVec p)))

def written (s : Fin 4 → L.Section) (q : A → ℚ) : bank.Section :=
  ∑ a, q a •
    let (i,j,k,l) := index a
    ((s i).mul (s j)).mul ((s k).mul (s l))

open LineMod

private theorem times {X Y : LineBundle J.space} (x : J.pts K)
    (e : (X.fiber x).Frame) (f : (Y.fiber x).Frame) (s : X.Section) (t : Y.Section) :
    (e.mul f).coord ((s.mul t).app x) = e.coord (s.app x) * f.coord (t.app x) :=
  e.coord_mul f _ _

abbrev wall {x : J.pts K} (e : (L.fiber x).Frame) : (bank.fiber x).Frame :=
  (e.mul e).mul (e.mul e)

variable {s : Fin 4 → L.Section}

theorem written_coord (q : A → ℚ) (x : J.pts K) (e : (L.fiber x).Frame)
    (y : Fin 4 → K) (h : ∀ i, e.coord ((s i).app x) = y i) :
    (wall e).coord ((written index s q).app x) = form index q y := by
  rw [written, section_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Section.smul_app, map_smul,smul_eq_mul]
  unfold face
  obtain ⟨i,j,k,l⟩ := index a
  have pair (u v) := (times (X := L) (Y := L) x e e (s u) (s v)).trans
    (congrArg₂ (· * ·) (h u) (h v))
  exact congrArg (algebraMap ℚ K (q a) * ·)
    ((times (X := L * L) (Y := L * L) x (e.mul e) (e.mul e)
      ((s i).mul (s j)) ((s k).mul (s l))).trans
      ((congrArg₂ (· * ·) (pair i j) (pair k l)).trans (mul_assoc ..).symm))

theorem exists_written (hs : Shine s) (hok : RangeOK index) {t : bank.Section} (ht : Safe t) :
    ∃ q, ∀ {k : Type} [Field k] [CharZero k] (x : J.pts k),
      (written index s q).app x = t.app x := by
  have map {R T : Type} [CommRing R] [CommRing T] (i : R →+* T) y a :
      i (face index y a) = face index (i ∘ y) a := by
    unfold face; obtain ⟨_,_,_,_⟩ := index a; simp
  obtain ⟨q,h⟩ := wax_burn.poly ht (face index) map hok
  refine ⟨q, ?_⟩
  intro k _ _ x
  rw [← sub_eq_zero,← Section.sub_app]
  apply sweep_zero
  intro k _ _ p
  rw [Section.sub_app,sub_eq_zero]
  apply (wax_burn.spans p).frame.coord.injective
  refine Eq.trans ?_ (h p).symm
  exact written_coord index q _ (candle_burn.spans p).frame _ (hs.pair p)

def Doubles (q : Fin 4 → A → ℚ) : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] (x : J.pts k),
    ∃ c : k, c ≠ 0 ∧ ∀ i, form index (q i) (κ x) = c * κ ((2 : ℕ) • x) i

theorem exists_doubles (hs : Shine s) (hok : RangeOK index) :
    ∃ q, Doubles index q := by
  obtain ⟨u⟩ := dbl_iso
  choose q h using fun i =>
    exists_written index hs hok (((hs.safe i).pull dbl).via u)
  refine ⟨q, ?_⟩
  intro k _ _ x
  obtain ⟨a,ha⟩ := hs.frame x
  obtain ⟨b,hb⟩ := hs.frame ((2 : ℕ) • x)
  let e : (bank.fiber x).Frame := b.map (u.app x)
  let r := (wall a).ratio e
  refine ⟨(↑(r⁻¹):k),(r⁻¹).ne_zero, ?_⟩
  intro i
  rw [← written_coord index _ _ a _ ha, h, Iso.sections_app,
    ← show r • e = wall a from Frame.ratio_smul .., Frame.coord_smul]
  exact congrArg _ ((b.coord_map (u.app x) _).trans (hb i))

theorem normalized (f : Fire) (hok : RangeOK index) :
    ∃ q, Doubles index q ∧ form index (q 3) (ori ℚ) = 1 := by
  obtain ⟨s,hs⟩ := shines f
  obtain ⟨q,hq⟩ := exists_doubles index hs hok
  have init {k : Type} [Field k] [CharZero k] :
      form index (q 3) (ori k) ≠ 0 := by
    obtain ⟨c,hc,h⟩ := hq (0 : J.pts k)
    simpa [κ_zero,ori] using (show form index (q 3) (κ (0 : J.pts k)) ≠ 0 by
      rw [h,smul_zero,κ_zero]; simpa [ori])
  obtain ⟨c,hc,origin⟩ : ∃ c : ℚ, c ≠ 0 ∧ form index (q 3) (ori ℚ) = c :=
    ⟨_,init,rfl⟩
  let p i a := c⁻¹ * q i a
  have v {k : Type} [Field k] [Algebra ℚ k] (i) (y : Fin 4 → k) :
      form index (p i) y = algebraMap ℚ k c⁻¹ * form index (q i) y := by
    simp only [map_mul,form,p,Finset.mul_sum,mul_assoc]
  refine ⟨p, ?_, by rw [v,origin]; simp [hc]⟩
  intro k _ _ x
  obtain ⟨d,hd,e⟩ := hq x
  exact ⟨_, mul_ne_zero ((map_ne_zero _).mpr (inv_ne_zero hc)) hd,
    fun i => by rw [v,e,mul_assoc]⟩

end

/-! ### Recovery via rank 136 -/

open Interp136

theorem fire : Fire := by
  unfold Fire
  exact (congrFun (lantern_sample 1 (by decide)) 0).trans_ne one_ne_zero

private abbrev index : Key → Face := Subtype.val

section
variable {R : Type} [CommRing R] [Algebra ℚ R]

private def table (x : Fin 4 → R) : Submodule ℚ R :=
  Submodule.span ℚ (Set.range (face index x))

private theorem mono_table (x : Fin 4 → R) (m : Face) (h : keyOK m) :
    mono x m ∈ table x :=
  Submodule.subset_span ⟨⟨m,h⟩, rfl⟩

private theorem value_table (x : Fin 4 → R) (q : Quartic)
    (h : ∀ t ∈ q, keyOK (t.i,t.j,t.k,t.l)) : value q x ∈ table x := by
  induction q with
  | nil => exact (table x).zero_mem
  | cons t q ih =>
    obtain ⟨ht,hq⟩ := List.forall_mem_cons.mp h
    rw [value_cons]
    refine add_mem ?_ (ih hq)
    simpa [mono,zsmul_eq_mul,mul_assoc] using
      zsmul_mem (mono_table x _ ht) t.c

private theorem via_surface (x : Fin 4 → R) (hx : S x = 0) :
    mono x (1,1,3,3) ∈ table x := by
  let a := surfaceForm[0]
  let b := surfaceForm[1]
  let q := surfaceForm.drop 3
  have h : value (a :: b :: ⟨1,1,1,3,3⟩ :: q) x = 0 := hx
  have hh : mono x (1,1,3,3) = -value (a :: b :: q) x := by
    simp only [mono,value_cons,Int.cast_one,one_mul] at h ⊢
    linear_combination h
  exact hh.symm ▸ neg_mem (value_table x (a :: b :: q) (by unfold a b q; decide))

end

private theorem spans : RangeOK index := by
  intro R _ _ p l hl h
  obtain ⟨i,j,a,b,rfl⟩ := List.length_eq_four.mp hl
  suffices mono (mainVec p) (i,j,a,b) ∈ table (mainVec p) by
    simpa [mono,mul_assoc,table]
  by_cases e : (i,j,a,b) = (1,1,3,3)
  · rw [e]
    exact via_surface _ (S_mainVec p)
  · simp at h
    exact mono_table _ _ ⟨h.1.1,h.2.1.1,h.2.2,e⟩

private theorem cross (q : Fin 4 → Key → ℚ) (hq : Doubles index q)
    (n : ℕ) (hn : n < 48) (i : Fin 4) :
    eval (q i) (k (sample n)) =
      eval (q 0) (k (sample n)) * k (sample (2*n+3)) i := by
  obtain ⟨c,_,h⟩ := hq ((n+3) • onePt (Cpt.seed ℚ))
  have e : (2 : ℕ) * (n+3) = 2*n+3+3 := by omega
  have h' (j) : eval (q j) (k (sample n)) = c * k (sample (2*n+3)) j := by
    rw [← lantern_sample n (by omega), ← lantern_sample (2*n+3) (by omega), ← e, mul_smul]
    exact h j
  rw [h',h',show k _ 0 = (1 : ℚ) from rfl,mul_one]

theorem surface (x : J.pts K) : S (κ x) = 0 := by
  rcases cases_J x with rfl|⟨p,rfl⟩|⟨p,rfl⟩
  · rw [κ_zero,S_ori]
  · rw [κ_onePt,S_rim]
  · rw [κ_rep,S_mainVec]

theorem duplication (x : J.pts K) :
    ∃ c : K, c ≠ 0 ∧ δ (κ x) = c • κ ((2 : ℕ) • x) := by
  obtain ⟨q,h,hn⟩ := normalized index fire spans
  obtain ⟨c,hc,e⟩ := h x
  exact ⟨c,hc, funext fun i => (recover q hn (cross q h) _ i).symm.trans (e i)⟩

theorem sections :
    ∃ s : Fin 4 → L.Section, Generated s ∧
      ∀ {F : Type} [Field F] [CharZero F] (x : J.pts F),
        ∃ a : (L.fiber x).Frame, ∀ i, a.coord ((s i).app x) = κ x i := by
  obtain ⟨s,h⟩ := shines fire
  exact ⟨s,h.generated,h.frame⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern
