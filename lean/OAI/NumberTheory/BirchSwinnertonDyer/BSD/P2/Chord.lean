module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Bound

/-!
# Chordal metric laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter Real
open scoped Classical

namespace Pole

variable {ι : Type} [Fintype ι]

lemma vecGrowth_neg (x : ι → Qbar) :
    vecGrowth (-x) = vecGrowth x := by simp [vecGrowth]

lemma pin_vecGrowth (x : ι → Qbar) : (vecGrowth x).IsPin := by
  unfold vecGrowth
  dsimp
  split
  · exact Finset.sup'_induction _ _ (fun _ ha _ hb ↦ ha.sup hb) (fun _ _ ↦ isPin_growth _)
  · intro; rfl

lemma contact_symm (x y : ι → Qbar) :
    contact x y = contact y x := by
  unfold contact
  rw [add_comm _ (vecGrowth y), ← vecGrowth_neg (fun _ : ι × ι ↦ _)]
  congr 3
  ext; simp; ring

lemma pin_contact (x y : ι → Qbar) : (contact x y).IsPin := by
  intro z
  rw [contact,posPart_apply,sub_apply,add_apply,pin_vecGrowth _ z,pin_vecGrowth _ z,pin_vecGrowth _ z]
  simp


lemma vecGrowth_max (v : AbsPlace) (x : ι → Qbar) {r : ℝ} (hr : 0 < r)
    (h : ∀ i, v.abs (x i) ≤ r) (hm : ∃ i, v.abs (x i) = r) :
    vecGrowth x (.inl v) = log r := by
  obtain ⟨i,hi⟩ := hm
  have mem : i ∈ Finset.univ.filter (fun j ↦ x j ≠ 0) := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun e ↦ hr.ne (by rw [← hi,e,map_zero])⟩
  unfold vecGrowth; dsimp
  rw [_root_.dite_eq_left ⟨i,mem⟩]
  apply le_antisymm
  · refine Finset.sup'_induction _ _ (p := fun p : Pole ↦ p (.inl v) ≤ log r) ?_ ?_
    · exact fun _ ha _ hb ↦ max_le ha hb
    · intro j hj
      rw [growth_inl]
      exact log_le_log (v.abs.pos (Finset.mem_filter.mp hj).2) (h j)
  · rw [← hi, ← growth_inl]
    exact Finset.le_sup' (f := fun j ↦ growth (x j)) mem _

end Pole

namespace Pencil

variable (P : Pencil) (v : AbsPlace)

lemma depth_symm (x y : P.Point) : P.depth x y = P.depth y x := by
  rw [depth,depth,eq_comm (a := x),Pole.contact_symm]

lemma chord_symm (x y : P.Point) : P.chord v x y = P.chord v y x := by
  rw [chord,chord,eq_comm (a := x),contact,P.depth_symm]; rfl

lemma pin_depth (x y : P.Point) : (P.depth x y).IsPin := by
  unfold depth
  split
  · intro; rfl
  · exact Pole.pin_contact _ _

def coord (x : P.Point) (m : P.HMon P.very) :=
  P.nVal v P.very x (P.uMon m.1)

lemma uVal_coord (x m) :
    P.uVal x (P.uMon m.1) = P.normalizer v x ^ P.very * P.coord v x m := by
  rw [coord,nVal_eq,mul_inv_cancel_left₀ (pow_ne_zero _ (P.normalizer_ne v x))]

lemma embedding_coord (x m) :
    P.embeddingVec x m = P.normalizer v x ^ P.very * P.coord v x m := by
  rw [embeddingVec_eq, ← uVal_uMon,uVal_coord]

lemma abs_coord (hv : ¬ v.IsArch) (x m) : v.abs (P.coord v x m) ≤ 1 :=
  P.nVal_le_one v x hv (Grid.uMon_pure m) (P.whole_uMon v _)

def vx : P.HMon P.very := ⟨⟨P.unit,P.very,0⟩,by simp [PencilData.weight]⟩
def vy : P.HMon P.very := ⟨⟨P.unit,0,P.very⟩,by simp [PencilData.weight]⟩

lemma coord_vx (x) : P.coord v x P.vx = P.nX v x ^ P.very := by
  rw [coord,P.nVal_uMon]; simp [vx]

lemma coord_vy (x) : P.coord v x P.vy = P.nY v x ^ P.very := by
  rw [coord,P.nVal_uMon]; simp [vy]

lemma coord_one (x) : ∃ m, P.coord v x m = 1 := by
  rcases P.chart v x with h | ⟨h,_⟩
  · exact ⟨_,by rw [P.coord_vy,h,one_pow]⟩
  · exact ⟨_,by rw [P.coord_vx,h,one_pow]⟩

namespace NA

variable {v} (hv : ¬ v.IsArch) {a b : Qbar}

lemma flip (v : AbsPlace) (a b : Qbar) : v.abs (a-b) = v.abs (b-a) := by
  rw [← neg_sub, AbsoluteValue.map_neg]

include hv

lemma add (a b : Qbar) : v.abs (a+b) ≤ max (v.abs a) (v.abs b) :=
  AbsPlace.nonarch hv ..

lemma sub (a b : Qbar) : v.abs (a-b) ≤ max (v.abs a) (v.abs b) := by
  simpa [sub_eq_add_neg] using add hv a (-b)

lemma sub_eq (h : v.abs b < v.abs a) : v.abs (a-b) = v.abs a := by
  refine ((sub hv ..).trans (max_le le_rfl h.le)).antisymm ?_
  have t := add hv (a-b) b
  rw [sub_add_cancel,le_max_iff] at t
  exact t.resolve_right (not_le.mpr h)

lemma eq (h : v.abs (a-b) < v.abs a) : v.abs b = v.abs a := by
  simpa using sub_eq hv h

lemma mul_sub {a b c d : Qbar} {M : ℝ} (ha : v.abs a ≤ 1) (hd : v.abs d ≤ 1)
    (hab : v.abs (a-b) ≤ M) (hcd : v.abs (c-d) ≤ M) :
    v.abs (a*c-b*d) ≤ M := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  refine (add hv ..).trans ?_
  rw [map_mul,map_mul]
  exact max_le ((mul_le_of_le_one_left (v.abs.nonneg _) ha).trans hcd)
    ((mul_le_of_le_one_right (v.abs.nonneg _) hd).trans hab)

lemma pow_sub {M : ℝ} (ha : v.abs a ≤ 1) (hb : v.abs b ≤ 1)
    (hab : v.abs (a-b) ≤ M) (k : ℕ) : v.abs (a^k-b^k) ≤ M := by
  induction k with
  | zero => simpa using (v.abs.nonneg _).trans hab
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact mul_sub hv (by rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) ha) hb ih hab

end NA

def wedge (x y : P.Point) (a b) :=
  P.coord v x a * P.coord v y b - P.coord v x b * P.coord v y a

lemma vecGrowth_eq (hv : ¬ v.IsArch) (x) :
    Pole.vecGrowth (P.embeddingVec x) (.inl v) = log (v.abs (P.normalizer v x ^ P.very)) := by
  apply Pole.vecGrowth_max _ _ (v.abs.pos (pow_ne_zero _ (P.normalizer_ne v x)))
  · intro i
    rw [embedding_coord,map_mul]
    exact mul_le_of_le_one_right (v.abs.nonneg _) (P.abs_coord v hv ..)
  · obtain ⟨m,hm⟩ := P.coord_one v x
    exact ⟨m,by rw [embedding_coord,hm,mul_one]⟩

variable {P v}

namespace IsFull

variable (h : P.IsFull) (hv : ¬ v.IsArch)
include h

lemma coord_ext (x y : P.Point) (c : Qbar)
    (he : ∀ m, P.coord v x m = c * P.coord v y m) : x = y := by
  refine h.ext x y ((P.normalizer v x ^ P.very * c) / (P.normalizer v y ^ P.very)) fun m ↦ ?_
  rw [P.uVal_coord v x,P.uVal_coord v y,he, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (P.normalizer_ne v y))]

include hv

lemma chord_formula (x y : P.Point) :
    (∀ a b, v.abs (P.wedge v x y a b) ≤ P.chord v x y) ∧
    ∃ a b, v.abs (P.wedge v x y a b) = P.chord v x y := by
  obtain ⟨⟨a,b⟩,_,hab⟩ := Finset.exists_max_image Finset.univ
    (fun ab : _ × _ ↦ v.abs (P.wedge v x y ab.1 ab.2)) Finset.univ_nonempty
  let r := v.abs (P.wedge v x y a b)
  have hle (i j) : v.abs (P.wedge v x y i j) ≤ r := hab (i,j) (Finset.mem_univ _)
  suffices P.chord v x y = r by rw [this]; exact ⟨hle,a,b,rfl⟩
  by_cases hn : x = y
  · unfold r wedge; subst y
    rw [chord_self,mul_comm,sub_self,map_zero]
  have hr : 0 < r := by
    by_contra! h0
    obtain ⟨i,hi⟩ := P.coord_one v y
    apply hn
    apply h.coord_ext (v := v) x y (P.coord v x i)
    intro m
    have e := (v.abs.eq_zero).mp (((hle m i).trans h0).antisymm (v.abs.nonneg _))
    rwa [wedge,hi,mul_one,sub_eq_zero] at e
  have hu : r ≤ 1 := by
    refine (NA.sub hv ..).trans ?_
    rw [map_mul,map_mul]
    exact max_le (_root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (P.abs_coord v hv ..)) (P.abs_coord v hv ..))
      (_root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (P.abs_coord v hv ..)) (P.abs_coord v hv ..))
  let A := v.abs (P.normalizer v x ^ P.very)
  let B := v.abs (P.normalizer v y ^ P.very)

  have ha : 0 < A := v.abs.pos (pow_ne_zero _ (P.normalizer_ne v x))
  have hb : 0 < B := v.abs.pos (pow_ne_zero _ (P.normalizer_ne v y))
  have ident (i j) :
      v.abs (P.embeddingVec x i * P.embeddingVec y j - P.embeddingVec x j * P.embeddingVec y i) =
        A*B * v.abs (P.wedge v x y i j) := by
    unfold A B
    rw [← map_mul, ← map_mul]
    apply congrArg
    simp only [P.embedding_coord v, wedge]
    ring
  rw [chord,_root_.ite_eq_right hn,contact,depth,_root_.ite_eq_right hn,Pole.contact,Pole.posPart_apply,Pole.sub_apply,
    Pole.add_apply,P.vecGrowth_eq v hv,P.vecGrowth_eq v hv,
    Pole.vecGrowth_max _ _ (mul_pos (mul_pos ha hb) hr)]
  · change exp (-(log A + log B - log (A*B*r))⁺) = r
    rw [log_mul (mul_pos ha hb).ne' hr.ne',log_mul ha.ne' hb.ne',
      sub_add_cancel_left, posPart_of_nonneg (neg_nonneg.mpr (log_nonpos hr.le hu)),
      neg_neg,exp_log hr]
  · intro ij
    rw [ident]
    exact mul_le_mul_of_nonneg_left (hle ..) (mul_pos ha hb).le
  · exact ⟨(a,b),ident a b⟩

lemma common_chart {x y} (hn : P.chord v x y < 1) :
    (P.nX v x = 1 ∧ P.nX v y = 1) ∨ (P.nY v x = 1 ∧ P.nY v y = 1) := by
  have cross (x y) (hn : P.chord v x y < 1)
      (hx : P.nX v x = 1) (hx' : v.abs (P.nY v x) < 1) (hy : P.nY v y = 1) : False := by
    have hw := ((h.chord_formula hv x y).1 P.vx P.vy).trans_lt hn
    rw [wedge,P.coord_vx,P.coord_vy,P.coord_vy,P.coord_vx,hx,hy,one_pow,mul_one] at hw
    rw [NA.sub_eq hv, map_one] at hw
    · exact (lt_irrefl _ hw)
    rw [map_mul,map_pow,map_pow,map_one]
    exact (mul_le_of_le_one_right (pow_nonneg (v.abs.nonneg _) _)
      (pow_le_one₀ (v.abs.nonneg _) (P.abs_nX v y))).trans_lt
      (pow_lt_one₀ (v.abs.nonneg _) hx' P.very_pos.ne')
  rcases P.chart v x with hx | ⟨hx,hx'⟩ <;>
    rcases P.chart v y with hy | ⟨hy,hy'⟩
  · exact .inr ⟨hx,hy⟩
  · exact (cross y x (by rwa [chord_symm]) hy hy' hx).elim
  · exact (cross x y hn hx hx' hy).elim
  · exact .inl ⟨hx,hy⟩

lemma lip_coord (x y m) :
    v.abs (P.coord v x m - P.coord v y m) ≤ P.chord v x y := by
  by_cases hn : P.chord v x y < 1
  · obtain ⟨i,hi,hj⟩ : ∃ i, P.coord v x i = 1 ∧ P.coord v y i = 1 := by
      rcases h.common_chart hv hn with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨P.vx,by simp [P.coord_vx,hx,hy]⟩
      · exact ⟨P.vy,by simp [P.coord_vy,hx,hy]⟩
    simpa [wedge,hi,hj] using (h.chord_formula hv x y).1 m i
  · exact (NA.sub hv ..).trans ((max_le (P.abs_coord v hv ..)
      (P.abs_coord v hv ..)).trans (not_lt.mp hn))

lemma pad {x y} (hn : P.chord v x y < 1) (j : ℕ) :
    ∃ s, P.At j s ∧ P.WholeAt v s ∧ P.nVal v j x s = 1 ∧ P.nVal v j y s = 1 := by
  rcases h.common_chart hv hn with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact ⟨_, P.at_X_pow j, (P.whole_uMon v _).pow hv _,
      by simp [nVal_X_pow,hx,hy]⟩
  · exact ⟨_, P.at_Y_pow j, (P.whole_uMon v _).pow hv _,
      by simp [nVal_Y_pow,hx,hy]⟩


lemma lipschitz {k : ℕ} {s : P.USec} (hs : P.At k s) (hw : P.WholeAt v s)
    (x y) : v.abs (P.nVal v k x s - P.nVal v k y s) ≤ P.chord v x y := by
  by_cases hn : P.chord v x y < 1
  swap
  · exact (NA.sub hv ..).trans ((max_le (P.nVal_le_one v x hv hs hw)
      (P.nVal_le_one v y hv hs hw)).trans (not_lt.mp hn))
  let f (k) := P.nVal v k x - P.nVal v k y
  let d := P.chord v x y
  have d0 : 0 ≤ d := P.chord_nonneg ..
  have lift {k} {s : P.USec} (hs : P.At k s) (hw : P.WholeAt v s)
      (hm : ∀ m : P.HMon k, v.abs (f k (P.uMon m.1)) ≤ d) :
      v.abs (f k s) ≤ d :=
    (hs.linear_le _ _ d0 hm).trans (mul_le_of_le_one_right d0 (hw.l1_le hv))
  have small {k} (hk : k ≤ P.very) {s : P.USec} (hs : P.At k s) (hw : P.WholeAt v s) :
      v.abs (f k s) ≤ d := by
    let j := P.very - k
    obtain ⟨r,hr,hrw,hx,hy⟩ := h.pad hv hn j
    have eq : P.very = k + j := by unfold j; omega
    have at' : P.At P.very (s*r) := by rw [eq]; exact hs.times hr
    have g := lift at' (hw.mul hv hrw) (h.lip_coord hv x y)
    unfold f at g
    rwa [eq,LinearMap.sub_apply,nVal_mul,nVal_mul,hx,hy,mul_one,mul_one] at g
  have hx : v.abs (P.nX v x - P.nX v y) ≤ d :=
    small P.very_pos P.pure_uX (P.whole_uMon v _)
  have hy : v.abs (P.nY v x - P.nY v y) ≤ d :=
    small P.very_pos P.pure_uY (P.whole_uMon v _)
  have hg (g) : v.abs (P.nG v x g - P.nG v y g) ≤ d :=
    small (le_trans (Finset.le_sup (Finset.mem_univ _)) (by unfold very; omega))
      (P.pure_uGen g) (P.whole_uMon v _)
  apply lift hs hw
  intro m
  rw [LinearMap.sub_apply,nVal_uMon,nVal_uMon,mul_assoc,mul_assoc]
  apply NA.mul_sub hv (P.abs_nG v x hv _) _ (hg _)
  · refine NA.mul_sub hv ?_ ?_ (NA.pow_sub hv (P.abs_nX ..) (P.abs_nX ..) hx _)
      (NA.pow_sub hv (P.abs_nY ..) (P.abs_nY ..) hy _)
    · rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) (P.abs_nX ..)
    · rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) (P.abs_nY ..)

  · rw [map_mul,map_pow,map_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (v.abs.nonneg _) _)
      (pow_le_one₀ (v.abs.nonneg _) (P.abs_nX ..))).trans (pow_le_one₀ (v.abs.nonneg _) (P.abs_nY ..))

lemma tight (x y : P.Point) :
    ∃ s : P.USec, P.At P.very s ∧ P.WholeAt v s ∧ P.uVal x s = 0 ∧
      v.abs (P.nVal v P.very y s) = P.chord v x y := by
  obtain ⟨a,b,e⟩ := (h.chord_formula hv x y).2
  refine ⟨_, ((Grid.uMon_pure b).smul (P.coord v x a)).sub ((Grid.uMon_pure a).smul (P.coord v x b)),
    ((P.whole_uMon v _).smul (P.abs_coord v hv ..)).sub hv
      ((P.whole_uMon v _).smul (P.abs_coord v hv ..)), ?_, ?_⟩
  · rw [← P.nVal_eq_zero v P.very,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      ← coord, ← coord,mul_comm,sub_self]
  · rw [map_sub,map_smul,map_smul]
    exact e

lemma metricLaws : P.MetricLaws v where
  nonarch := hv
  symm x y := by rw [contact,depth_symm]; rfl
  ultra x y z := by
    obtain ⟨s,hs,hw,h0,e⟩ := h.tight hv x z
    have hx := h.lipschitz hv hs hw x y
    have hz := h.lipschitz hv hs hw y z
    rw [NA.flip, (P.nVal_eq_zero ..).mpr h0, sub_zero] at hx
    rw [← e, ← sub_sub_cancel (P.nVal v P.very y s) (P.nVal v P.very z s)]
    exact (NA.sub hv ..).trans (max_le_max hx hz)
  whole hs hw x := P.nVal_le_one v x hv hs hw
  lip := h.lipschitz hv
  separate := h.tight hv
  pad x k := by
    obtain ⟨s,hs,hw,h0,_⟩ := h.pad hv (x := x) (y := x) (by simp) k
    exact ⟨s,hs,hw,h0⟩

end IsFull
end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
