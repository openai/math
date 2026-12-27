module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Guard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Filter Function
open scoped Classical
variable {K : Type}
variable {v : AbsPlace}

variable {Q : Fn K}

theorem Regular.lip (h : Regular Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v z, ball v z → ∀ w, ball v w →
      ∀ δ : ℝ, 0 ≤ δ → (∀ i, v.abs (z i - w i) ≤ δ) →
      v.abs (Q z - Q w) ≤ C*δ := by
  induction h with
  | const c => exact ⟨0,le_rfl,by simp⟩
  | coord i => exact ⟨1,zero_le_one,fun _ _ _ _ _ _ _ k => by simpa using k i⟩
  | add _ _ a b =>
    obtain ⟨A,hA,a⟩ := a
    obtain ⟨B,hB,b⟩ := b
    refine ⟨_,add_nonneg hA hB,fun v z hz w hw δ hδ k => ?_⟩
    rw [add_sub_add_comm,add_mul]
    exact (v.abs.add_le ..).trans (add_le_add (a v z hz w hw δ hδ k) (b v z hz w hw δ hδ k))
  | @mul f g hf hg a b =>
    obtain ⟨A,hA,a⟩ := a
    obtain ⟨B,hB,b⟩ := b
    obtain ⟨X,hX,x⟩ := hf.bound
    obtain ⟨Y,hY,y⟩ := hg.bound
    refine ⟨Y*A+X*B,by positivity,fun v z hz w hw δ hδ k => ?_⟩
    rw [show _ - _ = g z * (f z - f w) + f w * (g z - g w) by ring,
      add_mul,mul_assoc,mul_assoc]
    apply (v.abs.add_le ..).trans
    rw [map_mul,map_mul]
    exact add_le_add
      (mul_le_mul (y v z hz) (a v z hz w hw δ hδ k) (v.abs.nonneg _) hY)
      (mul_le_mul (x v w hw) (b v z hz w hw δ hδ k) (v.abs.nonneg _) hX)

open Polynomial


theorem Regular.line (h : Regular Q) :
    ∃ d : ℕ, ∀ a b : Param K, ∃ p : Qbar[X], p.natDegree ≤ d ∧ ∀ t,
      Q (fun i => a i + t*b i) = p.eval t := by
  induction h with
  | const c => exact ⟨0,fun _ _ => ⟨C c,by simp⟩⟩
  | coord i =>
    refine ⟨1,fun a b => ⟨C (a i) + X*C (b i),?_,fun _ => by rw [eval_add,eval_mul,eval_X,eval_C,eval_C]⟩⟩
    exact (natDegree_add_le ..).trans (max_le (by simp)
      ((natDegree_mul_C_le ..).trans (by simp)))
  | add _ _ h k =>
    obtain ⟨d,h⟩ := h
    obtain ⟨e,k⟩ := k
    refine ⟨max d e,fun a b => ?_⟩
    obtain ⟨p,hp,f⟩ := h a b
    obtain ⟨q,hq,g⟩ := k a b
    exact ⟨_,(natDegree_add_le ..).trans (max_le_max hp hq),by simp [f,g]⟩
  | mul _ _ h k =>
    obtain ⟨d,h⟩ := h
    obtain ⟨e,k⟩ := k
    refine ⟨d+e,fun a b => ?_⟩
    obtain ⟨p,hp,f⟩ := h a b
    obtain ⟨q,hq,g⟩ := k a b
    exact ⟨_,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [f,g]⟩

theorem abv_diff (v : AbsPlace) (x y : Qbar) :
    v.abs x ≤ v.abs y + v.abs (x-y) := by
  simpa using v.abs.add_le y (x-y)

theorem abv_sub (v : AbsPlace) (x y : Qbar) :
    v.abs (x-y) ≤ v.abs x + v.abs y := by
  simpa [sub_eq_add_neg] using v.abs.add_le x (-y)


private theorem gap (v : AbsPlace) {e : ℝ} (he : 0 < e) (s : Multiset Qbar)
    {l r : ℝ} (h : 2 ^ s.card * e ≤ r-l) :
    ∃ a, l ≤ a ∧ a+e ≤ r ∧ ∀ x ∈ s, v.abs x ≤ a ∨ a+e ≤ v.abs x := by
  induction s using Multiset.induction_on generalizing l r with
  | empty => simp at h; exact ⟨l,le_rfl,by linarith,by simp⟩
  | @cons x s ih =>
    rw [Multiset.card_cons,pow_succ] at h
    have : 0 < (2:ℝ)^s.card * e := by positivity
    rcases le_total (v.abs x) ((l+r)/2) with k|k
    · obtain ⟨a,ha,b,p⟩ := ih (l := (l+r)/2) (r := r) (by linarith)
      exact ⟨a,by linarith,b,Multiset.forall_mem_cons.mpr ⟨.inl (k.trans ha),p⟩⟩
    obtain ⟨a,ha,b,p⟩ := ih (l := l) (r := (l+r)/2) (by linarith)
    exact ⟨a,ha,by linarith,Multiset.forall_mem_cons.mpr ⟨.inr (b.trans k),p⟩⟩

private theorem eval_compare {p : Qbar[X]} {a b : Qbar} {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ x ∈ p.roots, v.abs (a-x) ≤ v.abs (b-x) * c) :
    v.abs (p.eval a) ≤ v.abs (p.eval b) * c^p.roots.card := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots,(IsAlgClosed.splits p).eval_eq_prod_roots b,
    map_mul,map_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (v.abs.nonneg _)
  generalize p.roots = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    obtain ⟨hx,k⟩ := Multiset.forall_mem_cons.mp h
    simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,Multiset.card_cons,pow_succ']
    rw [mul_mul_mul_comm _ _ c]
    exact mul_le_mul hx (ih k) (v.abs.nonneg _) (mul_nonneg (v.abs.nonneg _) (by linarith))


private theorem annulus {δ r : ℝ} (pos : 0 < δ) (hr : 0 < r) (one : r ≤ 1) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : AbsPlace) (p : Qbar[X]), p.natDegree ≤ d →
      δ ≤ v.abs (p.eval 1) → ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ r ∧ ∀ t,
        a < v.abs t → v.abs t < b → c ≤ v.abs (p.eval t) := by
  let e := r / 2^d
  have he : 0 < e := by positivity
  let C := 6 / e + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  have Cpos := zero_lt_one.trans_le hC
  refine ⟨δ/C^d,by positivity,fun v p hp l => ?_⟩
  have n := (card_roots' p).trans hp
  obtain ⟨y,y0,yr,k⟩ := gap v he p.roots (l := 0) (r := r) (by
    rw [sub_zero]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) n) he.le).trans
    exact (mul_div_cancel₀ _ (by positivity)).le)
  refine ⟨y+e/3,y+2*e/3,by linarith,by linarith,by linarith,fun t a b => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  refine (l.trans (eval_compare hC ?_)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC n) (v.abs.nonneg _))
  intro x hx
  have: e/3 ≤ v.abs (t-x) := by
    rcases k x hx with h|h
    · linarith [abv_diff v t x]
    rw [v.abs.map_sub]
    linarith [abv_diff v x t]
  apply (v.abs.sub_le 1 t x).trans
  unfold C
  rw [mul_add,mul_one]
  gcongr
  apply (abv_sub ..).trans
  rw [map_one,← mul_div_assoc,le_div_iff₀ he]
  nlinarith


theorem scalar_lower {x : Qbar} (ne : x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : AbsPlace, δ ≤ v.abs x := by
  obtain ⟨_,⟨v,rfl⟩,h⟩ := (AbsPlace.finite_range_abs x).exists_minimal (Set.range_nonempty _)
  exact ⟨_,v.abs.pos_iff.mpr ne,fun w => le_of_not_gt (fun lt => lt.not_ge (h (Set.mem_range_self w) lt.le))⟩

@[expose] def Anchor (Q : Fn K) :=
  ∃ z, (∀ i, circle (z i)) ∧ Q z ≠ 0

/-- Continue a bound across the guard hypersurface by a circle in a transverse line. -/
theorem through_bad (reg : Regular Q) (h : Anchor Q)
    {ρ R : ℝ} (lo : 0 ≤ ρ) (lt : ρ < R) (hi : R ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : AbsPlace), v.IsArch → ∀ f : Fn K, Regular f → ∀ b : ℝ,
      (∀ z, (∀ i, v.abs (z i) ≤ R) → c ≤ v.abs (Q z) → v.abs (f z) ≤ b) →
      ∀ w, (∀ i, v.abs (w i) ≤ ρ) → v.abs (f w) ≤ b := by
  obtain ⟨a,ha,ne⟩ := h
  obtain ⟨δ,pos,safe⟩ := scalar_lower ne
  obtain ⟨d,hd⟩ := reg.line
  obtain ⟨c,hc,good⟩ := annulus pos (show 0 < (R-ρ)/2 by linarith) (by linarith) d
  refine ⟨_,hc,fun v hv f hf b known w hw => ?_⟩
  obtain ⟨q,hq,eq⟩ := hd w (a-w)
  obtain ⟨_,line⟩ := hf.line
  obtain ⟨p,-,ep⟩ := line w (a-w)
  obtain ⟨l,r,hl,hr,kr,test⟩ := good v q hq (by rw [← eq]; simpa using safe v)
  have k t (h : l < v.abs t) (k : v.abs t < r) : v.abs (p.eval t) ≤ b := by
    rw [← ep]
    refine known _ (fun i => ?_) (by rw [eq]; exact test t h k)
    apply (v.abs.add_le ..).trans
    rw [map_mul,Pi.sub_apply]
    have u := abv_sub v (a i) (w i)
    rw [(ha i).unit] at u
    nlinarith [hw i,v.abs.nonneg t]
  simpa [coeff_zero_eq_eval_zero,← ep] using circle_read hv hl hr k 0


theorem circle_sum {x y} (hx : circle x) (hy : circle y) : small (x+y) := by
  intro v
  split
  · exact (v.abs.add_le ..).trans (by rw [hx.unit,hy.unit]; norm_num)
  · rename_i hv
    exact (AbsPlace.nonarch hv ..).trans (by rw [hx.unit,hy.unit]; simp)

private theorem two_units (z : ℂ) (h : ‖z‖ ≤ 1) :
    ∃ x y : ℂ, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ x+y = z := by
  let w := Complex.exp ((Real.arccos (‖z‖/2) : ℂ) * Complex.I)
  let d := Complex.exp (z.arg * Complex.I)
  refine ⟨w*d, starRingEnd ℂ w*d, by simp [w,d],by simp [w,d],?_⟩
  rw [← add_mul,Complex.add_conj]
  unfold w
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos (by linarith [_root_.norm_nonneg z]) (by linarith),
    mul_div_cancel₀ _ (by norm_num)]
  exact z.norm_mul_exp_arg_mul_I

private theorem sun_net {δ : ℝ} (pos : 0 < δ) :
    ∃ S : Finset Qbar, (∀ z ∈ S, small z) ∧ ∀ (v : AbsPlace), v.IsArch →
      ∀ w, v.abs w ≤ 1 → ∃ z ∈ S, v.abs (w-z) ≤ δ := by
  obtain ⟨n,h⟩ := exists_nat_gt (2 * Real.pi / δ)
  have pn : 0 < (n:ℝ) := lt_trans (by positivity) h
  have hn : 0 < n := by exact_mod_cast pn
  let T := nthRootsFinset n (1 : Qbar)
  have circleT z (hz : z ∈ T) : circle z := ⟨n,hn,(mem_nthRootsFinset hn _).mp hz⟩
  refine ⟨image₂ (·+·) T T, ?_, fun v hv w hw => ?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_image₂.mp hz
    exact circle_sum (circleT _ hx) (circleT _ hy)
  obtain ⟨σ,hσ⟩ := hv.exists_complex

  let e := σ.toRingHom
  have he (a) : ‖e a‖ = v.abs a := hσ a
  obtain ⟨x,y,hx,hy,f⟩ := two_units (e w) ((he w).trans_le hw)
  obtain ⟨a,ha,k⟩ := net_cover e hn (a := 1) (by simp) x hx
  obtain ⟨b,hb,l⟩ := net_cover e hn (a := 1) (by simp) y hy
  refine ⟨_,mem_image₂_of_mem ha hb,?_⟩
  rw [← he,map_sub,← f,map_add,add_sub_add_comm]
  apply (norm_add_le ..).trans
  apply (add_le_add k l).trans
  rw [← two_mul,← mul_div_assoc,div_le_iff₀ pn,mul_comm δ]
  exact ((div_lt_iff₀ pos).mp h).le


theorem sun [Fintype K] [DecidableEq K] (reg : Regular Q)
    {R S c δ : ℝ} (lt : R < S) (room : S ≤ 1) (pos : 0 < c) (hδ : 0 < δ) :
    ∃ A : Finset (Param K), (∀ z ∈ A, ∀ i, small (z i)) ∧
      ∀ (v : AbsPlace), v.IsArch → ∀ w, (∀ i, v.abs (w i) ≤ R) → c ≤ v.abs (Q w) →
        ∃ z ∈ A, (∀ i, v.abs (z i) ≤ S) ∧ c/2 ≤ v.abs (Q z) ∧
          ∀ i, v.abs (w i - z i) ≤ δ := by
  obtain ⟨C,hC,lip⟩ := reg.lip
  let d := min δ (min (S-R) (c/2/(C+1)))
  have : 0 < S-R := by linarith
  have pd : 0 < d := by unfold d; positivity
  obtain ⟨T,hT,net⟩ := sun_net pd
  refine ⟨Fintype.piFinset (fun _ => T),
    fun z hz i => hT _ (Fintype.mem_piFinset.mp hz i),fun v hv w hw h => ?_⟩
  have bw : ball v w := fun i => (hw i).trans (lt.le.trans room)
  choose z hz near using fun i => net v hv _ (bw i)
  have bz (i) : v.abs (z i) ≤ S := by
    apply (abv_diff v _ (w i)).trans
    rw [v.abs.map_sub]
    have : d ≤ S-R := min_le_of_right_le (min_le_left ..)
    linarith [hw i,near i]
  refine ⟨z,Fintype.mem_piFinset.mpr hz,bz,?_,fun i => (near i).trans (min_le_left ..)⟩
  have l := lip v w bw z (fun i => (bz i).trans room) d pd.le near
  have : d ≤ c/2/(C+1) := min_le_of_right_le (min_le_right ..)
  rw [le_div_iff₀ (by positivity)] at this
  linarith [abv_diff v (Q w) (Q z)]


private theorem few_bad (hv : ¬v.IsArch) {T : Finset Qbar}
    (u : ∀ z ∈ T, v.abs z = 1) (sep : ∀ z ∈ T, ∀ w ∈ T, z ≠ w → v.abs (z-w) = 1)
    {p : Qbar[X]} {z : Qbar} (hz : v.abs z ≤ 1) {δ} (safe : δ ≤ v.abs (p.eval z))
    (h : ∀ w ∈ T, v.abs (p.eval w) < δ) : T.card ≤ p.natDegree := by
  by_contra! big
  obtain ⟨w,hw,k⟩ := exists_max_image T (fun w => v.abs (p.eval w))
    (card_pos.mp ((Nat.zero_le _).trans_lt big))
  apply (h _ hw).not_ge
  apply safe.trans
  rw [eval_eq_sum,sum_def]
  apply AbsPlace.abs_sum_le_of_not_isArch hv (v.abs.nonneg _)
  intro i _
  rw [map_mul,map_pow]
  apply (mul_le_of_le_one_right (v.abs.nonneg _)
    (pow_le_one₀ (v.abs.nonneg _) hz)).trans
  apply residue_read hv u sep (L := 1) (by simpa) (v.abs.nonneg _)
  intro w hw j hj
  simpa [show j = 0 by omega] using k w hw

private theorem regular_few [DecidableEq K] (reg : Regular Q) :
    ∃ d : ℕ, ∀ (v : AbsPlace), ¬v.IsArch → ∀ T : Finset Qbar, (∀ z ∈ T, v.abs z = 1) →
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → v.abs (z-w) = 1) →
      ∀ i (x : Param K), v.abs (x i) ≤ 1 → ∀ δ, δ ≤ v.abs (Q x) →
        #{w ∈ T | v.abs (Q (update x i w)) < δ} ≤ d := by
  obtain ⟨d,h⟩ := reg.line
  refine ⟨d,fun v hv T u sep i x hi δ safe => ?_⟩
  obtain ⟨p,hp,h⟩ := h (update x i 0) (Pi.single i 1)
  have eq w : Q (update x i w) = p.eval w := by
    rw [← h]
    congr 1
    ext j
    rcases eq_or_ne j i with rfl|ne
    · simp
    · simp [ne]
  refine (few_bad hv (fun _ hw => u _ (mem_filter.mp hw).1)
    (fun _ hw _ hz => sep _ (mem_filter.mp hw).1 _ (mem_filter.mp hz).1) hi
    (δ := δ) ?_ ?_).trans hp
  · rwa [← eq,update_eq_self]
  · intro w hw; rw [← eq]; exact (mem_filter.mp hw).2


private theorem moon_net (n : ℕ) :
    ∃ S : Finset Qbar, (∀ z ∈ S, circle z) ∧ ∀ (v : AbsPlace), ¬v.IsArch →
      ∃ T ⊆ S, n ≤ T.card ∧ (∀ z ∈ T, v.abs z = 1) ∧
        (∀ z ∈ T, ∀ w ∈ T, z ≠ w → v.abs (z-w) = 1) := by
  let T m := nthRootsFinset (m+1) (1 : Qbar)
  have eq m z (hz : z ∈ T m) := (mem_nthRootsFinset (Nat.zero_lt_succ _) _).mp hz
  have c m z hz : circle z := ⟨_,Nat.zero_lt_succ _,eq m z hz⟩
  refine ⟨T n ∪ T (n+1), fun z hz =>
    (mem_union.mp hz).elim (c _ z) (c _ z), fun v hv => ?_⟩
  have ex : ∃ m ≥ n, T m ⊆ T n ∪ T (n+1) ∧ 1 ≤ v.abs ↑(m+1) := by
    rcases le_or_gt 1 (v.abs ↑(n+1)) with h|h
    · exact ⟨n,le_rfl,subset_union_left,h⟩
    refine ⟨n+1,Nat.le_succ _,subset_union_right,?_⟩
    have k := AbsPlace.nonarch hv ↑(n+1+1) (-↑(n+1))
    rw [v.abs.map_neg, Nat.cast_add, Nat.cast_one, add_comm _ 1, add_neg_cancel_right,
      map_one, add_comm 1, ← Nat.cast_succ] at k
    exact (le_max_iff.mp k).resolve_right h.not_ge
  obtain ⟨m,nm,hT,hm⟩ := ex
  refine ⟨_,hT,by unfold T; rw [net_card (Nat.zero_lt_succ _) one_ne_zero]; omega,
    fun z hz => (c _ _ hz).unit v,fun z hz w hw ne => ?_⟩
  have uz := (c _ _ hz).unit v
  have uw := (c _ _ hw).unit v
  refine le_antisymm ?_ ?_
  · simpa [uz,uw,sub_eq_add_neg] using AbsPlace.nonarch hv z (-w)
  have k := net_sep hm uz uw ((eq _ _ hz).trans (eq _ _ hw).symm) ne
  rwa [le_antisymm (AbsPlace.abs_natCast_le_one hv _) hm,one_mul] at k


variable [Fintype K] [DecidableEq K]

/-- Finite cloud contains a whole good residue grid. -/
theorem moon (reg : Regular Q) (J : ℕ) :
    ∃ A : Finset (Param K), (∀ z ∈ A, ∀ i, small (z i)) ∧
      ∀ (v : AbsPlace), ¬v.IsArch → ∀ a, ball v a →
        ∃ Z : K → Finset Qbar, (∀ i, (Z i).card = J) ∧ Residue v Z ∧
          ∀ z, (∀ i, z i ∈ Z i) → z ∈ A ∧ v.abs (Q a) ≤ v.abs (Q z) := by
  obtain ⟨d,few⟩ := regular_few reg
  obtain ⟨S,hS,net⟩ := moon_net (J + (J+1)^Fintype.card K * d)
  refine ⟨Fintype.piFinset (fun _ => S),
    fun z hz i => (hS _ (Fintype.mem_piFinset.mp hz i)).small,
    fun v hv a ha => ?_⟩
  obtain ⟨T,hT,big,u,sep⟩ := net v hv
  let δ := v.abs (Q a)
  suffices ∀ F : Finset K, ∃ Z : K → Finset Qbar, (∀ i ∈ F, (Z i).card = J ∧ Z i ⊆ T) ∧
      (∀ i ∉ F, Z i = {a i}) ∧ ∀ z ∈ Fintype.piFinset Z, δ ≤ v.abs (Q z) by
    obtain ⟨Z,h,_,safe⟩ := this univ
    simp only [mem_univ,true_implies] at h
    exact ⟨Z,fun i => (h i).1,⟨fun i _ hz => u _ ((h i).2 hz),
      fun i _ hz _ hw => sep _ ((h i).2 hz) _ ((h i).2 hw)⟩,
      fun z hz => ⟨Fintype.mem_piFinset.mpr (fun i => hT ((h i).2 (hz i))),
        safe z (Fintype.mem_piFinset.mpr hz)⟩⟩
  intro F
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨fun i => {a i},by simp,by simp,fun z hz => ?_⟩
    rw [show z = a from funext fun i => mem_singleton.mp (Fintype.mem_piFinset.mp hz i)]
  | insert i F hi ih =>
    obtain ⟨Z,h,e,safe⟩ := ih
    let P := Fintype.piFinset Z
    have bound : P.card ≤ (J+1)^Fintype.card K := by
      rw [Fintype.card_piFinset]
      apply prod_le_pow_card
      intro j _
      by_cases hj : j ∈ F
      · rw [(h j hj).1]; omega
      · simp [e j hj]

    let bad := P.biUnion (fun z => {w ∈ T | v.abs (Q (update z i w)) < δ})
    have bd : bad.card ≤ (J+1)^Fintype.card K * d := by
      apply le_trans _ (Nat.mul_le_mul_right d bound)
      apply card_biUnion_le_card_mul
      intro z hz
      have k := Fintype.mem_piFinset.mp hz i
      rw [e i hi,mem_singleton] at k
      exact few v hv T u sep i z (by rw [k]; exact ha i) δ (safe z hz)
    have room : J ≤ (T \ bad).card := by
      rw [card_sdiff]
      have : (bad ∩ T).card ≤ bad.card := card_le_card inter_subset_left
      omega
    obtain ⟨B,hB,cB⟩ := exists_subset_card_eq room
    refine ⟨update Z i B,fun j hj => ?_,fun j hj => ?_,fun z hz => ?_⟩
    · rcases mem_insert.mp hj with rfl|hj
      · rw [update_self]; exact ⟨cB,hB.trans sdiff_subset⟩
      · rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]; exact h j hj
    · simp at hj
      rw [update_of_ne hj.1,e j hj.2]
    rw [Fintype.mem_piFinset] at hz
    have p : update z i (a i) ∈ P := by
      refine Fintype.mem_piFinset.mpr (fun j => ?_)
      rcases eq_or_ne j i with rfl|ne
      · simp [e _ hi]
      · simpa [ne] using hz j
    obtain ⟨t,n⟩ := mem_sdiff.mp (hB (show z i ∈ B by simpa using hz i))
    exact le_of_not_gt fun lt => n (mem_biUnion.mpr ⟨_,p,mem_filter.mpr ⟨t,by simpa⟩⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
