module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage.Jets


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage

open Finset Function
variable {K : Type} [Fintype K] [DecidableEq K] {P : K → Pencil}
variable {x s : Sec P} {w : K → ℕ} {p : Pt P}

section Specialize

@[expose] def lineThrough (p : Pt P) (i : K) : Sec P →ₐ[Qbar] (P i).USec :=
  AlgHom.ofLinearMap (axis (trows p 0) i)
    (Sec.incl_injective P i (by rw [incl_axis,map_one,map_one]))
    (fun _ _ => Sec.incl_injective P i (by rw [map_mul (Sec.incl P i),incl_axis,incl_axis,incl_axis,map_mul]))

theorem incl_line (p : Pt P) (i) (s : Sec P) :
    Sec.incl P i (lineThrough p i s) = rest (univ.erase i) p s :=
  incl_axis ..

theorem line_pure (hx : x.Pure w) (p : Pt P) (i) :
    (lineThrough p i x).Pure (fun _ => w i) :=
  axis_pure hx _ _

theorem axial (p : Pt P) (i) (z) (n) (s : Sec P) :
    see (trows (update p i z) (Pi.single i n)) s =
      trow (P i) z n (lineThrough p i s) := by
  rw [see_one_axis (i := i) (r := trows p 0) (by simp +contextual [trows])]
  rw [trows,update_self,Pi.single_eq_same]
  rfl

theorem point_update (p : Pt P) (i) (z) (s : Sec P) :
    ptEval (update p i z) s = (P i).uVal z (lineThrough p i s) := by
  simpa [trow_zero,see_zero] using axial p i z 0 s

theorem line_live (live : ptEval p x ≠ 0) (i) : lineThrough p i x ≠ 0 := by
  intro h
  apply live
  rw [← update_eq_self i p,point_update,h,map_zero]

end Specialize

section Weighted

variable {b : K → ℕ} {d o : ℕ}

/-- Weighted orders after dividing, for a unique lead term. -/
theorem high.div {k : K → ℕ} (h : high p b (x*s) (d+o))
    (wt : (∑ j, b j * k j) = o)
    (lead : ∀ n, (∑ j, b j * n j) ≤ o → (see (trows p n) x ≠ 0 ↔ n = k)) :
    high p b s d := by
  let v (n : K → ℕ) := ∑ j, b j * n j
  intro n hn
  induction hv : v n using Nat.strong_induction_on generalizing n with
  | h t ih =>
    have add (m n) : v (m+n) = v m + v n := by simp [v,mul_add,sum_add_distrib]
    change v k = o at wt
    change v n < _ at hn
    have H := h (k+n) (show v (k+n) < _ by rw [add,wt]; omega)
    rw [see_convolution,sum_eq_single_of_mem (fun j => (k j, n j)) (by simp)] at H
    · exact (mul_eq_zero.mp H).resolve_left ((lead k wt.le).mpr rfl)
    intro a ha ne
    let m j := (a j).1
    let l j := (a j).2
    have e : m+l = k+n :=
      funext fun j => mem_antidiagonal.mp (Fintype.mem_piFinset.mp ha j)
    have mk : m ≠ k := by
      intro hk
      rw [hk,add_right_inj] at e
      exact ne (by rw [← hk,← e])
    rcases le_or_gt (v m) o with h|h
    · exact mul_eq_zero_of_left (not_not.mp ((lead m h).not.mpr mk)) _
    · have z := congrArg v e
      rw [add,add] at z
      rw [ih (v l) (by omega) l (show v l < d by omega) rfl,mul_zero]

/-- Weights making the axial Taylor term dominant. -/
@[expose] def tilt (i : K) (o : ℕ) (j : K) : ℕ := if j = i then 1 else o+1

variable {i : K} {z : (P i).Point}

theorem high.peel (e : ℕ)
    (h : high (update p i z) (tilt i o) (x^e*s) (d+e*o))
    (ord : (lineThrough p i x).order () z = (o : ℕ∞)) :
    high (update p i z) (tilt i o) s d := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',mul_assoc,Nat.succ_mul,← add_assoc] at h
    apply ih
    apply h.div (k := Pi.single i o)
    · rw [sum_eq_single_of_mem i (mem_univ i) (by simp +contextual)]
      simp [tilt]
    intro n hn
    have lt (j) : tilt i o j * n j ≤ o :=
      (single_le_sum (by intros; exact Nat.zero_le _) (mem_univ j)).trans hn
    have hi : n i ≤ o := by simpa [tilt] using lt i
    have he : n = Pi.single i (n i) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      rw [Pi.single_eq_of_ne h]
      by_contra! ne
      have hh := Nat.mul_le_mul_left (o+1) (Nat.one_le_iff_ne_zero.mpr ne)
      rw [mul_one] at hh; exact (lt j).not_gt (by rw [tilt,_root_.ite_eq_right h]; exact hh)
    constructor
    · intro hh
      rcases hi.eq_or_lt with e|e
      · rwa [e] at he
      rw [he,axial] at hh
      exact (hh (le_order_trow.mp ord.ge _ e)).elim
    intro e
    rw [e,axial]
    rw [(P i).order_unit] at ord
    simpa [ord,trow] using PowerSeries.coeff_order
      (show (P i).uExpansion z (lineThrough p i x) ≠ 0 from
        fun h => by simp [h] at ord)

end Weighted
/-- The divisor test data used on a finite grid. -/
@[expose] def Tilted (x s : Sec P) (p : Pt P) (m : ℕ) : Prop :=
  ∀ i z, let o := (lineThrough p i x).zeros z
    high (update p i z) (tilt i o) s (m*o)

variable {L N : ℕ}

private def wide (x s : Sec P) (p : Pt P) (L N : ℕ) : Prop :=
  ∀ i z, box (update p i z)
    (update (fun _ => L) i ((1+N)*(lineThrough p i x).zeros z)) s = 0

private theorem peel {m e : ℕ} (hx : x.Pure w) (live : ptEval p x ≠ 0)
    (hN : Fintype.card K * L < N) (lt : e < m)
    (test : Tilted x (x^e*s) p (m+3*N)) :
    wide x s p L N := by
  intro i z
  let o := (lineThrough p i x).zeros z
  have hi : high (update p i z) (tilt i o) s ((1+3*N)*o) := by
    apply high.peel e (x := x) _ ((line_pure hx p i).zeros_eq (line_live live i) z).symm
    intro n hn
    apply test i z n
    apply hn.trans_le
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [← map_zero (box _ _),box_eq]
  intro n hn
  rw [map_zero]
  apply hi n
  have hi : n i < (1+N)*o := by simpa [o] using hn i
  rw [← add_sum_erase _ _ (mem_univ i),show tilt i o i = 1 by simp [tilt],one_mul]

  have ho : 1 ≤ o := Nat.pos_of_ne_zero (by rintro h; simp [h] at hi)
  rw [show (1+3*N)*o = (1+N)*o + N*(o+o) by ring]
  apply add_lt_add_of_lt_of_le hi
  refine (sum_le_card_nsmul _ _ (L*(o+o)) ?_).trans ?_
  · intro j hj
    have ne := (mem_erase.mp hj).1
    rw [tilt,_root_.ite_eq_right ne,mul_comm]
    exact Nat.mul_le_mul (by simpa [ne] using (hn j).le) (by omega)
  · rw [smul_eq_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (card_le_univ _)).trans hN.le)

section Plug
variable (i : K) (z : (P i).Point)

private theorem see_put (p : Pt P) (n) (s : Sec P) :
    see (trows p n) (plug P i z s) =
      trow (P i) (p i) (n i) 1 * (P i).uVal z (axis (trows p n) i s) := by
  induction s using Sec.induction_on with
  | zero => simp
  | add _ _ a b => simp [a,b,mul_add]
  | smul _ _ h => simp [h,mul_left_comm]
  | mon m =>
    rw [plug_ofMon,map_smul,see_ofMon,axis_ofMon,← mul_prod_erase _ _ (mem_univ i),
      MMon.put_apply_self,map_smul]
    let a j (c : (P j).Mon) := trows p n j ((P j).uMon c)
    have he : (∏ j ∈ univ.erase i, a j (MMon.put P m i (P i).mOne j)) =
        ∏ j ∈ univ.erase i, a j (m j) :=
      prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
    unfold a at he
    rw [he,show (P i).uMon (P i).mOne = 1 from rfl]
    simp [trows,Pencil.uVal,tip]
    ring

private theorem pure_put (hs : s.Pure w) :
    (plug P i z s).Pure (update w i 0) := by
  let p : Pt P := update (fun j => Classical.ofNonempty) i z
  change (plug P i z s).Pure _
  have e : p i = z := update_self ..
  have h := plug_rest s ∅ p i
  rw [rest_empty,e] at h
  rw [h]
  convert rest_pure hs _ _ using 1
  funext j
  by_cases he : j = i <;> simp [he]

private theorem point_put (p : Pt P) (s : Sec P) :
    ptEval p (plug P i z s) = ptEval (update p i z) s := by
  rw [point_update,← see_zero,see_put]
  simp [trow_zero,lineThrough]

private theorem snap_put {s t : Sec P}
    (h : snap (update p i z) L s = snap (update p i z) L t) :
    snap p L (plug P i z s) = snap p L (plug P i z t) := by
  apply box_eq.mpr
  intro n hn
  have H := box_eq.mp h (update n i 0) (by
    intro j
    by_cases he : j = i
    · subst j; rw [update_self]; exact Nat.zero_le _ |>.trans_lt (hn i)
    rw [update_of_ne he]; exact hn j)
  rw [see_put,see_put]
  have e (s) : see (trows (update p i z) (update n i 0)) s =
      (P i).uVal z (axis (trows p n) i s) := by
    rw [see_one_axis (r := trows p n) (i := i) (by simp +contextual [trows])]
    simp [trows,trow_zero]
  rw [e,e] at H
  rw [H]

private theorem push_stencil (hN : Fintype.card K * L < N)
    (hp : affine (update p i z)) (x : Sec P) (w) :
    snap p L (plug P i z (x * stencil x (fill x w (univ.erase i) p) 1 N)) =
      (P i).uVal z (lineThrough p i x) ^ (1+N) • (1 : Sec P ⧸ _) := by
  let T := univ.erase i
  have e : rest T (update p i z) = rest T p :=
    rest_congr fun j hj => update_of_ne (mem_erase.mp hj).1 ..
  have he : plug P i z (rest T (update p i z) x) =
      ptEval (update p i z) x • (1 : Sec P) := by
    simpa [T,insert_erase (mem_univ i),rest_all] using plug_rest x T (update p i z) i
  have h := snap_put i z (stencil_fill hp hN x w T 1)
  rw [pow_one,map_pow (plug P i z),he,smul_pow,one_pow,map_smul,map_one,point_update,fill,e] at h
  exact h

end Plug

section Minor
open Classical
variable {c : K → ℕ} {i : K} {A : Finset (P i).Point}

/-- Divisor projection in one component: a detecting equation (resultant/minor)
from the strip obstruction to divisibility. -/
private def minor (x s : Sec P) (b : A → Qbar) : Sec P :=
  ∑ a, b a • (plug P i a.val s * ∏ z ∈ univ.erase a, plug P i z.val x)

private theorem pure_minor (hx : x.Pure w) (hs : s.Pure c) (b : A → Qbar) :
    (minor x s b).Pure (update c i 0 + (A.card-1) • update w i 0) := by
  apply Sec.pure_sum
  intro a _
  refine ((pure_put i _ hs).mul ?_).smul _
  convert Sec.pure_prod (fun (z : A) (_ : z ∈ univ.erase a) => pure_put i z hx) using 1
  simp

private theorem snap_minor (hx : x.Pure w) (hs : s.Pure (c+w))
    (full : (P i).IsFull) (hN : Fintype.card K * L < N)
    (live : ptEval p x ≠ 0) (clean : ∀ a : A,
      affine (update p i a.val) ∧ ptEval (update p i a.val) x ≠ 0)
    (high : wide x s p L N)
    (b : A → Qbar)
    (dual : ∀ q : (P i).USec, q.Pure (fun _ => c i) →
      ∑ a, b a * (P i).uVal a.val q = 0) :
    snap p L (minor x s b) = 0 := by
  let y := lineThrough p i x
  let g := stencil x (fill x w (univ.erase i) p) 1 N
  have py := line_pure hx p i
  have ny := line_live live i
  have pu : (s*g).Pure (c+(1+N) • w) := by
    rw [add_smul,one_smul,← add_assoc]
    exact hs.mul (stencil_pure hx (fill_pure hx _ _) _ _)
  let d (a : A) := ((P i).uVal a.val y)^(1+N)
  have nd (a) : d a ≠ 0 := pow_ne_zero _ (by simpa [y,point_update] using (clean a).2)
  suffices snap p L (∑ a, (b a / d a) • plug P i a.val (s*g)) = 0 by
    let r := ∏ a : A, plug P i a.val x
    rw [← zero_mul (snap p L r),← this,← map_mul,sum_mul,minor,map_sum,map_sum]
    apply sum_congr rfl
    intro a _

    have e : snap p L (plug P i a.val (x*g)) = d a • 1 :=
      push_stencil _ _ hN (clean a).1 _ _
    symm
    unfold r
    rw [← mul_prod_erase _ _ (mem_univ a),smul_mul_assoc,← mul_assoc,
      ← map_mul,show s*g*x = x*g*s by ring,map_mul (plug ..),mul_assoc,
      map_smul,map_mul,e,smul_mul_assoc,one_mul,← mul_smul,
      div_mul_cancel₀ _ (nd a),map_smul]
  rw [← map_zero (snap p L),box_eq]
  intro n hn
  obtain ⟨q,pq,eq⟩ := full (c i) _ (y^(1+N)) _
    (py.pow _) (axis_pure pu (trows p n) i) (pow_ne_zero _ ny) (by
      intro z
      have h := high i z
      have k := box_axis (s := s*g) (p := update p i z)
        (l := update (fun _ => L) i ((1+N)*y.zeros z)) (by rw [map_mul,h,zero_mul])
        (trows p n) i (by intro j hj; simp [hj]; exact ⟨_, hn j, rfl⟩)
      rw [update_self,update_self] at k
      rw [← (P i).order_unit,← (P i).order_unit,Sec.order_pow,
        ← py.zeros_eq ny z,nsmul_eq_mul,← Nat.cast_mul]
      exact k)
  rw [map_zero,map_sum,← mul_zero (trow (P i) (p i) (n i) 1),← dual q pq,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [map_smul,smul_eq_mul,see_put,eq,map_mul,map_pow]
  change _ * (_ * (_ * d a)) = _
  linear_combination
    (trow (P i) (p i) (n i) 1 * (P i).uVal a.val q) * div_mul_cancel₀ (b a) (nd a)

omit [Fintype K] [DecidableEq K] in
private theorem separate (d : ℕ) (f : A → Qbar)
    (h : ¬ ∃ q : (P i).USec, q.Pure (fun _ => d) ∧ ∀ a : A, (P i).uVal a.val q = f a) :
    ∃ b : A → Qbar,
      (∀ q : (P i).USec, q.Pure (fun _ => d) → ∑ a, b a * (P i).uVal a.val q = 0) ∧
      ∑ a, b a * f a ≠ 0 := by
  let V : Submodule Qbar (P i).USec := {
    carrier := {q | q.Pure (fun _ => d)}
    zero_mem' := Sec.pure_zero _ _
    add_mem' := Sec.Pure.add
    smul_mem' := fun _ _ hq => Sec.Pure.smul hq _
  }
  let eval := LinearMap.pi (fun a : A => ((P i).uVal a.val).toLinearMap)
  have h : f ∉ V.map eval := fun ⟨q,hq,e⟩ => h ⟨q,hq,congrFun e⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at h
  push Not at h
  obtain ⟨l,hl,ne⟩ := h
  let b a := l (Pi.single a 1)
  have eq (v : A → Qbar) : ∑ a, b a * v a = l v := by
    conv_rhs => rw [← univ_sum_single v,map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_comm,← smul_eq_mul]
    unfold b
    rw [← map_smul,← Pi.single_smul,smul_eq_mul,mul_one]
  refine ⟨b,fun q hq => (eq (eval q)).trans ((Submodule.mem_dualAnnihilator _).mp hl _ ⟨q,hq,rfl⟩),?_⟩
  rwa [eq]

private theorem point_ext {s t : Sec P} {d} (hs : s.Pure d) (ht : t.Pure d)
    (F : Patch P) (big : ∀ i, d i * (P i).deg < (F i).card)
    (h : ∀ y : ∀ i, F i, ptEval (fun i => y i) s = ptEval (fun i => y i) t) :
    s = t := by
  apply patch_ext hs ht F 1 (by simpa)
  intro p hp
  apply box_eq.mpr
  intro n hn
  rw [show n = 0 by ext i; simpa using hn i,see_zero,see_zero]
  exact h fun i => ⟨_,hp i⟩

private theorem obstruction (hx : x.Pure w) (hs : s.Pure (c+w))
    (F : Patch P) (big : ∀ i, (c+w) i * (P i).deg < (F i).card)
    (live : ∀ p, onPatch F p → ptEval p x ≠ 0)
    (h : ¬ ∃ f, Sec.Pure f c ∧ s = x*f) :
    ∃ (i : K) (b : F i → Qbar),
      (∀ q : (P i).USec, q.Pure (fun _ => c i) → ∑ a, b a * (P i).uVal a.val q = 0) ∧
      minor x s b ≠ 0 := by
  let loc (y : ∀ i, F i) : Pt P := fun i => y i
  have nz y := live (loc y) (fun i => (y i).property)
  let data y := ptEval (loc y) s / ptEval (loc y) x
  have fail : ¬ ∀ i y, ∃ q : (P i).USec, q.Pure (fun _ => c i) ∧
      ∀ a : F i, (P i).uVal a.val q = data (update y i a) := by
    intro ok
    obtain ⟨f,pf,eq⟩ := interpolate (fun i (a : F i) => trow (P i) a.val 0) c data
      (by simpa only [trow_zero] using ok)
    apply h
    refine ⟨f,pf,point_ext hs (by rw [add_comm]; exact hx.mul pf) F big (fun y => ?_)⟩
    have e : ptEval (loc y) f = data y := by rw [← see_zero]; exact eq y
    change ptEval (loc y) _ = _
    rw [map_mul,e,mul_comm]
    exact (div_mul_cancel₀ _ (nz y)).symm
  obtain ⟨i,fail⟩ := not_forall.mp fail
  obtain ⟨y,fail⟩ := not_forall.mp fail
  obtain ⟨b,dual,ne⟩ := separate _ _ fail
  refine ⟨i,b,dual,fun h => ?_⟩
  have el (a) : update (loc y) i a.val = loc (update y i a) := by
    funext j
    by_cases h : j = i
    · subst j; simp [loc]
    · simp [loc,h]
  have hnz : (∏ a, ptEval (loc (update y i a)) x) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => nz _
  apply mul_ne_zero ne hnz
  rw [← map_zero (ptEval (loc y)),← h,sum_mul,minor,map_sum]
  apply sum_congr rfl
  intro a _
  rw [map_smul,map_mul,map_prod,← mul_prod_erase _ _ (mem_univ a)]
  simp only [point_put,el,data,smul_eq_mul]
  rw [mul_assoc,← mul_assoc (_ / _),div_mul_cancel₀ _ (nz _)]

end Minor

private theorem scout
    (hx : x.Pure w) (ne : x ≠ 0)
    (G : Patch P) (live : ∀ p, onPatch G p → affine p ∧ ptEval p x ≠ 0)
    (D : ℕ) :
    ∃ F : Patch P, (∀ i, (F i).card = D+1) ∧
      (∀ p, onPatch F p → ptEval p x ≠ 0) ∧
      ∀ p, onPatch G p → ∀ i (a : F i),
        affine (update p i a.val) ∧ ptEval (update p i a.val) x ≠ 0 := by
  let t : Option (K × (∀ j, G j)) → Sec P
    | none => x
    | some (i,u) => Sec.incl P i (lineThrough (fun j => u j) i x)
  have h a : t a ≠ 0 ∧ ∃ d, (t a).Pure d := by
    rcases a with _|⟨i,u⟩
    · exact ⟨ne,_,hx⟩
    refine ⟨fun h => ?_,_,Sec.pure_incl P i (line_pure hx _ _)⟩
    exact line_live (live _ (fun j => (u j).property)).2 i
      (Sec.incl_injective P i (by rw [map_zero]; exact h))
  obtain ⟨F,hF,hp⟩ := grid (ok := fun i s => s.card = D+1 ∧ ∀ x ∈ s, (P i).y0 x = 1) t h (by
    intro i A hA
    have hi : Set.Infinite {x | (P i).y0 x = 1} := by
      intro fin
      apply Set.infinite_univ (α := Qbar)
      apply (fin.image (P i).x0).subset
      intro z _
      obtain ⟨x,hx⟩ := (P i).affineFiber_nonempty z
      exact ⟨x,hx.1,hx.2⟩
    obtain ⟨s,hs,c⟩ := (hi.sdiff (Filter.mem_cofinite.mp hA)).exists_subset_card_eq (D+1)
    exact ⟨s,⟨c,fun _ hx => (hs hx).1⟩,fun _ hx => not_not.mp (hs hx).2⟩)
  refine ⟨F,fun i => (hF i).1,fun p h => hp p h none,fun p hg i a => ⟨fun j => ?_,?_⟩⟩
  · by_cases he : j = i
    · subst j; rw [update_self]; exact (hF i).2 _ a.property
    · rw [update_of_ne he]; exact (live p hg).1 j
  choose q hq using fun j => card_pos.mp (show 0 < (F j).card by rw [(hF j).1]; omega)
  have nz : ptEval (update q i a.val) (Sec.incl P i (lineThrough p i x)) ≠ 0 :=
    hp _ (by
      intro j
      by_cases e : j = i
      · subst j; rw [update_self]; exact a.property
      rw [update_of_ne e]; exact hq j) (some (i,fun j => ⟨_,hg j⟩))
  rwa [point_incl, update_self, ← point_update] at nz

/--
Divisibility from the tilted slice tests.
Peeling one copy at a time. If the next fails after peeling
`e`, the restriction to the multiplier divisor supplies a nonzero
projected minor. Interpolate it to a contradiction.
-/
theorem peel_divisor (full : ∀ i, (P i).IsFull)
    (hx : x.Pure w) (ne : x ≠ 0)
    {c : K → ℕ} {m D : ℕ} (hs : s.Pure (c+m • w))
    (deg : ∀ i, (c+m • w) i * (P i).deg ≤ D)
    (G : Patch P) (live : ∀ p, onPatch G p → affine p ∧ ptEval p x ≠ 0)
    (hN : Fintype.card K * L < N)
    (detect : ∀ (t : Sec P) d, t.Pure d → (∀ i, d i ≤ D + D*w i) →
      (∀ p, onPatch G p → snap p L t = 0) → t = 0)
    (test : ∀ p, onPatch G p → Tilted x s p (m+3*N)) :
    ∃ f : Sec P, f.Pure c ∧ s = x^m*f := by
  obtain ⟨F,hF,onF,clean⟩ := scout hx ne G live D
  suffices ∀ e ≤ m, ∃ z : Sec P, z.Pure (c+(m-e) • w) ∧ s = x^e*z by
    simpa using this m le_rfl
  intro e
  induction e with
  | zero => exact fun _ => ⟨s,hs,by simp⟩
  | succ e ih =>
    intro he
    obtain ⟨z,hz,eq⟩ := ih (by omega)
    let r := c + (m-(e+1)) • w
    have er : c+(m-e) • w = r+w := by
      rw [show m-e = m-(e+1)+1 by omega,add_smul,one_smul,← add_assoc]
    have deg' (j) : (r+w) j * (P j).deg ≤ D := by
      rw [← er]
      exact (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl
        (Nat.mul_le_mul_right _ (Nat.sub_le _ e)))).trans (deg j)
    rw [er] at hz
    suffices ∃ f : Sec P, f.Pure r ∧ z = x*f by
      obtain ⟨f,hf,ef⟩ := this
      exact ⟨f,hf,by rw [eq,ef,pow_succ,mul_assoc]⟩
    by_contra fail
    obtain ⟨i,b,dual,nz⟩ := obstruction hx hz F (fun j => by rw [hF]; exact Nat.lt_succ_of_le (deg' j))
      onF fail
    apply nz
    apply detect _ _ (pure_minor hx hz b)
    · intro j
      rw [hF,Nat.add_sub_cancel,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases e : j = i
      · subst j; simp
      rw [update_of_ne e,update_of_ne e]
      exact Nat.add_le_add_right
        ((Nat.le_mul_of_pos_right _ (P j).deg_pos).trans (deg' j)) _
    intro p hp
    exact snap_minor hx hz (full i) hN (live p hp).2 (clean p hp i)
      (peel hx (live p hp).2 hN he (eq ▸ test p hp)) b dual

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Mirage
