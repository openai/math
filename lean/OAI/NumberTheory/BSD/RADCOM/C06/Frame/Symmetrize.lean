module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Join
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.FinJoin
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Step
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Compare
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-! Symmetrize a seed pen on a single-kind finite pattern. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

open Sheet Equiv

variable {T : Tower} {C : Sheet} {p : Finset Pos} {k : ℕ × Color}
  {u v : HMat ℕ} {x y : Pos}

section Stack

variable {ι : Type} [Finite ι] {P : ι → Pen T C}

lemma stack_twist (e : Perm ι)
    (obj : ∀ i u, Ok p u →
      (P (e i)).obj (u.ren (swapAxes x y)) = (P i).obj u)
    (map : ∀ i u v s, Ok p u → Ok p v → s ∈ T.H (v-u) →
      (P (e i)).map (u.ren (swapAxes x y)) (v.ren (swapAxes x y))
        (T.ren (swapAxes x y) s) = (P i).map u v s) :
    ∃ a, Twist p (Pen.stackPen (marks p) (box p) P) x y a := by
  let d u := stack fun i => (P i).obj u
  let g (u : HMat ℕ) := (d (u.ren (swapAxes x y))).reindex e
  have part {u} (hu : Ok p u) : (d u).part = (g u).part :=
    funext fun i => (obj i _ hu).symm
  refine ⟨fun u => (d u).compare (g u), fun _ => ⟨rfl,rfl⟩, ?_,
    fun hu => Stack.iso_compare _ _ (part hu)⟩
  intro u v s hu hv hs
  rw [Pen.stackPen_map, Pen.stackPen_map,
    ← Stack.reindex_diag _ _ e, funext (fun i => map i u v s hu hv hs)]
  exact (Stack.compare_diag _ _ _ _ (part hu) (part hv) _).symm

lemma stack_box [C.Linear KB] (h : ∀ i, OnBox p (P i)) :
    OnBox p (Pen.stackPen (marks p) (box p) P) where
  supp := rfl
  mem hu := hu
  ex := (Pen.stacked_stackPen ..).ex (fun i => (h i).ex) (box_domain p)
    (fun i => (h i).supp.symm) (fun i _ hu => (h i).mem hu)
  linear := (Pen.stacked_stackPen ..).linear (fun i => (h i).linear)
    (fun i _ hu => (h i).mem hu)

end Stack

section Perm

abbrev outer (f : Perm p) : Perm Pos := Perm.ofSubtype f
abbrev ax (f : Perm p) := axisMap (outer f)

lemma outer_mem (f : Perm p) (hx : x ∈ p) : outer f x ∈ p := by
  rw [outer, Perm.ofSubtype_apply_of_mem f hx]
  exact Subtype.property _

lemma outer_image (f : Perm p) : p.image (outer f) = p := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact outer_mem f hy
  · rw [Finset.card_image_of_injective _ (outer f).injective]

lemma bij_ax (f : Perm p) : Function.Bijective (ax f) := by
  let e := outer f
  have l : axisMap e.symm ∘ axisMap e = id := by rw [← axisMap_comp]; simp
  have r : axisMap e ∘ axisMap e.symm = id := by rw [← axisMap_comp]; simp
  exact ⟨(show Function.LeftInverse (axisMap e.symm) (axisMap e) from congrFun l).injective,
    (show Function.RightInverse (axisMap e.symm) (axisMap e) from congrFun r).surjective⟩

lemma perm_swap (s : Sw p x y) :
    ∃ g : Perm p, outer g = swap x y := by
  refine ⟨swap ⟨x,s.left⟩ ⟨y,s.right⟩, ?_⟩
  ext1 z
  by_cases h : z ∈ p
  · rw [outer, Perm.ofSubtype_apply_of_mem _ h]
    simp only [swap_apply_def, Subtype.mk.injEq]
    split_ifs <;> rfl
  rw [outer, Perm.ofSubtype_apply_of_not_mem _ h,
    swap_apply_of_ne_of_ne (Ne.symm (ne_of_mem_of_not_mem s.left h))
      (Ne.symm (ne_of_mem_of_not_mem s.right h))]

lemma ax_comp_swap (s : Sw p x y) :
    ∃ e : Perm (Perm p), ∀ i, ax (e i) ∘ swapAxes x y = ax i := by
  obtain ⟨g,hg⟩ := perm_swap s
  refine ⟨Equiv.mulRight g⁻¹, fun i => ?_⟩
  unfold ax swapAxes
  rw [← hg, ← axisMap_comp, show Equiv.mulRight g⁻¹ i = i * g⁻¹ from rfl, ← Perm.coe_mul]
  unfold outer
  rw [← map_mul, inv_mul_cancel_right]

lemma ren_diagonal (f : Perm p) (hu : u.Diagonal) :
    (u.ren (ax f)).Diagonal := by
  intro i j h
  obtain ⟨i,rfl⟩ := (bij_ax f).surjective i
  obtain ⟨j,rfl⟩ := (bij_ax f).surjective j
  rw [HMat.ren_apply _ (bij_ax f).injective]
  exact hu (ne_of_apply_ne _ h)

lemma prod_diag (f : Perm p) (u : HMat ℕ) :
    (∏ x ∈ p, ((u.ren (ax f)).diagonal x.b + (u.ren (ax f)).diagonal x.a))
      = ∏ x ∈ p, (u.diagonal x.b + u.diagonal x.a) := by
  conv_lhs => arg 1; rw [← outer_image f]
  rw [Finset.prod_image (outer f).injective.injOn]
  refine Finset.prod_congr rfl (fun x _ => ?_)
  simp_rw [← axisMap_b, ← axisMap_a, HMat.diagonal,
    HMat.ren_apply _ (bij_ax f).injective]

lemma ren_base_ax (f : Perm p) : (base p).ren (ax f) = base p := by
  rw [ax, ren_base (outer f).injective.injOn, outer_image]

variable (hk : ∀ x ∈ p, x.kind = k)
include hk

lemma outer_kind (f : Perm p) (x : Pos) : (outer f x).kind = x.kind := by
  by_cases h : x ∈ p
  · rw [hk _ (outer_mem f h), hk _ h]
  rw [outer, Perm.ofSubtype_apply_of_not_mem _ h]

lemma outer_src (f : Perm p) (x : Pos) : (outer f x).src = x.src :=
  Pos.src_eq (outer_kind hk f x)

lemma ax_color (f : Perm p) (i) : color (ax f i) = color i :=
  axisMap_color (outer_src hk f) _

lemma ren_ok (f : Perm p) (hu : Ok p u) : Ok p (u.ren (ax f)) := by
  have := hu.ren (fun x _ => outer_src hk f x) (outer f).injective.injOn
  rwa [outer_image] at this

lemma ren_gaps {z δ} (f : Perm p) (h : Gaps z p δ) :
    Gaps (fun u => z (u.ren (ax f))) p δ := by
  have m {x y} (s : Sw p x y) : Sw p (outer f x) (outer f y) :=
    ⟨outer_mem f s.left, outer_mem f s.right,
      by rw [outer_kind hk, outer_kind hk, s.kind]⟩
  constructor <;> simp only [gap_ren, ax, axisMap_a, axisMap_b]
  · exact fun s ne => h.gap_one (m s) ((outer f).injective.ne ne)
  · exact fun s ne e => h.gap_i (m s) ((outer f).injective.ne ne) (by rw [outer_src hk, e])

end Perm

section Build
variable [C.Linear KB] {P : Pen T C}

lemma raw_box [C.Length] {δ} (h : Raw P p δ) : OnBox p (P.shift (base p)) where
  supp := h.supp
  mem hu := ⟨by rw [h.supp]; exact hu.width, h.mem hu.pdf⟩
  ex := h.ex.shift _
  linear := h.linear.shift _

variable [T.BasicLaws] (hk : ∀ x ∈ p, x.kind = k)
include hk

lemma ren_box (h : OnBox p P) (i : Perm p) :
    OnBox p (P.ren (marks p) (ax i)) where
  supp := rfl
  mem hu := ⟨hu.width, h.mem (ren_ok hk i hu)⟩
  ex := h.ex.ren (fun j _ => ax_color hk i j)
    (by rw [h.supp]; exact axisMap_mapsTo (fun _ => outer_mem i))
  linear := h.linear.ren _ _

omit [C.Linear KB] in
lemma perm_twist (P : Pen T C) (s : Sw p x y) :
    ∃ a, Twist p (Pen.stackPen (marks p) (box p)
      (fun i : Perm p => P.ren (marks p) (ax i))) x y a := by
  obtain ⟨e,he⟩ := ax_comp_swap s
  apply stack_twist e
  · simp [HMat.ren_ren, he]
  · intro i u v t _ _ ht
    simp [HMat.ren_ren, T.ren_ren ht s.color (ax_color hk (e i)), he]

lemma perm_frame (h : OnBox p P) [C.Length] :
    ∃ F : Frame T C, F.Valid p ∧ ∀ u,
      F.r u = ∑ i : Perm p, (P.obj (u.ren (ax i))).rk := by
  have : Nonempty C.Arr := ⟨(0 : C.Ob).id⟩
  choose! a ha using fun x y s => perm_twist hk P (x := x) (y := y) s
  obtain ⟨F,hf,o,-⟩ :=
    (stack_box (ren_box hk h)).frame (a := a) (fun s => ha _ _ s)
  refine ⟨F,hf,fun u => ?_⟩
  rw [r,o,Pen.stackPen_obj,Stack.rk_total]
  rfl

end Build

lemma sum_gaps {ι : Type} [Fintype ι] {z : ι → HMat ℕ → ℝ} {δ : ℝ}
    (h : ∀ i, Gaps (z i) p δ) :
    Gaps (fun u => ∑ i, z i u) p (Fintype.card ι * δ) where
  gap_one s ne := by
    rw [gap_sum]
    exact Finset.sum_eq_zero fun i _ => (h i).gap_one s ne
  gap_i s ne he := by
    rw [gap_sum]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).gap_i s ne he)

/-- Ready-input precursor: valid frame on the finite pattern with
gaps and diagonal formula at full support. -/
public lemma symmetrize [T.BasicLaws] [C.Linear KB] [C.Tensor] [C.Biexact]
    [C.Compatible KB] [C.Rectangle] [C.Length] [C.ProductLength] [C.FullScale]
    (hk : ∀ x ∈ p, x.kind = k) {δ} {P : Pen T C} (h : Raw P p δ) :
    ∃ F : Frame T C, F.Valid p ∧ Gaps F.r p δ ∧
      ∀ A : HMat ℕ, A.PD (marks p) → A.Diagonal →
        F.r (A - base p) = ∏ x ∈ p, (A.diagonal x.b + A.diagonal x.a) := by
  obtain ⟨F,hf,r⟩ := perm_frame hk (raw_box h)
  let n : ℝ := Fintype.card (Perm p)
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨X,hx⟩ := C.exists_rk_eq (inv_pos.mpr hn).le
  have eq : (F.tensor X).r = fun u =>
      n⁻¹ * ∑ i : Perm p, (P.obj (u.ren (ax i) + base p)).rk := by
    funext u
    rw [Frame.r, tensor_obj, Ob.rk_mul, hx, mul_comm]
    exact congrArg _ (r u)
  refine ⟨F.tensor X, tensor_valid hf X, ?_, ?_⟩
  · rw [eq, ← inv_mul_cancel_left₀ hn.ne' δ]
    exact (sum_gaps (fun i => ren_gaps hk i h.gaps)).left_mul (inv_pos.mpr hn).le
  · intro A hp hd
    have pd (i : Perm p) : (A.ren (ax i)).PD (marks p) := by
      have := ren_ok hk i (ok_sub_base.mpr hp)
      rwa [HMat.ren_sub, ren_base_ax, ok_sub_base] at this
    rw [eq]
    simp_rw [HMat.ren_sub, ren_base_ax, sub_add_cancel,
      fun i => h.diag (pd i) (ren_diagonal i hd), prod_diag]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn.ne' _

end OAI.NumberTheory.BSD.RADCOM.SF.Frame
