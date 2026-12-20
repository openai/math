module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Task
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

namespace Polarize

open Sheet Ob Arr Sheet.Cut OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle]

/-- Binary frame for cuts A,B in child and P in parent. Filter by kernel of p. -/
structure Frame (X Y : C.Ob) (A B P : C.Cut) where
  a : A ≤ X.full
  b : B ≤ X.full
  h : P ≤ Y.full
  p : C.Arr
  i : C.Arr
  s : C.Arr
  dp : p :ₒ Y ⟶ X
  di : i :ₒ X ⟶ Y
  ds : s :ₒ X ⟶ Y
  mono : i.Mono
  pi : p ⊚ i = X.zero X
  ps : p ⊚ s = X.id
  ini : i.map A ≤ P
  outp : B ≤ p.map P

variable {X Y : C.Ob} {A B P : C.Cut}


def square (hA : A ≤ X.full) :
    Frame (X * X) (X * (X ⊞ X)) (A * A) (A * X.full ⊔ X.full * A)
      (A * (X ⊞ X).full) := by
  let s := X.id * (X.inl X)
  let t := X.id * (X.inr X) ⊚ X.swap X
  let q := X.id * X.fst X
  let p := q + (X.swap X ⊚ X.id * X.snd X)
  have qs : q ⊚ s = (X*X).id := by
    unfold q s
    rwₒ [← id_mul_comp, fst_inl, id_mul]
  have qt : q ⊚ t = (X*X).zero (X*X) := by
    unfold q t
    rwₒ [← comp_assoc, ← id_mul_comp, fst_inr]
    simp
  have ps : p ⊚ s = (X*X).id := by
    unfold p
    rwₒ [add_comp, qs, comp_assoc]
    unfold s
    rwₒ [← id_mul_comp, snd_inl]
    simp [add_zero_arr]
  have pt : p ⊚ t = (X*X).id := by
    unfold p
    rwₒ [add_comp, qt, comp_assoc]
    unfold t
    rwₒ [← comp_assoc (X.id * X.snd X), ← id_mul_comp, snd_inr, ← id_mul]
    simp
    rwₒ [add_comm_of, add_zero_arr]
  have ms : s.map (A * X.full) ≤ A * (X ⊞ X).full := by
    unfold s
    rwₒ [map_id_mul]
    exact mul_le_mul' le_rfl ((X.inl X).map_le_full _)
  have mt : t.map (X.full * A) ≤ A * (X ⊞ X).full := by
    unfold t
    rwₒ [map_comp, map_swap_mul, map_id_mul]
    exact mul_le_mul' le_rfl ((X.inr X).map_le_full _)

  refine ⟨by wt, by wt, by wt, p, s + -t, s, by wt, by wt, by wt, ?_, ?_, ps, ?_, sup_le ?_ ?_⟩
  · apply Mono.of_comp (g := q)
    rwₒ [comp_add, qs, comp_neg, qt]
    rw [show -((X*X).zero (X*X)) = (X*X).zero (X*X) from ?_, add_zero_arr]
    · simp
    · exact Arr.ext rfl rfl fun _ => by simp
  · rwₒ [comp_add, ps, comp_neg, pt, add_neg_arr]
    simp
  · refine (map_add_le ..).trans (sup_le ((s.map_mono (mul_le_mul' le_rfl hA)).trans ms) ?_)
    rw [map_neg_arr]
    exact (t.map_mono (mul_le_mul' hA le_rfl)).trans mt
  · have := p.map_mono ms
    rwa [← map_comp, ps, map_id, inf_eq_left.mpr (by wt)] at this
  · have := p.map_mono mt
    rwa [← map_comp, pt, map_id, inf_eq_left.mpr (by wt)] at this

def Frame.mul [C.FlatRects] (F : Frame X Y A B P) (S : C.Ob) :
    Frame (X*S) (Y*S) (A*S.full) (B*S.full) (P*S.full) := by
  rcases F with ⟨_,_,_,p,i,s,_,_,_,m,hpi,hps,ini,outp⟩
  refine ⟨by wt, by wt, by wt, p*S.id, i*S.id, s*S.id, by wt, by wt, by wt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Mono, ker_mul_id, m, bot_mul_cut]
  · rwₒ [← comp_mul_id, hpi]
    simp
  · rwₒ [← comp_mul_id, hps, id_mul]
  · rwₒ [map_mul_id]
    exact mul_le_mul' ini le_rfl
  · rwₒ [map_mul_id]
    exact mul_le_mul' outp le_rfl

variable [C.Length]

/-- Error = codimension of join + size of intersection. -/
def err (X : C.Ob) (A U : C.Cut) :=
  X.rk + len A + len U - 2 * len (A ⊔ U)

omit [C.Tensor] [C.Rectangle] in
theorem Frame.combine (F : Frame X Y A B P)
    (par : Y.rk = 2 * X.rk) (sum : len P = len A + len B)
    {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ X.full) :
    ∃ W, W ≤ Y.full ∧ err Y P W ≤ err X A U + err X B V := by
  rcases F with ⟨_,_,_,p,i,s,_,_,_,m,hpi,hps,ini,outp⟩
  let W := i.map U ⊔ s.map V
  have hw : W ≤ Y.full := by wt
  refine ⟨W, hw, ?_⟩
  have low : i.map (A ⊔ U) ≤ (P ⊔ W) ⊓ p.ker := by
    apply le_inf
    · rw [map_sup]
      exact sup_le_sup ini le_sup_left
    · apply (map_le_iff_le_comap (by wt)).mp
      rw [← map_comp, hpi]
      simp
  have high : B ⊔ V ≤ p.map (P ⊔ W) := by
    refine sup_le (outp.trans (p.map_mono le_sup_left)) ?_
    calc
      _ = p.map (s.map V) := by rw [← map_comp, hps, map_id, inf_eq_left.mpr hv]
      _ ≤ _ := p.map_mono ((show _ ≤ W from le_sup_right).trans le_sup_right)
  have l := len_mono low
  rwₒ [m.len_map] at l
  have w : len W ≤ len U + len V :=
    (len_sup_le ..).trans (add_le_add (len_map_le ..) (len_map_le ..))
  unfold err
  linarith only [par,sum,l,len_mono high,w,p.len_map_add (U := P ⊔ W) (by wt)]

private def phi (x a : ℝ) := Real.sqrt (a * (x-a))

private theorem cs (s t u v x : ℝ) (h : 0 ≤ x)
    (e : s^2+t^2=x) (d : u^2+v^2=3*x) :
    s*u+t*v ≤ 2*(9/10)*x := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (s^2+t^2)*(u^2+v^2) := by nlinarith only [sq_nonneg (s*v-t*u)]
    _ ≤ _ := by rw [e,d]; nlinarith

private theorem drop {x a : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) :
    phi (x*x) (a*a) + phi (x*x) (a*x+x*a-a*a) ≤ phi x a * (2*(9/10)*x) := by
  have x0 := ha.trans hx
  have b := sub_nonneg.mpr hx
  unfold phi
  rw [show a*a*_ = a*(x-a)*(a*(x+a)) by ring,
    show (a*x+x*a-a*a)*(x*x-_) = a*(x-a)*((x-a)*(x+(x-a))) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (mul_nonneg ha b), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.sqrt_mul ha, Real.sqrt_mul b]
  apply cs _ _ _ _ _ x0
  · rw [Real.sq_sqrt ha, Real.sq_sqrt b]
    ring
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring

variable [C.ProductLength] [C.PureRects]
variable (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r)

include scale in
private theorem bound (n : ℕ) (X : C.Ob) (hx : 0 < X.rk) (r : ℝ) (hr : 0 < r) :
    ∃ S : C.Ob, S.rk = r ∧
      ∀ A ≤ X.full, ∃ W, W ≤ (X*S).full ∧ err (X*S) (A*S.full) W ≤
        (9/10)^n * phi X.rk (len A) * S.rk := by
  induction n generalizing X r with
  | zero =>
    obtain ⟨S,rfl⟩ := scale r hr
    refine ⟨S,rfl,fun A ha ↦ ?_⟩
    rw [pow_zero, one_mul]
    have a := A.len_nonneg
    have b : 0 ≤ X.rk - len A := sub_nonneg.mpr (len_mono ha)
    rcases le_total (len A) (X.rk - len A) with le|le
    · refine ⟨_,le_rfl,?_⟩
      rw [err, sup_eq_right.mpr (mul_le_full ha le_rfl), Cut.len_mul ha le_rfl, len_full, len_full]
      have h : len A ≤ phi X.rk (len A) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
      linarith only [mul_le_mul_of_nonneg_right h hr.le]
    · refine ⟨⊥,bot_le,?_⟩
      rw [err, sup_bot_eq, Cut.len_mul ha le_rfl, len_full, rk_mul, Cut.len_bot]
      have h : X.rk - len A ≤ phi X.rk (len A) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
      linarith only [mul_le_mul_of_nonneg_right h hr.le]

  | succ n ih =>
    obtain ⟨S,rs,h⟩ := ih (X*X) (by rw [rk_mul]; positivity) (r/(X.rk+X.rk)) (by positivity)
    refine ⟨(X ⊞ X)*S, ?_, fun A ha ↦ ?_⟩
    · rw [rk_mul,rk_plus,rs,mul_div_cancel₀ _ (by positivity)]
    let F := square ha
    obtain ⟨U,hu,u⟩ := h _ F.a
    obtain ⟨V,hv,v⟩ := h _ F.b
    have b : len (A * X.full ⊔ X.full * A) = len A * X.rk + X.rk * len A - len A * len A := by
      have i := len_val (A * X.full) (X.full * A)
      rw [exchange ha ha, Cut.len_mul ha ha, Cut.len_mul ha le_rfl, Cut.len_mul le_rfl ha, len_full] at i
      linarith only [i]
    obtain ⟨W,hw,w⟩ := (F.mul S).combine (by simp only [rk_mul,rk_plus]; ring)
      (by rw [Cut.len_mul F.h le_rfl, Cut.len_mul F.a le_rfl, Cut.len_mul F.b le_rfl, b,
        Cut.len_mul ha ha, Cut.len_mul ha le_rfl, len_full, rk_plus]; ring)
      hu hv
    rw [← mul_assoc X, full_mul (X ⊞ X), ← mul_assoc A, rk_mul, rk_plus]
    refine ⟨W,hw,w.trans ((add_le_add u v).trans ?_)⟩
    rw [rk_mul,b,Cut.len_mul ha ha,← add_mul,← mul_add,pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (drop A.len_nonneg (len_mono ha)) (by positivity)) S.rk_nonneg)
      (le_of_eq (by ring))


public theorem split : SplitTask := by
  constructor
  intro C _ _ _ _ _ _ _ _ scale f epi hx ε he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (9/10 : ℝ) < 1)
  obtain ⟨S,s,h⟩ := bound scale n f.src hx 1 one_pos
  obtain ⟨W,hw,w⟩ := h _ f.ker_le_full
  refine ⟨S,s,W,hw,?_⟩
  have pp : phi f.src.rk (len f.ker) ≤ f.src.rk := by
    apply (Real.sqrt_le_iff).mpr
    rw [sq]
    exact ⟨hx.le, mul_le_mul (len_mono f.ker_le_full)
      (sub_le_self _ f.ker.len_nonneg) (sub_nonneg.mpr (len_mono f.ker_le_full)) hx.le⟩
  rw [← ker_mul_id, s, mul_one] at w
  replace w := w.trans (mul_le_mul hn.le pp (Real.sqrt_nonneg _) he.le)
  rw [err, rk_mul,s,mul_one,sup_comm] at w
  have rank := (f*S.id).len_add_ker
  rw [Arr.len_mul, epi.len_eq,len_id,src_mul,src_id,rk_mul,s,mul_one,mul_one] at rank
  rw [rk_mul,rk_mul,s,mul_one,mul_one]
  linarith only [rank,w,len_val W (f*S.id).ker,(f*S.id).len_map_add (U := W) (by wt)]

end Polarize
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
