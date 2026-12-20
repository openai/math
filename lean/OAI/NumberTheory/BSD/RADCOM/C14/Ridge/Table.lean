module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Tag
import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Register
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Tensor

/-!
# Ridge pricing

Use tape comparison on ridge scores. Naturality and cylinder
extension imply tensor extension by any independent test flag:
one rectangle at a time via its nonzero level as a subregister,
then equality by mean.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum
open scoped BigOperators

variable {W : Coh} [W.Here] {R : Type} {rel : Setoid R}
variable {A B : W.C.Ob} {x y : R → W.G.Back.NFlag}

section

theorem shift (t) (u : Offer rel A x) : Offer rel A (fun r => (x r).shift t) :=
  ⟨u.register, fun r => (u.test r).shift t, fun h => by rw [u.invariant h]⟩

variable [BackAPI]

theorem scale (a : ℝ) (u : Offer rel A x) : Offer rel A (fun r => a • x r) :=
  ⟨u.register, fun r => (u.test r).smul a, fun h => by rw [u.invariant h]⟩

theorem cylOffer (u : Offer rel A x) (b : W.Register B) :
    Offer rel (A*B) (fun r => (x r).rr (W.H B)) :=
  ⟨u.register.mul b, fun r => (u.test r).rr b.neutral, fun h => by rw [u.invariant h]⟩

theorem prod (u : Offer rel A x) (v : Offer rel B y) :
    Offer rel (A*B) (fun r => x r * y r) :=
  ⟨u.register.mul v.register, fun r => (u.test r).mul (v.test r),
    fun h => by rw [u.invariant h, v.invariant h]⟩

theorem act (u : Offer rel A x) (b : W.Register B) {f : W.C.Back.Arr}
    (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) :
    Offer rel B (fun r => (W.Harr f).act (x r)) :=
  ⟨b, fun r => (u.test r).act hf i b.neutral, fun h => by rw [u.invariant h]⟩

end

section
variable (Z : Ridge W R) [Fintype R]

theorem shift_score_scaled {a : ℝ} (ha : 0 < a) (t) (x : R → W.G.Back.NFlag) :
    Z.score (fun r => a • (x r).shift t) =
      bump (Z.score fun r => a • x r) (t*a) := by
  funext s B w
  rw [score_apply, bump_apply, score_apply]
  refine Finset.sup_congr rfl fun r _ => ?_
  rw [branch_apply, branch_apply]
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [NFlag.cut_smul _ ha, NFlag.cut_shift, NFlag.cut_smul _ ha,
    show (s-j)/a - t = (s-t*a-j)/a by field_simp; ring]

theorem cyl_score_scaled {a : ℝ} (ha : 0 < a) (x : R → W.G.Back.NFlag) (B : W.C.Ob) :
    Z.score (fun r => a • (x r).rr (W.H B)) = cyl (Z.score fun r => a • x r) B := by
  funext s C w
  rw [score_apply, cyl_apply, score_apply, Cut.finset_sup_mul]
  refine Finset.sup_congr rfl fun r _ => ?_
  rw [branch_apply, branch_apply, Cut.finset_sup_mul]
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [NFlag.cut_smul _ ha, NFlag.cut_rr, NFlag.cut_smul _ ha, mul_assoc]

variable [BackAPI] {Z} {D : Drum W}

theorem sends (z : Z.Good D rel) {a : ℝ} (ha : 0 < a) (u : Offer rel A x) {f : W.C.Back.Arr}
    (hf : f :ₒ A.back ⟶ B.back)
    (incl : ∀ r s, (W.Harr f).map ((x r).cut s) ≤ (y r).cut s) :
    D.Sends (Z.score (fun r => a • x r)) (Z.score (fun r => a • y r)) f := by
  intro s C w
  rw [score_apply, Arr.map_finset_sup]
  refine Finset.sup_le fun r _ => ?_
  rw [branch_apply, Arr.map_finset_sup]
  refine Finset.sup_le fun j _ => ?_
  apply le_trans _ (z.le_score r j)
  have tier := (((z.stitched r j).stable C).regular w).le
  have := u.test r
  rwₒ [NFlag.cut_smul _ ha, NFlag.cut_smul _ ha, Arr.map_id_mul]
  exact mul_le_mul' le_rfl (incl ..)

end

variable [Fintype R]

def eval (D : Drum W) (Z : Ridge W R) (d a : ℝ) (A : W.C.Ob) (x : R → W.G.Back.NFlag) :
    W.G.Back.NFlag :=
  a⁻¹ • ((D.extend A).wave (Z.score fun r => a • x r) d).shift (-D.mean Z.crown)

def table (D : Drum W) (Z : Ridge W R) (d a : ℝ) : Price W R where
  aux := D.T d
  eval := eval D Z d a

variable {D : Drum W} {Z : Ridge W R} {d a : ℝ}

omit [W.Here] in
theorem rank [BackAPI] (b : W.Register B) : 0 < (W.H B).rk :=
  by rw [W.rk_H]; exact b.pos

theorem host : (eval D Z d a A x).host = W.H (D.T d * A) := rfl

theorem cut (ha : 0 < a) (s) :
    (eval D Z d a A x).cut s =
      ((D.extend A).wave (Z.score fun r => a • x r) d).cut (s*a - (-D.mean Z.crown)) := by
  rw [eval, NFlag.cut_smul _ (inv_pos.mpr ha), NFlag.cut_shift, div_inv_eq_mul]

structure Fair (D : Drum W) (Z : Ridge W R) (rel : Setoid R) (d a : ℝ) : Prop where
  drum : D.Good
  ridge : Z.Good D rel
  d : 0 < d
  a : 0 < a

namespace Fair
variable [Nonempty R] [BackAPI] [DrumAPI] [TapeComparison] [RidgePack]
variable (g : Fair D Z rel d a)
include g

omit [BackAPI] [Nonempty R] [DrumAPI] [TapeComparison] [RidgePack] in
theorem reg : W.Register (D.T d) := g.drum.register g.d

omit [DrumAPI] [TapeComparison] in
theorem song (u : Offer rel A x) : (D.extend A).Song (Z.score fun r => a • x r) :=
  (RidgePack.scores g.drum g.ridge).score (scale a u)

theorem test (u : Offer rel A x) : W.TestF (D.T d * A) (eval D Z d a A x) :=
  ((((g.drum.extend u.register).optic g.d).test (g.song u)).shift _).smul _

theorem mean (u : Offer rel A x) : (eval D Z d a A x).mean = 𝔼 r, (x r).mean := by
  rw [eval, NFlag.mean_smul (inv_pos.mpr g.a).le,
    NFlag.mean_shift rfl (rank (g.reg.mul u.register)),
    ((g.drum.extend u.register).optic g.d).mean (g.song u),
    (RidgePack.scores g.drum g.ridge).mean (scale a u)]
  simp_rw [NFlag.mean_smul g.a.le]
  rw [← Finset.mul_expect, add_right_comm, add_neg_cancel, zero_add, inv_mul_cancel_left₀ g.a.ne']

omit [DrumAPI] in
theorem natural (u : Offer rel A x) (v : Offer rel B y) {f : W.C.Back.Arr}
    (hf : f :ₒ A.back ⟶ B.back)
    (incl : ∀ r s, (W.Harr f).map ((x r).cut s) ≤ (y r).cut s)
    (s) :
    ((W.H (D.T d)).id * W.Harr f).map ((eval D Z d a A x).cut s)
      ≤ (eval D Z d a B y).cut s := by
  rw [cut g.a, cut g.a]
  exact (g.drum.optic g.d).natural u.register v.register hf (g.song u) (g.song v)
    (sends g.ridge g.a u hf incl) _

omit [DrumAPI] in
theorem mono (u : Offer rel A x) (v : Offer rel A y) (l : ∀ r, x r ≤ y r) :
    eval D Z d a A x ≤ eval D Z d a A y := by
  refine (NFlag.le_iff_cut (by rw [host,host])).mpr fun t => ?_
  have e (r s) : (W.Harr A.back.id).map ((x r).cut s) ≤ (y r).cut s := by
    rw [W.Harr_id, Ob.map_id]
    exact inf_le_left.trans (NFlag.cut_mono (l r) s)
  have n := g.natural u v (by wt) e t
  rw [W.Harr_id, ← Ob.id_mul, ← W.H_mul, Ob.map_id] at n
  exact (le_inf le_rfl ((eval D Z d a A x).cut_le _)).trans n

theorem iso (u : Offer rel A x) (b : W.Register B) {f : W.C.Back.Arr}
    (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) :
    eval D Z d a B (fun r => (W.Harr f).act (x r))
      = ((W.H (D.T d)).id * W.Harr f).act (eval D Z d a A x) := by
  let φ := (W.H (D.T d)).id * W.Harr f
  have src : (eval D Z d a A x).host = φ.src := by rw [host]; unfold φ; wt
  have j : φ.Iso := by unfold φ; wt
  have arg (r) : (x r).host = (W.Harr f).src := by rw [(u.test r).host]; wt
  symm
  apply NFlag.eq_of_mean
  · rw [NFlag.le_iff_cut (by rw [host]; wt)]
    intro t
    rw [j.cut_act src]
    exact g.natural u (act u b hf i) hf
      (fun r s => ((W.iso_Harr i).cut_act (arg r) s).ge) t
  · rw [g.mean (act u b hf i), j.push.mean src, g.mean u]
    exact le_of_eq (Finset.expect_congr rfl fun r _ => (W.iso_Harr i).push.mean (arg r))

theorem translate (u : Offer rel A x) (t) :
    eval D Z d a A (fun r => (x r).shift t) = (eval D Z d a A x).shift t := by
  refine NFlag.ext (by rw [NFlag.host_shift, host, host]) fun s => ?_
  rw [cut g.a, shift_score_scaled Z g.a,
    ((g.drum.extend u.register).optic g.d).shift (g.song u), NFlag.cut_shift,
    NFlag.cut_shift, cut g.a, sub_mul, sub_right_comm]

theorem cylinder (u : Offer rel A x) (b : W.Register B) :
    eval D Z d a (A * B) (fun r => (x r).rr (W.H B)) =
      (eval D Z d a A x).rr (W.H B) := by
  refine NFlag.ext ?_ fun s => ?_
  · rw [host, NFlag.host_rr, host, ← mul_assoc, W.H_mul]
  · rw [cut g.a, cyl_score_scaled Z g.a, ← extend_extend,
      ((g.drum.extend u.register).optic g.d).cylinder (g.song u) b,
      NFlag.cut_rr, NFlag.cut_rr, cut g.a]

/- Use a nonempty level as a subregister. -/
omit g [Fintype R] [Nonempty R] [DrumAPI] [TapeComparison] [RidgePack] in
private theorem subregister {Y} (y : W.Free B Y) (ne : Y ≠ ⊥) :
    ∃ C, W.Register C ∧ ∃ f, f :ₒ C.back ⟶ B.back ∧ (W.Harr f).map (W.H C).full = Y := by
  refine ⟨W.bpre B Y, ⟨y.neutral_bpre, ?_⟩, _, W.binc_on B Y, ?_⟩
  · rw [y.r_bpre, ← Cut.len_bot (C := W.G.Back)]
    exact Ranked.strict (bot_lt_iff_ne_bot.mpr ne)
  · rw [← (W.Harr_on (W.binc_on B Y)).src, Arr.map_full, y.im_Harr_binc]
    rfl

theorem tensor (u : Offer rel A x) (b : W.Register B) {F} (v : W.TestF B F) :
    eval D Z d a (A * B) (fun r => x r * F) = eval D Z d a A x * F := by
  have uv := prod u (y := fun _ => F) ⟨b,fun _ => v,fun _ => rfl⟩
  have pos : 0 < F.host.rk := by rw [v.host]; exact rank b
  symm
  apply NFlag.eq_of_mean
  · rw [NFlag.tensor_le_iff (by rw [host, host, v.host, ← W.H_mul, mul_assoc])]
    intro s t
    by_cases e : F.cut t = ⊥
    · simp [e]
    obtain ⟨C,c,f,hf,im⟩ := subregister (v.free t) e
    have hf' : A.back.id * f :ₒ (A*C).back ⟶ (A*B).back := by wt
    have inc (r l) :
        (W.Harr (A.back.id*f)).map (((x r).shift t).rr (W.H C) |>.cut l) ≤ (x r * F).cut l := by
      have := u.test r
      rwₒ [W.Harr_mul, W.Harr_id, NFlag.cut_rr, NFlag.cut_shift, Arr.map_id_mul, im]
      exact NFlag.le_cut_mul _ _ (by linarith)
    have hx : (eval D Z d a A x).cut s ≤ (W.H (D.T d * A)).full := NFlag.cut_le ..
    have hn := g.natural (cylOffer (shift t u) c) uv hf' inc (s+t)
    rw [g.cylinder (shift t u) c, g.translate u, NFlag.cut_rr, NFlag.cut_shift,
      add_sub_cancel_right, W.Harr_mul, W.Harr_id, ← mul_assoc, ← Ob.id_mul, ← W.H_mul,
      Arr.map_id_mul hx (by wt), im] at hn
    exact hn
  · rw [g.mean uv, NFlag.mean_mul (by rw [host]; exact rank (g.reg.mul u.register)) pos,
      g.mean u]
    have rate (r) : 0 < (x r).host.rk := by rw [(u.test r).host]; exact rank u.register
    simp_rw [NFlag.mean_mul (rate _) pos, Finset.expect_add_distrib, Fintype.expect_const]
    exact le_rfl

theorem table_good : (table D Z d a).Good rel where
  register := g.reg
  test := g.test
  mean := g.mean
  mono := g.mono
  shift t u := g.translate u t
  act u b hf i := g.iso u b hf i
  tensor u b v := g.tensor u b v

end Fair
end OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
