module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.MRP.Gain
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Simultaneous catalysis, splitting and correction

In a catalytic sheet, finitely many equal-rank matching problems can
be handled with a common catalyst. Thus any given cuts split after
tensor amplification.

More precisely, a partial solution to a matching problem can be corrected
(after amplification), with rank error only the original deficiency.
Apply the catalyst to the *residual* kernel and cokernel cuts. This
new matching witnesses a splitting of the residual problem. Use this to
give the correcting term with no excess rank.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR Arr Ob Cut

variable {C : Sheet} [C.Length]

namespace Arr
variable [C.Ranked] {X Y : C.Ob} {f : C.Arr} {U V : C.Cut}

theorem gain_full_iff (hu : U ≤ f.src.full) :
    f.gain U V = len U ↔ Disjoint U (f.comap V) := by
  rw [gain_ker f hu, sub_eq_self, Cut.len_eq_zero, disjoint_iff]

theorem gain_splits (hf : f :ₒ X ⟶ Y) (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (bal : len U = Y.rk - len V) (h : f.gain U V = len U) :
    Disjoint U (f.comap V) ∧ U ⊔ f.comap V = X.full := by
  have hd := (gain_full_iff (by wt)).mp h
  have hc : f.comap V ≤ X.full := by wt
  refine ⟨hd, eq_of_len (sup_le hu hc) ?_⟩
  rw [len_sup hd]
  have k := f.gain_le_codom X.full (V := V) (by wt)
  rwₒ [gain_ker, inf_of_le_right hc, hf.tgt] at k
  linarith only [k, bal]

end Arr

omit [C.Length] in
private theorem disjoint_el {U V : C.Cut} (h : Disjoint U V) {x : C.El}
    (hu : x ∈ U) (hv : x ∈ V) : x = 0 :=
  mem_bot.mp ((disjoint_iff.mp h).le ⟨hu,hv⟩)

namespace Arr
variable {X Y : C.Ob} {f : C.Arr} {U V : C.Cut}

private theorem residual_balance (hu : U ≤ f.src.full) {r : ℝ} (h : len U = r - len V) :
    len (U ⊓ f.comap V) = r - len (f.map U ⊔ V) := by
  linarith only [h, gain_cok f U V, gain_ker f hu V]

theorem gain_correct [C.Ranked]
    (hf : f :ₒ X ⟶ Y) (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (bal : len U = Y.rk - len V)
    {w : C.Arr} (hw : w :ₒ X ⟶ Y)
    (hit : w.gain (U ⊓ f.comap V) (f.map U ⊔ V) = len (U ⊓ f.comap V)) :
    ∃ g, (g :ₒ X ⟶ Y) ∧ len g ≤ len U - f.gain U V ∧ (f+g).gain U V = len U := by
  let R := U ⊓ f.comap V
  let Z := f.map U ⊔ V
  have hr : R ≤ X.full := inf_le_left.trans hu
  have hz : Z ≤ Y.full := sup_le (by wt) hv
  obtain ⟨hd, hs⟩ := gain_splits hw hr hz (residual_balance (by wt) bal) hit
  let p := X.project R (w.comap Z)
  have hp : p.ProjOn X R := projOn_project hd hs
  refine ⟨w ⊚ p, by wt, ?_, ?_⟩

  · apply (len_comp_le_right ..).trans
    rwₒ [gain_ker, sub_sub_cancel, ← len_im, hp.im]
  rwₒ [gain_full_iff, disjoint_iff]
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨hx,kx⟩ := hx
  have k := (mem_comap.mp kx).2
  rwₒ [add_apply, comp_apply] at k
  have zero : p x = 0 := by
    apply disjoint_el hd (hp.mem x)
    refine mem_comap.mpr ⟨by wt, ?_⟩
    have s : f x + w (p x) ∈ Z := mem_sup_right k
    have t : f x ∈ Z := mem_sup_left (f.mem_map_of_mem hx)
    simpa only [add_sub_cancel_left] using Z.sub_mem s t
  rw [zero, map_zero, add_zero] at k
  have fix := hp.fix (x := x) ⟨hx, mem_comap.mpr ⟨by wt, k⟩⟩
  exact mem_bot.mpr (fix.symm.trans zero)

end Arr

variable [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Catalytic]
namespace Catalytic

theorem match_finset {ι : Type*} (a b : ι → C.Arr)
    (bal : ∀ i, len (a i) = len (b i)) (s : Finset ι) :
    ∃ W : C.Ob, 0 < W.rk ∧
      ∀ i ∈ s, ∃ f, (f :ₒ (a i).tgt * W ⟶ (b i).src * W) ∧
        len (b i * W.id ⊚ f ⊚ a i * W.id) = len (a i) * W.rk := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by rw [rk_one]; exact one_pos, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨W, hw, k⟩ := ih
    obtain ⟨T, ht, g, hg, kg⟩ := match_equal (a i * W.id) (b i * W.id) (by
      rw [Arr.len_mul, Arr.len_mul, bal])
    refine ⟨W*T, by rw [rk_mul]; exact mul_pos hw ht, fun j hj => ?_⟩
    rw [id_mul, rk_mul, ← mul_assoc (b j), ← mul_assoc (a j), ← mul_assoc (len _)]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Arr.len_mul, len_id] at kg
      exact ⟨g, by wt, kg⟩
    obtain ⟨f,hf,kf⟩ := k j hj
    refine ⟨f * T.id, by wt, ?_⟩
    rwₒ [← comp_mul_id, ← comp_mul_id, Arr.len_mul, kf, len_id]

variable [C.Ab] [C.FlatRects]
variable {ι : Type*} [Finite ι]

theorem match_cuts (X Y : ι → C.Ob) (U V : ι → C.Cut)
    (hu : ∀ i, U i ≤ (X i).full) (hv : ∀ i, V i ≤ (Y i).full)
    (bal : ∀ i, len (U i) = (Y i).rk - len (V i)) :
    ∃ W : C.Ob, 0 < W.rk ∧
      ∀ i, ∃ f, (f :ₒ X i * W ⟶ Y i * W) ∧
        f.gain (U i * W.full) (V i * W.full) = len (U i * W.full) := by
  let := Fintype.ofFinite ι
  obtain ⟨W,hw,k⟩ := match_finset
    (fun i => (X i).incl (U i)) (fun i => (Y i).proj (V i))
    (fun i => by
      rwₒ [← len_im, im_incl, (epi_proj ..).len_eq, tgt_proj, rk_quot]
      exact bal i)
    Finset.univ
  refine ⟨W, hw, fun i => ?_⟩
  obtain ⟨f,hf,kf⟩ := k i (Finset.mem_univ _)
  rwₒ [← gain_cross, im_mul, im_incl, im_id, ker_mul_id, ker_proj,
    ← len_im, im_incl] at kf
  exact ⟨f, by wt, by rwa [Cut.len_mul (hu i) le_rfl, len_full]⟩

variable [C.Ranked]

theorem split_cuts (X : ι → C.Ob) (U : ι → C.Cut)
    (hu : ∀ i, U i ≤ (X i).full) :
    ∃ W : C.Ob, 0 < W.rk ∧
      ∀ i, ∃ f : C.Arr, f.ProjOn (X i * W) (U i * W.full) := by
  obtain ⟨W,hw,k⟩ := match_cuts X (fun i => (X i).sub (U i)) U (fun _ => ⊥)
    hu (fun _ => bot_le) (fun i => by rw [rk_sub (hu i), Cut.len_bot, sub_zero])
  refine ⟨W,hw,fun i => ?_⟩
  obtain ⟨f,hf,kf⟩ := k i
  rw [bot_mul_cut] at kf
  obtain ⟨hd,hs⟩ := gain_splits hf (mul_le_full (hu i) le_rfl) bot_le (by
    rw [rk_mul, rk_sub (hu i), Cut.len_bot, sub_zero, Cut.len_mul (hu i) le_rfl, len_full]) kf
  exact ⟨_, projOn_project hd hs⟩

theorem correct (X : ι → C.Ob) (U V : ι → C.Cut) (f : ι → C.Arr) {δ : ℝ}
    (hu : ∀ i, U i ≤ (X i).full) (hv : ∀ i, V i ≤ (X i).full)
    (bal : ∀ i, len (U i) = (X i).rk - len (V i))
    (hf : ∀ i, f i :ₒ X i ⟶ X i)
    (h : ∀ i, (f i).Adequate (X i) (U i) (V i) δ) :
    ∃ W : C.Ob, 0 < W.rk ∧ ∀ i,
      ∃ g, (g :ₒ X i * W ⟶ X i * W) ∧ len g ≤ δ * (X i * W).rk ∧
        (f i * W.id + g).gain (U i * W.full) (V i * W.full) = len (U i * W.full) := by
  obtain ⟨W,hw,k⟩ := match_cuts X X
    (fun i => U i ⊓ (f i).comap (V i)) (fun i => (f i).map (U i) ⊔ V i)
    (by intro; wt) (by intro; wt) (fun i => residual_balance (by wt) (bal i))
  refine ⟨W,hw,fun i => ?_⟩
  obtain ⟨w,tw,hit⟩ := k i
  rwₒ [inf_mul_cut (hu i) _ le_rfl, ← comap_mul_id, sup_mul_cut,
    ← map_mul_id _ (Y := W)] at hit
  have bal' : len (U i * W.full) = (X i * W).rk - len (V i * W.full) := by
    rw [Cut.len_mul (hu i) le_rfl, Cut.len_mul (hv i) le_rfl,
      len_full, rk_mul, bal, sub_mul]

  obtain ⟨g,hg,kg,e⟩ := gain_correct (by wt)
    (mul_le_full (hu i) le_rfl) (mul_le_full (hv i) le_rfl) bal' tw hit
  have l := (h i).mul (hf i) (hu i) (hv i) W
  rw [Adequate, ← bal', min_self] at l
  exact ⟨g,hg,kg.trans l,e⟩

end Catalytic
end OAI.NumberTheory.BSD.RADCOM.Sheet
