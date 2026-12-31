module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pleat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.RackPie

/-! Generic layout rank and drop. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Toric Shutter DyadRoot

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
variable {k n : ℕ} [NeZero n] [Fintype (grid k)]

namespace MDS
variable {a b : MDS X} {U : Sb X}
lemma stableW (z : grid k) (i : Fin n) :
    (a.wick z i.succ).Compat (a.wick z i.castSucc)ᶜ :=
  (compat_of_le (a.wick_mono z i.castSucc_lt_succ.le)).symm.compl_right


lemma Stable.pleat (h : a.Stable U) (j : Flute k n) :
    ((a.pleat k n).tab j).Keeps U :=
  (stableW ..).both_keeps (h _ _) (h _ _).compl

lemma External.pleat {c} (h : a.External c) (j : Flute k n) :
    ((a.pleat k n).tab j).Compat c :=
  (stableW ..).both_compat (h.tiles _ _ |>.symm) ((h.tiles _ _).symm.compl_left)

lemma Cross.pleat (h : a.Cross b) (j : Flute k n) :
    b.External ((a.pleat k n).tab j) := fun _ _ => (h _ _).pleat j

lemma Stable.wick (h : a.Stable U) (z : grid k) (i : Fin (n+1)) :
    rk ((a.wick z i).lit ⊓ U) = notch k i * rk U := by
  obtain ⟨l,r⟩ := notch_mem (k := k) i
  have hi : notch k i ≤ 1 := r.trans (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by norm_num)) |>.trans (by norm_num))
  rw [wick_lit,h.share,rel,a.clip_eq (mul_nonneg a.pos.le l)
    (mul_le_of_le_one_right a.pos.le hi),mul_div_cancel_left₀ _ a.pos.ne']

lemma Stable.fraction (h : a.Stable U) (j : Flute k n) :
    rk ((a.pleat k n).part j ⊓ U) = stride k n * rk U := by
  let b := a.wick j.1 j.2.castSucc
  let c := a.wick j.1 j.2.succ
  have l : b ≤ c := a.wick_mono _ j.2.castSucc_lt_succ.le
  have hb : b.Keeps (c.lit ⊓ U) := (compat_of_le l).1.inf (h _ _)
  have r := rk_sup_add_rk_inf (b.lit ⊓ (c.lit ⊓ U)) (b.dim ⊓ (c.lit ⊓ U))
  rw [hb.split,(b.split.disjoint.mono inf_le_left inf_le_left).eq_bot,Sb.rk_bot,
    ←inf_assoc,inf_eq_left.mpr l.1,←inf_assoc,inf_comm b.dim] at r
  unfold b c at r
  rw [h.wick,h.wick] at r
  simp only [notch,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at r
  change rk ((a.wick _ _).lit ⊓ (a.wick _ _).dim ⊓ U) = _
  linarith only [r]

end MDS

namespace Rack
open MDS
variable {ι : Type} [Fintype ι] (r : Rack X ι)
variable (k n)

omit [Fintype ι] in
lemma fits : Facets.Compatible (fun i => (r.ax i).pleat k n) := by
  intro i j a b
  by_cases h : i = j
  · subst j; exact (Facets.cohere ..)
  exact ((r.cross (Ne.symm h)).pleat b).pleat a

def fluted := (r.fits k n).product

variable {k n} {U : Sb X}

lemma fluted_holds (h : r.Holds U) : (r.fluted k n).Holds U :=
  (r.fits k n).holds fun i => (h i).pleat

lemma fluted_rank (h : r.Holds U) (a : ι → Flute k n) :
    rk ((r.fluted k n).part a ⊓ U) = rk U / Nat.card (ι → Flute k n) := by
  classical
  have c : (Nat.card (Flute k n) : ℝ) = 2^k*n := by
    rw [Nat.card_prod,card_grid,Nat.card_fin]; push_cast; rfl
  rw [Nat.card_fun,Nat.cast_pow,c,div_eq_mul_inv,←inv_pow,mul_comm,
    Nat.card_eq_fintype_card,←Finset.card_univ]
  change rk ((⨅ i, ((r.ax i).pleat k n).part (a i)) ⊓ U) = _
  rw [←Finset.inf_univ_eq_iInf]
  induction Finset.univ (α:=ι) using Finset.induction_on with
  | empty => simp
  | @insert i s m ih =>
    have t : (r.ax i).Stable (s.inf fun j => ((r.ax j).pleat k n).part (a j)) := by
      rw [Finset.inf_eq_iInf]
      exact stable_iInf fun j => stable_iInf fun l =>
        ((r.cross (ne_of_mem_of_not_mem l m)).pleat _).stable
    rw [Finset.inf_insert,inf_assoc,(t.inf (h i)).fraction,ih,stride,one_div,
      Finset.card_insert_of_notMem m,pow_succ',mul_assoc]

lemma fluted_le (a : ι → Flute k n) :
    (r.fluted k n).part a ≤ r.shape (fun i => pin (a i).1)
      (fun i => r.width i * notch k (a i).2.succ) :=
  iInf_mono fun _ => le_trans inf_le_left (wick_lit ..).le

end Rack

omit [NeZero n] [Fintype (grid k)] in
lemma fan {ι : Type} (f : Facets X ι) {V U : Sb X} (h : f.Holds U)
    {P : ι → Prop} (d : ∀ i, ¬ P i → V ≤ (f.tab i).dim) :
    V ⊓ U ≤ ⨆ i, ⨆ (_ : P i), f.part i ⊓ U := by
  let S := (⨅ i, ⨅ (_ : ¬P i), (f.tab i).dim) ⊓ U
  have a : V ⊓ U ≤ S := inf_le_inf (le_iInf₂ d) le_rfl
  have k : f.Holds S := fun j => (keeps_iInf fun i => keeps_iInf fun _ =>
    (f.cohere j i).2).inf (h j)
  refine a.trans ((f.pieces k).ge.trans (iSup_le fun i => ?_))
  by_cases t : P i
  · exact le_iSup₂_of_le i t (inf_le_inf le_rfl inf_le_right)
  have l : S ≤ (f.tab i).dim := inf_le_left.trans (iInf₂_le i t)
  rw [((f.tab i).split.disjoint.mono_right l).eq_bot]
  exact bot_le

open MDS

lemma Rack.enclose {ι : Type} [Fintype ι] (r : Rack X ι) {U : Sb X} (h : r.Holds U)
    (z : ι → grid k) {y} (l : ∀ i, y i ≤ r.width i / 2^k) :
    r.shape (pin ∘ z) y ⊓ U ≤
      ⨆ a, ⨆ (_ : ∀ i, (a i).1 = z i ∧ r.width i * notch k (a i).2.castSucc < y i),
        (r.fluted k n).part a ⊓ U := by
  apply fan _ (r.fluted_holds h)
  intro a q
  obtain ⟨i,b⟩ := not_forall.mp q
  refine le_trans (iInf_le _ i)
    (le_trans (b := ((r.ax i).curl (a i).1 (a i).2).dim) ?_ (le_iSup_of_le i le_rfl))
  rw [curl_dim,Function.comp_apply]
  by_cases e : (a i).1 = z i
  · have le := le_of_not_gt fun m => b ⟨e,m⟩
    rw [e,wick_lit]
    exact le_trans ((r.ax i).mono _ le) le_sup_right
  · exact le_trans ((r.ax i).mono _ (l i)) ((wick_other _ _ _ (Ne.symm e)).trans le_sup_left)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
