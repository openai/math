module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
import OAI.NumberTheory.Langlands.Wires.RunningPeriod
import OAI.NumberTheory.Langlands.Wires.Up
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Exactness and crossings of links between slot readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Cloud Display Wires
open scoped Ac
open Filter


section

variable {A : Cloud} {d : ℝ} {X Y Z : A.N} {f : A.W.Mat X Y} {g : A.W.Mat Y Z}

lemma epic_wr (h : (A.W.coeff f d).Epic) (T) :
    (A.W.coeff (A.R.active.wr f T) d).Epic := by
  apply (len_faithful _).epic_of_rk
  rw [← crk, A.R.crk_wr, crk, Length.rk_epic _ h,
    A.W.len_eval, A.W.len_eval, A.R.rank_tensor, mul_assoc]

lemma short_wr (h : ShortExactA (A.W.coeff f d) (A.W.coeff g d)) (T) :
    ShortExactA (A.W.coeff (A.R.active.wr f T) d) (A.W.coeff (A.R.active.wr g T) d) := by
  refine ⟨(len_faithful _).monic_of_rk ?_,
    (len_faithful _).exact_of_rk_add ?_ ?_, epic_wr h.epic _⟩
  · rw [← crk, A.R.crk_wr, crk, Length.rk_monic _ h.monic,
      A.W.len_eval, A.W.len_eval, A.R.rank_tensor, mul_assoc]
  · rw [A.R.coeff_wr,A.R.coeff_wr, ← Active.wr_seq,h.exact.seq_eq_zero,Active.wr_zero]
  · rw [← crk, ← crk, A.R.crk_wr, A.R.crk_wr, crk, crk,
      Length.rk_monic _ h.monic, Length.rk_epic _ h.epic, ← add_mul, ← Length.add _ h,
      A.W.len_eval, A.W.len_eval, A.R.rank_tensor, mul_assoc]

lemma epic_wl (h : (A.W.coeff f d).Epic) (T) :
    (A.W.coeff (A.R.active.wl T f) d).Epic := by
  apply (len_faithful _).epic_of_rk
  rw [← crk, A.R.crk_wl, crk, Length.rk_epic _ h,
    A.W.len_eval, A.W.len_eval, A.R.rank_tensor, mul_left_comm]

lemma short_wl (h : ShortExactA (A.W.coeff f d) (A.W.coeff g d)) (T) :
    ShortExactA (A.W.coeff (A.R.active.wl T f) d) (A.W.coeff (A.R.active.wl T g) d) := by
  refine ⟨(len_faithful _).monic_of_rk ?_,
    (len_faithful _).exact_of_rk_add ?_ ?_, epic_wl h.epic _⟩
  · rw [← crk, A.R.crk_wl, crk, Length.rk_monic _ h.monic,
      A.W.len_eval, A.W.len_eval, A.R.rank_tensor, mul_left_comm]
  · rw [A.R.coeff_wl,A.R.coeff_wl, ← Active.wl_seq,h.exact.seq_eq_zero,Active.wl_zero]
  · rw [← crk, ← crk, A.R.crk_wl, A.R.crk_wl, crk, crk,
      Length.rk_monic _ h.monic, Length.rk_epic _ h.epic, ← mul_add, ← Length.add _ h,
      A.W.len_eval, A.W.len_eval, A.R.rank_tensor, mul_left_comm]

lemma ker_up [A.Central] {e : ℝ} {j : A.W.Mat X Z} (he : e ≤ d)
    (h : A.W.coeff f e ≫ₐ A.W.coeff g e = A.W.coeff j e) :
    (A.W.coeff f d).ker ⊓ (tau e _).ker ≤ (A.W.coeff j d).ker := by
  rw [tau_ker, ← A.W.up_range he]
  intro x hx
  obtain ⟨hx,y,rfl⟩ := hx
  rw [Mor.mem_ker, ← Mor.seq_apply, A.W.up_coeff] at hx ⊢
  rw [Mor.seq_apply] at hx
  have l := (A.W.up_monic he Y) (hx.trans (Mor.map_zero (A.W.up he Y)).symm)
  rw [← h, Mor.seq_apply, Mor.seq_apply,l,Mor.map_zero,Mor.map_zero]

end

lemma Slots.Filtered.short {L : Type} [Serre.Available.{0}] [Brew]
    {B : Cloud} {D : DiskChart} {V : UFrame L} {S : Slots B D V}
    {c : ℝ} {w : Wave D L} (h : S.Filtered c w)
    {s t u : ℝ} (hs : 0 < s) (hu : 0 < u) (hadd : s + u = t) (d) :
    ShortExactA
      ((V.brew fun _ => B).W.coeff (S.ins c w s t) d)
      ((V.brew fun _ => B).W.coeff (S.cut c w t u) d) := by
  have lt : s < t := hadd ▸ lt_add_of_pos_right _ hu
  refine ⟨h.ins_monic hs lt d, ExactA.iff_range.mpr ?_, h.cut_epic hu (by linarith) d⟩
  have : u = t - s := by linarith
  subst u
  exact h.ins_range hs lt d

variable [Serre.Available.{0}] [Brew]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}

local notation "Sea" => V.brew fun _ => B
local notation "Low" => U.brew fun _ => B
local notation "Pool" => U.brew fun _ => Sea

variable {K : I → (V.brew fun _ => B).N}

namespace Display.Shot
variable (s t u : Shot S a U K)

lemma fits (i) :
    (Wave.fixed (s.z i) : Wave D L).Fits a.c :=
  Wave.fits_fixed a.pos (s.z i).2.1

structure Adds : Prop where
  left : s.z = t.z
  right : t.z = u.z
  add (i) : s.t i + u.t i = t.t i

variable {s t u}

lemma cross_of_eq (hz : s.z = t.z) (ht : ∀ i, t.t i ≤ s.t i) (d) :
    s.Cross t d :=
  fun i => ⟨ht i, .inl (congrFun hz i)⟩

lemma Cross.le {d} (h : s.Cross t d) : ∀ i, t.t i ≤ s.t i :=
  fun i => (h i).1

lemma Adds.lt (h : s.Adds t u) : ∀ i, s.t i < t.t i :=
  fun i => (h.add i) ▸ lt_add_of_pos_right _ (u.tpos i)

lemma Adds.cross (h : s.Adds t u) (d) : t.Cross u d :=
  cross_of_eq h.right (fun i => h.add i ▸ le_add_of_nonneg_left (s.tpos i).le) _

variable (hs : S.Regular)
include hs

lemma Adds.scale (h : s.Adds t u) : t.scale = s.scale + u.scale := by
  refine tendsto_nhds_unique t.tends ((s.tends.add u.tends).congr (fun i => ?_))
  rw [(Sea).R.rank_tensor,(Sea).R.rank_tensor,(Sea).R.rank_tensor,
    hs.rank (s.tpos i),hs.rank (u.tpos i),hs.rank (t.tpos i),← mul_add,h.add i]

lemma Adds.short (h : s.Adds t u) (d) :
    ShortExactA ((Pool).W.coeff (s.ins t) d) ((Pool).W.coeff (t.cut u) d) := by
  rw [ins,cut,U.coeff_bmat,U.coeff_bmat]
  refine ULPlan.map_short _ _ _ _ (.of_forall fun i => short_wl ?_ _)
  rw [← h.right, ← h.left]
  exact (hs.filtered (s.fits i)).short (s.tpos i) (u.tpos i) (h.add i) d

lemma cut_epic (h : ∀ i, t.t i ≤ s.t i) (d) :
    ((Pool).W.coeff (s.cut t) d).Epic := by
  rw [cut,U.coeff_bmat]
  exact ULPlan.map_epic _ _ _ (.of_forall fun i =>
    epic_wl ((hs.filtered (t.fits i)).cut_epic (t.tpos i) (h i) d) _)

lemma cut_cut {d} (h : ∀ i, t.t i ≤ s.t i) (k : t.Cross u d) :
    (Pool).W.coeff (s.cut t) d ≫ₐ (Pool).W.coeff (t.cut u) d = (Pool).W.coeff (s.cut u) d := by
  rw [cut,cut,cut,U.coeff_bmat,U.coeff_bmat,U.coeff_bmat,← ULPlan.map_seq]
  apply ULPlan.map_congr
  intro i
  rw [(Sea).R.coeff_wl,(Sea).R.coeff_wl,(Sea).R.coeff_wl,← Active.wl_seq, ← coeff_seq]
  obtain ⟨hu,he|⟨q,he,cap⟩⟩ := k i
  · rw [he,(hs.filtered (u.fits i)).cut_cut (u.tpos i) hu (h i)]
  · rw [hs.cut_cross (t.fits i) (u.fits i) (Wave.close_fixed he) (u.tpos i) hu (h i) cap]

variable [Blend]

omit hs in
@[instance_reducible]
def reduce (s t : Shot S a U K) (d) (X) :=
  (s.link t d (s.cut t)).app X

omit hs in
@[instance_reducible]
def increase (s t : Shot S a U K) (d) (X) :=
  (s.link t d (s.ins t)).app X

lemma Adds.short_app (h : s.Adds t u) (d X) :
    ShortExactA (s.increase t d X) (t.reduce u d X) :=
  short_wr (h.short hs d) _

lemma epic (h : ∀ i, t.t i ≤ s.t i) (d X) :
    (s.reduce t d X).Epic :=
  epic_wr (cut_epic hs h d) _

lemma reduce_reduce {d} (h : ∀ i, t.t i ≤ s.t i) (k : t.Cross u d) (X) :
    s.reduce t d X ≫ₐ t.reduce u d X = s.reduce u d X := by
  simp only [reduce, link, Running.coeff_wr, ← Active.wr_seq, cut_cut hs h k]

lemma near [B.Central] {e d} (he : e ≤ d)
    (h : ∀ i, t.t i ≤ s.t i) (k : t.Cross u e) (X) :
    (s.reduce t d X).ker ⊓ (tau e _).ker ≤ (s.reduce u d X).ker :=
  ker_up he (reduce_reduce hs h k X)

omit [Blend]

open scoped Topology

@[instance_reducible]
def resize (s : Shot S a U K) (c : ℝ) (hc : 0 < c) : Shot S a U K where
  z := s.z
  t i := c * s.t i
  tpos i := mul_pos hc (s.tpos i)
  scale := c * s.scale
  pos := mul_pos hc s.pos
  tends := (s.tends.const_mul c).congr (fun i => by
    rw [(Sea).R.rank_tensor,(Sea).R.rank_tensor,hs.rank (s.tpos i),
      hs.rank (mul_pos hc (s.tpos i)),mul_left_comm])

lemma prolong {e d} (he : 0 < e) (hed : e ≤ d)
    (hz : s.z = u.z) (h : s.Cross t e) (k : t.Cross u e) :
    ∃ l : Shot S a U K, l.Cross s d ∧ l.Cross t d ∧ l.Cross u d := by
  have a : 1 ≤ d / e := (one_le_div he).mpr hed
  have b : 0 < d / e := zero_lt_one.trans_le a
  let l := s.resize hs _ b
  have hl i : s.t i ≤ l.t i := le_mul_of_one_le_left (s.tpos i).le a
  have ht i : t.t i ≤ l.t i := (h.le i).trans (hl i)
  refine ⟨l, cross_of_eq (s:=l) (t:=s) rfl hl d, ?_,
    cross_of_eq (s:=l) hz (fun i => (k.le i).trans (ht i)) d⟩
  intro i
  refine ⟨ht i,?_⟩
  obtain ⟨c,r|⟨q,r,v⟩⟩ := h i
  · exact .inl r
  refine .inr ⟨q,r,?_⟩
  have m := pos_of_mul_pos_left (he.trans_le v) (sub_nonneg.mpr c)
  apply (show d ≤ _ from (div_mul_cancel₀ d he.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left v b.le)).trans
  rw [mul_left_comm, mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (le_mul_of_one_le_left (t.tpos i).le a) _) m.le

end Display.Shot

end OAI.NumberTheory.Langlands.ArithmeticShtukas
