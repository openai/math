module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Pressure addition on stacks

In particular for columns, projected cuts in stack coordinates need not witness
attainment of pressure: everything here requires bounded-above degrees only.

* `P_echelon`: upper inequality, replacing every target by an echelon split.
* `P_box`: equality for split targets. `P_le_sum`: combination.
* `PBetween_box`: equality for intervals with split endpoints, split targets.
* `H_interval_box`: specialization (also `H_sum`).

In all, assume `Feasible` in the parts and regular left endpoints. `feasible`
and `feasible_iff` to trade separately. Right endpoints and targets even allowed
outside the host, except `P_le_sum` (for convenience).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {D : Deg L ℝ}

theorem Feasible.sum_P_le_iff {ds : ι → Deg L ℝ} (h : ∀ i, (ds i).Feasible)
    {p : ι → Pens κ L} {t c : ℝ} :
    (∑ i, (ds i).P (p i) t) ≤ c ↔
      ∀ (x : ι → L), (∀ i, (ds i).Reg (x i)) → (∑ i, (ds i).pObj (p i) t (x i)) ≤ c := by
  refine ⟨fun le x hx => le_trans (Finset.sum_le_sum fun i _ =>
    (h i).pObj_le_P _ _ (hx i)) le, ?_⟩
  intro b
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (Fintype.card ι + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose x hx hv using fun i =>
    ((h i).lt_P_iff (p := p i) (t := t)).mp
      (sub_lt_self _ hδ)
  refine le_trans (Finset.sum_le_sum (fun i _ => (sub_lt_iff_lt_add.mp (hv i)).le)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine add_le_add (b x hx) ?_
  have e : (Fintype.card ι + 1 : ℝ) * δ = ε := mul_div_cancel₀ _ (by positivity)
  rw [add_mul,one_mul] at e
  exact e ▸ le_add_of_nonneg_right hδ.le

omit [OrderBot L] [LenZero L] in
theorem Feasible.feasible_interval {a b} (h : D.Feasible) (ha : D.Reg a) (hab : a ≤ b) :
    (D.interval a b).Feasible where
  nonempty := ⟨⟨a,le_rfl,hab⟩,ha⟩
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨c - D.deg a, fun _ hx => sub_le_sub_right (hc hx) _⟩
  host := ⟨⟨b,hab,le_rfl⟩, fun x _ => x.2.2⟩

theorem Feasible.PBetween_empty {C : Sheet} [C.Length] {D : Deg C.Cut ℝ} {a b}
    (h : D.Feasible) (ha : D.Reg a) (hab : a ≤ b) (t : ℝ) :
    D.PBetween a b .empty t = (D.interval a b).H (-t) := by
  let : Fact (a ≤ b) := ⟨hab⟩
  let : LenZero (Icc a b) := ⟨sub_self _⟩
  have f := h.feasible_interval ha hab
  have e (x : Icc a b) :
      (D.interval a b).score (-t) x = D.pObj .empty t x - D.pObj .empty t a := by
    rw [pObj_empty, pObj_empty]
    change D.deg x - D.deg a - -t * (len (x : C.Cut) - len a) = _
    ring
  unfold PBetween
  apply le_antisymm
  · rw [sub_le_iff_le_add, h.P_restrict_le_iff ⟨_,ha,le_rfl,hab⟩]
    intro x hx hmem
    rw [← sub_le_iff_le_add, ← e ⟨x,hmem⟩]
    exact f.score_le_H _ hx
  · rw [f.H_le_iff]
    intro x hx
    rw [e]
    exact sub_le_sub_right (h.pObj_le_P_restrict _ _ hx x.2) _

theorem Law.PBetween_bot {u} (h : D.Law) (hu : ∀ ⦃x⦄, D.Reg x → x ≤ u)
    (p : Pens κ L) (t : ℝ) : D.PBetween ⊥ u p t = D.P p t := by
  rw [PBetween, h.pObj_bot, sub_zero]
  exact P_congr (fun _ => ⟨And.left, fun hx => ⟨hx,bot_le,hu hx⟩⟩) fun _ _ => rfl

end OAI.NumberTheory.BSD.RADCOM.Deg

namespace OAI.NumberTheory.BSD.RADCOM.Chart.Stable
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable {G : Sheet} {S : Shell G} {c : Chart S ℝ} {A : S.F}
  {ι κ : Type*} [Fintype κ] {a : ι → S.F}

section
variable [Finite ι] {s : G.Stack ι} (hs : c.Stable s a A) (hc : c.Law)
include hs hc

theorem feasible (hf : ∀ i, (c.D (a i)).Feasible) : (c.D A).Feasible where
  nonempty := ⟨_,hc.bot hs.ok⟩
  bdd := by
    let := Fintype.ofFinite ι
    choose b hb using fun i => (hf i).bdd
    refine ⟨∑ i, b i, fun X hx => (hs.le_echelon hc hx).trans ?_⟩
    let U i := (s.pr i).map (s.echelon X)
    have e : s.box U = s.echelon X := s.split_echelon (hs.total.symm ▸ hc.le hx)
    have hr i : c.Reg (a i) (U i) := (hs.pr i).map hc (hs.echelon hc hx)
    rw [← e, hs.deg_box hc hr]
    exact Finset.sum_le_sum fun i _ => hb i (hr i)
  host := ⟨_,fun _ => hc.le⟩

theorem feasible_iff : (c.D A).Feasible ↔ ∀ i, (c.D (a i)).Feasible := by
  refine ⟨fun h i => ⟨⟨_,hc.bot (hs.ok_part i)⟩,?_,⟨_,fun _ => hc.le⟩⟩, hs.feasible hc⟩
  obtain ⟨b,hb⟩ := h.bdd
  exact ⟨b, fun _ hx => ((hs.tight_inc hc i).deg_map_mono hc (s.mono_inc i) hx).ge.trans
    (hb ((hs.inc i).map hc hx))⟩

variable [G.Length]

theorem pObj_echelon {p : Pens κ G.Cut} (hp : p.Nonneg) {X} (hx : c.Reg A X) (t : ℝ) :
    (c.D A).pObj p t X ≤ (c.D A).pObj (p.map s.echelon) t (s.echelon X) := by
  have le := hs.total.symm ▸ hc.le hx
  unfold Deg.pObj
  rw [s.len_echelon le]
  refine sub_le_sub (add_le_add (hs.le_echelon hc hx) le_rfl) ?_
  rw [Pens.loss_eq, Pens.loss_eq]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (s.gap_echelon le (p.tgt j)) (hp j)

theorem P_echelon (hf : (c.D A).Feasible) {p : Pens κ G.Cut} (hp : p.Nonneg) (t : ℝ) :
    (c.D A).P p t ≤ (c.D A).P (p.map s.echelon) t :=
  hf.P_le_iff.mpr fun _ hx =>
    (hs.pObj_echelon hc hp hx t).trans (hf.pObj_le_P _ _ (hs.echelon hc hx))

end

variable [G.Length] [Fintype ι] {s : G.Stack ι} (hs : c.Stable s a A) (hc : c.Law)
include hs hc

theorem pObj_box {U : ι → G.Cut} (hu : ∀ i, c.Reg (a i) (U i))
    (p : Pens κ (ι → G.Cut)) (t : ℝ) :
    (c.D A).pObj (p.map s.box) t (s.box U) =
      ∑ i, (c.D (a i)).pObj (p.map (· i)) t (U i) := by
  have le i : U i ≤ (s.part i).full := (hs.part i).symm ▸ hc.le (hu i)
  unfold Deg.pObj
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, s.len_box le, Finset.mul_sum]
  refine congrArg₂ (· - ·) (congrArg (· + _) (hs.deg_box hc hu)) ?_
  simp only [Pens.loss_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    change p.w j * gap (s.box U) (s.box (p.tgt j)) = _
    rw [s.gap_box le,Finset.mul_sum]
    rfl

variable (hf : ∀ i, (c.D (a i)).Feasible)
include hf

theorem P_restrict_box {U V : ι → G.Cut} (hu : ∀ i, c.Reg (a i) (U i))
    (le : ∀ i, U i ≤ V i) {p : Pens κ (ι → G.Cut)} (hp : p.Nonneg) (t : ℝ) :
    ((c.D A).restrict (· ∈ Icc (s.box U) (s.box V))).P (p.map s.box) t =
    ∑ i, ((c.D (a i)).restrict (· ∈ Icc (U i) (V i))).P (p.map (· i)) t := by
  have f := hs.feasible hc hf
  apply le_antisymm
  · rw [f.P_restrict_le_iff ⟨_, hs.box hc hu, le_rfl, s.box_mono le⟩]
    intro X hx hi
    have lx : X ≤ s.total.full := hs.total.symm ▸ hc.le hx
    let W i := (s.pr i).map (s.echelon X)
    have e : s.box W = s.echelon X := s.split_echelon lx
    have hr i : c.Reg (a i) (W i) := (hs.pr i).map hc (hs.echelon hc hx)
    have el z := (s.split_box z).echelon_eq
    have l : ∀ i, U i ≤ W i :=
      (s.box_le_box_iff fun i => (hs.part i).symm ▸ hc.le (hu i)).mp
        (by rw [e, ← el U]; exact s.echelon_mono hi.1)
    have r : ∀ i, W i ≤ V i :=
      (s.box_le_box_iff fun i => (hs.part i).symm ▸ hc.le (hr i)).mp
        (by rw [e, ← el V]; exact s.echelon_mono hi.2)
    refine (hs.pObj_echelon hc (p := p.map s.box) hp hx t).trans ?_
    rw [Pens.map_map, funext el, ← e, hs.pObj_box hc hr]
    exact Finset.sum_le_sum fun i _ =>
      (hf i).pObj_le_P_restrict _ _ (hr i) ⟨l i,r i⟩
  · rw [Deg.Feasible.sum_P_le_iff fun i => (hf i).restrict ⟨_,hu i,le_rfl,le i⟩]
    intro W hw
    have h i := (hw i).1
    exact (hs.pObj_box hc h _ t).ge.trans (f.pObj_le_P_restrict _ _ (hs.box hc h)
      ⟨s.box_mono fun i => (hw i).2.1,s.box_mono fun i => (hw i).2.2⟩)

theorem PBetween_box {U V : ι → G.Cut} (hu : ∀ i, c.Reg (a i) (U i))
    (le : ∀ i, U i ≤ V i) {p : Pens κ (ι → G.Cut)} (hp : p.Nonneg) (t : ℝ) :
    (c.D A).PBetween (s.box U) (s.box V) (p.map s.box) t =
      ∑ i, (c.D (a i)).PBetween (U i) (V i) (p.map (· i)) t := by
  unfold Deg.PBetween
  rw [Finset.sum_sub_distrib, hs.pObj_box hc hu, hs.P_restrict_box hc hf hu le hp]

theorem H_interval_box {U V : ι → G.Cut} (hu : ∀ i, c.Reg (a i) (U i))
    (le : ∀ i, U i ≤ V i) (t : ℝ) :
    ((c.D A).interval (s.box U) (s.box V)).H t =
      ∑ i, ((c.D (a i)).interval (U i) (V i)).H t := by
  have h := hs.PBetween_box hc hf hu le (p := .empty) (fun i => i.elim) (-t)
  rw [Pens.map_empty, (hs.feasible hc hf).PBetween_empty (hs.box hc hu) (s.box_mono le),
    neg_neg] at h
  exact h.trans <| Finset.sum_congr rfl fun i _ => by
    rw [Pens.map_empty, (hf i).PBetween_empty (hu i) (le i), neg_neg]

theorem P_box {p : Pens κ (ι → G.Cut)} (hp : p.Nonneg) (t : ℝ) :
    (c.D A).P (p.map s.box) t =
      ∑ i, (c.D (a i)).P (p.map (· i)) t := by
  have h := hs.PBetween_box hc hf (fun i => hc.bot (hs.ok_part i))
    (fun i => bot_le (a := (s.part i).full)) hp t
  rw [s.box_bot,s.box_full,hs.total,
    (hc.law hs.ok).PBetween_bot (fun _ => hc.le)] at h
  exact h.trans <| Finset.sum_congr rfl fun i _ => by
    rw [hs.part i, (hc.law (hs.ok_part i)).PBetween_bot (fun _ => hc.le)]

theorem H_sum (t : ℝ) :
    (c.D A).H t = ∑ i, (c.D (a i)).H t := by
  simpa only [Pens.map_empty, Deg.P_empty, neg_neg] using
    hs.P_box hc hf (p := .empty) (fun i => i.elim) (-t)

theorem P_split {p : Pens κ G.Cut} (hp : p.Nonneg) (ht : ∀ j, s.Split (p.tgt j)) (t : ℝ) :
    (c.D A).P p t =
      ∑ i, (c.D (a i)).P (p.map (s.pr i).map) t := by
  let q := p.map (fun X i => (s.pr i).map X)
  have e : q.map s.box = p := Pens.ext rfl (funext fun j => ht j)
  exact (congrArg (fun p => (c.D A).P p t) e.symm).trans
    (hs.P_box hc hf (p := q) hp t)

theorem P_le_sum {p : Pens κ G.Cut} (hp : p.Nonneg) (ht : ∀ j, p.tgt j ≤ s.total.full) (t : ℝ) :
    (c.D A).P p t ≤
      ∑ i, (c.D (a i)).P (p.map fun X => (s.pr i).map (s.echelon X)) t :=
  (hs.P_echelon hc (hs.feasible hc hf) hp t).trans_eq
    (hs.P_split hc hf (p := p.map s.echelon) hp (fun j => s.split_echelon (ht j)) t)

end OAI.NumberTheory.BSD.RADCOM.Chart.Stable
