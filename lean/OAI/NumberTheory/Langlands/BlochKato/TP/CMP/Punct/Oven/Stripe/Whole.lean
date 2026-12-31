module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Block

/-!
# Rectangular sector space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven.Stripe

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} (S : Stripe O)
  {s s' : F.Axis → ℝ} {t t' : F.Axis → WithTop ℝ}
  {i j k l : F.Axis} {a b r u : ℝ}

abbrev quarter (s) := S.block s ⊤

def whole := ⨆ s, S.quarter s

theorem whole_sub (s t) : S.block s t ≤ S.whole :=
  (S.block_mono le_rfl le_top).trans (le_iSup S.quarter s)

theorem quarter_anti : Antitone S.quarter := fun _ _ h => S.block_mono h le_rfl

variable {x : F.Y}

theorem cover (hx : x ∈ S.whole) : ∃ s, x ∈ S.quarter s :=
  (Submodule.mem_iSup_of_directed _ S.quarter_anti.directed_le).mp hx

/-- Include empty rectangles. -/
def cell (s t) := if Live s t then S.block s t else ⊥

@[simp] theorem cell_top : S.cell s ⊤ = S.quarter s := ite_eq_left live_top

theorem cell_le : S.cell s t ≤ S.block s t := by unfold cell; split <;> simp

theorem cell_mono (f : s' ≤ s) (g : t ≤ t') : S.cell s t ≤ S.cell s' t' := by
  unfold cell
  split
  · rename_i h
    rw [ite_eq_left (h.mono f g)]
    exact S.block_mono f g
  exact bot_le

theorem cell_zero (h : ¬ Live s t) : S.cell s t = ⊥ := ite_eq_right h

theorem cell_solid : Solid (S.cell s t) := by
  unfold cell; split
  · exact S.block_solid (by assumption)
  exact solid_bot

theorem cell_split (hi : t i = ⊤) (y : s i < b) :
    S.cell s (update t i b) ⊔ S.cell (update s i b) t = S.cell s t ∧
    Disjoint (S.cell s (update t i b)) (S.cell (update s i b) t) := by
  by_cases h : Live s t
  · simpa [cell,h,h.lo y,h.hi hi b] using S.divide h hi y
  rw [S.cell_zero h]
  have l : update t i (↑b) ≤ t := by
    intro j; by_cases e : j = i <;> simp [e,hi]
  have r : s ≤ update s i b := by
    intro j; by_cases e : j = i <;> simp [e,y.le]
  rw [S.cell_zero (fun x => h (x.mono le_rfl l)),
      S.cell_zero (fun x => h (x.mono r le_rfl))]
  simp

theorem tail (h : ∀ a, x ∈ S.quarter (update s i a)) : x = 0 := by
  have f := S.flag (s := s) live_top (i := i) rfl
  change x ∈ (⊥ : F.Site)
  rw [← f.toGood.clear, Submodule.mem_iInf]
  intro a
  obtain ⟨b,e,pos⟩ : ∃ b, a ≤ b ∧ 0 < b := ⟨max a 1,le_max_left ..,by positivity⟩
  let t := S.tile i
  let r := b / t.ratio t.hi
  have rp := div_pos pos (t.ratio_pos t.hi)
  apply F.nib_anti _ _ _ e
  apply F.nib_one f.here
  rw [depth,ite_eq_right f.ne,max_eq_left pos.le]
  have g := S.flag (s := update s i (s i+r)) live_top (i := i) rfl
  apply t.post_low f rp.le pos (div_mul_cancel₀ _ (t.ratio_pos _).ne').ge
  have keep : (S.all).Keeps (F.box (F.active ⊤) (S.twist (update s i (s i+r)) ⊤)) := by
    simpa using S.keeps g.toGood g.perm
  have h' := keep.le_part (S.through f.axis.1 f.axis.2) (h (s i+r))
  rwa [S.twist_left, add_sub_cancel_left] at h'

theorem cell_wt (p : ∀ i, t i ≠ ⊤) :
    wt (S.cell s t) ≤ ENNReal.ofReal (F.rate (F.active t) (F.active t) (S.twist s t) 0) := by
  unfold cell
  split
  · rename_i h
    have g := S.good h
    have y : F.nib (F.active t) (S.twist s t) (F.active t) 0 = ⊥ := by
      rw [show F.active t = insert F.z ∅ from F.active_bounded p] at *
      rw [g.nib_perm (by simp), nib_empty]
    rw [← g.bill,y,gap_bot]
    exact wt_map_le ..
  · simp

theorem cell_finite (p : ∀ i, t i ≠ ⊤) : wt (S.cell s t) < ⊤ :=
  (S.cell_wt p).trans_lt ENNReal.ofReal_lt_top

theorem thin (p : ∀ j, t j ≠ ⊤) (hi : t i ≤ b)
    (h : ∀ a < b, x ∈ S.cell (update s i a) t) : x = 0 := by
  obtain ⟨c,e⟩ := WithTop.ne_top_iff_exists.mp (p i)
  have cb := WithTop.coe_le_coe.mp (e.le.trans hi)
  let B := F.active t
  let d a := S.twist (update s i a) t
  have cont : Continuous (fun a => F.rate B B (d a) 0) := by
    refine continuous_const.mul (continuous_finsetProd _ (fun j hj => ?_))
    let k := F.toAx (i := j) ⟨(mem_sdiff.mp hj).1,
      Ne.symm (ne_of_mem_of_not_mem (F.active_z t) (mem_sdiff.mp hj).2)⟩
    obtain ⟨r,v⟩ := WithTop.ne_top_iff_exists.mp (p k)
    change Continuous (fun a => F.girth (S.twist (update s i a) t) k)
    simp_rw [S.girth v.symm]
    by_cases y : k = i
    · simp_rw [y, update_self]
      fun_prop
    simp_rw [update_of_ne y]
    exact continuous_const
  have y : F.rate B B (d c) 0 = 0 := by
    have no : i.val ∉ B := mt (F.mem_active (t := t) i).mp (p i)
    unfold d
    rw [F.rate_insert (F.openAx i).1 no,S.girth e.symm,update_self,sub_self,zero_mul,mul_zero]
  let L := ⨅ a, ⨅ (_ : a < c), S.cell (update s i a) t
  have hx : x ∈ L := by
    simp only [L,Submodule.mem_iInf]
    exact fun _ u => h _ (u.trans_le cb)
  have hz : wt L ≤ ENNReal.ofReal (F.rate B B (d c) 0) := by
    apply ge_of_tendsto (ENNReal.tendsto_ofReal
      ((cont.tendsto c).mono_left (nhdsWithin_le_nhds (s := Set.Iio c))))
    filter_upwards [self_mem_nhdsWithin] with a u
    exact (wt_mono (iInf₂_le a (show a < c from u))).trans (S.cell_wt p)
  rw [y,ENNReal.ofReal_zero,nonpos_iff_eq_zero] at hz
  have : L = ⊥ := wt_eq_zero.mp hz
  rwa [this] at hx

/-- Global radial kernel. -/
def rope (i j : F.Axis) (r : ℝ) :=
  if i = j then (⊥ : F.Site) else ⨆ s, S.knot s ⊤ i j r

@[simp] theorem self : S.rope i i r = ⊥ := ite_eq_left rfl

theorem rope_gen (e : i ≠ j) : S.knot s t i j r ≤ S.rope i j r := by
  rw [rope,ite_eq_right e]
  exact le_iSup_of_le s (S.knot_mono le_rfl le_top)

theorem rope_mem (e : i ≠ j) (hx : x ∈ S.rope i j r) : ∃ s, x ∈ S.knot s ⊤ i j r := by
  have a : Antitone (fun s => S.knot s ⊤ i j r) := fun _ _ h => S.knot_mono h le_rfl
  rwa [rope,ite_eq_right e,Submodule.mem_iSup_of_directed _ a.directed_le] at hx

theorem rope_le {p : F.Site} (h : i ≠ j → ∀ s, S.knot s ⊤ i j r ≤ p) : S.rope i j r ≤ p := by
  unfold rope; split
  · exact bot_le
  exact iSup_le (h (by assumption))

theorem rope_sub : S.rope i j r ≤ S.whole :=
  S.rope_le fun e _ => (S.knot_le live_top rfl rfl e).trans (S.whole_sub ..)

theorem rope_anti (h : a ≤ b) : S.rope i j b ≤ S.rope i j a :=
  S.rope_le fun e _ => (S.knot_anti h).trans (S.rope_gen e)

theorem rope_flip : S.rope i j r ≤ S.rope j i r :=
  S.rope_le fun e _ => S.knot_symm.le.trans (S.rope_gen e.symm)

theorem rope_symm : S.rope i j r = S.rope j i r := le_antisymm S.rope_flip S.rope_flip

theorem rope_tri (ha : 0 ≤ a) (hb : 0 ≤ b) :
    S.rope i j (a+b) ≤ S.rope i k a ⊔ S.rope k j b := by
  by_cases e : i = k
  · subst k
    exact (S.rope_anti (le_add_of_nonneg_left ha)).trans le_sup_right
  by_cases f : j = k
  · subst k
    exact (S.rope_anti (le_add_of_nonneg_right hb)).trans le_sup_left
  rw [S.rope_symm (i := k)]
  apply S.rope_le
  intro g s
  exact (S.tri (S.two live_top rfl rfl g) (S.two live_top rfl rfl e)
    (S.two live_top rfl rfl f) ha hb).trans (sup_le_sup (S.rope_gen e) (S.rope_gen f))

private theorem reflect_split {X : Type*} [Lattice X] [OrderBot X] [IsModularLattice X]
    {p q k r : X} (a : p ≤ q) (b : k ≤ r) (d : Disjoint q r) :
    (p ⊔ k) ⊓ r ≤ k := by
  rw [sup_comm,sup_inf_assoc_of_le _ b,(d.mono_left a).eq_bot,sup_bot_eq]

variable (h : Live s t) (hi : t i = ⊤) (hj : t j = ⊤) (ij : i ≠ j)
include h hi hj ij

private theorem bind (rp : 0 < r) (f : s' ≤ s) (e : s i = s' i)
    (hx : x ∈ S.block s t) (y : x ∈ S.knot s' ⊤ i j r) :
    x ∈ S.knot s t i j r := by
  have v := (S.exchange (s := s') live_top rfl rfl ij rp).2
  refine reflect_split ?_ (S.knot_mono f le_top) v ⟨(S.exchange h hi hj ij rp).1.ge hx,y⟩
  exact S.block_mono f (fun k => by by_cases p : k = i <;> simp [p,e])

theorem localize (hx : x ∈ S.block s t) (y : x ∈ S.rope i j r) :
    x ∈ S.knot s t i j r := by
  rcases le_or_gt r 0 with rp|rp
  · rwa [S.knot_zero h hi hj ij rp]
  obtain ⟨u,f⟩ := S.rope_mem ij y
  let w := s ⊓ u
  let p := update w i (s i)
  have ps : p ≤ s := by
    intro k; by_cases e : k = i <;> simp [p,e,w]
  have wp : w ≤ p := by
    intro k; by_cases e : k = i <;> simp [p,e,w]
  apply S.bind h hi hj ij rp ps (by simp [p]) hx
  rw [S.knot_symm]
  apply S.bind live_top rfl rfl ij.symm rp wp (by simp [p,ij.symm])
    (S.block_mono ps le_top hx)
  rw [S.knot_symm]
  exact S.knot_mono inf_le_right le_rfl f

end Oven.Stripe
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
