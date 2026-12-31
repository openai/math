module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Weight

/-! Multiple matching. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}
variable {σ : Type*} {b : BaseGeo X}
variable {ι : Type*}

/-- Independent pairs on the same object, with common age and frequency. -/
structure Warp (b : BaseGeo X) (σ ι : Type*) where
  pair : ι → Reel b σ
  across : Across (fun i => (pair i).panel)

namespace Warp

variable [Measured C] [LengthComplete C] (w : Warp b σ ι)

abbrev panel := fun i => (w.pair i).panel

omit [Measured C] [LengthComplete C] in
lemma fixed (u) : Fixed w.panel (b.age u) :=
  fun i => (w.pair i).fixed u

def hand (s : ι → Stamp σ) : Hand w.panel :=
  fun i => (w.pair i).stamp (s i)

def box (u s) := cell (w.hand s) (b.age u)

lemma box_factor (u s i) : w.box u s ≤ (w.pair i).rect u (s i) :=
  le_inf (cell_le ..) (cell_le_base ..)

lemma box_pos {u s} (h : w.box u s ≠ ⊥) (i) : 0 < (s i).y ∧ 0 < (s i).z :=
  (w.pair i).rect_pos fun k => h (le_bot_iff.mp ((w.box_factor u s i).trans k.le))

def freeze (s i) := w.across.others (w.hand s) i

lemma freeze_box (u s i) :
    (w.freeze s i).castOn ((w.pair i).rect u (s i)) = w.box u s :=
  w.across.others_cast (w.hand s) _ i (w.fixed _) fun _ _ => rfl

lemma freeze_test [DecidableEq ι] {s : ι → Stamp σ} {i u t U} :
    (w.pair i).rect u t ≤ (w.freeze s i).iris.pull U ↔
      w.box u (Function.update s i t) ≤ U := by
  have h : ∀ j, j ≠ i → w.hand s j = w.hand (Function.update s i t) j := by
    intro j h
    simp [hand,h]
  rw [box,w.across.test _ i (w.fixed u) h,Reel.rect]
  simp only [freeze,hand,Function.update_self]

variable [Fintype ι]

def cone (e) := ⨆ u, ⨆ (_ : 0 ≤ u), ⨆ s : ι → Stamp σ,
  ⨆ (_ : u + ∑ i, (s i).cost b.L < e), w.box u s

lemma box_cone {u e} (hu : 0 ≤ u) {s : ι → Stamp σ} (h : u + ∑ i, (s i).cost b.L < e) :
    w.box u s ≤ w.cone e :=
  le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le s (le_iSup_of_le h le_rfl)))

lemma cone_le {e U}
    (h : ∀ u, 0 ≤ u → ∀ s : ι → Stamp σ,
      u + ∑ i, (s i).cost b.L < e → w.box u s ≤ U) :
    w.cone e ≤ U :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => h _ ‹_› _ ‹_›

lemma cone_mono : Monotone w.cone :=
  fun _ _ k => w.cone_le fun _ hu _ h => w.box_cone hu (h.trans_le k)

lemma cone_left (e) : w.cone e = ⨆ t : {t // t < e}, w.cone t := by
  refine le_antisymm (w.cone_le ?_) (iSup_le fun t => w.cone_mono t.2.le)
  intro u hu s h
  obtain ⟨y,k,l⟩ := exists_between h
  exact le_iSup_of_le ⟨y,l⟩ (w.box_cone hu k)

lemma isolate [DecidableEq ι] (i : ι) {f g : ι → ℝ}
    (h : ∀ j, j ≠ i → f j = g j) {u e} :
    u + ∑ j, f j < e ↔ u + f i < e - ∑ j ∈ Finset.univ.erase i, g j := by
  rw [lt_sub_iff_add_lt,add_assoc, ← Finset.add_sum_erase _ f (Finset.mem_univ i)]
  have he := Finset.sum_congr (show Finset.univ.erase i = _ from rfl)
    (fun j hj => h j (Finset.mem_erase.mp hj).1)
  rw [he]

lemma keeps_cone {a} {i} (ha : (w.panel i).allows a)
    (k : ∀ t, a.Keeps ((w.pair i).diag t)) (e) : a.Keeps (w.cone e) := by
  classical
  rw [Keeps,castOn,Mor.push_le_iff]
  refine w.cone_le fun u hu s h => Mor.push_le_iff.mp ?_
  change a.castOn (w.box u s) ≤ _
  have hh : (w.freeze s i).Compat a := w.across.others_compat _ _ ha
  rw [← w.freeze_box u s i,hh.symm.cast_comm,castOn,Mor.push_le_iff]
  have hd := (w.pair i).rect_diag hu ((isolate i (fun _ _ => rfl)).mp h)
  refine (a.cast_mono hd).trans ((k _).trans ?_)
  refine (w.pair i).diag_le fun v hv d l => w.freeze_test.mpr (w.box_cone hv ?_)
  rw [isolate i (g:=fun j => (s j).cost b.L) (by intro j hj; simp [hj])]
  simpa using l

lemma weight_cone {i} (k : (w.pair i).Homogeneous) (p t e) :
    ((w.pair i).weight p t).Keeps (w.cone e) :=
  w.keeps_cone (Reel.wall_panel ((w.pair i).weight_wall _ _)) (k _ _) _

/-- Simultaneous replacement: `g` the new cost function. -/
lemma replace (A : ι → Stamp σ → Prop) (g : ι → Stamp σ → ℝ)
    (one : ∀ i t U, (∀ v, 0 ≤ v → ∀ s, A i s → v + g i s < t →
      (w.pair i).rect v s ≤ U) → (w.pair i).diag t ≤ U)
    {e V} (all : ∀ v, 0 ≤ v → ∀ s : ι → Stamp σ, (∀ i, A i (s i)) →
      v + ∑ i, g i (s i) < e → w.box v s ≤ V) :
    w.cone e ≤ V := by
  classical
  let k (d : Finset ι) (s : ι → Stamp σ) (i : ι) :=
    if i ∈ d then (s i).cost b.L else g i (s i)
  suffices ∀ d : Finset ι, ∀ u, 0 ≤ u → ∀ s : ι → Stamp σ, (∀ i ∉ d, A i (s i)) →
      u + ∑ i, k d s i < e → w.box u s ≤ V by
    exact w.cone_le fun u hu s h => this Finset.univ _ hu _ (by simp) (by simpa [k])
  intro d
  induction d using Finset.induction with
  | empty => simpa [k]
  | insert i d hi ih =>
    intro u hu s ha h
    rw [isolate i (fun _ _ => rfl)] at h
    have ki : k (insert i d) s i = (s i).cost b.L := by simp [k]
    rw [ki] at h
    rw [← w.freeze_box _ _ i,castOn,Mor.push_le_iff]
    refine ((w.pair i).rect_diag hu h).trans (one i _ _ ?_)
    intro v hv t kt ht
    rw [w.freeze_test]
    refine ih v hv _ ?_ ?_
    · intro j hj
      by_cases eq : j = i
      · cases eq; simpa
      simpa [eq] using ha j (by simp [eq,hj])
    · rw [isolate i (g:=k (insert i d) s) (by intro j hj; simp [k,hj])]
      simpa [k,hi] using ht

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Warp
