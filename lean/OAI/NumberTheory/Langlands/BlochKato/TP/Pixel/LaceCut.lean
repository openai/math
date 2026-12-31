module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.MeshFocus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chart.Localization

/-!
# Pixel: Lace cuts

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Light Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


open scoped Classical

lemma pane_nhds {x : TimeGroup K} {V} (hv : V ∈ 𝓝 x) :
    ∃ S ∈ 𝓝 x, Pane S ∧ S ⊆ V := by
  obtain ⟨S,h,p,s⟩ := Chart.pane_basis (0 : Anchor K) (z := (x,0))
    (continuous_fst.continuousAt.preimage_mem_nhds hv)
  exact ⟨_, (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds h,
    p, fun _ e => s e⟩

private lemma pane_small {U} (hu : U ∈ 𝓝 (1 : TimeGroup K)) (x : TimeGroup K) :
    ∃ S ∈ 𝓝 x, Pane S ∧ ∀ y ∈ closure S, ∀ z ∈ S, y/z ∈ U := by
  obtain ⟨_,ha,_,hb,h⟩ := mem_nhds_prod_iff.mp <|
    (continuous_fst.div' continuous_snd).continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 ((x,x).1/(x,x).2) by simpa)
  obtain ⟨_,hv,c,s⟩ := exists_mem_nhds_isClosed_subset (inter_mem ha hb)
  obtain ⟨_,hn,p,t⟩ := pane_nhds hv
  exact ⟨_,hn,p,fun y hy z hz => @h (y,z) ⟨(s (closure_minimal t c hy)).1,(s (t hz)).2⟩⟩


variable {ι : Type}

private lemma pane_biInter {s : ι → Set (TimeGroup K)} (hs : ∀ i, Pane (s i)) (t : Finset ι) :
    Pane (⋂ i ∈ t, s i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Pane.univ (K := K))
  | @insert i t h ih => simpa using (hs i).inter ih

private lemma pane_color [Fintype ι] {s : ι → Set (TimeGroup K)}
    (hs : ∀ i, Pane (s i)) (J : Set ι) : Pane {x | {i | x ∈ s i} = J} := by
  let t (i) := {x | x ∈ s i ↔ i ∈ J}
  have p (i) : Pane (t i) := by
    by_cases h : i ∈ J
    · simpa [t,h] using hs i
    · simpa [t,h] using! (hs i).compl
  convert pane_biInter p Finset.univ using 1
  ext x
  simp only [mem_ofPred, mem_iInter, Finset.mem_univ, forall_const]
  exact Set.ext_iff

private lemma lace_color [Fintype ι] {f : Anchor K} (hf : 0 ≤ f)
    {color : TimeGroup K → ι} (p : ∀ i, Pane {x | color x = i})
    {U} (hu : ∀ z, f z ≠ 0 → ∀ y ∈ closure {x | color x = color z}, y/z ∈ U) :
    ∃ l : Lace K, l.total = Pole.anchor f ∧ l.Fine U := by
  let I := {i // ∃ z, color z = i ∧ f z ≠ 0}
  have ex (i : I) := i.property
  choose z hz fz using ex
  let c (i : I) := (p i).cut f
  have n (x) : 0 ≤ f x := hf x
  let l : Lace K := {
    I := I
    cell := c
    tag := z
    nonneg := fun i x => by by_cases h : color x = i <;> simp [c,h,n]
    apart := by
      intro i j h
      ext x
      have w : i.val ≠ j.val := fun m => h (Subtype.ext m)
      by_cases e : color x = i
      · simp [c,e,w,n]
      by_cases g : color x = j
      · simp [c,g,w.symm,n]
      simp [c,e,g]
    spot i := by simpa [c,hz] using lt_of_le_of_ne' (n _) (fz i)
  }
  refine ⟨l,?_,?_⟩
  · rw [Lace.total]
    simp only [Lace.pole, ← map_sum]
    congr 1
    change ∑ i : I, c i = f
    ext x
    rw [Voice.sum_apply]
    by_cases h : f x = 0
    · simp [c, Set.indicator, h]
    let i : I := ⟨color x,x,rfl,h⟩
    rw [Fintype.sum_eq_single i]
    · simp [c,i]
    intro j hj
    have e : color x ≠ j := fun h => hj (Subtype.ext h.symm)
    simp [c,e]
  · intro (i : I) y hy
    apply hu _ (fz i)
    rw [hz]
    apply closure_mono _ hy
    intro x hx
    by_contra e
    change c i x ≠ 0 at hx
    exact hx (indicator_of_notMem e _)

lemma lace {f : Anchor K} (hf : 0 ≤ f) {U} (hu : U ∈ 𝓝 (1 : TimeGroup K)) :
    ∃ l : Lace K, l.total = Pole.anchor f ∧ l.Fine U := by
  choose s h p d using pane_small hu
  obtain ⟨t,_,r⟩ := IsCompact.elim_nhds_subcover f.hasCompactSupport s (fun x _ => h x)
  let color (x) := {i : t | x ∈ s i}
  refine lace_color (color := color) hf (pane_color (fun i : t => p i)) ?_
  intro z hz y hy
  obtain ⟨i,m,g⟩ := mem_iUnion₂.mp (r (subset_tsupport _ hz))
  refine d i y (closure_mono ?_ hy) z g
  intro x (hx : color x = color z)
  change (⟨i,m⟩ : t) ∈ color x
  rw [hx]; exact g

variable (K) in
theorem focusAPI : FocusAPI K where
  lace h := lace h
  focus := focus
  legible _ := legible

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
