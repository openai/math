module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Model
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Mean
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Step

/-!
# Graph crossings

On a diagonal (graph) or a fixed column, almost surely we get disjoint
sets of the correct numbers of crossings with each graph. This amounts
to generic no-triples. We only need some disjoint subsets of crossing
sites; for parallel graphs we count zero even if not distinct.

Cost of vanishing on these sites on a curve code; residual through rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
open C11EC Rand Filter

variable {I J : Type} (p : SitePlane I J)

def Crossings (b : J → Γ) (s : Γ → Γ) (c : J → ℤ) : Prop :=
  ∃ D : J → Finset Γ, Pairwise (fun j l ↦ Disjoint (D j) (D l)) ∧
    (∀ j, ((D j).card : ℤ) = c j) ∧
    ∀ j z, z ∈ D j → s z = p.atGraph b j z

variable [Fintype J]

private lemma sure_crossings [DecidableEq J] (r : ℤ) (t : Ω J → Γ)
    (h : ∀ j, r - p.r j ≠ 0 → ∀ b z, t (b + Pi.single j z) = t b) :
    ∀ᶠ b in sure, p.Crossings b (fun z ↦ t b + r • z) (fun j ↦ (r - p.r j)^2) := by
  let d (j) := r - p.r j
  let D (b : Ω J) (j) := if d j = 0 then ∅ else Γ.zfiber (d j) (b j - t b)
  have dis : ∀ᶠ b in sure, Pairwise (fun j l ↦ Disjoint (D b j) (D b l)) := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun l ↦ ?_
    by_cases ne : j = l
    · simp [ne]
    by_cases hj : d j = 0
    · simp [D,hj]
    by_cases hl : d l = 0
    · simp [D,hl]
    let f (b : Ω J) := d l • (b j - t b) - d j • (b l - t b)
    have hf : ∀ᶠ b in sure, f b ≠ 0 := by
      refine sure_ne_of_translate _ (fun z ↦ ?_) _
      obtain ⟨u,rfl⟩ := Γ.zsmul_surjective hl z
      refine ⟨Pi.single j u, fun b ↦ ?_⟩
      unfold f
      rw [h _ hj]
      simp [Ne.symm ne, smul_sub]
      abel
    filter_upwards [hf] with b hb _
    rw [Finset.disjoint_left]
    simp only [D, ite_eq_right hj, ite_eq_right hl, Γ.mem_zfiber hj, Γ.mem_zfiber hl]
    exact fun _ h₁ h₂ ↦ hb (by unfold f; rw [← h₁, ← h₂, smul_comm, sub_self])
  filter_upwards [dis] with b hb
  refine ⟨_,hb,fun j ↦ ?_,fun j z ↦ ?_⟩
  · change _ = d j ^ 2
    by_cases hj : d j = 0
    · simp [D,hj]
    · simp [D,hj,Γ.card_zfiber hj]
  · by_cases hj : d j = 0
    · simp [D,hj]
    intro hz
    have eq := (Γ.mem_zfiber hj).mp (show z ∈ Γ.zfiber _ (b j - t b) by simpa [D,hj] using hz)
    rw [atGraph, ← sub_add_cancel (b j) (t b), ← eq]
    unfold d
    rw [sub_smul]
    abel_nf

theorem sure_cross_diag (j) :
    ∀ᶠ b in sure, p.Crossings b (p.atGraph b j) (p.cross j) := by
  classical
  refine p.sure_crossings (p.r j) (fun b ↦ b j) (fun l hl b z ↦ ?_)
  have : j ≠ l := by rintro rfl; simp at hl
  simp [this]

theorem sure_cross_column (s) :
    ∀ᶠ b in sure, p.Crossings b (fun _ ↦ s) (fun j ↦ (p.r j)^2) := by
  classical
  simpa using p.sure_crossings 0 (fun _ ↦ s) (fun _ _ _ _ ↦ rfl)

theorem sure_avoid (z : Γ) (T : Finset Γ) :
    ∀ᶠ b in sure, ∀ j, p.atGraph b j z ∉ T := by
  refine eventually_all.mpr fun j ↦ ?_
  have h : ∀ᶠ b : Ω J in sure, ∀ t : T, b j ≠ t.val - p.r j • z :=
    eventually_all.mpr fun _ ↦ sure_ne ..
  exact h.mono fun b hb ht ↦ hb ⟨_,ht⟩ (add_sub_cancel_right ..).symm

open Sheet SectCode OAI.NumberTheory.HeckeWeil.AR

variable {Λ : Type} [Finite Λ] [Fintype I]
  {C : Sheet} [C.Linear KB] [C.Reg] [C.Length] [C.Complete] {V : C.Ob}
  {p} {g : Grid V I Λ} {A : Atlas I Λ}
  [CodeFacts]

omit [Fintype J] in
theorem Crossings.cost {b s c} (h : p.Crossings b s c)
    (T : Finset J) (U : J → C.Cut)
    {x H X Y} (hX : X ≤ (g.sec A x H).through Y)
    (ht : ∀ j ∈ T, ∀ z, s z = p.atGraph b j z → (g.sec A x H).valAt X z ≤ U j) :
    ∃ G : Twist, G.deg = H.deg - ∑ j ∈ T, c j ∧
      len X ≤ len ((g.sec A x G).through Y) + ∑ j ∈ T, c j * len (U j) := by
  classical
  obtain ⟨D,dis,card,site⟩ := h
  have hd : (T : Set J).PairwiseDisjoint D := fun _ _ _ _ e ↦ dis e
  have hx := ((g.sec A x H).le_through_iff Y).mp hX
  refine ⟨H - Twist.divisor (T.biUnion D), by simp [Finset.card_biUnion hd, card], ?_⟩
  obtain ⟨X',hx',l,off⟩ := g.step_cost A x (H.divisor_step (T.biUnion D)) hx.1
  refine l.trans (add_le_add (len_mono ?_) ?_)
  · exact g.omission A x _ hx' _ (fun z hz ↦ (off z hz).trans (hx.2 z))
  rw [Finset.sum_biUnion hd]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [← card, Int.cast_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun z hz ↦ len_mono (ht j hj z (site j z hz))

end OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
