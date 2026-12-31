module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Valley
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Clear
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
The length lattice of finite Stone submodules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open scoped ENNReal

variable {E : Point} {A B C : Type}
  [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B]
  [AddCommGroup C] [Module E.R C]
  [Clear E A] [Clear E B] [Clear E C]

namespace Pebble

/-- Relative closedness can be tested on any pebble. -/
theorem in_closed {x y : Pebble E A} (h : x.sub ≤ E.close y.sub) : x ≤ y :=
  sub_le.mp (by rwa [← inf_eq_left, ← close_rel, inf_eq_left])

instance : Ranked (Pebble E A) where
  rk x := (E.length x.sub).toReal
  rk_strictMono := by
    intro x y lt
    refine (ENNReal.toReal_lt_toReal x.finite y.finite).mpr
      (lt_of_not_ge fun ge => lt.not_ge (in_closed (E.le_close_iff.mpr ?_)))
    apply le_bot_iff.mp
    change _ ≤ (0 : ℝ≥0∞)
    rwa [← ENNReal.add_le_add_iff_right x.finite, zero_add, E.h_add_length (sub_le.mpr lt.le)]
  rk_sup_add_rk_inf x y := by
    rw [← ENNReal.toReal_add (finite _) (finite _), ← ENNReal.toReal_add x.finite y.finite,
      sub_sup, sub_inf, E.length_sup_add_length_inf]

theorem rk_eq (x : Pebble E A) : rk x = (E.length x.sub).toReal := rfl

theorem shade_le (N : Submodule E.R A) (x : Pebble E A) : shade N x ≤ x := sub_le.mp inf_le_left

theorem shade_of {x : Pebble E A} {N} (h : N ≤ x.sub) :
    E.length (shade N x).sub = E.length N := by
  apply le_antisymm
  · rw [← E.length_close N]; exact E.length_mono inf_le_right
  exact E.length_mono (le_inf h (E.le_close N))

variable {ι : Sort*}

theorem lub {f : ι → Pebble E A} {x : Pebble E A} (hx : ∀ i, f i ≤ x) :
    IsLUB (Set.range f) (shade (⨆ i, (f i).sub) x) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact sub_le.mp (le_inf (hx i) ((le_iSup (fun j => (f j).sub) i).trans (E.le_close _)))
  intro y hy
  exact in_closed (inf_le_right.trans (E.close_mono (iSup_le fun i => hy ⟨i,rfl⟩)))

theorem glb [Nonempty ι] (f : ι → Pebble E A) :
    ∃ x : Pebble E A, IsGLB (Set.range f) x ∧ x.sub = ⨅ i, (f i).sub := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let x := shade (⨅ i, (f i).sub) (f i)
  have e : x.sub = ⨅ i, (f i).sub := le_antisymm
    (le_iInf fun j => sub_le.mpr (in_closed (inf_le_right.trans (E.close_mono (iInf_le _ j)))))
    (le_inf (iInf_le _ i) (E.le_close _))
  refine ⟨x, ⟨?_, ?_⟩, e⟩
  · rintro _ ⟨j,rfl⟩
    exact sub_le.mp (e.le.trans (iInf_le _ j))
  · intro y hy; exact sub_le.mp ((le_iInf fun j => sub_le.mpr (hy ⟨j,rfl⟩)).trans e.ge)

open Classical in
instance : ConditionallyCompleteLattice (Pebble E A) where
  sSup S := if h : ∃ x, IsLUB S x then h.choose else ⊥
  sInf S := if h : ∃ x, IsGLB S x then h.choose else ⊥
  isLUB_csSup S _ b := by
    obtain ⟨x,hx⟩ := b
    have u := lub (f := fun i : S => i.1) (x := x) (fun i => hx i.2)
    rw [Subtype.range_val] at u
    have g : ∃ y, IsLUB S y := ⟨_,u⟩
    exact (dite_eq_left g).symm ▸ g.choose_spec
  isGLB_csInf S n _ := by
    let := n.to_subtype
    obtain ⟨x,u,_⟩ := glb (fun i : S => i.1)
    rw [Subtype.range_val] at u
    have g : ∃ y, IsGLB S y := ⟨_,u⟩
    exact (dite_eq_left g).symm ▸ g.choose_spec

theorem sub_meet [Nonempty ι] (f : ι → Pebble E A) :
    (iInf f).sub = ⨅ i, (f i).sub := by
  obtain ⟨x,h,e⟩ := glb f
  rwa [(isGLB_ciInf (f := f) (by exact OrderBot.bddBelow _)).unique h]

private theorem near_glb {ι : Type} [Nonempty ι] (f : ι → Pebble E A)
    {a x : Pebble E A} (bd : ∀ i, f i ≤ a) (dr : Directed (· ≥ ·) f)
    (g : IsGLB (Set.range f) x) {ε : ℝ} (he : 0 < ε) :
    ∃ i, rdist (f i) x < ε := by
  have le (i) : x ≤ f i := g.1 ⟨i,rfl⟩
  have ie : x.sub = ⨅ i, (f i).sub := by
    obtain ⟨y,h,e⟩ := glb f
    rwa [g.unique h]
  have xb := (le (Classical.ofNonempty)).trans (bd _)
  have eq : E.length x.sub = ⨅ i, E.length (f i).sub := by
    rw [← E.length_equiv (Submodule.comapSubtypeEquivOfLe (sub_le.mpr xb)),
      ie, Submodule.comap_iInf, a.stone.length_iInf (B := ⊤)]
    · exact iInf_congr fun i =>
        E.length_equiv (Submodule.comapSubtypeEquivOfLe (sub_le.mpr (bd i)))
    · intro i j; obtain ⟨k,l,r⟩ := dr i j
      exact ⟨k,Submodule.comap_mono l,Submodule.comap_mono r⟩
    · exact fun i => comap_compact_of_le (bd i)
    · exact fun _ => le_top
    · rw [E.length_top]; exact a.finite
  have q : E.length x.sub < ENNReal.ofReal (rk x + ε) :=
    (ENNReal.lt_ofReal_iff_toReal_lt x.finite).mpr (by rw [← rk_eq]; linarith)
  rw [eq, iInf_lt_iff] at q
  obtain ⟨i,hi⟩ := q
  rw [ENNReal.lt_ofReal_iff_toReal_lt (f i).finite, ← rk_eq] at hi
  exact ⟨i, by rw [rdist_comm, rdist_of_le (le i)]; linarith⟩

instance : Valley (Pebble E A) where
  zero := by rw [rk_eq, sub_bot, E.length_bot, ENNReal.toReal_zero]
  near_inf {S x} n g st ε he := by
    let := n.to_subtype
    obtain ⟨a,ha⟩ := n
    let f (i : S) := a ⊓ i.1
    have mem (i : S) : f i ∈ S := st _ ha _ i.2
    have dr : Directed (· ≥ ·) f := fun i j =>
      ⟨⟨i.1 ⊓ j.1, st _ i.2 _ j.2⟩, inf_le_inf le_rfl inf_le_left, inf_le_inf le_rfl inf_le_right⟩
    have gx : IsGLB (Set.range f) x := by
      constructor
      · rintro _ ⟨i,rfl⟩; exact g.1 (mem i)
      · intro z hz
        exact g.2 fun _ hi => (hz (Set.mem_range_self (f := f) ⟨_,hi⟩)).trans inf_le_right
    obtain ⟨i,hi⟩ := near_glb f (fun _ => inf_le_left) dr gx he
    exact ⟨_,mem i,hi⟩
  near_sup {S x} n g st ε he := by
    have bd (i : S) : i.1 ≤ x := g.1 i.2
    have eq : E.length x.sub = ⨆ i : S, E.length i.1.sub := by
      have u := lub (f := fun i : S => i.1) bd
      rw [Subtype.range_val] at u
      have k := shade_of (iSup_le fun i => sub_le.mpr (bd i))
      rw [u.unique g] at k
      rw [k,E.length_iSup]
      exact fun i j => ⟨⟨i.1 ⊔ j.1, st _ i.2 _ j.2⟩, le_sup_left, le_sup_right⟩
    have : ∃ i : S, rk x - ε < rk i.1 := by
      rcases lt_or_ge (rk x - ε) 0 with l|l
      · exact ⟨⟨_,n.some_mem⟩, l.trans_le ENNReal.toReal_nonneg⟩
      · have q : ENNReal.ofReal (rk x - ε) < E.length x.sub :=
          (ENNReal.ofReal_lt_iff_lt_toReal l x.finite).mpr (by rw [← rk_eq]; linarith)
        rw [eq,lt_iSup_iff] at q
        obtain ⟨i,hi⟩ := q
        exact ⟨i,(ENNReal.ofReal_lt_iff_lt_toReal l i.1.finite).mp hi⟩
    obtain ⟨i,h⟩ := this
    exact ⟨_,i.2,by rw [rdist_of_le (bd i)]; linarith⟩

end Pebble
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
