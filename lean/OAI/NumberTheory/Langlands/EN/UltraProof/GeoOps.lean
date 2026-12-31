module

public import OAI.NumberTheory.Langlands.EN.UltraAPI
import OAI.NumberTheory.Langlands.LabLens.Cursor
import OAI.NumberTheory.Langlands.EN.Emit
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.UltraCAT0

/-!
# Passing geometric structure

Cone, splitting and solar maps pass to the limit.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.UltraProof

open Lab _root_.Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}
  {Gs : (i : I) → Geo (F.K i)} {A B C : Lab K}

variable {G : Geo K} {L : GeoUL E s Gs G}

public lemma cone (L : GeoUL E s Gs G) [∀ i, IsCone (Gs i)] : IsCone G where
  cone A := (L.space (E.base A)).cat0Cone

public lemma rep_dilate [∀ i, IsCone (Gs i)] {a : E.Cursor A} {xs x}
    (hx : L.RepAt a xs x) (t : ℝ) :
    L.RepAt a (fun i => dilate t (xs i)) (dilate t x) :=
  XUL.Rep.dilate hx tendsto_const_nhds

public lemma rep_interp {a : E.Cursor A} {xs x ys y}
    (hx : L.RepAt a xs x) (hy : L.RepAt a ys y) (t : ℝ) :
    L.RepAt a (fun i => interp (xs i) (ys i) t) (interp x y t) :=
  XUL.Rep.interp hx hy tendsto_const_nhds

public lemma rep_split (a : E.Cursor A) (b : E.Cursor B) {xs x}
    (hx : L.RepAt (a.prod b) xs x) :
    L.RepAt a (fun i => (split (xs i)).1) (split x).1 ∧
    L.RepAt b (fun i => (split (xs i)).2) (split x).2 := by
  have hn := hx.dist (L.zeroAt _)
  have ha : ∃ m, L.RepAt a (fun i => (split (xs i)).1) m := by
    refine L.exists_lim_of_le (L.zeroAt _) hn (Eventually.of_forall fun i =>
      div_le_div_of_nonneg_right ?_ (s.D_pos i).le)
    simpa only [split_zero] using dist_split_fst_le (xs i) 0
  have hb : ∃ n, L.RepAt b (fun i => (split (xs i)).2) n := by
    refine L.exists_lim_of_le (L.zeroAt _) hn (Eventually.of_forall fun i =>
      div_le_div_of_nonneg_right ?_ (s.D_pos i).le)
    simpa only [split_zero] using dist_split_snd_le (xs i) 0
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  have e : split x = (m, n) := by
    apply split_eq_of_min
    intro y z
    obtain ⟨_, hy⟩ := L.exists_repAt a y
    obtain ⟨_, hz⟩ := L.exists_repAt b z
    exact le_of_tendsto_of_tendsto (hx.dist (hm.tens hn)) (hx.dist (hy.tens hz))
      (Eventually.of_forall fun i => div_le_div_of_nonneg_right (splitProj_min ..) (s.D_pos i).le)
  rw [e]
  exact ⟨hm, hn⟩

lemma reps_shuffle {D} (a : E.Cursor A) (b : E.Cursor B) (c : E.Cursor C) (d : E.Cursor D) :
    ((a.prod b).prod (c.prod d)).Reps ((a.prod c).prod (b.prod d)) (Gate.shuffle ..)
      (fun _ => Gate.shuffle _ _ _ _) := by
  have hf := (a.prod b).reps_fst (c.prod d)
  have hs := (a.prod b).reps_snd (c.prod d)
  exact (((a.reps_fst b).comp hf).pair ((c.reps_fst d).comp hs)).pair
    (((a.reps_snd b).comp hf).pair ((c.reps_snd d).comp hs))


public lemma transferSplit (L : GeoUL E s Gs G) [∀ i, Split (Gs i)] : Split G where
  grouped {A B C D} x y := by
    obtain ⟨xs, hx⟩ := L.exists_repAt ((E.base A).prod (E.base B)) x
    obtain ⟨ys, hy⟩ := L.exists_repAt ((E.base C).prod (E.base D)) y
    have h := (hx.tens hy).pushAt _ _ _ (reps_shuffle _ _ _ _)
    obtain ⟨h₁, h₂⟩ := rep_split _ _ h
    obtain ⟨ha, hb⟩ := rep_split _ _ hx
    obtain ⟨hc, hd⟩ := rep_split _ _ hy
    simp only [Split.grouped] at h₁ h₂
    exact Prod.ext (h₁.unique (ha.tens hc)) (h₂.unique (hb.tens hd))

public lemma exists_solar {Hs H}
    (L : GeoUL E s Gs G) (M : GeoUL E s Hs H) (Rs : (i : I) → Solar (Gs i) (Hs i)) :
    ∃ R, SolarUL L M Rs R := by
  have hex (A : Lab K) (x : State G A) :
      ∃ y, ∀ (a : E.Cursor A) xs, L.RepAt a xs x →
        M.RepAt a (fun i => Rs i (xs i)) y := by
    obtain ⟨xs, hx⟩ := L.exists_rep x
    obtain ⟨y, hy⟩ := M.exists_lim_of_le (xs := fun i => Rs i (xs i)) (M.zeroAt (E.base A))
      (hx.dist (L.zero _)) (Eventually.of_forall fun i => by rw [(Rs i).norm])
    refine ⟨y, ?_⟩
    rintro ⟨_, rfl⟩ xs' hx'
    rw [hy.rep_iff]
    exact squeeze_zero (fun i => div_nonneg dist_nonneg (s.D_pos i).le)
      (fun i => div_le_div_of_nonneg_right ((Rs i).dist_le ..) (s.D_pos i).le)
      (hx.rep_iff.mp hx')
  choose f hf using hex
  have h {A} {a : E.Cursor A} {xs x} (hx : L.RepAt a xs x) := hf _ _ _ _ hx
  refine ⟨{ app := fun {A} => f A
            norm := ?_, dist_le := ?_, map_push := ?_, map_tens := ?_, map_warm := ?_ },
    fun _ _ _ _ hx => h hx⟩
  · intro A x
    obtain ⟨_, hx⟩ := L.exists_rep x
    exact tendsto_nhds_unique ((h hx).dist (M.zero _))
      ((hx.dist (L.zero _)).congr fun i => by rw [(Rs i).norm])
  · intro A x y
    obtain ⟨_, hx⟩ := L.exists_rep x
    obtain ⟨_, hy⟩ := L.exists_rep y
    exact le_of_tendsto_of_tendsto ((h hx).dist (h hy)) (hx.dist hy)
      (Eventually.of_forall fun i =>
        div_le_div_of_nonneg_right ((Rs i).dist_le ..) (s.D_pos i).le)
  · intro A B e x
    obtain ⟨_, hx⟩ := L.exists_rep x
    obtain ⟨es, he⟩ := (E.base _).exists_map (E.base _) e.toMap
    refine ((h (hx.pushIfAt _ e es he)).congr ?_).unique ((h hx).pushIfAt _ e es he)
    filter_upwards [he.eventually_gate] with i hi
    obtain ⟨_, hi⟩ := hi
    rw [hi, pushIf_gate, pushIf_gate, Solar.map_push]
  · intro A B x y
    obtain ⟨_, hx⟩ := L.exists_rep x
    obtain ⟨_, hy⟩ := L.exists_rep y
    exact ((h (hx.tens hy)).congr (Eventually.of_forall fun i => (Rs i).map_tens ..)).unique
      ((h hx).tens (h hy))
  · intro A x t
    obtain ⟨_, hx⟩ := L.exists_rep x
    exact ((h (hx.warm (s.tendsto_T t))).congr
      (Eventually.of_forall fun i => (Rs i).map_warm ..)).unique ((h hx).warm (s.tendsto_T t))

end OAI.NumberTheory.Langlands.EN.UltraProof
