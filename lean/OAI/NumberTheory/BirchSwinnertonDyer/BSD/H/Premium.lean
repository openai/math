module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Extrusion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mask
import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Flat
open scoped RealInnerProductSpace

variable {E K R Λ : Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c : Clause E} {p : TF E K} {t : ℝ}

/-!
One-row fee on a proper clause. Its properties as a functional on
profiles: monotone, and exact increment for adding a hinge.
-/

namespace Clause
lemma convex_above [CompleteSpace E] {a : Pair E}
    (h : ∀ q, a.eval q ≤ c.profile q) :
    ∃ v : ℝ, a.2 ≤ v ∧ (a.1,v) ∈ convexHull ℝ (c.set : Set (Pair E)) := by
  by_contra! hc
  have hd : Disjoint (convexHull ℝ (c.set : Set (Pair E))) ({a.1} ×ˢ Set.Ici a.2) := by
    rw [Set.disjoint_right]
    rintro ⟨x,y⟩ ⟨e,g⟩
    obtain rfl := Set.mem_singleton_iff.mp e
    exact hc y g
  obtain ⟨f,x,y,left,mid,right⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ..) (c.set.finite_toSet.isCompact_convexHull ℝ)
    ((convex_singleton _).prod (convex_Ici _))
    (isClosed_singleton.prod isClosed_Ici) hd
  let z := (InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let t := f (0,1)
  let g (u : ℝ) (b : Pair E) := ⟪b.1,z⟫ + b.2*u
  have e (b : Pair E) : g t b = f b := by
    unfold g z t
    rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
    change f (b.1,0) + b.2 • f (0,1) = _
    rw [←map_smul,←map_add]
    congr 1
    ext <;> simp
  have ht : t ∈ closure (Set.Ioi 0) := by
    rw [closure_Ioi,Set.mem_Ici]
    by_contra! h
    obtain ⟨v,ha,hv⟩ : ∃ v, a.2 < v ∧ (y-⟪a.1,z⟫)/t < v := by
      simpa [max_lt_iff] using exists_gt (max a.2 ((y-⟪a.1,z⟫)/t))
    have k := right (a.1,v) ⟨rfl,ha.le⟩
    rw [←e] at k
    exact ((div_lt_iff_of_neg h).mp hv).not_ge (by simpa [g,sub_le_iff_le_add',add_comm] using k.le)
  have bound : g t a ≤ c.set.sup' c.nonempty (g t) := by
    refine closure_minimal (t := {u | g u a ≤ c.set.sup' c.nonempty (g u)}) ?_
      (isClosed_le (by unfold g; fun_prop)
        (by unfold g; fun_prop)) ht
    intro u hu
    obtain ⟨b,hb,hb'⟩ := (le_profile ..).mp (h (u⁻¹ • z))
    have i (b : Pair E) : g u b = b.eval (u⁻¹ • z)*u := by
      simp only [g,Pair.eval,real_inner_smul_right]
      have : u ≠ 0 := ne_of_gt hu
      field_simp
    refine le_trans ?_ (Finset.le_sup' (g u) ((mem_set _ _).mpr hb))
    rw [i,i]
    exact mul_le_mul_of_nonneg_right hb' (le_of_lt hu)
  refine (mid.trans (right a ⟨rfl,Set.self_mem_Ici⟩)).not_ge ?_
  rw [←e]
  refine bound.trans (Finset.sup'_le _ _ fun b hb => ?_)
  rw [e]
  exact (left _ (subset_convexHull _ _ hb)).le

end Clause

lemma Pair.interp_combo (a b : Pair E) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) : Pair.Interp v a b (u • a + v • b) := by
  obtain rfl : u = 1-v := by linarith
  constructor
  · simp [Step,dist_eq_norm]
    rw [show a.1 - ((1-v) • a.1 + v • b.1) = v • (a.1 - b.1) by module,
        show b.1 - ((1-v) • a.1 + v • b.1) = -((1-v) • (a.1 - b.1)) by module]
    simp [norm_smul,abs_of_nonneg hu,abs_of_nonneg hv]
  · simp

namespace Bose

lemma Has.hull [Finite Λ] [CompleteSpace E]
    {ρ : R → Pair E} {A : Factor E K Λ} {s} {z} {a}
    (hp : p.Realizes) (ht : 0 < t)
    (h : ∀ b ∈ c.pairs, Has p t ρ A s z b)
    (ha : ∀ q, a.eval q ≤ c.profile q) :
    Has p t ρ A s z a := by
  obtain ⟨v,g,hv⟩ := Clause.convex_above ha
  have hx : convexHull ℝ (c.set : Set (Pair E)) ⊆ {b | Has p t ρ A s z b} :=
    convexHull_min (fun b hb => h _ ((Clause.mem_set _ _).mp hb))
      (by
        intro x hx y hy u v hu hv e
        exact Has.interp hp ⟨hv,by linarith⟩ (Pair.interp_combo _ _ hu hv e) hx hy)
  exact Has.lower ht (hx hv) g

end Bose

open Bose

def hinge (d : Pair E) (q : E) := max (d.eval q) 0

namespace Clause

def premium (p : TF E K) (t : ℝ) (c : Clause E) : ℝ :=
  num p t (fun _ => c.head) (bundle (Signal.X ()) c.pairs)

def gap (c : Clause E) (q : E) := c.profile q - c.head.eval q

lemma gap_nonneg (q) : 0 ≤ c.gap q := sub_nonneg.mpr (c.head_le q)

@[simp] lemma single_gap (a : Pair E) : (single a).gap = 0 := by ext; simp [gap]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma Proper.beats (g : c.Proper) {b} (hb : b ∈ c.pairs) : c.head.Beats b := by
  rcases (c.mem_pairs b).mp hb with rfl|h
  · exact .inr rfl
  · exact g _ h

section
omit [InnerProductSpace ℝ E]
lemma beats_down {a b : Pair E} : a.Beats b ↔ Down (b - a) := by
  simp [Pair.Beats,Down,sub_eq_zero,or_comm]

lemma Proper.strict (g : c.Proper) :
    Strict (K:=K) (fun _ => c.head) (bundle (Signal.X ()) c.pairs) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact forms_X (beats_down.mp (g.beats hb))
end

variable (hp : p.Realizes) (ht : 0 < t)
include hp ht

section
omit [InnerProductSpace ℝ E]
lemma Proper.star_pairs (g : c.Proper) :
    star p t c.head c.pairs = ↑(premium p t c) :=
  fee_num hp ht g.strict

lemma Proper.star_tail (g : c.Proper) :
    star p t c.head c.tail = ↑(premium p t c) :=
  (price_row_impl p t (fun _ => c.head) 1 _).symm.trans (g.star_pairs hp ht)

lemma premium_single (a : Pair E) : premium p t (single a) = 0 := by
  have h := (proper_single a).star_tail hp ht
  rw [single_tail,star_nil] at h
  exact EReal.coe_eq_zero.mp h.symm

end

lemma premium_mono [CompleteSpace E] {b : Clause E}
    (gb : b.Proper) (gc : c.Proper) (e : b.head = c.head)
    (h : ∀ q, b.gap q ≤ c.gap q) :
    premium p t b ≤ premium p t c := by
  rw [← EReal.coe_le_coe_iff, ←gb.star_pairs hp ht, ←gc.star_pairs hp ht,e]
  refine Has.bound ?_
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  refine Has.hull (c := c) hp ht (fun _ hy => Has.mem (List.mem_map_of_mem hy)) ?_
  intro q
  refine ((le_profile ..).mpr (⟨_,hx,le_rfl⟩)).trans ?_
  simpa [gap,e] using h q

lemma inflate (g : c.Proper) {d} (hd : Down d) :
    ∃ b : Clause E, b.Proper ∧ b.head = c.head ∧ b.gap = c.gap + hinge d ∧
      premium p t b = premium p t c + toll t d := by
  let b : Clause E := ⟨c.head,c.pairs.map (· + d) ++ c.pairs⟩
  have gb : b.Proper := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [beats_down,add_sub_right_comm]
      exact (beats_down.mp (g.beats hy)).add hd
    · exact g.beats hx
  refine ⟨b,gb,rfl,?_,?_⟩
  · ext q
    suffices e : b.profile q = c.profile q + hinge d q by
      simp [gap,e,show b.head = c.head from rfl]
      ring
    apply le_antisymm
    · rw [profile_le]
      intro x hx
      have l : c.profile q ≤ c.profile q + hinge d q :=
        le_add_of_nonneg_right (le_max_right ..)
      rcases (mem_pairs ..).mp hx with rfl|hx
      · exact (c.head_le q).trans l
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        rw [Pair.add_eval]
        exact add_le_add ((le_profile ..).mpr ⟨_,hy,le_rfl⟩) (le_max_left ..)
      · exact ((le_profile ..).mpr ⟨_,hx,le_rfl⟩).trans l
    · obtain ⟨x,hx,e⟩ := c.exists_profile q
      rw [e,hinge,add_max,add_zero,←Pair.add_eval,max_le_iff,le_profile,le_profile]
      exact ⟨⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hx)),le_rfl⟩,
        ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ hx),le_rfl⟩⟩
  · let m : Model E Unit K := bundle (Signal.X ()) c.pairs
    have eq : bundle (Signal.X ()) b.tail = extr d m := by
      simp [extr,shift,move,bundle,b,m,Function.comp_def]
    have e := gb.star_tail hp ht
    rw [Bose.star,eq,fee_num hp ht (g.strict.extr hd)] at e
    rw [← EReal.coe_eq_coe_iff.mp e]
    have hf : Full (fun _ => c.head) m := fun _ => List.mem_map_of_mem (by simp)
    simpa [b,premium] using (num_extr hp ht g.strict hf hd)

end Clause

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
