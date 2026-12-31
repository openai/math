module

public import OAI.NumberTheory.Langlands.AlbumNear
public import OAI.NumberTheory.Langlands.BLWindow
public import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.BF.BFComplete

/-!
# Drag on bounded arrows

The topology of rank convergence in all windows. Compare two arrows
via the gap between graphs with respect to lattice pairs. In a
length-complete local model this criterion also gives existence of
limits, on families of uniformly bounded cost. Used to pass from
moving literal arrows to their continuations at all parameter values.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BF

open CategoryTheory.Langlands

open Filter BL
open scoped Ac Topology

variable {C : Ac} [Abel C] [Tau C] [Measured C]
  {A B : FB C} (L : BL A) (M : BL B)
  (f g k : Mor (bd C A) (bd C B))

def drag : ℝ :=
  (len C).bGap (push (f - g) L M) M

lemma drag_nonneg : 0 ≤ drag L M f g :=
  (len C).bGap_nonneg ..

lemma drag_eq :
    drag L M f g = (len C).bGap (act (bshear f) (L.sum M)) (act (bshear g) (L.sum M)) :=
  ((len C).bGap_shears ..).symm

lemma drag_symm : drag L M f g = drag L M g f := by
  have i (f g : Mor (bd C A) (bd C B)) : push (f - g) L M ≤ push (g - f) L M :=
    (push_le ..).mpr ⟨by simpa using (sends_push (g - f) L M).neg, le_push ..⟩
  unfold drag
  rw [le_antisymm (i f g) (i g f)]

lemma drag_self : drag L M f f = 0 :=
  (drag_eq ..).trans ((len C).bGap_of_le le_rfl)

lemma drag_triangle : drag L M f k ≤ drag L M f g + drag L M g k := by
  rw [drag_eq, drag_eq, drag_eq]
  exact (len C).bGap_triangle ..

lemma drag_move (t : ℝ) :
    drag (L.move t) (M.move t) f g = drag L M f g := by
  unfold drag
  rw [push_move, Length.bGap_move]

lemma drag_separates (he : ∀ L M, drag L M f g = 0) : f = g := by
  refine sub_eq_zero.mp (eq_zero_of_bound (fun t => (bound_iff ..).mpr ?_))
  exact ((push_le ..).mp (((len C).bGap_eq_zero (len_faithful C)).mp (he ..))).1

variable {L M}

lemma drag_anti {N} (h : N ≤ M) : drag L M f g ≤ drag L N f g := by
  unfold drag
  rw [← Length.bGap_pull_eq_push, ← Length.bGap_pull_eq_push]
  exact (len C).bGap_mono le_rfl (pull_mono _ le_rfl h)

lemma drag_mono {L' M'} (h : L ≤ L') (h' : M' ≤ M) :
    drag L M f g ≤ drag L' M' f g :=
  (drag_anti f g h').trans ((len C).bGap_mono (push_mono _ h le_rfl) le_rfl)

lemma bGap_push_le_drag :
    (len C).bGap (push f L M) (push g L M) ≤ drag L M f g := by
  apply le_trans _ (drag_anti f g (le_push g L M))
  refine (len C).bGap_mono ((push_le ..).mpr ⟨?_, ?_⟩) le_rfl
  · simpa using (sends_push (f - g) L (push g L M)).add
      ((sends_push g L M).mono le_rfl (le_push ..))
  · exact (le_push ..).trans (le_push ..)

lemma drag_test (L : BL A) (M : BL B) (c : ℝ) :
    ∃ d, 0 ≤ d ∧ ∀ f g, drag L M f g ≤ drag (base A) ((base B).move (c - d)) f g := by
  obtain ⟨t, ht⟩ := L.exists_upper
  obtain ⟨s, hs⟩ := M.exists_lower
  let d := max (c+t-s) 0
  refine ⟨d, le_max_right .., fun f g => ?_⟩
  rw [← drag_move (base A) _ f g t, move_move]
  exact drag_mono f g ht ((move_mono le_rfl
    (show c-d+t ≤ s by unfold d; linarith [le_max_left (c+t-s) (0:ℝ)])).trans hs)

variable {f g}

lemma drag_window {c d} {u v : Mor A B}
    (hd : 0 ≤ d)
    (hu : (bd C).map u = f ≫ₐ (tauIso c _).hom)
    (hv : (bd C).map v = g ≫ₐ (tauIso c _).hom) :
    drag (base A) ((base B).move (c - d)) f g =
      dist ((win d).map u) ((win d).map v) := by
  have i : act (tauIso c (bd C B)).symm ((base B).move (-d)) =
      (base B).move (c - d) := by
    apply (act (tauIso c (bd C B))).injective
    rw [act_act_symm, act_tauIso, move_move, show c - d + -c = -d by ring]
  rw [Mor.dist_eq, ← AF.map_sub]
  exact (len C).bGap_push_chart _ _ hd (act_refl _) i (by simp [hu, hv, Mor.sub_seq])

variable {ι : Type*}

def Drifts (l : Filter ι) (s : ι → Mor (bd C A) (bd C B))
    (f : Mor (bd C A) (bd C B)) : Prop :=
  ∀ L M ε, 0 < ε → ∀ᶠ i in l, drag L M (s i) f ≤ ε

lemma Drifts.unique {l : Filter ι} [l.NeBot] {s}
    (h : Drifts l s f) (h' : Drifts l s g) : f = g := by
  refine drag_separates f g fun L M => le_antisymm
    (le_of_forall_pos_le_add fun ε he => ?_) (drag_nonneg ..)
  obtain ⟨i, a, b⟩ := ((h L M _ (half_pos he)).and (h' L M _ (half_pos he))).exists
  rw [drag_symm] at a
  simpa using (drag_triangle L M f (s i) g).trans (add_le_add a b)

variable [LengthComplete C] {l : Filter ι} [l.NeBot]

lemma converges_integral {u : ι → Mor A B}
    (h : ∀ d : ℝ, 0 ≤ d → Cauchy (map (fun i => (win d).map (u i)) l)) :
    ∃ v : Mor A B, ∀ d, Tendsto (fun i => (win d).map (u i)) l (𝓝 ((win d).map v)) := by
  have k (d : ℝ) : ∃ v, Tendsto (fun i => (win d).map (u i)) l (𝓝 v) := by
    rcases le_total 0 d with t|t
    · exact cauchy_iff_exists_le_nhds.mp (h d t)
    · refine ⟨0, tendsto_const_nhds.congr (fun i => Mor.ext fun x => ?_)⟩
      rw [el_win_of_nonpos _ t ((win d).map (u i) x), Mor.zero_apply]
  choose v hv using k
  refine ⟨FB.mkMor v ?_, hv⟩
  intro d e he
  have td : Tendsto (fun i => down A he ≫ₐ (win d).map (u i)) l
      (𝓝 (down A he ≫ₐ v d)) :=
    Mor.lipschitzWith_seq.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (hv d))
  have te : Tendsto (fun i => (win e).map (u i) ≫ₐ down B he) l
      (𝓝 (v e ≫ₐ down B he)) :=
    Mor.lipschitzWith_seq.continuous.continuousAt.tendsto.comp
      ((hv e).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (td.congr (fun i => down_nat (u i) he)) te

lemma drifts_of_test {s : ι → Mor (bd C A) (bd C B)} {c}
    (hc : ∀ᶠ i in l, Bound (s i) c)
    (h : ∀ d : ℝ, 0 ≤ d → ∀ ε, 0 < ε → ∀ᶠ i in l ×ˢ l,
      drag (base A) ((base B).move (c - d)) (s i.1) (s i.2) ≤ ε) :
    ∃ f, Bound f c ∧ Drifts l s f := by
  classical
  let u (i) : Mor A B := if hi : Bound (s i) c then hi.lift else 0
  have hu : ∀ᶠ i in l, (bd C).map (u i) = s i ≫ₐ (tauIso c _).hom := by
    filter_upwards [hc] with i hi
    simp only [u, dite_eq_left hi, hi.bd_lift]
  have k (d) (hd : 0 ≤ d) : Cauchy (map (fun i => (win d).map (u i)) l) := by
    rw [cauchy_map_iff]
    refine ⟨inferInstance, Metric.uniformity_basis_dist.tendsto_right_iff.mpr fun ε he => ?_⟩
    filter_upwards [h d hd _ (half_pos he), tendsto_fst.eventually hu, tendsto_snd.eventually hu]
      with i hi h1 h2
    rw [drag_window hd h1 h2] at hi
    exact hi.trans_lt (half_lt_self he)
  obtain ⟨v, hv⟩ := converges_integral k
  let f := (bd C).map v ≫ₐ (tauIso c _).inv
  have hfv : (bd C).map v = f ≫ₐ (tauIso c _).hom := by simp [f]
  refine ⟨f, ⟨v, hfv⟩, ?_⟩
  intro L M ε he
  obtain ⟨d, hd, b⟩ := drag_test L M c
  filter_upwards [hu, Metric.tendsto_nhds.mp (hv d) ε he] with i hi ih
  exact (b ..).trans ((drag_window hd hi hfv).trans_le ih.le)

end OAI.NumberTheory.Langlands.BF
