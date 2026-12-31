module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Tail
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.EdgeDefect

/-!
# Tail reduction in a Laurent clique

Inverse-direction complement to the tail injectivity theorem.
If support is above the gate left ends, reduction stays there.
For finitely many faces sharing a root, reduction is possible for
arbitrary inputs if the root gate starts sufficiently far left.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Finset Filter
open scoped Classical

/-- Mask splitting inside an arbitrary region. -/
theorem Screen.Mask.part_split {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] {Ω : Type} [TopologicalSpace Ω]
  {D : Screen E X Ω}
    {s : Set Ω} (m : D.Mask s) (t : Set Ω) :
    D.part t = D.part (t ∩ s) ⊔ D.part (t ∩ sᶜ) := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (D.part_mono Set.inter_subset_left) (D.part_mono Set.inter_subset_left))
  have h := D.mem_part.mp hx
  rw [← m.split x]
  exact Submodule.add_mem_sup ((h.cut _).inter (D.on_cut ..)).mem
    ((h.cut _).inter (D.on_cut ..)).mem

section Regions

variable {ι : Type} {S S' : Finset ι} {i j : ι}
  {p a b w : ι → ℝ}

/-- Basic gate. -/
abbrev base (b : ι → ℝ) (i) := gate i 0 (b i)

theorem mem_base : p ∈ base b i ↔ 0 ≤ p i ∧ p i < b i := by
  simp [base,gate,window,strip]

/-- Spectator constraints. -/
def bed (b : ι → ℝ) (S : Finset ι) := {p | ∀ i ∉ S, p ∈ base b i}

theorem bed_mono (h : S ⊆ S') : bed b S ⊆ bed b S' :=
  fun _ hp i hi => hp i (fun hi' => hi (h hi'))

theorem bed_insert [DecidableEq ι] (hi : i ∉ S) :
    bed b (insert i S) ∩ base b i = bed b S :=
  Set.Subset.antisymm
    (fun _ hp j hj => by
      by_cases e : j = i
      · subst j; exact hp.2
      · exact hp.1 j (by simpa [e]))
    (fun _ hp => ⟨bed_mono (subset_insert ..) hp, hp i hi⟩)

theorem tail_anti (h : S ⊆ S') : tail S' a w ⊆ tail S a w :=
  fun _ hp i hi j hj => hp i (h hi) j (h hj)

theorem tail_up (ht : p ∈ tail S a w)
    (hg : ∀ i ∈ S', i ∉ S → p ∈ gate i (a i) (w i)) :
    p ∈ tail S' a w := by
  intro i hi j hj ne
  by_cases hi' : i ∈ S
  · by_cases hj' : j ∈ S
    · exact ht i hi' j hj' ne
    · exact .inr (hg j hj hj')
  · exact .inl (hg i hi hi')

variable [Fintype ι]

theorem bed_eq [DecidableEq ι] (b : ι → ℝ) (S) :
    bed b S = {p | ∀ i ∈ Sᶜ, p ∈ base b i} := by
  simp [bed]

/-- A lower bound on a pair sum together with exterior componentwise
lower bounds. -/
def beam (i j : ι) (t : ℝ) (a : ι → ℝ) :=
  high (duo i j) t ∩ {p | ∀ k ∈ aside univ i j, a k ≤ p k}

theorem beam_swap (i j : ι) (t a) : beam i j t a = beam j i t a := by
  have e : aside univ i j = aside univ j i := by ext; simp [and_comm]
  rw [beam,beam,duo_comm,e]

variable {t l r : ℝ}

theorem beam_gate {q : ι → ℝ} (hi : q i ≤ l) (hj : q j ≤ t - (l+r))
    (hq : ∀ k, k ≠ i → k ≠ j → q k ≤ a k) :
    beam i j t a ∩ gate i l r ⊆ quad q := by
  rintro p ⟨⟨h,hp⟩,hl,hr⟩ k
  change t ≤ p i + p j at h
  change p i < l + r at hr
  by_cases ki : k = i
  · subst k; exact hi.trans hl
  by_cases kj : k = j
  · subst k; linarith
  exact (hq k ki kj).trans (hp k (by simp [ki,kj]))

theorem beam_bound (i j : ι) (t l r a) :
    ∃ q, beam i j t a ∩ gate i l r ⊆ quad q :=
  ⟨fun k => min (min l (t - (l+r))) (a k),
    beam_gate (min_le_of_left_le (min_le_left ..)) (min_le_of_left_le (min_le_right ..))
      (fun _ _ _ => min_le_right ..)⟩

end Regions

namespace Radial

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)
  {S S' : Finset ι} {i j : ι} {a b w v : ι → ℝ} {x : X}

theorem clique_le {p : Submodule E.R X}
    (h : ∀ i ∈ S, ∀ j ∈ S, D.K i j (w i + w j) ≤ p) :
    D.clique S w ≤ p :=
  iSup₂_le (fun i hi => iSup₂_le (h i hi))

theorem clique_mono (hs : S ⊆ S') (hw : ∀ i ∈ S, v i ≤ w i) :
    D.clique S w ≤ D.clique S' v :=
  D.clique_le (fun i hi j hj => (D.anti (add_le_add (hw i hi) (hw j hj))).trans
    (D.le_clique (hs hi) (hs hj) _))

@[simp] theorem clique_singleton (i : ι) (w) : D.clique {i} w = ⊥ :=
  bot_unique (D.clique_le (by simp [D.selfK]))

theorem clique_pair [DecidableEq ι] (i j : ι) (w) :
    D.clique {i,j} w = D.K i j (w i + w j) := by
  refine le_antisymm (D.clique_le (fun k hk l hl => ?_)) (D.le_clique (by simp) (by simp) _)
  simp at hk hl
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
  · rw [D.selfK]; exact bot_le
  · exact le_rfl
  · rw [D.sym,add_comm]
  · rw [D.selfK]; exact bot_le

theorem bed_honors (hi : i ∈ S) (hj : j ∈ S) (b r l) :
    D.Honors (D.R i j r l) (bed b S) := by
  rw [bed_eq]
  exact D.honors_fin_all (fun _ hk =>
    (D.watch_R ((ne_of_mem_of_not_mem hi (mem_compl.mp hk)).symm)
      ((ne_of_mem_of_not_mem hj (mem_compl.mp hk)).symm)).interval ..)

theorem honors_K {z r l} (h : D.Honors (D.R i j r l) z)
    (hx : x ∈ D.K i j r) : D.cut z x ∈ D.K i j r :=
  (D.zero_R (a := l)).mp (by rw [h.cut,D.zero_R.mpr hx,map_zero])

theorem honors_clique {z}
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ r l, D.Honors (D.R i j r l) z)
    (hx : x ∈ D.clique S w) : D.cut z x ∈ D.clique S w := by
  have g : D.clique S w ≤ (D.clique S w).comap (D.cut z) :=
    D.clique_le (fun i hi j hj _ hy =>
      D.le_clique hi hj _ (D.honors_K (h i hi j hj _ 0) hy))
  exact g hx

private theorem keep {z y}
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ r l, D.Honors (D.R i j r l) z)
    (hx : x ∈ D.part y ⊔ D.clique S w) (hz : D.On x z) :
    x ∈ D.part (y ∩ z) ⊔ D.clique S w := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [← hz.eq,map_add]
  exact Submodule.add_mem_sup (((D.mem_part.mp hu).cut _).inter (D.on_cut ..)).mem
    (D.honors_clique h hv)

private theorem keeps_beam (i j r l t a) :
    D.Keeps (D.R i j r l) (beam i j t a) := by
  intro x hx
  refine (D.duo_R.on hx.left).inter (D.on_fin_all.mpr (fun _ hk => ?_))
  obtain ⟨hi,hj,_⟩ := mem_aside.mp hk
  exact (D.watch_R hi hj).up.on (D.on_fin_all.mp hx.right _ hk)

/-- Two-axis reduction. -/
theorem pair_reduce (broad : D.Broad) (hne : i ≠ j) (a : ι → ℝ) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) :
    D.part (quad a) ≤ D.part (quad a ∩ gate i (a i) r) ⊔ D.part (quad a ∩ gate j (a j) t) ⊔
      D.K i j (r+t) := by
  let T : Twin D := ⟨i,j,hne,a i,a j,r,t,hr,ht,broad⟩
  let u := (a i+r)+(a j+t)
  let z := beam i j u a
  have reg : T.Region z := ⟨fun _ _ => D.keeps_beam .., fun _ _ => by
    rw [show z = beam j i u a from beam_swap ..]; exact D.keeps_beam ..⟩
  have guard (d) : T.Guard (z ∩ high total d) := by
    constructor
    · intro l w
      obtain ⟨q,hq⟩ := beam_bound i j u l w a
      exact ⟨q,fun _ hp => hq ⟨hp.1.1,hp.2⟩⟩
    · intro l w
      obtain ⟨q,hq⟩ := beam_bound j i u l w a
      rw [show z = beam j i u a from beam_swap ..]
      exact ⟨q,fun _ hp => hq ⟨hp.1.1,hp.2⟩⟩
  have emp : z ∩ T.overlap = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun p hp =>
      (show u ≤ p i + p j from hp.1.1).not_gt
        (add_lt_add (show p i < a i + r from hp.2.1.2)
          (show p j < a j + t from hp.2.2.2)))
  obtain ⟨sol,e⟩ := T.formula reg guard 0 0 (by simp [emp])
  rw [emp,D.part_empty,wt_bot] at e
  have := (T.kernel_shut guard).quotient
  have lift : D.part z ≤ D.part (z ∩ T.tails) ⊔ D.K i j (r+t) := by
    have e' := Submodule.map_le_iff_le_comap.mp (wt_eq_zero.mp e).le
    change D.part z ≤ T.kernel z
    simpa using e'
  have m : D.Mask T.left := D.mask_gate ..
  have n : D.Mask T.right := D.mask_gate ..
  have split : D.part (quad a ∩ T.tails) ≤
      D.part (quad a ∩ gate i (a i) r) ⊔ D.part (quad a ∩ gate j (a j) t) := by
    rw [m.part_split (quad a ∩ T.tails)]
    exact sup_le_sup (D.part_mono (fun _ hp => ⟨hp.1.1,hp.2⟩))
      (D.part_mono (fun _ hp => ⟨hp.1.1,hp.1.2.resolve_left hp.2⟩))
  rw [(m.union n).part_split (quad a)]
  refine sup_le (split.trans le_sup_left) ?_
  have high : quad a ∩ T.tailsᶜ ⊆ z := by
    rintro p ⟨hp,no⟩
    have hl : a i+r ≤ p i := le_of_not_gt (fun h => no (.inl ⟨hp i,h⟩))
    have hs : a j+t ≤ p j := le_of_not_gt (fun h => no (.inr ⟨hp j,h⟩))
    exact ⟨add_le_add hl hs,fun k _ => hp k⟩
  refine ((D.part_mono high).trans lift).trans
    (sup_le_sup ((D.part_mono ?_).trans split) le_rfl)
  intro p hp
  refine ⟨?_,hp.2⟩
  rcases hp.2 with h|h
  · exact beam_gate le_rfl (show a j ≤ u - (a i + r) by dsimp [u]; linarith)
      (fun _ _ _ => le_rfl) ⟨hp.1,h⟩
  · have hs : p ∈ beam j i u a := by rw [beam_swap]; exact hp.1
    exact beam_gate le_rfl (show a i ≤ u - (a j + t) by dsimp [u]; linarith)
      (fun _ _ _ => le_rfl) ⟨hs,h⟩

theorem tail_reduce (broad : D.Broad) (a) (pos : ∀ i ∈ S, 0 < w i) :
    D.part (quad a) ≤ D.part (quad a ∩ tail S a w) ⊔ D.clique S w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have gated (i) (hi : i ∈ S) :
        D.part (quad a ∩ gate i (a i) (w i)) ≤ D.part (quad a ∩ tail S a w) ⊔ D.clique S w := by
      intro x hx
      have h := D.mem_part.mp hx
      have sub := erase_subset i S
      have y := ih _ (erase_ssubset hi) (fun k hk => pos k (sub hk)) h.left.mem
      have z := D.keep (fun _ hj _ hk _ _ =>
        (D.watch_R (mem_erase.mp hj).1.symm (mem_erase.mp hk).1.symm).interval ..) y h.right
      refine sup_le_sup (D.part_mono ?_) (D.clique_mono sub (fun _ _ => le_rfl)) z
      intro p hp
      refine ⟨hp.1.1, tail_up hp.1.2 (fun k hk no => ?_)⟩
      have e : k = i := of_not_not (fun ne => no (mem_erase.mpr ⟨ne,hk⟩))
      subst k; exact hp.2
    by_cases h : ∃ i ∈ S, ∃ j ∈ S, i ≠ j
    · obtain ⟨i,hi,j,hj,ne⟩ := h
      exact (D.pair_reduce broad ne _ (pos i hi) (pos j hj)).trans
        (sup_le (sup_le (gated i hi) (gated j hj)) ((D.le_clique hi hj _).trans le_sup_right))
    · refine (D.part_mono ?_).trans le_sup_left
      exact fun _ hp => ⟨hp,fun i hi j hj ne => (h ⟨i,hi,j,hj,ne⟩).elim⟩

private theorem prep {U : Finset ι} (sub : U ⊆ S) (hi : i ∈ S) (ni : i ∉ U)
    (hx : D.On x (bed b S)) (w) :
    ∃ y, x ≡ y [SMOD D.clique S w] ∧ D.On y (bed b S) ∧
      ∀ k ∈ U, D.On y (high (axis k) 0) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨x,.rfl,hx,by simp⟩
  | @insert j U nj ih =>
    have nu : i ∉ U := fun h => ni (mem_insert_of_mem h)
    have ne : j ≠ i := ne_of_mem_of_not_mem (mem_insert_self ..) ni
    obtain ⟨hj,su⟩ := insert_subset_iff.mp sub
    obtain ⟨y,e,h,u⟩ := ih su nu
    refine ⟨D.R j i (w j+w i) 0 y,
      e.trans ((D.mod_R ..).symm.mono (D.le_clique hj hi _)),
      (D.bed_honors hj hi ..).keeps h,?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact (D.gate_R ne ..).left
    · exact (D.watch_R (ne_of_mem_of_not_mem hk nj) (ne_of_mem_of_not_mem hk nu)).up.on (u k hk)

end Radial

/-- Shift the root gate. -/
def offset {ι : Type} (i : ι) (r : ℝ) : ι → ℝ := fun k => if k = i then r else 0

theorem offset_zero {ι : Type} {k i : ι} (ne : k ≠ i) (r) : offset i r k = 0 := ite_eq_right ne

namespace Radial

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)

/-- For all sufficiently negative root positions, lift an arbitrary
slot coefficient to the (common full) tail. -/
theorem tail_lift (broad : D.Broad) {S : Finset ι} {i : ι} (hi : i ∈ S)
    {b w : ι → ℝ} (pos : ∀ k, 0 < w k) (big : b ≤ w)
    {x : X} (hx : D.On x (bed b S)) :
    ∀ᶠ r in atBot, ∃ z, x ≡ z [SMOD D.clique S w] ∧
      D.On z (tail univ (offset i r) w ∩ bed b S) := by
  obtain ⟨y,e,h,u⟩ := D.prep (erase_subset i S) hi (notMem_erase _ _) hx w
  obtain ⟨q,hq⟩ := D.cover y
  refine (eventually_le_atBot (q i)).mono (fun r hr => ?_)
  have quadY : D.On y (quad (offset i r)) := by
    refine D.on_all.mpr (fun k => ?_)
    change D.On y (high (axis k) (offset i r k))
    by_cases ki : k = i
    · subst k; simpa [offset] using (hq.axis i).hi hr
    rw [offset_zero ki]
    by_cases ks : k ∈ S
    · exact u k (mem_erase.mpr ⟨ki,ks⟩)
    · exact h.mono (fun _ hp => (hp k ks).1)
  have g := D.tail_reduce (S := S) broad _ (fun k _ => pos k) quadY.mem
  obtain ⟨z,hz,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (D.keep (fun _ hj _ hk => D.bed_honors hj hk _) g h)
  refine ⟨z,e.trans (SModEq.sub_mem.mpr (by simpa using hv)),(D.mem_part.mp hz).mono ?_⟩
  rintro p ⟨⟨-,ht⟩,hb⟩
  refine ⟨tail_up ht (fun k _ ks => ?_),hb⟩
  rw [offset_zero (ne_of_mem_of_not_mem hi ks).symm]
  exact ⟨(hb k ks).1,LT.lt.trans_le (hb k ks).2 (add_le_add le_rfl (big k))⟩

end Radial
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
