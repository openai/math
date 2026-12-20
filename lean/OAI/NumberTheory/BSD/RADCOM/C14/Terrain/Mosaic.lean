module

public import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Mosaic

open Set

variable {L I Λ : Type*} [Lattice L]
    (M : L) (P : I → Λ → ℝ → L) (g : I → Λ) (w : ℝ)

/-- The positive rectangle at a given tuple of depths. -/
def rect [Fintype I] (x : I → ℝ) : L :=
  fmeet M Finset.univ fun i => P i (g i) (x i)

/-- The cut meets the single-site tests distributively, as witnessed by
its splitting against complementary pairs using an alternate site. -/
structure Clear (U : L) : Prop where
  le : U ≤ M
  splits (i : I) (a : Λ) (hne : a ≠ g i) (t : ℝ) (ht : t ∈ Icc 0 w) :
    SplitsAt (P i (g i) t) (P i a (w-t)) U

variable {M P g w} {U V : L}

lemma Clear.sup (hu : Clear M P g w U) (hv : Clear M P g w V) :
    Clear M P g w (U ⊔ V) :=
  ⟨sup_le hu.le hv.le, fun i a h t ht =>
    (hu.splits i a h t ht).join (hv.splits i a h t ht)⟩

lemma Clear.inf [IsModularLattice L] (hu : Clear M P g w U) (hv : Clear M P g w V) :
    Clear M P g w (U ⊓ V) :=
  ⟨inf_le_left.trans hu.le, fun i a h t ht =>
    (hu.splits i a h t ht).meet (hv.splits i a h t ht)⟩

variable [OrderBot L]

/-- Complementary tests form a pair. -/
lemma test_pair {Q : Λ → ℝ → L} {u v : Λ} (hne : v ≠ u) {t : ℝ} (ht : t ∈ Icc 0 w) :
    DFanPair w Q (Q u t) (Q v (w-t)) :=
  dFanPair_iff.mpr ⟨{u},{v},fun _ => t,fun _ => w-t, by simpa using hne.symm,
    fun _ _ => ht.1, fun _ _ => sub_nonneg.mpr ht.2, by simp, by simp, by simp⟩

section

variable (fan : IsDFanFam M univ (fun _ => w) P)
include fan

lemma clear_bot : Clear M P g w ⊥ :=
  ⟨bot_le, fun i _ h _ ht =>
    ((fan.fan (mem_univ i)).compl (test_pair h ht)).splits_lo⟩

lemma clear_full : Clear M P g w M :=
  ⟨le_rfl, fun i _ h _ ht =>
    ((fan.fan (mem_univ i)).compl (test_pair h ht)).splits_hi⟩

variable [IsModularLattice L]

lemma clear_test (j : I) (u : ℝ) : Clear M P g w (P j (g j) u) := by
  refine ⟨(fan.fan (mem_univ j)).le .., ?_⟩
  intro i a h t ht
  have pair := test_pair (Q := P i) h ht
  by_cases he : i = j
  · subst j
    have f := fan.fan (mem_univ i)
    rcases le_total t u with hl|hl
    · exact .of_left_le (f.mono _ hl)
        (by rw [(f.compl pair).sup]; exact f.le ..)
    · exact .of_le_left (by rw [(f.compl pair).inf]; exact bot_le)
        (f.mono _ hl)
  · exact ((fan.stable (mem_univ _) (mem_univ _) he _ _).dual.splits pair).dual

lemma clear_rect [Fintype I] (x : I → ℝ) : Clear M P g w (rect M P g x) := by
  unfold rect
  exact fmeet_mem (fun _ _ => Clear.inf) (clear_full fan)
    (fun i _ => clear_test fan i _)

variable [Nontrivial Λ]

lemma distrib_test (hu : Clear M P g w U) (hv : Clear M P g w V)
    (i : I) (t : ℝ) :
    (U ⊔ V) ⊓ P i (g i) t = (U ⊓ P i (g i) t) ⊔ (V ⊓ P i (g i) t) := by
  have f := fan.fan (mem_univ i)
  rcases le_total t 0 with h|h
  · rw [show P i (g i) t = ⊥ from le_bot_iff.mp ((f.mono _ h).trans_eq (f.zero _))]
    simp
  rcases le_total w t with h'|h'
  · rw [show P i (g i) t = M from le_antisymm (f.le ..) ((f.full _).symm.trans_le (f.mono _ h'))]
    rw [inf_eq_left.mpr (hu.sup hv).le, inf_eq_left.mpr hu.le, inf_eq_left.mpr hv.le]
  obtain ⟨a,ha⟩ := exists_ne (g i)
  exact (hu.splits i a ha t ⟨h,h'⟩).sup_inf (hv.splits i a ha t ⟨h,h'⟩)

variable [Fintype I]

lemma distrib_rect (x : I → ℝ) :
    ∀ {U V}, Clear M P g w U → Clear M P g w V →
      (U ⊔ V) ⊓ rect M P g x = (U ⊓ rect M P g x) ⊔ (V ⊓ rect M P g x) := by
  unfold rect
  refine fmeet_induction (P := fun y => ∀ {U V},
    Clear M P g w U → Clear M P g w V →
    (U ⊔ V) ⊓ y = (U ⊓ y) ⊔ (V ⊓ y)) ?_ ?_
  · intro U V hu hv
    rw [inf_eq_left.mpr (hu.sup hv).le, inf_eq_left.mpr hu.le, inf_eq_left.mpr hv.le]
  · intro i _ y ih U V hu hv
    rw [← inf_assoc, ← inf_assoc, ← inf_assoc, distrib_test fan hu hv]
    exact ih (hu.inf (clear_test fan i _)) (hv.inf (clear_test fan i _))

lemma cut_insert (x : I → ℝ) (hu : Clear M P g w U) (hv : Clear M P g w V) :
    U ⊓ (rect M P g x ⊔ V) = (U ⊓ rect M P g x) ⊔ (U ⊓ V) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left)
    (inf_le_inf_left _ le_sup_right))
  set R := rect M P g x
  have aux : U ⊓ (R ⊔ V) ≤ (U ⊓ R) ⊔ V := by
    calc
      _ ≤ (V ⊔ R) ⊓ (U ⊔ V) := le_inf (by rw [sup_comm]; exact inf_le_right)
        (inf_le_left.trans le_sup_left)
      _ = V ⊔ ((U ⊔ V) ⊓ R) := by
        rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm]
      _ ≤ _ := by
        rw [distrib_rect fan x hu hv]
        exact sup_le le_sup_right (sup_le le_sup_left (inf_le_left.trans le_sup_right))
  calc
    _ ≤ ((U ⊓ R) ⊔ V) ⊓ U := le_inf aux inf_le_left
    _ = _ := by rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm V]

variable {ι : Type*}

omit [Nontrivial Λ] in
lemma clear_join (s : Finset ι) (x : ι → I → ℝ) :
    Clear M P g w (s.sup (fun j => rect M P g (x j))) :=
  Finset.sup_induction (clear_bot fan) (fun _ h _ => h.sup)
    (fun _ _ => clear_rect fan _)

lemma cut_join (hu : Clear M P g w U) (s : Finset ι) (x : ι → I → ℝ) :
    U ⊓ s.sup (fun j => rect M P g (x j)) = s.sup (fun j => U ⊓ rect M P g (x j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, cut_insert fan _ hu (clear_join fan ..), ih, Finset.sup_insert]

omit [Nontrivial Λ] [IsModularLattice L] in
lemma rect_inf (x y : I → ℝ) :
    rect M P g x ⊓ rect M P g y = rect M P g (x ⊓ y) := by
  rw [rect, rect, rect, fmeet_inf_fmeet, inf_idem]
  refine fmeet_congr (fun i _ => ?_)
  rcases le_total (x i) (y i) with h | h
  · rw [Pi.inf_apply, inf_eq_left.mpr h,
      inf_eq_left.mpr ((fan.fan (mem_univ i)).mono _ h)]
  · rw [Pi.inf_apply, inf_eq_right.mpr h,
      inf_eq_right.mpr ((fan.fan (mem_univ i)).mono _ h)]

end

variable {ι : Type*}

/-- Inclusion-exclusion value of the join. -/
def massList (vol : (I → ℝ) → ℝ) : List ι → (ι → I → ℝ) → ℝ
  | [], _ => 0
  | i :: s, x => vol (x i) + massList vol s x -
      massList vol s (fun j => x i ⊓ x j)

def mass (vol : (I → ℝ) → ℝ) (s : Finset ι) (x : ι → I → ℝ) : ℝ :=
  massList vol s.toList x

omit [OrderBot L] in
lemma rect_le [Fintype I] (x : I → ℝ) : rect M P g x ≤ M :=
  fmeet_le_self ..

lemma join_mass [IsModularLattice L] [Fintype I] [Nontrivial Λ]
    (fan : IsDFanFam M univ (fun _ => w) P)
    (ℓ : L → ℝ) (bot : ℓ ⊥ = 0)
    (val : ∀ U, U ≤ M → ∀ V, V ≤ M → ℓ (U ⊓ V) + ℓ (U ⊔ V) = ℓ U + ℓ V)
    (z : ℝ) (vol : (I → ℝ) → ℝ)
    (hr : ∀ x, (∀ i, x i ∈ Icc 0 w) → ℓ (rect M P g x) = z * vol x)
    (s : Finset ι) (x : ι → I → ℝ) (hx : ∀ j ∈ s, ∀ i, x j i ∈ Icc 0 w) :
    ℓ (s.sup (fun j => rect M P g (x j))) = z * mass vol s x := by
  classical
  suffices ∀ (l : List ι) (f : ι → I → ℝ), (∀ j ∈ l, ∀ i, f j i ∈ Icc 0 w) →
      ℓ (l.toFinset.sup (fun j => rect M P g (f j))) = z * massList vol l f by
    simpa [mass] using this s.toList x (by simpa using hx)
  intro l
  induction l with
  | nil => intros; simp [massList, bot]
  | cons j l ih =>
    intro f hf
    rw [List.toFinset_cons, Finset.sup_insert, massList]
    have hj := hf j List.mem_cons_self
    have htail (k) (hk : k ∈ l) := hf k (List.mem_cons_of_mem j hk)
    have hm := val (rect M P g (f j)) (rect_le _) (l.toFinset.sup
      (fun k => rect M P g (f k))) (Finset.sup_le fun _ _ => rect_le _)
    rw [hr _ hj, ih f htail, cut_join fan (clear_rect fan _)] at hm
    simp_rw [rect_inf fan] at hm
    have hmeet (k) (hk : k ∈ l) (i) : (f j ⊓ f k) i ∈ Icc 0 w :=
      ⟨le_inf (hj i).1 (htail k hk i).1, inf_le_left.trans (hj i).2⟩
    rw [ih (fun k => f j ⊓ f k) hmeet] at hm
    rw [mul_sub, mul_add, ← hm, add_sub_cancel_left]

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Mosaic
