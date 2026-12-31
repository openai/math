module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom

/-!
# Marked RR usage

Concentration from boosted inertia. For base ($ℝ$) widths with nonnegative
background and no inertia margin. In particular the Euler length in `Invoice`
gives the Betti number up to sign.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {P S : Type} [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]
  {t : Bed P S ℝ} {d : Twist P S}

omit [Lattice P] in
lemma Bed.w_of_outside_axes (t : Bed P S ℝ) {i : ℕ} (hi : i ∉ d.axes) :
    t.w d i = t.b i := by simp [w, t.shift_of_notMem hi]

omit [Turn S] in
/-- At most one spectator among active axes: no internal bills. -/
lemma Bed.OK.pays_one_off (ok : t.OK) {J : Finset ℕ} {i : ℕ}
    (hd : d.axes ⊆ insert i J) : t.Pays (J : Set ℕ)ᶜ d.2 0 := by
  refine ⟨le_rfl, fun r hr => ?_⟩
  have : r ∉ Pair.within ((insert i J : Finset ℕ) : Set ℕ) := by
    intro h
    have h₁ := (Finset.mem_insert.mp h.1).resolve_right hr.1
    have h₂ := (Finset.mem_insert.mp h.2).resolve_right hr.2
    exact r.ne (h₁.trans h₂.symm)
  rw [(Twist.axes_subset.mp hd).2 r this]
  exact ok.free

omit [Turn S] in
lemma Bed.OK.pays_off (ok : t.OK) {J : Finset ℕ} (hd : d.axes ⊆ J) :
    t.Pays (J : Set ℕ)ᶜ d.2 0 :=
  ok.pays_one_off (hd.trans (Finset.subset_insert 0 _))

namespace Fabric.Boost

variable {R : Type} [Ring R] {F : Fabric R (Twist P S)} {a : Roads S}
variable {l : Route P S} (h : F.Boost t a) (rug : t.rug = 0)
  (hl : l.Legal a) (hl' : l.pay = l.used)
  (free : t.Pays (l.pay : Set ℕ)ᶜ d.2 0)
include h rug hl hl' free

/-- Concentration at the number of cold spectators (width-zero can be counted either way). -/
lemma pure_spectators (I : Finset ℕ) (hs : Disjoint I l.pay)
    (cold : ∀ i ∈ I, t.w d i ≤ 0)
    (hot : ∀ i ∉ I, i ∉ l.pay → 0 ≤ t.w d i) :
    (F.slot l.cuts d).Pure I.card := by
  rw [DC.pure_iff]
  constructor
  · refine h.lower hl I (by rwa [← hl'])
      ⟨0, free.subset (fun _ hi => Finset.disjoint_left.mp hs hi), ?_⟩
    simpa [rug] using cold
  · refine h.upper hl I (by simp [← hl'])
      ⟨0, free.subset (fun _ hi hip => hi (.inr hip)), fun i hi => ?_⟩
    simpa [rug] using hot i (fun e => hi (.inl e)) (fun e => hi (.inr e))

lemma pure_warm (hot : ∀ i ∉ l.pay, 0 ≤ t.w d i) :
    (F.slot l.cuts d).Pure 0 := by
  simpa using h.pure_spectators rug hl hl' free ∅ (by simp) (by simp) (fun i _ => hot i)

variable (b : ∀ i, 0 ≤ t.b i)
include b

/-- A width-zero spectator forces vanishing. -/
lemma van_spectator {i : ℕ} (hi : i ∉ l.pay) (hw : t.w d i = 0) (n : ℤ) :
    (F.slot l.cuts d).Van n := by
  let I := (d.axes \ l.pay).filter (t.w d · < 0)
  have mem (j) : j ∈ I ↔ j ∉ l.pay ∧ t.w d j < 0 := by
    by_cases e : j ∈ d.axes
    · simp [I,e]
    · simp [I,e,t.w_of_outside_axes e,(b j).not_gt]
  have hs : Disjoint I l.pay := Finset.disjoint_left.mpr fun _ hj => ((mem _).mp hj).1
  have cold (j) (hj : j ∈ I) := ((mem _).mp hj).2.le
  have hot (j) (hj : j ∉ I) (hj' : j ∉ l.pay) : 0 ≤ t.w d j :=
    le_of_not_gt (fun e => hj ((mem _).mpr ⟨hj',e⟩))
  by_cases hn : n = I.card
  · refine h.pure_spectators rug hl hl' free (insert i I) (by simp [hs,hi]) ?_
      (fun j hj => hot _ fun e => hj (Finset.mem_insert_of_mem e)) n ?_
    · simpa [hw] using cold
    · simp [hn, Finset.card_insert_of_notMem (show i ∉ I by simp [mem,hw])]
  · exact h.pure_spectators rug hl hl' free I hs cold hot n hn

omit free

lemma pure_full (ok : t.OK) (hd : d.axes ⊆ l.pay) : (F.slot l.cuts d).Pure 0 :=
  h.pure_warm rug hl hl' (ok.pays_off hd) fun i hi => by
    rw [t.w_of_outside_axes (mt (@hd i) hi)]
    exact b i

end Fabric.Boost

namespace Fabric.Invoice

variable {E : Point} {F : Fabric E.R (Twist P S)} {a : Roads S} {k : Finset ℕ → ℝ}

lemma full (h : F.Invoice t a k) (ok : t.OK) {l : Route P S}
    (hl : l.Legal a) (hl' : l.pay = l.used) (hd : d.axes ⊆ l.pay) :
    (F.slot l.cuts d).euler = k l.pay * l.fee t := by
  simpa using h hl hl' (Finset.Subset.refl _) hd (ok.pays_off hd)

lemma marks_eq (h : F.Invoice t a k) {T : Finset ℕ} {p : ℕ → P}
    (hp : ∀ i ∈ T, 0 ≤ p i) {I : Finset ℕ} (hs : T ⊆ I) (hd : d.axes ⊆ I)
    (free : t.Pays (T : Set ℕ)ᶜ d.2 0) :
    (F.slot (marks T p) d).euler =
      k I * (∏ i ∈ T, t.pole (p i)) * ∏ i ∈ I \ T, t.w d i := by
  obtain ⟨l,hl,rfl,hu,hc,hf⟩ := exists_tags_fee t a T p hp
  rw [← hc, ← hf]
  exact h hl hu.symm hs hd free

end Fabric.Invoice

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
