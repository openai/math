module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed.Bump
import OAI.NumberTheory.Langlands.BlochKato.TP.Exchange
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

/-!
# Open slots and regularity through surgery

Simple criterion to transport regularity and cohomological bounds,
suitable for forest slots. If K is regular in F and the distinguished
pin stays monic on every face (K "open"), K stays regular in G. Any
one more cut regular over K in F remains regular over K in G.

Moreover on K or K+one slots, the cones of raising along the pin
in F and G vanish in the same degrees. This even applies when
raising on K+one is NOT itself a monic cut (essential to avoid
losing one count on forests that already pay the modified axis).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {K L : Set D} {a b : ℝ}

/-- The cut set is finite regular, with pin still monic. -/
structure PinOpen (F : Fabric R D) (e : ℝ →+o D) (K : Set D) : Prop where
  finite : K.Finite
  reg : F.Reg K
  monic {L : Set D} (hs : L ⊆ K) {a : ℝ} (ha : 0 ≤ a) : F.Monic L (e a)

theorem pinOpen_empty : F.PinOpen e ∅ where
  finite := Set.finite_empty
  reg := by intro _ h; contradiction
  monic hs _ ha := by
    obtain rfl := Set.subset_empty_iff.mp hs
    exact F.monic_empty (map_nonneg _ ha)

theorem PinOpen.subset (h : F.PinOpen e K) (hs : L ⊆ K) : F.PinOpen e L :=
  ⟨h.finite.subset hs, h.reg.subset hs, fun hs' => h.monic (hs'.trans hs)⟩

/-- Open, or open plus one cut. -/
def PinNear (F : Fabric R D) (e : ℝ →+o D) (K : Set D) : Prop :=
  F.Reg K ∧ (F.PinOpen e K ∨ ∃ L c, F.PinOpen e L ∧ c ∉ L ∧ K = insert c L)

theorem PinOpen.near (h : F.PinOpen e K) : F.PinNear e K := ⟨h.reg, Or.inl h⟩

namespace Probe.OK

variable {p : Probe F G e b} (s : p.OK)
include s

theorem monic_on {c : D} (hpin : G.Monic K (e b)) (hc : F.Monic K c) :
    G.Monic K c where
  nonneg := hc.nonneg
  inj d := by
    let t := sub_le_self d hc.nonneg
    intro x y h
    apply s.peekAt_inj hpin
    have q := add_le_add_left t (e b)
    apply hc.inj_of q (by rw [add_right_comm, sub_add_cancel])
    rw [Op.post_apply, Op.post_apply, ← Op.pre_apply _ t le_rfl,
      ← Op.pre_apply _ t le_rfl, h]

theorem monic_window {c : D} (ha : 0 ≤ a) (hc : F.Monic (insert (e a) K) c) :
    G.Monic (insert (e a) K) c where
  nonneg := hc.nonneg
  inj d x y h := by
    let t := sub_le_self d hc.nonneg
    apply (s.decode_bij K ha _).injective
    apply hc.inj
    change (((F.up _ t).comp (p.decode K a ha _)).f _) = (((F.up _ t).comp (p.decode K a ha _)).f _)
    rw [← p.decode_up]
    simp only [Hom.comp_f, LinearMap.comp_apply, h]

theorem monic_open (h : F.PinOpen e K) (ha : 0 ≤ a) : G.Monic K (e a) := by
  have hf := h.finite
  induction K, hf using Set.Finite.induction_on generalizing a with
  | empty => exact G.monic_empty (map_nonneg _ ha)
  | @insert c K hn _ ih =>
    have h0 := h.subset (Set.subset_insert ..)
    have c0 := h.reg.monic hn
    have c' := s.monic_on (ih h0 s.nonneg) c0
    exact Monic.exchange (ih h0 ha) c' (s.monic_window ha
      (Monic.exchange c0 (h0.monic (Set.Subset.refl _) ha)
        (h.monic (Set.Subset.refl _) ha)))

theorem pinOpen (h : F.PinOpen e K) : G.PinOpen e K where
  finite := h.finite
  monic hs _ ha := s.monic_open (h.subset hs) ha
  reg := fun _ hc _ hs hn =>
    s.monic_on (s.monic_open (h.subset hs) s.nonneg) (h.reg hc hs hn)

theorem pinNear (h : F.PinNear e K) : G.PinNear e K := by
  rcases h with ⟨_, hK | ⟨L, c, hL, hn, rfl⟩⟩
  · exact (s.pinOpen hK).near
  · rename_i hr
    refine ⟨(s.pinOpen hL).reg.extend ?_, Or.inr ⟨L, c, s.pinOpen hL, hn, rfl⟩⟩
    intro M hs
    apply s.monic_on (s.monic_open (hL.subset hs) s.nonneg)
    exact hr (Set.mem_insert ..) (hs.trans (Set.subset_insert ..)) (fun h => hn (hs h))

private theorem quiet_near (h : F.PinNear e K) {d : D} {i : ℤ} (ha : 0 ≤ a)
    (q : (F.up K (sub_le_self d (map_nonneg e ha))).Quiet i) :
    (G.up K (sub_le_self d (map_nonneg e ha))).Quiet i := by
  have h' := s.pinNear h
  rcases h with ⟨hr, hK | ⟨L, c, hL, hn, rfl⟩⟩
  · rw [((s.monic_open hK ha).short d).quiet_iff]
    exact (Hom.Quasi.van_iff (Hom.quasi_of_bijective _ (s.decode_bij _ ha d)) i).mpr
      (((hK.monic (Set.Subset.refl _) ha).short d).quiet_iff.mp q)
  · have hF := quiet_exchange (hr.monic hn)
      (hL.monic (Set.Subset.refl _) ha) q
    apply quiet_exchange (s.monic_open hL ha) (h'.1.monic hn)
    exact hF.of_quasi (Hom.quasi_of_bijective _ (s.decode_bij L ha _))
      (Hom.quasi_of_bijective _ (s.decode_bij L ha _))
      (p.decode_up L ha _).symm

private theorem quiet_near_to (h : F.PinNear e K) {d t : D} {i : ℤ} (ha : 0 ≤ a)
    (he : d ≤ t) (hs : d + e a = t)
    (q : (F.up K he).Quiet i) : (G.up K he).Quiet i := by
  obtain rfl : d = t - e a := (eq_sub_iff_add_eq).mpr hs
  exact s.quiet_near h ha q

private theorem h_zero {d u t : D} {i : ℤ}
    (h : d + e b ≤ u) (k : u + e b ≤ t) (hv : (F.slot K u).Van i)
    (z : (G.slot K d).H i) :
    (G.up K ((s.earn h).trans (s.earn k))).H i z = 0 := by
  rw [← s.vp_map K h k, Hom.comp_H, LinearMap.comp_apply,
    hv.elim (((p.peekAt K).map h).H i z) 0, map_zero]

theorem atLeast (h : F.PinNear e K) {d : D} {n : ℤ}
    (h₀ : (F.slot K d).AtLeast n)
    (h₁ : (F.slot K (d + e b)).AtLeast n)
    (h₂ : (F.slot K (d + e (b + b))).AtLeast (n - 1)) :
    (G.slot K d).AtLeast n := by
  rintro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hq := s.quiet_near_to h (add_nonneg s.nonneg s.nonneg)
    (le_add_of_nonneg_right (map_nonneg _ (add_nonneg s.nonneg s.nonneg))) rfl
    (.of_van (h₀ (j + 1) hi) (h₂ _ (by omega)))
  have ht : (d + e b) + e b ≤ d + e (b + b) := by rw [map_add, add_assoc]
  exact ⟨fun x y => hq.inj ((s.h_zero le_rfl ht (h₁ _ hi) x).trans
    (s.h_zero le_rfl ht (h₁ _ hi) y).symm)⟩

theorem atMost (h : F.PinNear e K) {d : D} {n : ℤ}
    (h₀ : (F.slot K d).AtMost n)
    (h₁ : (F.slot K (d - e b)).AtMost n)
    (h₂ : (F.slot K (d - e (b + b))).AtMost (n + 1)) :
    (G.slot K d).AtMost n := by
  intro i hi
  have hq := s.quiet_near h (add_nonneg s.nonneg s.nonneg)
    (.of_van (h₂ (i + 1) (by omega)) (h₀ i hi))
  have ht : d - e (b + b) + e b ≤ d - e b := by rw [map_add, ← sub_sub, sub_add_cancel]
  have hv := s.h_zero ht (sub_add_cancel ..).le (h₁ i hi)
  refine ⟨?_⟩
  intro x y
  obtain ⟨x, rfl⟩ := hq.surj x
  obtain ⟨y, rfl⟩ := hq.surj y
  exact (hv x).trans (hv y).symm

end Probe.OK

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric


/-! ## Forests: charge only the width of one interleaving fee. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R P S : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  {F G : Fabric R (Twist P S)} {e : ℝ →+o Twist P S} {b : ℝ}
  {x : ℕ} {r : Roads S} {K : Set (Twist P S)} {p : Probe F G e b}

/-- The pin lives on a single axis. -/
def PinAt (e : ℝ →+o Twist P S) (x : ℕ) : Prop := ∀ a, ∃ t, e a = mark x t

/-- Regularity part of a loom. -/
def Woods (F : Fabric R (Twist P S)) (r : Roads S) :=
  ∀ ⦃K⦄, Forest r K → F.Reg K

namespace Woods

theorem pinOpen (h : F.Woods r) (he : PinAt e x) {l : Route P S}
    (hl : l.Legal r) (hx : x ∉ l.pay) :
    F.PinOpen e l.cuts where
  finite := l.cuts_finite
  reg := h hl.forest
  monic {L} hs {a} ha := by
    obtain ⟨t, ht⟩ := he a
    rw [ht]
    by_cases hz : mark (S := S) x t = 0
    · rw [hz]
      rw [F.monic_iff le_rfl]
      simp only [sub_zero]
      exact fun _ => inf_le_right
    · exact h (hl.forest_insert_mark hx (mark_nonneg.mp (ht ▸ map_nonneg e ha)))
        (Set.mem_insert ..) (hs.trans (Set.subset_insert ..))
        (fun hm => Route.notMem_mark hx hz (hs hm))

theorem pinNear (h : F.Woods r) (he : PinAt e x) (hK : Forest r K) :
    F.PinNear e K := by
  obtain ⟨l, hl, rfl⟩ := hK
  by_cases hx : x ∈ l.pay
  · obtain ⟨k, hk, hx', c, hc, hck⟩ := hl.exists_unpay hx
    refine ⟨h hl.forest, Or.inr ⟨_, c, h.pinOpen he hk hx', ?_, ?_⟩⟩
    · simp [hck]
    · rw [hck, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hc]
  · exact (h.pinOpen he hl hx).near

end Woods

theorem Probe.OK.woods (s : p.OK) (he : PinAt e x) (h : F.Woods r) : G.Woods r :=
  fun _ hK => (s.pinNear (h.pinNear he hK)).1

variable {B : Type} [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {t : Bed P S B}

omit [IsOrderedAddMonoid B] in
theorem Loom.woods (h : F.Loom t r) : F.Woods r :=
  fun _ => h.reg

theorem Probe.OK.boost (s : p.OK) (he : PinAt e x) (hw : F.Woods r)
    (hf : F.Boost t r) {v : B} (hv : 0 ≤ v)
    (fee : t.shift (e b) x ≤ v) :
    G.Boost (t.bump x v) r := by
  obtain ⟨u, hu⟩ := he b
  obtain ⟨w, hw'⟩ := he (b + b)
  have fee' : t.pole u ≤ v := by simpa [hu] using fee
  constructor
  · intro l hl d I hI h
    refine s.atLeast (hw.pinNear he hl.forest)
      (hf.lower hl I hI (h.of_bump hv))
      (hf.lower hl I hI (hu.symm ▸ h.mark_of_bump fee')) ?_
    let J := I.erase x
    apply (hf.lower hl J (hI.mono_left (Finset.erase_subset ..)) _).mono
    · have := Finset.pred_card_le_card_erase (s := I) (a := x)
      unfold J
      omega
    · rw [hw']
      refine ((h.of_bump hv).subset (Finset.erase_subset ..)).of_le (by simp) ?_
      intro i hi
      have := Finset.ne_of_mem_erase hi
      simp [Bed.w_add, Finsupp.single_eq_of_ne this]
  · intro l hl d I hI h
    refine s.atMost (hw.pinNear he hl.forest)
      (hf.upper hl I hI (h.of_bump hv))
      (hf.upper hl I hI (hu.symm ▸ h.mark_of_bump fee')) ?_
    let J := insert x I
    have hi : l.used ⊆ J ∪ l.pay :=
      hI.trans (Finset.union_subset_union (Finset.subset_insert ..) (Finset.Subset.refl ..))
    apply (hf.upper hl J hi _).mono
    · have : J.card ≤ I.card + 1 := Finset.card_insert_le ..
      omega
    · rw [hw']
      have hi' : (I : Set ℕ) ∪ l.pay ⊆ (J : Set ℕ) ∪ l.pay :=
        Set.union_subset_union (Finset.subset_insert ..) (Set.Subset.refl _)
      refine ((h.of_bump hv).subset (Set.compl_subset_compl.mpr hi')).of_le (by simp) ?_
      intro i hi
      have hix : i ≠ x := fun h => hi (Or.inl (h ▸ Finset.mem_insert_self ..))
      simp [Bed.w_sub, Finsupp.single_eq_of_ne hix]


omit [IsOrderedAddMonoid B] in
/-- Repackage regularity, boost, and access to payouts as a loom. -/
theorem Woods.makeLoom (hw : F.Woods r)
    (ok : t.OK) (pos : F.Pos) (hb : F.Boost t r)
    (cv : F.Covered) (ps : F.Passes t r) : F.Loom t r where
  ok := ok
  pos := pos
  covered := cv
  passes := ps
  reg h := hw h
  lower {d} I h :=
    (Hom.quasi_of_bijective _ (F.rf_empty_bij d)).atLeast_iff.mpr
      (hb.lower (l := .nil) (by trivial) I (by simp) h)
  upper {d} I h :=
    (Hom.quasi_of_bijective _ (F.rf_empty_bij d)).atMost_iff.mpr
      (hb.upper (l := .nil) (by trivial) I (by simp) (by simpa using h))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
