module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicLevels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Mosaic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Slots

/-!
# Split flags for the creator

A level has two grades in each low polygon, uniquely determined
by the index in the prescribed grade of size 1. In a high polygon
the level is a permutation. This realizes the bijection with `Choices`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step FlagShape

variable {n : ℕ} {E : Type} [NeZero n] (d : Lists n E)

lemma home_place (c : Colors d) (j : d.Leg) :
    (home d c (d.place j)).val = {c j} := by
  have h := coords_home d c
  rw [Idxs.coords, ← d.ofFn_place, List.map_ofFn, List.ofFn_inj] at h
  simpa using congrFun h (d.place j)

section

variable {m : ℕ} {w : Fin m → ℕ} {a b : Fin m}

omit [NeZero n] in
private lemma two_level (hne : a ≠ b)
    (hw : ∀ i, w i = if i = a then 1 else if i = b then n-1 else 0) :
    ∃ f : Fin n → Level w (Fin n), Function.Surjective f ∧
      ∀ x j, (f x).level j = if j = x then a else b := by
  let g (x j : Fin n) := if j = x then a else b
  have ga x j : g x j = a ↔ j = x := by simp [g, hne.symm]
  have gb x j : g x j = b ↔ j ≠ x := by simp [g, hne]
  have cd (x i) : Fintype.card {j // g x j = i} = w i := by
    rw [hw, Fintype.card_subtype]
    split
    · subst i
      exact Finset.card_eq_one.mpr ⟨x, by ext; simp [ga]⟩
    rename_i ha
    split
    · subst i
      rw [show Finset.univ.filter (fun j => g x j = b) = ({x} : Finset (Fin n))ᶜ by
        ext; simp [gb], Finset.card_compl]
      simp
    · rename_i hb
      have h (j) : g x j ≠ i := by unfold g; split <;> exact Ne.symm ‹_›
      simp [h]
  refine ⟨fun x => ⟨g x, cd x⟩, ?_, fun _ _ => rfl⟩
  intro l
  have ca := l.card a
  rw [hw, ite_eq_left rfl, Fintype.card_subtype, Finset.card_eq_one] at ca
  obtain ⟨x, ha⟩ := ca
  have he (j) : l.level j = a ↔ j = x := by
    simpa using Finset.ext_iff.mp ha j
  refine ⟨x, Level.ext (funext fun j => ?_)⟩
  change g x j = _
  unfold g
  split
  · exact ((he j).mpr ‹_›).symm
  · rename_i hj
    have hpos : 0 < w (l.level j) := by
      rw [← l.card]
      exact Fintype.card_pos_iff.mpr ⟨⟨j, rfl⟩⟩
    rw [hw, ite_eq_right (mt (he j).mp hj)] at hpos
    split at hpos
    · exact Eq.symm ‹_›
    · omega

end

private lemma low_levels (o : d.Out) :
    ∃ f : Fin n → Level (d.lowPoly o).wt (Fin n), Function.Surjective f ∧
      ∀ x j, (f x).level j = if ((d.outLetter o).down = true ↔ j = x)
        then d.lowLeft o else d.lowRight o := by
  have lr := (d.lowLeft_lt o).ne
  cases h : (d.outLetter o).down
  · simp only [Bool.false_eq_true, false_iff, ite_not]
    apply two_level lr.symm
    intro i
    rw [d.wt_low]
    by_cases l : i = d.lowLeft o
    · simp [l, lr, h]
    · simp [l, h]
  · simp only [true_iff]
    apply two_level lr
    intro i
    rw [d.wt_low]
    by_cases l : i = d.lowLeft o
    · simp [l, lr, h]
    · simp [l, h]

private lemma high_levels (b : d.Block) :
    ∃ f : Equiv.Perm (Fin n) → Level (d.highPoly b).wt (Fin n), Function.Surjective f ∧
      ∀ σ i, (f σ).level (σ i) = d.highEdge b i := by
  let g (σ : Equiv.Perm (Fin n)) := σ.symm.trans (d.highEdge b)
  have cd (σ j) : Fintype.card {k // g σ k = j} = (d.highPoly b).wt j := by
    rw [d.wt_high, Fintype.card_subtype, Finset.card_eq_one]
    exact ⟨(g σ).symm j, by ext; simp [← Equiv.eq_symm_apply]⟩
  refine ⟨fun σ => ⟨g σ, cd σ⟩, ?_, fun σ i => by simp [g]⟩
  intro l
  let h := (d.highEdge b).symm ∘ l.level
  have hs : Function.Surjective h := by
    refine (d.highEdge b).symm.surjective.comp ?_
    intro i
    have hi := l.card i
    rw [d.wt_high] at hi
    obtain ⟨⟨j, hj⟩⟩ : Nonempty {j // l.level j = i} :=
      Fintype.card_pos_iff.mp (by rw [hi]; decide)
    exact ⟨j, hj⟩
  let σ := Equiv.ofBijective h ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨σ.symm, Level.ext (funext fun j => ?_)⟩
  exact (d.highEdge b).apply_symm_apply _

variable {d} {hn : 2 ≤ n}

/-- Low polygon component. -/
def lowLevel (l : (d.mosaic hn).Levels) (o : d.Out) :
    Level (d.lowPoly o).wt (Fin n) :=
  l (d.blocksEquiv hn (.inl o))

/-- High polygon component. -/
def highLevel (l : (d.mosaic hn).Levels) (b : d.Block) :
    Level (d.highPoly b).wt (Fin n) :=
  l (d.blocksEquiv hn (.inr b))

structure MatchesLevel (c : Choices d) (l : (d.mosaic hn).Levels) : Prop where
  low (o j) : (lowLevel l o).level j =
    if ((d.outLetter o).down = true ↔ j = c.1 o) then d.lowLeft o else d.lowRight o
  high (b i) : (highLevel l b).level (c.2 b i) = d.highEdge b i

private lemma matched (d : Lists n E) (hn : 2 ≤ n) :
    ∃ f : Choices d → (d.mosaic hn).Levels,
      Function.Surjective f ∧ ∀ c, MatchesLevel c (f c) := by
  let U := ∀ o : d.Out, Level (d.lowPoly o).wt (Fin n)
  let V := ∀ b : d.Block, Level (d.highPoly b).wt (Fin n)
  let e : (d.mosaic hn).Levels ≃ U × V :=
    (Equiv.piCongrLeft' (fun b => Level b.val.wt (Fin n)) (d.blocksEquiv hn).symm).trans
      (Equiv.sumPiEquivProdPi _)
  choose f fs fe using low_levels d
  choose g gs ge using high_levels d
  let k (c : Choices d) : U × V :=
    (fun o => f o (c.1 o), fun b => g b (c.2 b))
  have ks : Function.Surjective k := by
    rintro ⟨u, v⟩
    choose x hx using fun o => fs o (u o)
    choose y hy using fun b => gs b (v b)
    exact ⟨(x, y), Prod.ext (funext hx) (funext hy)⟩
  refine ⟨_, e.symm.surjective.comp ks, fun c => ⟨fun o j => ?_, fun b i => ?_⟩⟩
  · change ((e (e.symm (k c))).1 o).level j = _
    rw [e.apply_symm_apply]
    exact fe ..
  · change ((e (e.symm (k c))).2 b).level _ = _
    rw [e.apply_symm_apply]
    exact ge ..

private lemma mem_low (l : (d.mosaic hn).Levels) (o : d.Out)
    (i : (d.lowPoly o).Edge) (hi : i = d.lowLeft o ∨ i = d.lowRight o)
    (k : Fin d.word.length) (e : (d.lowPoly o).edge i = k) (j : Fin n) :
    j ∈ ((d.mosaic hn).idxs l k).val ↔
      (((d.lowPoly o).step i).down = true ↔ (lowLevel l o).level j = i) := by
  subst k
  exact (d.mosaic hn).mem_idxs_edge l (d.blocksEquiv hn (.inl o)) i
    ((d.low_factor_iff o i).mpr hi) j

private lemma mem_high (l : (d.mosaic hn).Levels) (b : d.Block) (i j : Fin n) :
    j ∈ ((d.mosaic hn).idxs l (d.place (high d b i))).val ↔
      (highLevel l b).level j = d.highEdge b i := by
  unfold high
  rw [← d.edge_high]
  have h : (d.highPoly b).Active (d.highEdge b i) := by
    rw [Polygon.Active, d.step_high]; rfl
  trans (((d.highPoly b).step (d.highEdge b i)).down = true ↔
    (highLevel l b).level j = d.highEdge b i)
  · exact (d.mosaic hn).mem_idxs_edge l (d.blocksEquiv hn (.inr b)) _ h j
  · rw [d.step_high]
    simp

lemma MatchesLevel.idxs {c : Choices d} {l : (d.mosaic hn).Levels} (h : MatchesLevel c l) :
    (d.mosaic hn).idxs l = home d (colors d c) := by
  funext k
  apply Subtype.ext
  ext j
  induction k using d.place_cases with
  | left o =>
    rw [home_place, Finset.mem_singleton, colors_out,
      mem_low _ _ _ (.inl rfl) _ (d.edge_lowLeft o), d.step_lowLeft,
      Letter.toStep_down, h.low]
    cases (d.outLetter o).down <;> simp [(d.lowLeft_lt o).ne']
  | right o =>
    rw [home_place, Finset.mem_singleton, colors_back,
      mem_low _ _ _ (.inr rfl) _ (d.edge_lowRight o), d.step_lowRight,
      Letter.toStep_down, Letter.rev_down, h.low]
    cases (d.outLetter o).down <;> simp [(d.lowLeft_lt o).ne]
  | high b i =>
    obtain ⟨j, rfl⟩ := (c.2 b).surjective j
    rw [home_place, Finset.mem_singleton, colors_high, mem_high, h.high]
    simp

theorem levels_choices (d : Lists n E) (hn : 2 ≤ n) :
    ∃ e : Choices d ≃ (d.mosaic hn).Levels, ∀ c, MatchesLevel c (e c) := by
  obtain ⟨f, fs, fe⟩ := matched d hn
  have fi : Function.Injective f :=
    fun x y h => colors_injective d ((home d).injective (by
      rw [← (fe x).idxs, h, (fe y).idxs]))
  exact ⟨Equiv.ofBijective f ⟨fi, fs⟩, fe⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
