module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anthem

/-!
# A menu of prices

The scalar-slot and single-step price results used in assembling
the economic rectangle operations. See `Backdrop.Frozen.fares` in
`Fares`. Reset prices are separate (`Reset`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Fare

open _root_.CategoryTheory CategoryTheory Log P3.Stars Backdrop

variable {C : Context} {ι : Type}
variable {X Y : ι → QA C}

/-- Strong tameness price, on AQ. -/
abbrev Price (u : ι → ℝ) (f : ∀ i, X i ⟶ Y i) :=
  (cold C).Good (.basic u) (VP.matrices f)

/-- There is a lift with specified support and pricing. -/
abbrev Lift (u : ι → ℝ) (s : ι → Set ℝ) (f : ∀ i, X i ⟶ Y i) :=
  ∃ g : ∀ i, Y i ⟶ X i, Price u g ∧ (∀ i, g i ≫ f i = 𝟙 _) ∧
    ∀ i, (g i).over (C.inBlockQ (s i))

abbrev Rate (C : Context) (u : ι → ℝ) (x : ι → Raw C.R.A) :=
  C.R.plot.Good (.basic u) (VP.pmatrix x)

abbrev single (x : ℝ) (I : Slab) : Packet :=
  .step (Aster.single x) I

abbrev q (M : Dress C) := (payQ C).obj M.raw

abbrev res (M N : Dress C) : q M ⟶ q N := (payQ C).map (M.res N)


/-- A priced direct map (high sections `M` to primary at zero cap `N`,
compatible with primary at high cap `H`), with priced section. -/
abbrev Direct (u : ι → ℝ) (M N H : ι → Dress C) :=
  ∃ (f : ∀ i, q (M i) ⟶ q (N i)) (g : ∀ i, q (N i) ⟶ q (M i)),
    Price u f ∧ Price u g ∧
    (∀ i, f i ≫ res (N i) (H i) = res (M i) (H i)) ∧
    (∀ i, g i ≫ f i = 𝟙 _)

abbrev High (D : Backdrop C) (Y : Primary) (x c : ℝ) (a : Caps) :=
  ((D.deed Y (Aster.single x) c).wide C).High a

structure Menu (u : ι → ℝ) (D : ι → Backdrop C) : Prop where
  tab {a} : Seat.Frozen C u a → ∀ j, Rate C u (fun i => ((D i).tab (a i) j).raw)
  dial {a b} : Seat.Frozen C u a → Seat.Frozen C u b → (∀ i, a i ≤ b i) →
    ∀ {j k}, k ≤ j → Price u (fun i => (D i).dial (a i) j (D i) (b i) k)
  act {A B} : Plate.Frozen C u A → Plate.Frozen C u B →
    ∀ (h : ∀ i, A i ≤ B i) {j}, (∀ i, (D i).PaidFresh j (A i) (B i)) →
    ∀ P : ι → Pool C, (∀ i, Free (P i) ((D i).foot (B i).face)) →
      Lift u (fun i => (D i).foot (B i).face ∪ (P i).active)
        (fun i => plumb (le_refl (D i)) (.act j (h i)))
  rise {A} {E : ι → Backdrop C} : Plate.Frozen C u A → Frozen u E →
    ∀ (r : ∀ i, D i ≤ E i), (∀ i, (D i).SameOff (E i) (A i).face) →
    ∀ j, Price u (fun i => plumb (r i) (.refl j (.cell (A i)))) ∧
      Lift u (fun i => (E i).foot (A i).face) (fun i => plumb (r i) (.refl j (.cell (A i))))
  flip {A} {x : ι → ℝ} : Plate.Frozen C u A → ∀ (e : ∀ i, (A i).face = {x i}) (j : ℕ),
    Price u (fun i => plumb (le_refl (D i)) (.skim j (gen_single_of (e i)))) ∧
    Price u (fun i => plumb (le_refl (D i)) (.showCell (thick_single_of (n := j) (e i))))
  step {x : ι → ℝ} {I : ι → Slab} : (∀ i, x i ∈ C.model.axes) → (Set.range I).Finite →
    ∀ j, Rate C u (fun i => (D i).groundZ j (single (x i) (I i)))
  lower {x : ι → ℝ} {I : ι → Slab} : (∀ i, x i ∈ C.model.axes) → (Set.range I).Finite →
    ∀ {j k : ℕ} (le : k ≤ j),
      Price u (fun i => plumb (le_refl (D i)) (.lower (single (x i) (I i)) le)) ∧
      Lift u (fun i => (D i).foot {x i})
        (fun i => plumb (le_refl (D i)) (.lower (single (x i) (I i)) le))
  hot {x : ι → ℝ} : (∀ i, x i ∈ C.model.axes) → ∀ Y I,
    Rate C u (fun i => ((D i).hot Y (single (x i) I)).raw)
  hdr {x : ι → ℝ} : (∀ i, x i ∈ C.model.axes) → ∀ (Y) (I) {P : ι → Pool C},
    (∀ i, Free (P i) ((D i).foot {x i})) →
      Knot.Tame (cold C) (.basic u) (fun i => (P i).hdr ((D i).anthem Y (single (x i) I)))
  direct {x : ι → ℝ} : (∀ i, x i ∈ C.model.axes) → ∀ (Y) (I : Slab),
    ∃ a : Caps, 0 ≤ a ∧ (∀ i, High (D i) Y (x i) I.lo a) ∧ (∀ i, High (D i) Y (x i) I.hi a) ∧
      Direct u (fun i => (D i).dressE Y (Aster.single (x i)) I.hi a)
        (fun i => (D i).hot Y (single (x i) I))
        (fun i => (D i).cuff Y (single (x i) I) I.hi a)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Fare
