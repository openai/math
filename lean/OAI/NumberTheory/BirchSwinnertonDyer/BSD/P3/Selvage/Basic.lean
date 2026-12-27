module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.Stack

/-!
# Wallet and Ledger

Interfaces for the grid-cost argument. `Fund.cone_bound` bounds the
total length of the comparison cone in terms of the changes in widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal

namespace BSD.P3.Selvage
open P2 SharedCat
open scoped Cut

variable {I P : Type*}

local notation "T" => Twist I P Seam

section
variable [Fintype I] [LinearOrder I]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
  [Controls P] [HasOrdinary P] [RefinesPole P]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]

/-- A change touching active axes only: unary on active, seams incident to active. -/
structure Touch (s : Finset I) (d : T) : Prop where
  pole (i : I) (hi : i ∉ s) : d.pole i = 0
  seam (i j : I) (hi : i ∉ s) (hj : j ∉ s) : d.seam i j = 0

/-- Widths and allowances controlled on the active axes. Also records the vector w for
convenience when summing over configurations (entries off s ignored). -/
structure Budget (s : Finset I) (D : T) (w : I → ℝ) (B : ℝ) : Prop where
  width (i : I) (hi : i ∈ s) : D.width i = w i
  bound (i : I) (hi : i ∈ s) : |w i| ≤ B
  fits : D.seam.Fits s (fun _ => B)

/-- Unary cuts. -/
abbrev gates (p : I → Cut P) (vs : List I) : List (Cut T) :=
  vs.map (fun i => unaryCut i (p i))

abbrev box (X : Sh I T A) (D : T) (p : I → Cut P) (vs : List I) :=
  (Γ (QSlot X (gates p vs))).obj D

abbrev full (s : Finset I) (X : Sh I T A) (D : T) (p : I → Cut P) :=
  box X D p s.toList

/-- A sequence of disjoint tuples of places, so we can test the full-grid isomorphism
hypothesis for fresh gates. -/
def freshPlace (I : Type*) [Fintype I] : ℕ × I ↪ Place ℚ :=
  letI : Infinite (Place ℚ) :=
    Infinite.of_injective (fun q : Nat.Primes => Place.finite (ratPlace q))
      (fun _ _ h => Place.finite.inj h)
  Function.Embedding.trans ⟨_, (Countable.exists_injective_nat (ℕ × I)).choose_spec⟩
    (Infinite.natEmbedding _)


variable (P) in
def fleet (n : ℕ) (m : I → Cut ℝ) (i : I) : Cut P :=
  RefinesPole.pinCut P (freshPlace I (n,i)) (m i)

/-- The full-grid isomorphism test at D,D', sufficient for the section comparison there. -/
def Clear (s : Finset I) {X Y : Sh I T A} {d D D' : T}
    (f : Sat X Y d) (h : D + d ≤ D') : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : I → Cut ℝ, IsIso ((sections I A).map
    ((f.qslot (gates (fleet P n m) s.toList)).app D D' h))

/-- Numerical and qualitative rules after pinning all axes outside s in a
measured frame. Inherited by retracts (e.g., event pieces). -/
structure Wallet (s : Finset I) (X : Sh I T A) : Prop where
  finite (D) : elen ((Γ X).obj D) ≠ ∞
  chinese : Chinese (RΓ X)
  regular (p : I → Cut P) {vs : List I} (hv : vs.Nodup) (hs : vs.toFinset ⊆ s) :
    QSlot.Regular X (gates p vs)
  lower (p : I → Cut P) {vs : List I} (hv : vs.Nodup) (hs : vs.toFinset ⊆ s)
      {U : Finset I} (hU : U ⊆ s \ vs.toFinset)
      {D : T} (h : (-D).BigOn U 0) :
    ((KSlot (RΓ X) (gates p vs)).obj D).IsGE U.card
  high (p : I → Cut P) {vs : List I} (hv : vs.Nodup) (hs : vs.toFinset ⊆ s)
      {U : Finset I} (hU : U ⊆ s \ vs.toFinset)
      {D : T} (h : D.BigOn U 0) :
    ((KSlot (RΓ X) (gates p vs)).obj D).IsLE (↑(s \ vs.toFinset).card - ↑U.card)
  stable {D D' : T} (f : D ⟶ D') (hf : Touch s (D' - D)) :
    ∀ᶠ n : ℕ in atTop, ∀ m : I → Cut ℝ,
      IsIso ((Γ (QSlot X (gates (fleet P n m) s.toList))).map f)

/-- Wallet with known full-grid length, as for a whole frame (possibly pinned). -/
structure Fund (s : Finset I) (X : Sh I T A) (c : ℝ) : Prop extends Wallet s X where
  nonneg : 0 ≤ c
  price (D : T) (p : I → Cut P) :
    elen (full s X D p) = ENNReal.ofReal (c * ∏ i ∈ s, mass (p i).val)

/-- Wallets with known aggregate full-grid length (e.g., a partition). -/
structure Ledger (s : Finset I) {J : Type*} [Fintype J] (X : J → Sh I T A)
    (D : J → T) (c : ℝ) : Prop where
  wallet (j) : Wallet s (X j)
  nonneg : 0 ≤ c
  price : ∀ᶠ n : ℕ in atTop, ∀ m : I → Cut ℝ,
    ∑ j, elen (full s (X j) (D j) (fleet P n m)) =
      ENNReal.ofReal (c * ∏ i ∈ s, (m i).val)


end

-- We keep uniform parameter constraints corresponding to our frame setting.

section
variable [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]

theorem Wallet.upper
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A}
    (w : Wallet s X)
    (p : I → Cut P) {vs : List I} (hv : vs.Nodup) (hs : vs.toFinset ⊆ s)
    {D : T} (h : D.BigOn (s \ vs.toFinset : Finset I) 0) :
    ((KSlot (RΓ X) (gates p vs)).obj D).IsLE 0 := by
  simpa using w.high p hv hs (Finset.Subset.refl _) h

theorem Wallet.lower_nil
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A}
    {D : T}
    (w : Wallet s X)
    {U : Finset I} (hU : U ⊆ s) (h : (-D).BigOn U 0) :
    ((RΓ X).obj D).IsGE U.card :=
  (w.regular 0 (vs := []) (by simp) (by simp)).isGE
    (w.lower 0 (by simp) (by simp) (by simpa) h)

theorem Wallet.upper_nil
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A}
    {D : T}
    (w : Wallet s X)
    {U : Finset I} (hU : U ⊆ s) (h : D.BigOn U 0) :
    ((RΓ X).obj D).IsLE (↑s.card - ↑U.card) := by
  have k := (w.regular 0 (vs := []) (by simp) (by simp)).isLE
    (w.high 0 (by simp) (by simp) (by simpa) h)
  rw [List.toFinset_nil, Finset.sdiff_empty] at k
  exact k

end

theorem Touch.zero
    [Fintype I] [LinearOrder I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {s : Finset I} : Touch s (0:T) := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Touch.add
    [Fintype I] [LinearOrder I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {s : Finset I} {D D' : T}
    (h : Touch s D) (h' : Touch s D') : Touch s (D + D') where
  pole i hi := by simp [h.pole i hi, h'.pole i hi]
  seam i j hi hj := by simp [h.seam i j hi hj, h'.seam i j hi hj]

theorem Touch.unary
    [Fintype I] [LinearOrder I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {s : Finset I}
    {i} (hi : i ∈ s) (p) : Touch s (Twist.unary i p : T) where
  pole j hj := by simp [show j ≠ i from fun h => hj (h ▸ hi)]
  seam _ _ _ _ := by simp

theorem Touch.pair
    [Fintype I] [LinearOrder I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    {s : Finset I}
    {i j} (hi : i ∈ s ∨ j ∈ s) (q) :
    Touch s (Twist.pair i j q : T) where
  pole _ _ := by simp
  seam k l hk hl := by
    exact SeamTuple.pair_outside _ (by rintro ⟨rfl,rfl⟩; tauto) (by rintro ⟨rfl,rfl⟩; tauto)

@[simp]
theorem mass_fleet
    [Fintype I] [LinearOrder I] [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Apart P] [Mass P ℝ] [Controls P] [HasOrdinary P] [RefinesPole P]
    (n : ℕ) (m : I → Cut ℝ) (i) :
    mass (fleet P n m i).val = (m i).val :=
  RefinesPole.mass_pinCut ..

variable [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]

theorem Wallet.clear_inc
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A}
    {D D' : T}
    (h : Wallet s X) (ht : Touch s (D'-D))
    (hD : D + 0 ≤ D') : Clear s (Sat.id X) hD := by
  unfold Clear
  simp_rw [Sat.id_qslot]
  exact h.stable (homOfLE (by simpa using hD)) ht

/-- Isomorphism test for division arrows: clear after relaxation to a larger twist. -/
theorem Wallet.clear_div
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A}
    {D D' d : T}
    (w : Wallet s X)
    (f : Sat X X d) (h : D + d ≤ D') {U : T} (h₁ : D ≤ U) (h₂ : D' ≤ U)
    (t₁ : Touch s (U-D)) (t₂ : Touch s (U-D'))
    (e : f.app D U (h.trans h₂) = X.map (homOfLE h₁)) :
    Clear s f h := by
  filter_upwards [w.stable (homOfLE h₁) t₁, w.stable (homOfLE h₂) t₂] with n h₃ h₄ m
  let ps := gates (fleet P n m) s.toList
  have : IsIso ((sections I A).map ((QSlot X ps).map (homOfLE h₂))) := h₄ m
  have k : (f.qslot ps).app D D' h ≫ (QSlot X ps).map (homOfLE h₂) =
      (QSlot X ps).map (homOfLE h₁) := by
    rw [Sat.post, ← cancel_epi ((QSlot.π X ps).app D), Sat.π_qslot, e, NatTrans.naturality]
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _
    ((sections I A).map ((QSlot X ps).map (homOfLE h₂))) _ ?_
  rw [← Functor.map_comp, k]
  exact h₃ m

theorem Fund.ledger
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I T A} {c} (h : Fund s X c) (D : T) :
    Ledger s (fun _ : Unit => X) (fun _ => D) c where
  wallet _ := h.toWallet
  nonneg := h.nonneg
  price := Eventually.of_forall fun n m => by simp [h.price]

theorem Ledger.lift
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I}
    {J : Type*} [Fintype J]
    {Y Z : J → Sh I T A} {a b δ : J → T} {c : ℝ}
    (h : Ledger s Y b c) (w : ∀ j, Wallet s (Z j))
    (f : ∀ j, Sat (Z j) (Y j) (δ j)) (hle : ∀ j, a j + δ j ≤ b j)
    (hf : ∀ j, Clear s (f j) (hle j)) :
    Ledger s Z a c where
  wallet := w
  nonneg := h.nonneg
  price := by
    unfold Clear at hf
    filter_upwards [h.price, eventually_all.mpr hf] with n hp hf' m
    rw [← hp m]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact @elen_of_isIso _ _ _ _ _ _ _ (hf' j m)

theorem Ledger.down
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I}
    {J : Type*} [Fintype J]
    {Y : J → Sh I T A} {a b : J → T} {c : ℝ}
    (h : Ledger s Y b c)
    (hle : ∀ j, a j ≤ b j) (ht : ∀ j, Touch s (b j - a j)) :
    Ledger s Y a c :=
  h.lift h.wallet (δ := 0) (fun j => Sat.id _) (by simpa using hle)
    (fun j => (h.wallet j).clear_inc (ht j) _)

section Retracts

variable {U C : Type*} [Category* C]

theorem mono_retract [Category* U] {X Y : U ⥤ C}
    (r : Retract X Y) {a b} (f : a ⟶ b) (h : Mono (Y.map f)) : Mono (X.map f) := by
  refine @mono_of_mono _ _ _ _ _ (X.map f) (r.i.app b) ?_
  rw [r.i.naturality]
  infer_instance

theorem iso_retract [Category* U] [Balanced C] {X Y : U ⥤ C}
    (r : Retract X Y) {a b} (f : a ⟶ b) (h : IsIso (Y.map f)) : IsIso (X.map f) := by
  have := mono_retract r f (by infer_instance)
  have : Epi (X.map f) := by
    refine @epi_of_epi _ _ _ _ _ (r.r.app a) (X.map f) ?_
    rw [← r.r.naturality]
    infer_instance
  exact isIso_of_mono_of_epi _

theorem zero_retract [Category* U] [HasZeroMorphisms C] {X Y : U ⥤ C}
    (r : Retract X Y) {a b} (f : a ⟶ b) (h : Y.map f = 0) : X.map f = 0 := by
  rw [← cancel_mono (r.i.app b), r.i.naturality, h, comp_zero, zero_comp]

variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

theorem reg_retract [Abelian C] {F G : U ⥤ C} (r : Retract F G)
    {p} (h : QSlot.Reg G p) : QSlot.Reg F p :=
  fun x => mono_retract r _ (h x)

variable [Abelian C]

theorem regular_retract {F G : U ⥤ C} (r : Retract F G)
    {ps} (h : QSlot.Regular G ps) : QSlot.Regular F ps :=
  fun p qs k => reg_retract (r.map (QSlot.functor qs)) (h p qs k)

theorem slot_retract {F G : Sh I U C} (r : Retract F G) (ps n) {a b : U} (f : a ⟶ b)
    (h : (cohom (KSlot (RΓ G) ps) n).map f = 0) :
    (cohom (KSlot (RΓ F) ps) n).map f = 0 :=
  zero_retract (r.map <| globalComplex U I ⋙ slot ps ⋙
    (Functor.whiskeringRight _ _ _).obj
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)) f h

theorem sends_retract {F G : Sh I U C} (r : Retract F G) : Sends (RΓ G) (RΓ F) :=
  .of_zero (fun ps n _ _ => slot_retract r ps n)

end Retracts

theorem Wallet.retract
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {s : Finset I} {X : Sh I (Twist I P Seam) A}
    (h : Wallet s X) {U : Sh I T A} (r : Retract U X) :
    Wallet s U where
  finite d :=
    let t := r.map (sectionsFunctor I T A ⋙ (evaluation _ _).obj d)
    ne_top_of_le_ne_top (h.finite d) (elen_le_of_mono t.i)
  chinese := (sends_retract r).toSendsBounds.chinese h.chinese
  regular p _ hv hs := regular_retract r (h.regular p hv hs)
  lower p _ hv hs _ hu _ hd := (sends_retract r).ge (h.lower p hv hs hu hd)
  high p _ hv hs _ hu _ hd := (sends_retract r).le (h.high p hv hs hu hd)
  stable f hf := by
    filter_upwards [h.stable f hf] with n hn m
    exact iso_retract (r.map (QSlot.functor (gates (fleet P n m) s.toList) ⋙
      sectionsFunctor I T A)) f (hn m)

variable [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {s : Finset I} {X : Sh I (Twist I P Seam) A} {D D' d : Twist I P Seam}
variable {J : Type*} [Fintype J] {Y Z : J → Sh I (Twist I P Seam) A}
  {a b δ : J → Twist I P Seam} {c : ℝ}

theorem parts_elen {X : A} {Y : J → A} (p : Parts Y X) :
    elen X = ∑ j, elen (Y j) :=
  p.len_eq_sum (LengthInf.std A)

theorem qslot_additive {U C : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* C] [Abelian C] (ps : List (Cut U)) :
    (QSlot.functor (C := C) ps).Additive where
  map_add {F G} f g := by
    show QSlot.map ps (f+g) = QSlot.map ps f + QSlot.map ps g
    rw [← cancel_epi (QSlot.π F ps), Preadditive.comp_add, QSlot.π_map, QSlot.π_map,
      QSlot.π_map, Preadditive.add_comp]

theorem Fund.parts (h : Fund s X c) (p : Parts Y X) (D : T) :
    Ledger s Y (fun _ => D) c where
  wallet j := h.toWallet.retract ⟨p.ι j, p.π j, p.ι_π j⟩
  nonneg := h.nonneg
  price := Eventually.of_forall fun n m => by
    let ps := gates (fleet P n m) s.toList
    have t : Parts (fun j => full s (Y j) D (fleet P n m)) (full s X D (fleet P n m)) := by
      letI := qslot_additive (C := Chart I ⥤ A) ps
      exact p.map (QSlot.functor ps ⋙ sectionsFunctor I T A ⋙ (evaluation _ _).obj D)
    rw [← parts_elen t, h.price]
    simp

end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
