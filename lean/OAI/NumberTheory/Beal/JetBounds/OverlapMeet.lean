module

public import OAI.NumberTheory.Beal.JetBounds.Mark
public import OAI.NumberTheory.Beal.JetBounds.Savings
public import OAI.NumberTheory.Beal.JetBounds.JetLaws

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

/-! ## Coordinates and taps -/

abbrev Coord (s : Input K) (b : Budget v.resPrime) :=
  overlapCoords s → b.alphabet K

def entry (r : s.Rows) : Coord s b →+ b.alphabet K :=
  Pi.evalAddMonoidHom _ (.inl r)

def rows : Coord s b →+ (s.Rows → b.alphabet K) :=
  AddMonoidHom.pi entry

theorem rows_surj : Function.Surjective (rows (s := s) (b := b)) :=
  fun x => ⟨Sum.elim x 0, rfl⟩

def cipher (r : s.Rows) : Coord s b →+ b.alphabet K where
  toFun x := x (.inl r) - ∑ i, modO _ (s.L r i) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

def flag (f : Fin 2 → ℤ) : Coord s b →+ b.alphabet K where
  toFun x := ∑ i, (f i : b.alphabet K) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

abbrev alpha (s : Input K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).α

abbrev beta (s : Input K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag (s.flag v).β

theorem slot_eq (τ : Gal(K/ℚ)) (x : Coord s b) :
    entry (s.slot τ) x = cipher (s.slot τ) x +
      (modO _ (hot s v τ) * alpha s b x + modO _ (cold s v τ) * beta s b x) := by
  have he (i) : s.L (s.slot τ) i =
      hot s v τ * (s.flag v).α i + cold s v τ * (s.flag v).β i :=
    Flag.coords ..
  change x _ = x _ - (∑ i, modO _ (s.L (s.slot τ) i) * x (.inr i)) +
    (_ * (∑ i, ((s.flag v).α i : b.alphabet K) * x (.inr i)) +
     _ * (∑ i, ((s.flag v).β i : b.alphabet K) * x (.inr i)))
  simp only [he, map_add, map_mul, map_intCast, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, sub_add_cancel]

def listen (t : ℝ) (f : Coord s b →+ b.alphabet K) : BProbe L I (fun _ => Coord s b) :=
  (tap t).pull (fun _ => f)

def taps (A U : ℝ) : BProbe L I (fun _ => Coord s b) :=
  Finset.univ.sup (fun r => listen U (cipher r)) ⊔
  (listen (A + (s.flag v).w/2) (alpha s b) ⊔ listen (A - (s.flag v).w/2) (beta s b))

/-! ## Markers -/

variable (T : Frame L P b)

def lit (f : Coord s b →+ b.alphabet K) (i) : Coord s b →+ T.X i :=
  (T.lit i).comp f

theorem covers {Q : BProbe L I (fun _ => Coord s b)} (f) {t : ℝ}
    (ht : 0 ≤ t) (h : listen t f ≤ Q) :
    T.Covers (lit T f) Q t := by
  intro R hr
  unfold lit
  rw [← pull_pull]
  exact (pull_mono _ ((le_tap ht).mpr (hr.pull ht _))).trans h

def want (I : Sector) (U : ℝ) (D : Band) (m : ℕ) (τ : Gal(K/ℚ)) :
    BProbe L I (fun _ => Coord s b) :=
  (T.jet I (branch v m τ) 2 (Strip.rect b D U)).pull (lit T (entry (s.slot τ)))

def marker (F : Fold v.resPrime s.band) (I : Sector) (U : ℝ) :=
  F.parts.sup fun D => (F.shifts D).sup fun m => Finset.univ.sup (want (s := s) T I U D m)

theorem marker_ceil (hu : 0 ≤ U) : (marker T F I U).Ceil U :=
  ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ =>
    (T.ceil_jet I _ 2 ((Strip.le_rect hu).mp le_rfl).2).pull hu _

theorem cap_marker :
    (marker T F I U).cap = (T.mark F I 2 (fun D => Strip.rect b D U)).cap := by
  rw [← cap_pull (fun _ => rows) (T.mark F I 2 _) (Eventually.of_forall fun _ => rows_surj)]
  simp only [Frame.mark, pull_finset_sup, pull_pull]
  rfl

/-- The overlap meet over the high-precision alphabet, at floor zero. -/
def meet (F : Fold v.resPrime s.band) (I : Sector) (A U : ℝ) :=
  marker T F I U ⊓ taps A U

/-! ## Defect -/

theorem supply_slot (hu : 0 ≤ U) (D : Band) (m : ℕ) :
    Finset.univ.sup (want T I U D m) ≤ taps A U ⊔
      T.requests (lit T (alpha s b)) (lit T (beta s b)) I s D m U := by
  apply Finset.sup_le
  intro τ _
  let j := s.slot τ
  let f := lit T (cipher j)
  let g := T.C.row (lit T (alpha s b)) (lit T (beta s b))
    (P.of (hot s v τ)) (P.of (cold s v τ))
  have he : ∀ᶠ i in u, ∀ x, lit T (entry j) i x = (f+g) i x := by
    filter_upwards [T.compatible (hot s v τ), T.compatible (cold s v τ)] with i h1 h2 x
    have lp (a) : lit T a i x = T.literal i (a x) := rfl
    simp only [f, g, lp, j, Pi.add_apply, AddMonoidHom.add_apply, Coeff.row_apply,
      slot_eq, map_add, map_mul, h1, h2]
  refine (pull_congr _ he).trans_le ((pull_add_le ..).trans (sup_le_sup ?_ ?_))
  · apply covers T _ hu
    · exact le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
    · exact T.ceil_jet _ _ _ ((Strip.le_rect hu).mp le_rfl).2
  · unfold Frame.requests
    exact Finset.le_sup_of_le (Finset.mem_univ τ) le_rfl

private theorem defect_sum {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {α : Type} (d : Finset α) (f : α → BProbe L I X) (Q : BProbe L I X) :
    (d.sup f).defect Q ≤ ∑ i ∈ d, (f i).defect Q :=
  (defect_mono le_rfl (Finset.sup_le (f := fun _ => Q) (fun _ _ => le_rfl))).trans
    (defect_finset_sup d f (fun _ => Q))

theorem defect_marker (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U)
    (h : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, Priced s v P b A U D m) :
    (marker T F I U).defect (taps A U) ≤ remainder s v A U s.band := by
  rw [← sum_remainder s v F]
  refine (defect_sum ..).trans (Finset.sum_le_sum fun D hd =>
    (defect_sum ..).trans (Finset.sum_le_sum fun m hm => ?_))
  refine (defect_mono (supply_slot T (A := A) hu D m) le_rfl).trans ?_
  rw [sup_comm, defect, sup_right_idem, ← defect]
  apply h D hd m hm T
  · apply covers
    · linarith only [hA, (s.flag v).w_nonneg]
    · exact le_sup_of_le_right le_sup_left
  · exact covers T _ (sub_nonneg.mpr hA) (le_sup_of_le_right le_sup_right)

/-- Target overlap. -/
def gain (s : Input K) (v : FinPlace K) (A loss : ℝ) : ℝ :=
  Module.finrank ℚ K * (2 * s.band.len * A + (s.flag v).psi s.band +
    2 * s.band.width * s.δ v) -
    2 * s.band.width * Real.log (v.abv (discr K)) - 4 * loss

theorem eventually_gain [IsGalois ℚ K] (P : Prism v.resPrime K)
    (F : Fold v.resPrime s.band) (hA : (s.flag v).w/2 ≤ A) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b) (I : Sector),
        gain s v A (F.loss P) ≤ (meet T F I A U).cap := by
  have h : ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D,
      Priced s v P b A U D m := by
    apply double_finset
    intro D _
    apply double_finset
    exact fun m _ => eventually_priced s v P hA D m
  filter_upwards [h, F.eventually_active P 2 1 one_pos] with U hp ha
  filter_upwards [hp, ha] with b price active
  simp only [Band.scale_one] at active
  intro ι u L T I
  have hd := defect_marker T (I := I) hA active.pos price
  rw [defect_inf, cap_marker, T.cap_mark active I (by decide) le_rfl, remainder,
    Nat.cast_ofNat] at hd
  rw [gain, meet]
  linear_combination hd

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
