module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Cables
public import OAI.NumberTheory.Langlands.BlochKato.TP.MULBraid
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gambit
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.OpenRide
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Ticket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairCuts

/-!
# Cord passage in the presence of rolls
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Function Studio Studio.Fabric Studio.Fabric.Op CX Scale

set_option autoImplicit false

section

variable {J L : Type} [Fintype L]

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

theorem through_relay {F : Fabric R D} (u : Cord F J L)
    {s : Set D} {d e a b : D} {i : ℤ} (mon : F.Monic s a) (f : F.Op F s (b-a)) (h : f.Relay b)
    (de : d+(b-a) ≤ e) (x : L → (F.slot s d).H i) :
    through u ((f.map de).H i ∘ x) = (f.map de).H i ∘ through u x := by
  apply through_natural
  intro j l
  refine DC.square_H ?_ i
  intro z
  have dae : d + b ≤ e + a := by
    rw [← sub_le_iff_le_add, add_sub_assoc]
    exact de
  apply mon.inj_add e
  rw [← every_up, h.post_apply de _ dae, h.post_apply de _ dae, every_up]

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]
variable {I : Batch} {S : Finset (Place ℚ)} {F : Fabric R (HD I K)}
variable {x y : ℕ} {a : HS I K} {d e r : HD I K} {i : ℤ}

/-- Entrywise calmness with respect to the Tate move. -/
def Clear (u : Cord F J L) (S : Finset (Place ℚ)) (t : Roll F MonoT) : Prop :=
  ∀ j l, t.Calm S (u j l)

variable {u : Cord F J L} {t : Roll F MonoT}

theorem through_atom {s : Set (HD I K)} (h : Clear u S t) (ok : Envoy S x y a r)
    (c : F.Covers {seam x y a} s) (de : d+r ≤ e) (v : L → (F.slot s d).H i) :
    let f := ((t.atom x y a r c).map de).H i
    through u (f ∘ v) = f ∘ through u v := by
  apply through_natural
  intro j l
  refine DC.square_H ?_ i
  have nat := congrArg (fun g => Op.map g (show d+(r+0) ≤ e by rwa [add_zero]))
    ((h j l).compAt ok c ((),()) ((),()))
  rw [comp_map _ _ de (add_zero e).le, pay_map, comp_map _ _ (add_zero d).le de] at nat
  intro z
  exact congrArg (fun g => g.f z) nat

omit [Fintype L] in
theorem Clear.ml (h : Clear u S t) (D : Type) [DecidableEq D] : Clear (ml D u) S t := by
  intro j l
  rw [ml_apply]
  split
  · exact h _ _
  · intro _ _ _ _ _ _ _
    simp

omit [Fintype L] in
theorem Clear.mr (h : Clear u S t) (D : Type) [DecidableEq D] : Clear (mr D u) S t := by
  intro j l
  rw [mr_apply]
  split
  · exact h _ _
  · intro _ _ _ _ _ _ _
    simp

variable [Fintype J] {M : Roll F J} {N : Roll F L}

theorem through_move (h : M.Braid N (Envoy S) u) (ok : Envoy S x y a r)
    (de : d+r ≤ e) (v : L → (F.slot {seam x y a} d).H i) :
    through u (mh (N.move x y a r) i de v) =
      mh (M.move x y a r) i de (through u v) := by
  have nat := congrArg (fun g => mh g i de) (h _ _ _ _ ok)
  unfold mcompPay at nat
  rw [mh_mpay, mh_mpay, mh_mcomp _ _ _ (add_zero d).le de, mh_mcomp _ _ _ de (add_zero e).le] at nat
  exact LinearMap.congr_fun nat.symm v

theorem braid_right (h : M.Braid N (Envoy S) u) (D : Type) [Fintype D] [DecidableEq D] :
    (M.right D).Braid (N.right D) (Envoy S) (mr D u) := by
  intro x y a r ok
  simpa only [Roll.right, mcompPay, mcut, mrestrict_mr, mcomp_mr, mpay_mr] using
    congrArg (mr D) (h _ _ _ _ ok)

end

open Stream Arc

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {S : Finset (Place ℚ)} {p : Panel K}
variable {E : Point} {X : Hull E I K} {J L : Type} [Fintype L]
variable {x y : ℕ} {a : HS I K}

theorem envoy_toll (h : Trial p.P a) (ne : x ≠ y) : Envoy S x y a (toll S x) :=
  h.familiar.envoy ne (pow_le_pow_right₀ HB.natScale_ge_one (by decide))

variable {u : Cord X.F J L}

theorem through_spray (α : Head X.F L S) :
    (fun x => through u (spray S α x)) = spray S (fun x => through u (α x)) :=
  funext fun x => through_up u (basin_le S x) (α x)

theorem Steady.openSurf (hu : Steady X u) {act : ℕ → Prop}
    {ζ : Surf X.F L S} (h : OpenSurf S act X.spin ζ) :
    OpenSurf S act X.spin (fun x => through u (ζ x)) := by
  obtain ⟨α,rfl,ha⟩ := h
  exact ⟨_, (through_spray α).symm, fun x hx => hu.dots (ha x hx)⟩

theorem through_incident (w : Wharf X.F L S x ∅) (k) :
    through u (incident w k) = incident (through u w) k :=
  through_res u (Set.empty_subset _) w

theorem through_test {t : Roll X.F MonoT} {k : Set (HD I K)}
    (h : Clear u S t) (ha : Trial p.P a) (ne : x ≠ y) (d e : ℝ) (w : Wharf X.F L S x k) :
    through u (test S t x y k a d e w) = test S t x y k a d e (through u w) := by
  have c := X.F.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert (seam x y a) k))
  refine (through_atom h (envoy_toll ha ne) c (port_tax_le_float S x d e)
    ((X.F.res (Set.subset_insert ..) _).H 1 ∘ w)).trans ?_
  rw [through_res]
  rfl

variable [Fintype J] {M : Roll X.F J} {N : Roll X.F L}

theorem through_wMove (h : M.Braid N (Envoy S) u) (ha : Trial p.P a) (ne : x ≠ y)
    (w : Cell X.F L S x y {seam x y a}) :
    through u (wMove S N x y a w) = wMove S M x y a (through u w) :=
  through_move h (envoy_toll ha ne) (cellar_tax_le S x y) w

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {I : Batch} {S : Finset (Place ℚ)} {p : Panel K}
variable {E : Point} {X : Hull E I K} {J L : Type} [Fintype J] [Fintype L]
variable {x y : ℕ} {a : HS I K}
variable {u : Cord X.F J L} {M : Roll X.F J} {N : Roll X.F L}

theorem through_ride (useX : p.Use X.F) (h : M.Braid N (Envoy S) u)
    {α : Head X.F L S} {e : Seam K} (ht : Trial p.P (HS.const I e))
    (ne : x ≠ y) (ride : RideOne N α x y e) :
    RideOne M (fun z => through u (α z)) x y e := by
  intro f hf j
  have mon : X.F.Monic (edge x y e) (haul S x) :=
    (useX.loom.monic_seam ne ht.nonneg (HP.stamp_nonneg S (pow_nonneg HB.natScale_nonneg 14))
      ht.short ht.short.turn).back (haul_nonneg S x)
  have small :
      (X.F.res (Set.empty_subset (edge x y e)) _).H 1 ∘ spray S α x =
      mh (N.move x y (HS.const I e) (toll S x)) 1 (toll_due S x y)
        ((f.map (relay_due S x y)).H 1 ∘ ((X.F.res (Set.empty_subset _) _).H 1 ∘ α y)) :=
    funext (ride f hf)
  have big := congrArg (through u) small
  rw [through_move h (envoy_toll ht ne), through_relay u mon f hf, through_res, through_res,
    congrFun (through_spray (u := u) α) x] at big
  exact congrFun big j

theorem Steady.openEdge [PaletteAPI K] (hu : Steady X u)
    (useX : p.Use X.F) (h : M.Braid N (Envoy S) u)
    {ζ : Surf X.F L S} (ne : x ≠ y) (q : OpenEdge S N X.spin x y a ζ) :
    OpenEdge S M X.spin x y a (fun z => through u (ζ z)) := by
  obtain ⟨α,e,post,rfl,rfl,s,r⟩ := q
  exact ⟨_, e, post, rfl, (through_spray α).symm, hu.dots s,
    through_ride useX h (post.turn.trial I _) ne.symm r⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
