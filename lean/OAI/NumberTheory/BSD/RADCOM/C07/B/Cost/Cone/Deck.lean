module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Matches
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Deck actions on literal horizontal rectangles

For the spectral switch. A family of shift tuples killed by n
yields a family of commuting endomorphisms of n-th power one,
also in presence of spectator. Preimage moves a rectangle at τ
to the one at the shifted tuple.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones.CostProof

open Sheet

section
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.PureRects]
  {X Y X' Y' : C.Ob} {f : C.Arr} {U V : C.Cut}

theorem comap_left (hf : f :ₒ X ⟶ X') (hu : U ≤ X'.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (X'.cross Y U V) = X.cross Y (f.comap U) V := by
  rcases hf with ⟨rfl,rfl⟩
  exact Arr.comap_mul_id_cross hu hv

theorem comap_right (hf : f :ₒ Y ⟶ Y') (hu : U ≤ X.full) (hv : V ≤ Y'.full) :
    (X.id * f).comap (X.cross Y' U V) = X.cross Y U (f.comap V) := by
  rcases hf with ⟨rfl,rfl⟩
  exact Arr.comap_id_mul_cross hu hv

end

variable (W : Coh) [W.Coords]
  (E : Curve) (C : HMat ℕ) (z : Finset ℕ)

/-- Literal horizontal rectangle. -/
def hzRect (τ : ℕ → E.dyadic) (d : ℕ → ℝ) : W.G.Cut :=
  fjoin ⊥ z fun i => W.hdy E .E C i (τ i) (d i)

variable {C z} in
theorem hzRect_bound [Coh.HJetAPI]
    (hc : C.DP z) (hz : ∀ i ∈ z, color i = .E) (τ d) :
    hzRect W E C z τ d ≤ (W.η.ob (W.horiz E C)).full :=
  fjoin_le bot_le fun _ hi => W.hjet_le E hc hi (hz _ hi) _ _

open CategoryTheory AG.Space
variable (M : W.C.Ob)

private def deck (x : pt KB ⟶ E.world) : (W.horiz E C * M).End :=
  ⟨W.deck E C x * M.id, by wt⟩

variable {C z} [Coh.MarkerAPI] {x y : pt KB ⟶ E.world}

private lemma deck_zero (hc : C.DP z) : deck W E C M 0 = 1 := by
  apply Ob.Hom.ext
  change W.deck _ _ _ * _ = (W.horiz E C * M).id
  rw [W.deck_zero E hc.toPD, Ob.id_mul]

private lemma deck_add (hc : C.DP z) (hx : IsOfFinAddOrder x) (hy : IsOfFinAddOrder y) :
    deck W E C M (x+y) = deck W E C M x * deck W E C M y := by
  apply Ob.Hom.ext
  change W.deck _ _ _ * _ = _
  rw [W.deck_add E hc.toPD hx hy, Arr.comp_mul_id (by wt)]
  rfl

private lemma deck_nsmul (hc : C.DP z) (hx : IsOfFinAddOrder x) (n : ℕ) :
    deck W E C M (n • x) = deck W E C M x ^ n := by
  induction n with
  | zero => rw [zero_smul, deck_zero W E M hc, pow_zero]
  | succ n ih => rw [succ_nsmul, deck_add W E M hc hx.nsmul hx, ih, pow_succ]

variable [Coh.HJetAPI]

private lemma comap_hzRect (hc : C.DP z) (hz : ∀ i ∈ z, color i = .E)
    (hx : IsOfFinAddOrder x)
    (g : ℕ → E.dyadic)
    (hit : ∀ i ∈ z, x ≫ E.row kbI .E color (QMat.unitRow i) = E.points KB (g i))
    (τ : ℕ → E.dyadic) (d : ℕ → ℝ) :
    (W.η.arr (W.deck E C x)).comap (hzRect W E C z τ d) = hzRect W E C z (g+τ) d := by
  have map : (W.η.arr (W.deck E C x)).map (hzRect W E C z (g+τ) d) = hzRect W E C z τ d := by
    rw [hzRect, hzRect, fjoin_bot, fjoin_bot, Arr.map_finset_sup]
    refine Finset.sup_congr rfl fun i hi => ?_
    have t : IsOfFinAddOrder (((g+τ) i : E.dyadic) : E.Point KB) :=
      E.dyadic_le_tors ((g+τ) i).property
    refine (W.deck_hjet E hc hi (hz i hi) hx t (hit i hi) _).trans ?_
    change W.hjet E .E _ _ ((g i : E.Point KB) + (τ i : E.Point KB) - (g i : E.Point KB)) _ = _
    rw [add_sub_cancel_left]
  rw [← map]
  apply (W.η.iso_arrT (W.deck_iso E hc.toPD hx)).mono.comap_map
  simpa using hzRect_bound W E hc hz (g+τ) d

theorem deck_shifts (hc : C.DP z) (hz : ∀ i ∈ z, color i = .E)
    {n : ℕ} (hn : 0 < n)
    {α : Type*} (g : α → ℕ → E.dyadic)
    (hg : ∀ a i, i ∈ z → (g a i : E.Point KB) ∈ E.grid n) :
    ∃ d : α → (W.horiz E C * M).End,
      (∀ a b, Commute (d a) (d b)) ∧ (∀ a, d a ^ n = 1) ∧
      let cross := (W.η.ob (W.horiz E C)).cross (W.η.ob M)
      ∀ a τ v, ∀ U ≤ (W.η.ob M).full,
        (W.η.arr (d a).arr).comap (cross (hzRect W E C z τ v) U) =
          cross (hzRect W E C z (g a + τ) v) U := by
  choose x order hit using fun a =>
    E.exists_tuple_nsmul (a := .E) (n := n) (fun i => (g a i : E.Point KB)) hz (hg a)
  have hx a : IsOfFinAddOrder (x a) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,order a⟩
  refine ⟨fun a => deck W E C M (x a), ?_, ?_, ?_⟩
  · intro a b
    unfold Commute SemiconjBy
    rw [← deck_add W E M hc (hx a) (hx b), add_comm, deck_add W E M hc (hx b) (hx a)]
  · intro a
    rw [← deck_nsmul W E M hc (hx a), order, deck_zero W E M hc]
  · dsimp only
    intro a τ v U hU
    have hf : W.η.arr (W.deck E C (x a)) :ₒ
        W.η.ob (W.horiz E C) ⟶ W.η.ob (W.horiz E C) := by wt
    change (W.η.arr (W.deck E C (x a) * M.id)).comap _ = _
    rw [W.η.arr_mulT, W.η.arr_idT, comap_left hf (hzRect_bound W E hc hz τ v) hU,
      comap_hzRect W E hc hz (hx a) (g a) (hit a)]

end OAI.NumberTheory.BSD.RADCOM.Cones.CostProof
