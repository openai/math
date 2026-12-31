module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Room
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Needle.Fits.Thread

/-!
# From a row defect to a horizontal balance

Horizontal comparison core, TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function


open Scale

variable {I : ℕ → Type}
  {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Fabric Scale Filter
variable {S : Finset (Place ℚ)} {aux : Place ℚ → Place ℚ} {x y : ℕ}
  {R : Type} [Ring R] {F : Fabric R (HD I K)} {b : Dust F} {E : Set (HD I K)}
  {J : Type} [Fintype J] {r : HD I K}

/-- Given room and cold storage, merely knowing patching at very deep
widths, conclude the horizontal balance in degree-one cohomology even
at the fixed testing widths on either side. This works with the
*y* side paying for any allowed relay. -/
theorem Defect.balance
    {ok : b.Good E}
    {M : J → Op b.X b.X E r}
    {nx : Needle b.X S aux x} {ny : J → Needle b.X S aux y}
    (defect : Defect ok M nx ny)
    (fx : nx.Fits) (fy : ∀ j, (ny j).Fits)
    {s : HD I K} (s0 : s ≤ 0) (r0 : 0 ≤ r)
    (room : ∀ᶠ H in atTop, ∀ᶠ A in atTop, ∀ᶠ B in atTop,
      Room b E S aux x y A B (bank S x y H) r s)
    (cold : ∀ h, Den h → ((b.fog (h.intReal * topCut)).slot E s).Van 0)
    {i j : HB I} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (xi : -badge S x i ≤ s)
    {fare fee k} {G : Op b.X b.X E fee} (rel : G.Relay fare)
    (fits : -badge S y j + fare ≤ 0)
    (px : -badge S y j + fee ≤ k) (py : k+r ≤ s) :
    (b.X.up E xi).H 1 ((b.X.res (Set.empty_subset E) _).H 1 (nx.tail i)) =
      ∑ l, ((M l).map py).H 1 ((G.map px).H 1
        ((b.X.res (Set.empty_subset E) _).H 1 ((ny l).tail j))) := by
  unfold Defect at defect
  obtain ⟨H, ⟨hR,hP⟩, h0⟩ := ((room.and defect).and (eventually_ge_atTop 0)).exists
  obtain ⟨A, ⟨aR,aP⟩, ha⟩ := ((hR.and hP).and (eventually_ge_atTop i)).exists
  obtain ⟨B, ⟨budget,pat⟩, hb⟩ := ((aR.and aP).and (eventually_ge_atTop j)).exists
  have nn : 0 ≤ (bank S x y H : HD I K) :=
    add_nonneg (badge_nonneg h0) (badge_nonneg h0)
  obtain ⟨z,lx,zx⟩ := fx.thread E hi ha
  choose w ly wy using fun l => (fy l).thread E hj hb
  have k0 := (le_add_of_nonneg_right r0).trans (py.trans s0)
  have t0 := add_nonneg nn r0
  let h := Lien.sum (fun l => ((ly l).relay rel px k0 fits).move
    (M l) py (add_le_add_left nn r) (s0.trans t0)) Finset.univ
  exact sub_eq_zero.mp
    (budget.kill pat (hi.trans ha) (hj.trans hb) nn r0 cold zx wy
      (((lx.shorten xi s0).widen t0).sub h))

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
