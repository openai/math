module

public import OAI.NumberTheory.BSD.C14.Second.Arena
public import OAI.NumberTheory.BSD.C14.Second.Sectors
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
import OAI.NumberTheory.BSD.C14.Box.Point
import OAI.NumberTheory.BSD.C04.Packet.Frob

/-!
# Crossing the high grid at q

We fix **all** dyadic sites once (including those needed after
relabeling). At q, discharge `Crossed` via the packet crossing law
and sector selectors: take as horizontal leaves the sector parts
of the usual horizontal leaves.
-/

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Second

variable {A : AC} [A.Tensor]

section
variable {P : A.Point} {L : Line A}

@[expose] public def piece (L : Line A) (a : P.Beam) (b : ℝ) (g : Dyad) : Space P L.obj :=
  (a L.obj).dmap (L.leaf P b g)

/-- The sector-selected rectangle is supported on that sector
(also when inserted in a product). -/
public theorem piece_supported {a : P.Beam} (h : P.Shutter a)
    (b : ℝ) (g : Dyad) (F X : A.Bundle) (U : Space P F) :
    P.dbox F (X ⊗ᵦ L.obj) U (P.dbox X L.obj ⊤ (piece L a b g)) ≤
      (a (F ⊗ᵦ X ⊗ᵦ L.obj)).drange := by
  refine le_trans (P.dbox_mono _ _ le_top le_rfl) ?_
  rw [piece, ← P.dmap_id_tensHom_dbox_top, ← h.right, ← P.dmap_id_tensHom_dbox_top,
    ← h.right]
  exact Hom.dmap_le_drange ..

lemma sweep {ι : Type} [Fintype ι] {a : ι → P.Beam}
    (h : ∀ i, P.Shutter (a i))
    (hs : ∀ B, ∑ i, a i B = (P.obj B).id)
    {Y Y' : A.Bundle} (c : P.obj Y ⟶ₒ P.obj Y')
    {G : Finset Dyad} (y : Dyad → Space P Y) (z : Dyad → Space P Y')
    {s : G × ι → Dyad}
    (cross : ∀ (g : G) i, ((a i Y').comp c).dmap (z g) ≤ y (s (g, i)))
    (b : ℝ) (g : G) :
    P.dbox Y L.obj (c.dmap (z g)) (L.leaf P b g) ≤
      ⨆ j, P.dbox Y L.obj (y (s j)) (piece L (a j.2) b j.1) := by
  refine AC.Point.parts_le (hs _) fun i => le_iSup_of_le (g, i) ?_
  rw [(h i).both]
  refine (P.dmap_tensHom_dbox_le ..).trans (P.dbox_mono _ _ ?_ le_rfl)
  rw [← Hom.comp_dmap, (h i).natural]
  exact cross g i

end

section

variable [SlotAPI] [A.TorsionComplete] [AC.BarePlace.EvalGap]
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {rel : Relabel V} {q : pr}
  {t : ℝ} (ht : 0 < t)
  {D : Rig A pr} {C : ℝ}

local notation "v" => V.place q
local notation "Pq" => AC.Place.point (V.place q) _ ht

theorem crossed (h : D.Valid V rel 1 C) (R : ℝ) {B B' : Box}
    (hc : CrossAt q 1 t B B')
    {ι : Type} [Fintype ι] {x : ι → A.BarePlace} (hs : (v).Splits x)
    [∀ i, (x i).IsMonoidal]
    {G : Finset Dyad} {s : G × ι → Dyad}
    (lab : ∀ (g : G) i, rel q 1 (x i) g (s (g, i))) (L : Line A) (b : ℝ) :
    Crossed Pq D R B B' L b G s (fun j => piece L ((v).beam ht (x j.2)) b j.1) := by
  have pre := h.full.toPre
  have cross := pre.hasCross q hc.spec
  let c := D.R.cross v t B B' (w R)
  refine ⟨(v).ptWrapHom ht _ _ c, (v).ptWrapHom_surjective ht (pre.cross_surjective cross _),
    ?_, ?_⟩
  · rw [← (v).ptWrapHom_map, ← (v).ptWrapHom_map, ← (v).ptWrapHom_comp]
    exact congrArg _ (cross.eval _)
  · exact sweep (fun i => (v).shutter ht (hs.branch i)) ((v).sum_beam ht hs) _
      (fun g => D.jet R B Pq g Transfer.d)
      (fun g => D.jet R B' Pq g Transfer.d)
      (fun g i => by
        rw [AC.Place.beam, ← AC.Place.ptWrapHom_comp]
        exact (v).ptWrapHom_drespect ht _
          ((h.packet.one 0).cross q ht hc (w R) (lab g i) _)) _

end

open RankCircuits RankCircuits.EC

@[expose] public section

/-- All sites needed for the two grids fixed ahead of q. Relabeling
at a spot sends a site to a (possibly different) site in the same set. -/
structure Mesh (E : Geo) (G : Finset Dyad) (F : Amb) : Prop where
  size : 2 ≤ G.card * Transfer.d
  labels (q : Nat.Primes) (hq : E.Good q) :
    ∃ s : G × Spot F (some q) → G, ∀ (g : G) (i : Spot F (some q)), i.Frob E 1 g (s (g, i))

end

public theorem exists_mesh (E : Geo) :
    ∃ (G : Finset Dyad) (F : Amb) (_ : NumberField F) (_ : IsGalois ℚ F), Mesh E G F := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / Transfer.d)
  let f := Dyad.ofGrid n
  have inj := Dyad.ofGrid_injective n
  have range (g : Dyad) : g ∈ Set.range f ↔ (2^n : ℕ) • g = 0 := by
    rw [← Dyad.grid_iff_smul]
    exact ⟨fun ⟨x, e⟩ => e ▸ x.prop, fun h => ⟨⟨g, h⟩, rfl⟩⟩
  obtain ⟨F, nf, gal, lab⟩ := exists_frob_grid E (pow_ne_zero n (by decide)) inj range
  let G := Finset.univ.image f
  refine ⟨G, F, nf, gal, ?_, ?_⟩
  · rw [← div_le_iff₀ Transfer.d_pos]
    refine hn.le.trans ?_
    have card : G.card = (2^n)^2 := by
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, EC.Grid.card]
    rw [card]
    exact_mod_cast (show n ≤ (2^n)^2 from Nat.lt_two_pow_self.le.trans <|
      le_self_pow₀ (Nat.one_le_pow _ _ (by decide)) (by decide))
  · intro q hq
    have step (a : G × Spot F (some q)) : ∃ g : G, a.2.Frob E 1 a.1 g := by
      obtain ⟨τ, hτ⟩ := lab hq a.2 1
      obtain ⟨x, _, e⟩ := Finset.mem_image.mp a.1.prop
      rw [← e]
      exact ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (τ x))⟩, hτ x⟩
    choose s hs using step
    exact ⟨s, fun g i => hs (g, i)⟩

section

variable [SlotAPI] [AC.BarePlace.EvalGap]
  {S : ArithSys} {E : Geo}
  {D : Rig S.A (goodPrimes E)} {C : ℝ}
  {G : Finset Dyad} {F : Amb} [NumberField F] [IsGalois ℚ F]

@[expose] public def pieceSpot (S : ArithSys) {q : Nat.Primes}
    {t : ℝ} (ht : 0 < t) (L : Line S.A) (b : ℝ) (j : G × Spot F (some q)) :
    Space ((S.place q).point _ ht) L.obj :=
  piece L ((S.place q).beam ht (S.spot j.2)) b j.1

public theorem crossed_spots
    (h : D.Valid (S.goodEnv E) (S.relabel E) 1 C)
    {q : goodPrimes E} {t} (ht : 0 < t) (R : ℝ) {B B' : Box}
    (hc : CrossAt q 1 t B B')
    {s : G × Spot F (some q) → G}
    (lab : ∀ (g : G) (i : Spot F (some q)), i.Frob E 1 g (s (g, i)))
    (L : Line S.A) (b : ℝ) :
    Crossed ((S.place q).point _ ht) D R B B' L b G (fun j => s j)
      (pieceSpot S ht L b) :=
  crossed ht h R hc (S.splits F (some q))
    (fun g i => S.frobTest_spot (lab g i)) L b

end
end OAI.NumberTheory.BSD.C14.Second
