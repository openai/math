module

public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Multi
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.LawSpec
import OAI.NumberTheory.BSD.C03.Coord.Place
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.Central.Arith.Split
import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# The dyadic panel

At good primes distinct dyads have distinct reductions. Packets of
total width thus specialize spanning, not only in each sector, but
also at the rational place by the sector decomposition.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz.Multi
open ShaFiniteness Stage Obj HeckeWeil.AR Lit Filter AC OrderDual
open RankCircuits RankCircuits.EC

-- As in BSD.AG.Metric.DyadFrob (keeping imports lighter)
private theorem sep {E : Geo} {p : Nat.Primes} (hp : E.Good p)
    (e : ℂ ≃+* Cp p) {i j : Dyad} (ne : i ≠ j) :
    E.rho (.fin e) ((i : Pt) - (j : Pt)) = 1 := by
  obtain ⟨n,h⟩ := Dyad.exists_mem_grid (i - j)
  have hnd : ¬ p.val ∣ 2 ^ n :=
    fun h => (show 2 < p.val from lt_of_lt_of_le (by decide) hp.1).not_ge
      (Nat.le_of_dvd (by decide) (p.property.dvd_of_dvd_pow h))
  exact E.rho_grid_unit _ ((World.v_nat_unit ..).mpr hnd) h
    (fun h => ne (Subtype.ext (sub_eq_zero.mp h)))

variable [AG.JetLocalAPI] [Coord.LocalAPI] [PktAPI] [PktPlaceAPI]

private theorem full_sp_rat (S : ArithSys) (E : Geo) {p : Nat.Primes} (hp : E.Good p)
    {w : ℚ} (hw : 0 < w) (t : ℝ)
    (s : Finset Dyad) (d : Dyad → ℝ) (hs : (∑ i ∈ s, max (d i) 0) = w) :
    (s.sup fun i => toDual ((S.place p).sp t (Z S.coord w)
      (ofDual (pkt S.coord E w i (d i))))) = ⊤ := by
  rw [← Finset.sup_attach]
  rw [← Finset.sum_attach] at hs
  let B := Z S.coord w
  let x (i : s) := ofDual (pkt S.coord E w (i.val : Pt) (d i))
  obtain ⟨F, _, hF⟩ := together (fun i : s => Dyad.horiz_algebraic E i)
  refine le_antisymm le_top ?_
  change (s.attach.inf fun i => (S.place p).sp t B (x i)) ≤ ⊥
  refine ((S.splits F p).le_iff ..).mpr (fun v => ?_)
  rw [Hom.map_bot]
  refine le_trans (b := s.attach.inf fun i => (S.spot v).sp t B (x i)) ?_ ?_
  · refine Finset.le_inf fun i hi => ?_
    rw [← ((S.splits F p).each v).down_sp]
    exact Hom.map_mono _ (Finset.inf_le hi)
  · obtain ⟨σ, hv⟩ := world_fin v
    have h := full_sp S.coord hw hp v hF
      (by rw [hv]; exact fun _ _ ne => sep hp σ (Subtype.val_injective.ne ne))
      t (fun i => d i) hs.ge
    exact le_of_eq h

theorem pktPanelAPI : PktPanelAPI where
  pkt_localPanel S E _ _ hp _ hw := {
    pos := Rat.cast_pos.mpr hw
    mono g := pkt_mono _ hw (Dyad.horiz_algebraic E g)
    good g := pkt_dgood _ hw (Dyad.horiz_algebraic E g)
    law s d := by
      rw [pkt_len_finset S.coord hw (Dyad.horiz_algebraic E)
        Subtype.val_injective s d, DCut.len_top]
      rfl
    spread p t _ s d h := by
      rw [ArithSys.env_place]
      refine Eq.trans ?_ (full_sp_rat S E (hp p.prop) hw t s d h)
      refine Finset.sup_congr rfl (fun g _ => congrArg toDual ?_)
      exact Place.spec_eq_sp _ t (pkt_dgood _ hw (Dyad.horiz_algebraic E g) _)
  }

theorem pktLawAPI : PktLawAPI where
  pkt_law C E _ hw s d := by
    let := C.hasPlaces
    exact pkt_len_finset C hw (fun P : Algebraic E => P.2) Subtype.val_injective s d


end OAI.NumberTheory.BSD.Horiz.Multi
