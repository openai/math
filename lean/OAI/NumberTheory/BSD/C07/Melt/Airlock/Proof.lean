module
public import OAI.NumberTheory.BSD.C07.Melt.Airlock.Spec
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Spec
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C07.Melt.Airlock.Trip
import OAI.NumberTheory.BSD.C07.Melt.Combustion
import OAI.NumberTheory.BSD.C07.Separator.InvoiceTensor
import OAI.NumberTheory.BSD.C07.Persistence.Packet.Map

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07.Trial

variable [RFClosed]

section
variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι] {d : Dial}
    {T : Thermos S E ι} {R : Recipe S E d}
    {X : RDiag S.A (goodPrimes E)}
    {n : Nook T R X} {m : PktMode} {c K : ℝ}

private theorem pkt [SlotAPI] (hn : n.Basic m c K) :
    PacketLawOne (S.goodEnv E) (S.relabel E) X (n.a n.i) n.vp :=
  (((hn.therm.axes hn.pos).one n.i).rten (T.pre _) hn.recipe.neutral_fuel).iso
    n.iso ((T.pre _).rten hn.recipe.neutral_fuel)

variable [MeanAPI]

private theorem board_bill (hn : n.Basic m c K) (B : Box) :
    let M := Recipe.board T n.a B B.m d
    Billed (meanMul E K) B M.obj d (fun e _ => M.diag (.axis n.i) () n.τ d.ell e) := by
  intro M
  apply Billed.of_mean
  intro X D hX hD hDX k
  have hv : M.ForMean m K :=
    ⟨⟨_, hn.therm.pkt⟩, (hn.board ..).pd, (hn.board ..).pos, rfl⟩
  have hc : X ≤ M.crit (.axis n.i) () / 4 := (hn.crit B B.m).symm ▸ hX.quarter
  rw [← hn.span B B.m]
  exact hv.diag (m.column_axis n.i) () n.τ hX.slope hD hDX hc

private theorem bill [SlotAPI] (hK : 0 ≤ K) (hn : n.Armor m c K) (B : Box) :
    Billed (4 * (1 + 2 * K) + meanMul E K) B (X.slot B B.m) d (fun e => n.wing B B.m e) := by
  let u := n.slot B B.m
  let fog e := u.fiber.dmapIso (R.fogAt T n.i n.τ n.a B B.m S.A.genPoint e)
  have hc : Billed (meanMul E K) B (X.slot B B.m) d (fun e _ => fog e) := by
    let v := (T.Y n.a B B.m).assoc (d.water S) R.aux
    exact fun {_ _} => Billed.dmap (Billed.dmap
      (Billed.tens_top (board_bill hn.toBasic B) R.aux hn.recipe.neutral_aux) v.symm) u
  have hp : Billed (4 * (1 + 2 * K)) B (X.slot B B.m) d (fun _ => n.wing B B.m none) :=
    Billed.of_mass hn.full.toPre hK hn.degree (fun _ => hn.cost B)
  apply Billed.congr (hp.inf hc (by positivity) (meanMul_pos E K).le
    (hn.full.toPre.slot_cost_nonneg le_rfl))
  intro e _
  funext k
  exact u.fiber.dmapIso.map_inf (R.sparkAt T n.i n.a B B.m S.A.genPoint k)
    (R.fogAt T n.i n.τ n.a B B.m S.A.genPoint e)

end

public theorem airlock [SlotAPI] [MeanAPI] : Airlock where
  get S E K hK := by
    refine ⟨4 * (1 + 2 * K) + meanMul E K, add_pos (by positivity) (meanMul_pos ..), ?_⟩
    intro ι _ d T R X n m c hn
    exact ⟨bill hK hn, hn.trip (T.pre _) hn.recipe.neutral_fuel (pkt hn.toBasic)⟩

end OAI.NumberTheory.BSD.C07.Trial
