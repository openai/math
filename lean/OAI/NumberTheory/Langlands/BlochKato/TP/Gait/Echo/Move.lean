module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.EchoAPI.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Evidence
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Entry

/-!
# A hit reads the move on the edge
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale MUL _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma reg_single {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
    [IsOrderedAddMonoid D] (F : Fabric R D) {c : D} (hc : 0 ≤ c) : F.Reg {c} :=
  (F.reg_pair hc (le_refl 0) (by intro d; rw [add_zero]; exact inf_le_right)).subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

variable [Burst]
variable {J : Type} {r : Radar K J} {I : ℕ → Type} {T : Track K I}
  {A : Aura K} (h : A.Shines r.R) (q : QBatch I)
  (ok : T.OK r A) (hear : Heard r T.toDial)
  {i : J}

local notation "F" => A.ink.F I
local notation "L" => A.dust I

include hear

include h q ok in
lemma good : (L).Good {T.cut} :=
  (h.boarded q).good fun _ _ => reg_single _ (hear.valid ok.toOK).wall_nonneg

lemma hit_rep
    {l : LieQuotient K} {M : Fleet (L).X} (rate : Rated r l)
    (lease : YLease h.toStageLights q l r.S M)
    {j : J} {b : (F).W T.b} {c : (F).W T.v}
    (hit : Hits r T i j (h.readEtch q ok.bTab b) (h.readEtch q ok.vTab c))
    {d : HZ} (hd : Den d) {t : (L).X.W T.b}
    (rep : (h.lit q ok.bTab.high).lightWin.Rep d b t)
    (g : (L).Good {T.cut}) :
    (g.win T.v).Rep (Factor T.p * d) ((F).castZ {T.cut} T.v c).val
      (((M.move (fun z => r.X z i j) T.x T.y T.E (T.fee r.S)).map ok.bPay).f
        ((L).X.castZ {T.cut} T.b t).val) := by
  obtain ⟨w, round, tags⟩ := hear.effects ok.toOK rate i j
  refine lease.move (hear.valid ok.toOK) g (ok.envoy _) le_rfl (rate.letter i j)
    ok.juiced.factor_le round tags ok.bPay ok.bTab ok.vTab ?_ hd
    ((h.lit q ok.bTab.high).cast hd rep g)
  exact hit.mono fun _ hk k t => (hk k).tooth t

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
