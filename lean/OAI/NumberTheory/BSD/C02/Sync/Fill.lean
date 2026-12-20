module
public import OAI.NumberTheory.BSD.C02.Sync.Result
public import OAI.NumberTheory.BSD.C02.Win.Laws
import OAI.NumberTheory.BSD.C02.Sync.Assembly
import OAI.NumberTheory.BSD.C02.Sync.Select
import OAI.NumberTheory.BSD.C02.Sync.Plate
import OAI.NumberTheory.BSD.C02.Sync.Glass
import OAI.NumberTheory.BSD.C02.Win.Moves

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Sync
open HeckeWeil.AR HeckeWeil.G Win Filter

section
variable {P : Type} [Fintype P] [Nonempty P] {ν : P → ℝ} {M : Mesh ν}
  {F : Frame} [Copies F] {D : Persona M F}

lemma exists_ready (h : D.Valid) (v₀ : P) : ∃ S : Shots D v₀, S.Ready := by
  choose V hV using fun v => Sampling.aggregate M v (Ultrafilter.of_le _)
  obtain ⟨A,hA,hJ⟩ := Sampling.auxiliary M v₀
  let g (o : Option P) :
      View M (o.getD v₀) (o.elim M.root (fun _ => M.scale)) :=
    match o with
    | none => A
    | some v => V v
  let S : Shots D v₀ :=
    { view := g
      Y := fun o => (g o).web D
      aux_tc := A.trivial D
      plate := fun o => (g o).plate D }
  exact ⟨S, S.ready h (Ultrafilter.of_le _) hV hA⟩

variable [Box.HSP] [∀ ω, Windows (D.W ω)] {v₀ : P}

lemma windows_X {S : Shots D v₀} (b : S.Binding) : Windows b.web := by
  have win (o) : Windows (S.Y o) := (S.plate o).windows
  have sky (o) : Windows (S.Y o).sky := windows_sky _
  have : Windows S.album := windows_prod _
  apply windows_sub
  intro A I x hx
  apply b.unpad (B := F.copy I)
  rw [← Web.act_swap, ← Blocks.stack_const]
  exact Subweb.act _ hx

end

public theorem syncAPI [Box.HSP] : SyncAPI where
  synchronize D _ h := by
    obtain ⟨S,r⟩ := exists_ready h (Classical.arbitrary _)
    obtain ⟨b⟩ := S.has_binding h r
    exact ⟨b.result h r, windows_X b, fun v => (S.plate (some v)).windows⟩

end OAI.NumberTheory.BSD.C02.Sync
