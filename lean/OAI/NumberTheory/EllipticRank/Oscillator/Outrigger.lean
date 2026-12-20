module
public import OAI.NumberTheory.RankCircuits.Archive.Palette
public import OAI.NumberTheory.EllipticRank.Oscillator.Mast

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Station.Scope Butterfly HX.Obj

variable (z : Archive)

/-- Independently pristine inputs. No simultaneous representatives required. -/
def Afloat {s : Slot} (a : s.Good z.main.u) (F : z.craft a) : Prop :=
  ∀ i, ∃ U, z.main.FineCut U ∧ z.main.restrict U s.mu = F.val.val i

theorem mastHigh : hiSlot.Good z.main.u := by trop

theorem mastLow {s} (l : Low s) : s.Good z.main.u := by trop

theorem nesting (U) {s} (l : Low s) :
    z.main.restrict (z.main.restrict U hiSlot.mu).zone s.mu = z.main.restrict U s.mu := by
  have e := z.main.v_mono (x:=s.mu) (y:=hiSlot.mu) (by trop) (by trop) (by trop)
  apply Sub.zone_injective
  change ((U ⊓ z.main.v _ ⊔ ⊥) ⊓ z.main.v _ ⊔ ⊥) = (U ⊓ z.main.v _ ⊔ ⊥)
  rw [sup_bot_eq,sup_bot_eq,sup_bot_eq,inf_assoc,inf_eq_right.mpr e]

/-- Restrict nestedly; fine-cut compatibility row by row. -/
theorem lower (H : z.craft z.mastHigh) (a : z.Afloat z.mastHigh H) {s} (l : Low s) :
    ∃ F : z.craft (z.mastLow l), z.Afloat (z.mastLow l) F ∧
      ∀ i, ∃ U, z.main.FineCut U ∧ z.main.restrict U s.mu = F.val.val i ∧
        z.main.restrict U hiSlot.mu = H.val.val i := by
  let f i := z.main.restrict (H.val.val i).zone s.mu

  have b i : ∃ U, z.main.FineCut U ∧ z.main.restrict U s.mu = f i ∧
      z.main.restrict U hiSlot.mu = H.val.val i := by
    obtain ⟨U,u,e⟩ := a i
    exact ⟨_,u,by dsimp only [f]; rw [← e,z.nesting _ l],e⟩
  refine ⟨⟨⟨f,by unfold f; legal⟩,fun i => ?_⟩,fun i =>
    (b i).imp (fun _ c => ⟨c.1,c.2.1⟩),b⟩
  change Tight (z.main.windowScope (z.mastLow l)) (f i)
  obtain ⟨U,u,e,_⟩ := b i
  rw [← e]
  exact tight_restrict u

end OAI.NumberTheory.RankCircuits.Archive
