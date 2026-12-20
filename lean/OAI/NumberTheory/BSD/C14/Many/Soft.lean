module

public import OAI.NumberTheory.BSD.C14.Many.Sector
public import OAI.NumberTheory.BSD.C14.Tape.Cheap

/-!
# Loom packet closure

Any packet is split; given cheap packets we finish the scored sector OK.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Stage Obj HeckeWeil.AR Loom
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {rel : Relabel V}

namespace Loom

namespace OK

variable (ok : X.OK) {a : ℝ}
    {y : ∀ B w, Dyad → ℝ → (X.slot B w).DCut}
    (hy : PacketLawOne V rel X.toBDiag a y)

include ok hy

theorem split_pkt [SlotAPI] (B : Box) (g : Dyad) (d : ℝ) :
    X.Split (y B 0 g d) :=
  ok.split_of_rest (z := fun D => y D 0 g d) (fun _ => ok.stable_pkt hy ..)
    (fun h => hy.res h ..) (fun _ => ok.len_pkt hy ..) B

theorem soft_pkt (g : Dyad) (d : ℝ) (hc : X.Cheap (fun B => y B 0 g d)) :
    X.Soft (fun B => y B 0 g d) :=
  ⟨fun _ => ok.stable_pkt hy .., fun h => hy.res h .., hc⟩

end OK

variable [SlotAPI] (ok : X.OK) {ι : Type*} [Finite ι] {u : ∀ B : Box, ι → X.Core B}
include ok

theorem Soft.iInf_app (h : ∀ i, X.Soft (fun B => u B i)) :
    X.Soft (fun B => ⨅ i, u B i) := by
  rw [show (fun B => ⨅ i, u B i) = ⨅ i, fun B => u B i from
      funext (fun B => by rw [iInf_apply])]
  exact iInf ok h

theorem Soft.biSup_app (s : Set ι) (h : ∀ i ∈ s, X.Soft (fun B => u B i)) :
    X.Soft (fun B => ⨆ i ∈ s, u B i) := by
  rw [show (fun B => ⨆ i ∈ s, u B i) = ⨆ i : s, fun B => u B i from
      funext (fun B => by rw [iSup_apply, iSup_subtype])]
  exact iSup ok (fun i => h _ i.2)

end Loom

namespace Many.Bins.Warp

variable [SlotAPI] {G κ : Type*} [Fintype G] {d : ℕ}
    {b : Bins G d} (t : Tags G Dyad)
    {y : PacketData (Fin d) X.toBDiag} (hy : Warp b X y rel)
    (hc : ∀ a g z, X.Cheap (fun B => y B 0 a g z))
include hy hc

lemma soft_pick (s : Set b.Ticket) : X.Soft (fun B => b.pick t (y B 0) s) := by
  have pkt a g z := hy.ok.soft_pkt (hy.law.one a) g z (hc a g z)
  unfold pick cell slice
  refine Soft.biSup_app hy.ok s (fun _ _ => Soft.iInf_app hy.ok fun i => ?_)
  exact (pkt i _ _).inf hy.ok (pkt i _ _)

theorem sector_ok [Nonempty G] [A.TorsionComplete] [Fintype κ] {P : ℝ}
    {zone : (Fin d → G) → κ} (hm : t.Motion zone rel) (hp : 0 ≤ P) :
    (b.sector X t y zone P).OK :=
  hy.sector_ok_of_pick hm hp fun s => ⟨(hy.soft_pick t hc s).stable, (hy.soft_pick t hc s).cheap⟩

end Many.Bins.Warp
end OAI.NumberTheory.BSD.C14
