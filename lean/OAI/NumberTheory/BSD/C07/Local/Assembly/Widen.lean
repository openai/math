module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Gather
public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
import OAI.NumberTheory.BSD.C07.Payload.Law
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.Cat.VolLe
import OAI.NumberTheory.BSD.C04.RF.Action

/-!
# Removing vertical width lower bounds

It suffices to match labels after widening one vertical axis:
a wall arrow is injective and respects both pairs of labels.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj

private theorem matches_back {C : Stage} [C.Full] {X Y : C.Obj}
    {l r : Label X.Cut Phase} {L R : Label Y.Cut Phase}
    {f : X ⟶ₒ Y} (hf : Function.Injective f)
    (hl : l.Intertwines f L) (hr : r.Intertwines f R)
    {c p} (h : Matches L R c p) :
    Matches l r c p where
  norm ht := h.norm (lt_of_lt_of_le ht (Hom.vol_le_of_injective hf))
  map g hg := by
    have w := hl.map (show Measurable (· * g) by fun_prop)
    rw [h.map g hg] at w
    exact (w.eq_viaMono hf).trans (hr.eq_viaMono hf).symm

section

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {x y : RDiag A pr} {p : pr} {ω : (V.place p).Eval}
    {G : PhaseGroup} {M : Masks x G} {N : Masks y G}
    [SlotAPI]

theorem inter (m : M.Special V) (n : N.Special V)
    (r : (V.place p).Residue ω)
    {f : x ⟶ᴰ y} (h : M.Respects N f) (B : Box) (w : ℝ) :
    (M.lower r.P B w).Intertwines (r.P.map (f.slot B w)) (N.lower r.P B w) ∧
    (M.upper r m.pre B w).Intertwines (r.P.map (f.slot B w)) (N.upper r n.pre B w) := by
  have lower B : (M.lower r.P B w).Intertwines (r.P.map (f.slot B w)) (N.lower r.P B w) :=
    (m.step_at r B w).intertwines (n.step_at r B w) (r.P.sync_map _) (h B w)
  refine ⟨lower B, ?_⟩
  apply (N.upper_intertwines r n.pre B w).cancel_mono (r.step n.pre B w).injective
  rw [r.step_natural m.pre n.pre f]
  exact (lower _).comp (M.upper_intertwines r m.pre B w)

end

namespace Beacon
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

variable [RFClosed] [SlotAPI] [PacketSys.Shortening]
variable {P : Probes E S.A.N}
variable {κ : Type} [Finite κ]
variable {D : Kit S E ⊤ κ} {K : ℝ}

theorem widen {b : Beacon S E p ω} (h : Ready D K P)
    {a a' : κ → ℚ} (ha : ∀ j, 0 < a j) (ha' : ∀ j, 0 < a' j)
    {i} (step : AxisStep i a a') (hi : a i ≤ a' i)
    {B w} (wide : b.Test h ha' B w) :
    b.Test h ha B w := by
  obtain ⟨t,ht,e⟩ := step.exists_wall hi .axial
  have mono := h.pkt.wall.short.mono t ht ((D.pkt.D.deg t).symm ▸ e)
  have inj := (rfPoint (S.goodEnv E) b.pt (.slot B w)).map_injective mono
  have z := inter (h.special ha) (h.special ha') b.r (h.mask_wall t _ _) B w
  exact matches_back inj z.1 z.2 wide

end Beacon
end OAI.NumberTheory.BSD.C07.Local
