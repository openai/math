module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.MachineMarker
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Neutral factor compatibility for internal limits

If two inputs to the machine are related by a constant (pinned)
neutral factor then so are their outputs, up to isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine

open Sheet Filter

variable [UPTheory]
  {ι : Type} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {E : Curve} {T : Tower} {U : Ultrafilter ι} (M : Machine W P U)

local notation "R" => W.R P

theorem ob_congr {X Y : ι → (R).Ob} (h : ∀ᶠ i in U, X i = Y i) :
    M.ob X = M.ob Y := congrArg M.F.ob (UP.ob_congr h)

theorem arr_congr {f g : ι → (R).Arr} (h : ∀ᶠ i in U, f i = g i) :
    M.arr f = M.arr g := congrArg M.F.arr (UP.arr_congr h)

def unroll (N : W.N.Ob) (q : ι → PacketRF W P E) (A : HMat ℕ) : (R).Arr :=
  M.act (fun i => (q i).X A) N

variable {M} {s : Finset ℕ} {q q' : ι → PacketRF W P E} {N : W.N.Ob}
  {C : Controls E} {pins : Set W.N.Arr}
  {a a' : ι → ℝ} {c c' : ℝ}

theorem ActLaws.square (h : M.ActLaws pins) (pin : N.id ∈ pins)
    {X Y : ι → (R).Ob} {f g : ι → (R).Arr}
    (hx : UP.Fits U X) (hy : UP.Fits U Y)
    (hf : ∀ᶠ i in U, f i :ₒ X i ⟶ Y i)
    (he : ∀ᶠ i in U, g i = f i ⋆[W.ract P] N.id) :
    M.act Y N ⊚ M.arr g = (M.arr f ⋆[W.ract P] N.id) ⊚ M.act X N := by
  have e : M.arr g = M.arr (fun i => f i ⋆[W.ract P] N.id) := M.arr_congr he
  rw [e, h.natural pin pin pin ⟨rfl, rfl⟩ hx hy hf]

theorem Laws.iso_unroll (h : M.Laws C pins) (pin : N.id ∈ pins)
    (hq : Controlled C U s q a c) (hq' : Controlled C U s q' a' c')
    (he : ∀ᶠ i in U, q' i = (q i).right N) :
    (M.run q').Iso s ((M.run q).right N) (M.unroll N q) where
  wall := {
    on := by
      intro A hA
      have e : (M.run q').X A = M.ob (fun i => (q i).X A ⋆[W.ract P] N) :=
        M.ob_congr (he.mono fun i hi => by rw [hi]; rfl)
      rw [e]
      exact h.act.on pin (hq.fits hA)
    iso hA := h.act.iso pin (hq.fits hA)
    comm hA hp :=
      h.act.square pin (hq.fits hA) (hq.fits (hq.uLaws.closed.step hA hp))
        (hq.uLaws.on hA hp)
        (he.mono fun i hi => by rw [hi]; rfl) }
  cut_eq hA hv B w g b :=
    h.act.send pin ((h.result hq).qualified hA hv B w g b)
      ((h.result hq').qualified hA hv B w g b)
      (he.mono fun i hi => by rw [hi]; exact ⟨rfl, rfl⟩)

theorem Laws.intertwine_unroll (h : M.Laws C pins) (pin : N.id ∈ pins)
    (hq : Controlled C U s q a c)
    {m m' : ι → MarkMap T (R)} (hm : ∀ᶠ i in U, (q i).Marked s (m i))
    (he : ∀ᶠ i in U, m' i = (m i).right N) :
    (M.mark m').Intertwine (.rat s) (WallDom.rat s).Valid
      ((M.mark m).right N) (M.unroll N q) := by
  intro A H f hA hH hf
  exact h.act.square (f := fun i => m i H A f) (g := fun i => m' i H A f) pin
    (hq.fits hA) (hq.fits ((rat_mark_closed s).valid hA hH))
    (hm.mono fun _ hi => hi.laws.on hA hH hf)
    (he.mono fun i hi => by rw [hi]; rfl)

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
