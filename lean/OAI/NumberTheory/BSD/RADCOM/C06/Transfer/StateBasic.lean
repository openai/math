module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.State
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Shift

/-!
# From local windows to global state properties
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter

variable {A : HMat ℕ} {p : Wall ℤ} {v : QRow ℕ}

theorem Width.large (h : Width A) :
    ∀ᶠ s in atTop, (WallDom.rat s).Valid A := by
  obtain ⟨s,hs⟩ := A.exists_on
  exact (eventually_ge_atTop s).mono fun _ t => (h.valid hs).mono t

theorem Width.occurs (h : Width A) :
    ∀ᶠ s in atTop, ∃ X, (WallDom.rat s).Valid X ∧ A = -HMat.diagId s + X :=
  h.large.mono fun s hs => ⟨_, (WallDom.valid_diagId s false).add hs,
    (neg_add_cancel_left ..).symm⟩

theorem Allowed.large (h : Allowed p) :
    ∀ᶠ s in atTop, (WallDom.rat s).Step p := by
  obtain ⟨s,hs⟩ := p.v.exists_cols
  exact (eventually_ge_atTop s).mono fun _ t => h.step (hs.mono t)

theorem Row.large (h : Row v) :
    ∀ᶠ s in atTop, PacketRow s v := by
  obtain ⟨s,hs⟩ := h
  exact (eventually_ge_atTop s).mono fun _ t => hs.mono t

theorem ren_bijOn {f : ℕ → ℕ} (hf : Function.Injective f) (s : Finset ℕ) :
    Set.BijOn f s (s.image f) := by
  rw [Finset.coe_image]
  exact hf.injOn.bijOn_image

theorem Row.ren (h : Row v) {f : ℕ → ℕ} (hf : Function.Injective f) :
    Row (v.renR f) :=
  let ⟨s,hs⟩ := h
  ⟨_,hs.ren (ren_bijOn hf s)⟩

namespace State

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
  {d : State W P E} {c : ℝ}

namespace Windows
variable (h : d.Windows c)
include h

theorem cut_le (hA : Width A) (hv : Row v) (B w g b) :
    d.cut A B w v g b ≤ ((W.gv P (.slot B w)).ob (d.ob A)).full := by
  obtain ⟨s, ⟨X,hX,rfl⟩, hv⟩ := (hA.occurs.and hv.large).exists
  exact (h.basic s).le hX hv B w g b

theorem laws (s) : d.packets.toWallRep.Laws (.rat s) := by
  have a : (d.packets.toWallRep.shift (-HMat.diagId s)).Laws (.rat s) :=
    (h.basic s).wall.laws
  simpa only [WallRep.shift_shift, neg_add_cancel, WallRep.shift_zero]
    using a.shift (WallDom.valid_diagId s false).shift

theorem on_wall (hp : Allowed p) (hA : Width A) :
    d.packets.d p A :ₒ d.ob A ⟶ d.ob (A + p.wt) :=
  let ⟨s,hp',hA'⟩ := (hp.large.and hA.large).exists
  (h.laws s).on hA' hp'

end Windows

namespace Valid
variable (h : d.Valid c)
include h

theorem dia : d.toDia.Valid where
  on := by
    rintro (p | σ) hu _ hA
    · exact h.on_wall hu hA
    · exact (h.respects (Set.mem_univ σ)).on hA
  one := h.one
  mul hA σ τ := h.mul hA (Set.mem_univ σ) (Set.mem_univ τ)
  act hp _ hA σ := (h.respects (Set.mem_univ σ)).wall hp hA
  comm hp hq _ hA :=
    let ⟨s,hA',hp',hq'⟩ := (hA.large.and (hp.large.and hq.large)).exists
    (h.laws s).comm hA' hp' hq'

theorem play (M : Meter W) : (d.play M).Valid :=
  valid_both _ h.dia.on.wallRep M.valid

end Valid
end State
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
