module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Summer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore

/-!
# Marked increments in trial layouts

Their exact widths and leading marker also pull back to a second hedge
on a refinement of years. Thus these increments are mark inputs
on both sides. See `Voucher.mark`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT Supply Cart

variable {I J : Type} {M : Machine I} {N : Machine J}
variable {W : I → Tokens} {D : Hedge M} {A : Hedge N}

/-- A white increment in the sale. -/
structure Voucher (D : Hedge M) (q : Qty) (W : I → Tokens) (m : I → Marker) : Prop where
  white : D.st.F.White q
  width : HasWidth D.st.U D.st.F W q
  usage : Usage D.st.U D.st.K D.st.F D.roles W
  marked : ∀ᶠ i in D.st.U.f, (D.st.K i).Marked (W i) (m i)
  valid : ∀ᶠ i in D.st.U.f, (m i).For D.st.F
  gate : ∀ᶠ i in D.st.U.f, D.st.Gate (m i)

lemma Voucher.mark {q m} (v : Voucher D q W m)
    (trim : D.st.trim = RoleSpare D.st.U) (pad : 0 ≤ D.st.pad) :
    Mark D.st q W m :=
  ⟨v.white,.from_approach v.width pad,v.usage.toAllowed,
   v.marked.and (v.valid.mono fun _ h => h.1),v.gate,trim.symm ▸ v.usage.spare.roleSpare⟩

structure Whisper (D : Hedge M) (A : Hedge N) (π : J → I) : Prop where
  tendsto : Tendsto π A.st.U.f D.st.U.f
  kit : ∀ᶠ j in A.st.U.f, A.st.K j = D.st.K (π j)
  face : A.st.F = D.st.F
  batch : A.st.batch = D.st.batch
  roles : ∀ᶠ j in A.st.U.f, A.roles j = D.roles (π j)

namespace Whisper

variable {π : J → I} (s : Whisper D A π)
include s

private lemma buf {p} (h : Buffered D.st.U p W) :
    Buffered A.st.U p (W ∘ π) :=
  h.imp fun _ v => ⟨v.1,s.tendsto.eventually v.2⟩

lemma usage (h : Usage D.st.U D.st.K D.st.F D.roles W) :
    Usage A.st.U A.st.K A.st.F A.roles (W ∘ π) := by
  rw [s.face]
  refine ⟨⟨?_,s.tendsto.eventually h.fits⟩,s.tendsto.eventually h.regular,?_,
    s.buf h.spare.batchSpare,s.buf h.spare.roleSpare⟩
  · filter_upwards [s.tendsto.eventually h.valid,s.kit] with _ v eq
    rw [eq]; exact v
  · filter_upwards [s.tendsto.eventually h.roles,s.roles] with _ v eq
    rw [eq]; exact v

lemma width {q} (h : HasWidth D.st.U D.st.F W q) :
    HasWidth A.st.U A.st.F (W ∘ π) q := by
  rw [s.face]
  exact ⟨h.supports,s.tendsto.eventually h.current,
    s.tendsto.eventually h.le,h.tendsto.comp s.tendsto⟩

lemma grown {x} (h : Grown D x) : Grown A (x.reweave π) :=
  ripe (s.usage h.usage) (s.width h.width)

lemma voucher {q m} (h : Voucher D q W m) :
    Voucher A q (W ∘ π) (m ∘ π) := by
  refine ⟨s.face.symm ▸ h.white,s.width h.width,s.usage h.usage,?_,?_,?_⟩
  · filter_upwards [s.tendsto.eventually h.marked,s.kit] with _ v eq
    rw [eq]; exact v
  · rw [s.face]; exact s.tendsto.eventually h.valid
  · unfold Station.Gate; rw [s.face,s.batch]
    exact s.tendsto.eventually h.gate

end Whisper

namespace Request

abbrev stub (t : I → Lot) : I → Tokens := fun i => (t i).T
abbrev buy (r : Request D) (t : I → Lot) := fun i => (t i).W (r.x.w i)
abbrev sell (r : Request D) (t : I → Lot) := fun i => (t i).W (r.y.w i)
abbrev proceeds (r : Request D) (q : Qty) := q - r.x.width + r.y.width

namespace Trial
variable {r : Request D} {q t} (h : r.Trial q t)
include h

lemma vstub : Voucher D q (stub t) r.mark :=
  have s := h.sized.x
  ⟨h.white,s.widthT,s.usageT,s.markT,s.valid,r.gate⟩

lemma vbuy : Voucher D q (r.buy t) r.mark :=
  have s := h.sized.x
  ⟨h.white,h.sized.x_width,s.usageW,s.markW,s.valid,r.gate⟩

lemma vsell : Voucher D (r.proceeds q) (r.sell t) r.mark :=
  have s := h.sized.y
  ⟨r.y_white h.white,s.widthW,s.usageW,s.markW,s.valid,r.gate⟩

end Trial
end Request
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
