module
public import OAI.NumberTheory.EllipticRank.FQ.Input
public import OAI.NumberTheory.EllipticRank.Oracle.Eval

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

def Frame.smallMenu (F : Frame) : F.toPalette.Menu :=
  ⟨∅, by simp, by simp⟩

def Frame.Good (F : Frame) (w : Oracle.World) :=
  Inv.Palette.Prices F.extra F.smallMenu (F.reader.table w)

namespace Input
variable (z : Input)

@[internal] def Tickets : NSA.Obj.{1} := ★[F := z.f](F.toPalette.Ticket)

@[internal] def Needs (t : z.Tickets) : Prop :=
  ★[F := z.f](Requested F.book t)

@[internal] def Done (t : z.Tickets) (w : Oracle.Worlds) : Prop :=
  ★[F := z.f](Inv.Palette.Holds F.extra (F.reader.table w) (F.reader.fee w) t)

/-- Empty menu honored (this already gives local laws `Db.Local` for size-limited contexts of primitives). -/
@[internal] def Good (w : Oracle.Worlds) : Prop :=
  ★[F := z.f](F.Good w)

@[internal] def emptyTicket : z.Tickets := ★[F := z.f](.menu F.smallMenu)

theorem good_iff (w : Oracle.Worlds) :
    z.Good w ↔ z.Done z.emptyTicket w := by standardize; rfl

theorem needs_empty : z.Needs z.emptyTicket := by standardize; trivial

variable (ω : Oracle.Eye)

theorem honored {t} (ht : z.Needs t) :
    ∃ s, Oracle.Fits s ∧ ∀ w, Oracle.Good s w → z.Done t w := by
  obtain ⟨x,h⟩ : ∃ x : Hy Oracle.Ticket,
      ∀ w, Oracle.Good (★(({x} : Finset Oracle.Ticket))) w → z.Done t w := by
    std_named [F := z.f,wb := z.width] with ht
    obtain ⟨x,h⟩ := F.reader.honors t ht
    exact ⟨x,fun w hw => h w (by exact_mod_cast hw.1.trans wb) (hw.2 (by simp))⟩
  exact ⟨_,Oracle.fits_singleton x,h⟩

variable {f g : Oracle.Read}

theorem optimistic_on {t} (ht : z.Needs t) (hf : Oracle.Bounded f) :
    ∃ w, z.Done t w ∧ ω.eval f ≤ₐ[z.G.v] f w := by
  obtain ⟨s,hs,g⟩ := z.honored ht
  have : 0 < z.M := by trop
  let c := ω.eval f - z.M⁻¹
  have : ∃ w, z.Done t w ∧ c < f w := by
    by_contra! b
    have u := ω.eval_mono_on z.ready hs hf (Oracle.bounded_const c) (fun w h => by
      rw [iconst_apply]; exact b w (g w h))
    rw [Oracle.Observer.eval_const] at u
    dsimp [c] at u
    exact (sub_lt_self _ (inv_pos.mpr ‹_›)).not_ge u
  obtain ⟨w,h,j⟩ := this
  dsimp [c] at j
  exact ⟨w,h,by trop⟩

/-- To verify an estimate for evaluations, enough to verify on all scenarios
honoring a given ticket. -/
theorem eval_on {t} (ht : z.Needs t)
    (hf : Oracle.Bounded f) (hg : Oracle.Bounded g)
    (h : ∀ w, z.Done t w → f w ≤ₐ[z.G.v] g w) :
    ω.eval f ≤ₐ[z.G.v] ω.eval g := by
  obtain ⟨w,d,l⟩ := z.optimistic_on ω ht (hf.sub hg)
  rw [Oracle.Observer.eval_sub, Arr.sub_apply] at l
  trop [h w d]

theorem eval_mono (hf : Oracle.Bounded f) (hg : Oracle.Bounded g)
    (h : ∀ w, z.Good w → f w ≤ₐ[z.G.v] g w) :
    ω.eval f ≤ₐ[z.G.v] ω.eval g :=
  z.eval_on ω z.needs_empty hf hg fun w d => h w ((z.good_iff w).mpr d)

theorem optimistic (hf : Oracle.Bounded f) :
    ∃ w, z.Good w ∧ ω.eval f ≤ₐ[z.G.v] f w := by
  obtain ⟨w,d,u⟩ := z.optimistic_on ω z.needs_empty hf
  exact ⟨_,(z.good_iff w).mpr d,u⟩

theorem pessimistic (hf : Oracle.Bounded f) :
    ∃ w, z.Good w ∧ f w ≤ₐ[z.G.v] ω.eval f := by
  obtain ⟨w,d,u⟩ := z.optimistic ω hf.neg
  rw [Oracle.Observer.eval_neg,Arr.neg_apply] at u
  exact ⟨_,d,by trop⟩

theorem eval_le (hf : Oracle.Bounded f) {c}
    (h : ∀ w, z.Good w → f w ≤ₐ[z.G.v] c) :
    ω.eval f ≤ₐ[z.G.v] c := by
  obtain ⟨w,d,u⟩ := z.optimistic ω hf
  trop [h w d]

theorem le_eval (hf : Oracle.Bounded f) {c}
    (h : ∀ w, z.Good w → c ≤ₐ[z.G.v] f w) :
    c ≤ₐ[z.G.v] ω.eval f := by
  obtain ⟨w,d,u⟩ := z.pessimistic ω hf
  trop [h w d]
