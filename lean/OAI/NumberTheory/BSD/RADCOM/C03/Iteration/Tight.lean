module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Moments
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SliceDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Slice

/-!
# Tight intervals

A row has a sequence of saturated slices recovering both endpoints,
so losing only ranks tending to zero. On generic fibers we may choose
a link so these slices limit to the whole slice (both legs go to the
identity).

These tight intervals are closed under sums and tensors. In effect,
the endpoint recoveries in each factor force both endpoint recoveries
in the product by the escape upper bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open OAI.NumberTheory.HeckeWeil.AR Sheet Filter Topology

variable [UPTheory] {ι : Type*} [Small.{1} ι]
  {U : Ultrafilter ι} {W : ι → Coh} {X : Coh}
  {L : Limit U W X}

namespace Row

variable {a b : Row L}
variable {s t : ∀ i, (W i).C.Slice} {m n : L.g.UPLink}

section
omit [Small.{1} ι] [UPTheory]

abbrev slices (s : ∀ i, (W i).C.Slice) := fun i => (W i).η.slice (s i)
abbrev lo (s : ∀ i, (W i).C.Slice) := fun i => (slices s i).lo
abbrev hi (s : ∀ i, (W i).C.Slice) := fun i => (slices s i).hi
abbrev cell (s : ∀ i, (W i).C.Slice) := fun i => (s i).obj
abbrev mid (s : ∀ i, (W i).C.Slice) := fun i => (s i).mid

end

structure Span (a : Row L) (s : ∀ i, (W i).C.Slice) (m : L.g.UPLink) : Prop where
  sat : ∀ᶠ i in U, (W i).Sat (s i)
  host (i) : (s i).host = a.src i
  slices : a.g.Slices m (Row.slices s) a.g.tgt.whole

structure Tight (a : Row L) (s : ∀ i, (W i).C.Slice) (m : L.g.UPLink) : Prop
    extends Span a s m where
  lower : a.Recover (lo s) ⊥
  upper : a.Recover (hi s) a.top

namespace Span

variable (h : a.Span s m)
include h

theorem obj_bundle : ∀ᶠ i in U, (W i).Bundle (cell s i) :=
  h.sat.mono fun _ hi => hi.obj

theorem mid_bundle : ∀ᶠ i in U, (W i).Bundle (mid s i) :=
  h.sat.mono fun _ hi => hi.mid

theorem low : a.g.Cut (lo s) ⊥ := (a.g.tgt.lo_whole ▸ h.slices.lo)
theorem high : a.g.Cut (hi s) a.g.tgt.full := (a.g.tgt.hi_whole ▸ h.slices.hi)

theorem lo_reg : ∀ᶠ i in U, (W i).Reg (a.src i) (lo s i) :=
  h.sat.mono fun i hi => h.host i ▸ hi.reg_lo

theorem hi_reg : ∀ᶠ i in U, (W i).Reg (a.src i) (hi s i) :=
  h.sat.mono fun i hi => h.host i ▸ hi.reg_hi

theorem rank_mid : Tendsto (fun i => (W i).r (mid s i)) U (𝓝 a.r) :=
  (a.valCone.tendsto_len_one h.high).congr' (h.sat.mono fun _ hi => hi.r_mid.symm)

theorem rank_cell : Tendsto (fun i => (W i).r (cell s i)) U (𝓝 a.r) := by
  have lim := (a.valCone.tendsto_len_one h.high).sub (a.valCone.tendsto_len_one h.low)
  rw [LenZero.len_bot, sub_zero] at lim
  exact lim.congr' (h.sat.mono fun _ hi => hi.r_obj.symm)

theorem d_mid : ∀ᶠ i in U,
    (W i).d (mid s i) = (W i).deg (a.src i) (hi s i) :=
  h.sat.mono fun i sat => h.host i ▸ sat.d_mid

theorem d_cell : ∀ᶠ i in U,
    (W i).d (cell s i) = (W i).deg (a.src i) (hi s i) - (W i).deg (a.src i) (lo s i) :=
  h.sat.mono fun i sat => h.host i ▸ sat.d_obj

end Span

theorem Tight.degree_mid (h : a.Tight s m) :
    Tendsto (fun i => (W i).d (mid s i)) U (𝓝 (a.d + a.q)) := by
  rw [q, add_sub_cancel]
  exact h.upper.lim.congr' (h.d_mid.mono fun _ => Eq.symm)

theorem Tight.degree_cell (h : a.Tight s m) :
    Tendsto (fun i => (W i).d (cell s i)) U (𝓝 (a.d + a.q - a.p)) := by
  rw [q, add_sub_cancel]
  exact (h.upper.lim.sub h.lower.lim).congr' (h.d_cell.mono fun _ => Eq.symm)

variable [∀ i, (W i).Core] [FreeUl U]

theorem Span.tight (h : a.Span s m) {p q}
    (unit : Tendsto (fun i => (W i).d (mid s i)) U (𝓝 (a.d + q)))
    (cell : Tendsto (fun i => (W i).d (cell s i)) U (𝓝 (a.d + q - p)))
    (hp : a.p ≤ p) (hq : a.q ≤ q) :
    a.Tight s m := by
  have hiLim := unit.congr' h.d_mid
  have diff := unit.sub cell
  rw [sub_sub_cancel] at diff
  have loLim : Tendsto (fun i => (W i).deg (a.src i) (lo s i)) U (𝓝 p) := by
    refine diff.congr' ?_
    filter_upwards [h.d_mid,h.d_cell] with i hm hc
    rw [hm,hc,sub_sub_cancel]
  have loEq := hp.antisymm (a.relax.lower h.low h.lo_reg loLim).2
  have hiEq : a.raw.deg a.top = a.d + q :=
    (sub_le_iff_le_add'.mp hq).antisymm (a.relax.lower h.high h.hi_reg hiLim).2
  rw [← loEq] at loLim
  rw [← hiEq] at hiLim
  exact ⟨h,⟨h.low,a.bot_le_raw.1,h.lo_reg,loLim⟩,⟨h.high,a.top_le_raw.1,h.hi_reg,hiLim⟩⟩

theorem exists_tight (a : Row L) : ∃ s m, a.Tight s m := by
  obtain ⟨x,hx⟩ := a.relax.upper a.bot_le_raw.1
  obtain ⟨y,hy⟩ := a.relax.upper a.top_le_raw.1
  have h := (a.relax.recover_inf_sup a.valCone.repLat a.laws hx hy bot_le).1
  let s := fun i => (W i).slice (a.src i) ((x ⊓ y) i) (y i)
  have hxy := h.ev.and hy.ev
  have sat : ∀ᶠ i in U, (W i).Sat (s i) :=
    hxy.mono fun _ hi => Reg.slice hi.1 hi.2 inf_le_right
  have elo : ∀ᶠ i in U, (x ⊓ y) i = lo s i :=
    hxy.mono fun _ hi => (Reg.eta_lo_slice hi.1 hi.2 inf_le_right).symm
  have ehi : ∀ᶠ i in U, y i = hi s i :=
    hxy.mono fun _ hi => (Reg.eta_hi_slice hi.1 hi.2 inf_le_right).symm
  have low := h.congr_xs elo (a.valCone.congr h.rep elo)
  have high := hy.congr_xs ehi (a.valCone.congr hy.rep ehi)
  obtain ⟨m,-,link⟩ := a.g.exists_slices_of (s := slices s) (sat.mono fun _ hi => hi.eta)
    a.g.tgt.valid_whole (a.eta.mono fun _ hi => hi.symm) rfl
    (by rw [Ob.lo_whole]; exact low.rep)
    (by rw [Ob.hi_whole]; exact high.rep)
  exact ⟨s,m,⟨sat,fun _ => rfl,link⟩,low,high⟩

omit [FreeUl U] in
theorem Span.plus (h : a.Span s m) (k : b.Span t n) :
    (a.plus b).Span (fun i => s i ⊞ t i) (m.plus n) := by
  refine ⟨(h.sat.and k.sat).mono (fun _ h => h.1.plus h.2),
    (fun i => congrArg₂ (· ⊞ ·) (h.host i) (k.host i)), ?_⟩
  have q := h.slices.plus k.slices
  rw [← Slice.whole_plus] at q
  exact q.congr ((h.sat.and k.sat).mono fun _ h => (h.1.eta_plus h.2).symm)

theorem Span.mul (h : a.Span s m) (k : b.Span t n) :
    (a.mul b).Span (fun i => s i * t i) (m * n) := by
  refine ⟨(h.sat.and k.sat).mono (fun _ h => h.1.mul h.2),
    (fun i => congrArg₂ (· * ·) (h.host i) (k.host i)), ?_⟩
  have q := h.slices.mul k.slices
  rw [← Slice.whole_mul] at q
  exact q.congr ((h.sat.and k.sat).mono fun _ h => (h.1.eta_mul h.2).symm)


theorem Tight.plus (h : a.Tight s m) (k : b.Tight t n) :
    (a.plus b).Tight (fun i => s i ⊞ t i) (m.plus n) := by
  refine (h.toSpan.plus k.toSpan).tight ?_ ?_ (a.p_plus b).le (a.q_plus b).le
  · rw [show (a.plus b).d = a.d + b.d from rfl, add_add_add_comm]
    exact (h.degree_mid.add k.degree_mid).congr (fun _ => (d_plus _ _ _).symm)
  · rw [show (a.plus b).d + (a.q + b.q) - (a.p + b.p) =
      (a.d + a.q - a.p) + (b.d + b.q - b.p) from by change a.d + b.d + _ - _ = _; ring]
    exact (h.degree_cell.add k.degree_cell).congr (fun _ => (d_plus _ _ _).symm)

theorem Tight.mul (h : a.Tight s m) (k : b.Tight t n) :
    (a.mul b).Tight (fun i => s i * t i) (m * n) := by
  have eq : (a.mul b).d = a.r * b.d + a.d * b.r := rfl
  refine (h.toSpan.mul k.toSpan).tight ?_ ?_ (a.p_mul_le b) (a.q_mul_le b)
  · rw [eq, add_add_add_comm, ← mul_add, ← add_mul]
    exact ((h.rank_mid.mul k.degree_mid).add (h.degree_mid.mul k.rank_mid)).congr'
      (h.mid_bundle.mono fun _ hi => (d_mul _ hi _).symm)
  · rw [show (a.mul b).d + (a.r * b.q + a.q * b.r) - (a.r * b.p + a.p * b.r) =
      a.r * (b.d + b.q - b.p) + (a.d + a.q - a.p) * b.r from by rw [eq]; ring]
    exact ((h.rank_cell.mul k.degree_cell).add (h.degree_cell.mul k.rank_cell)).congr'
      (h.obj_bundle.mono fun _ hi => (d_mul _ hi _).symm)

theorem tight_whole (adm : Adm U W a.src) :
    a.Tight (fun i => (a.src i).whole) a.g := by
  have f : ∀ᶠ i in U, (a.grading i).FullOn (a.source i) :=
    a.bundle.mono fun _ hi => hi.fullOn
  refine ⟨⟨a.bundle.mono (fun _ hi => hi.whole),fun _ => rfl,
    (Sheet.Map.UPLink.Slices.whole a.g).congr ?_⟩, ?_, ?_⟩
  · filter_upwards [a.eta] with i e
    rw [← e]
    exact (eta_whole _ _).symm
  · unfold lo slices; simp only [eta_whole,Ob.lo_whole]
    exact a.relax.recover_bot_of_ui a.valCone f adm.ui
  · unfold hi slices; simp only [eta_whole,Ob.hi_whole]
    exact a.relax.recover_top_of_ui a.valCone f adm.ui

end Row
end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
