module
public import OAI.NumberTheory.EllipticRank.Engine.Move

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor
variable (H)

/-- Kernel ticket, by eye at negative offset (or zero). -/
def kernel (E : H.Ticket A) (d : Tick G) : H.Ticket A :=
  E.plus (Budget.see_ok (H.sense_eye A) d.neg_mod E.good)

@[legal] theorem legal_kernel : Legal (@kernel _ _ _ _ H) := by unfold kernel; legal

end Motor

namespace Tick

variable (d : Tick G)

theorem killed {x : H.Signal A} (hx : H.Live o x) :
    d.run (H.pin o x) = 0 ↔ H.Silent o {see (H.eye A) (-d.val) x} := by
  rw [d.run_pin hx,(hx.hop d.mod).pin_eq_zero]
  simpa using (silent_tick (M := H.toMarket) (o := o)
    (g := {see (H.eye A) (-d.val) x}) d.mod)

theorem mem_kernel (E : H.Ticket A) (p : H.model.Pin o A) :
    p ∈ₕ H.zone (H.kernel E d) ↔ p ∈ₕ H.zone E ∧ d.run p = 0 := by
  rw [H.mem_zone,H.mem_zone]
  simp only [kernel,Card.plus,Op.load_sup,Op.load_only,Op.run_see,Silent.both_iff]
  constructor
  · rintro ⟨i,w,⟨g,h⟩,rfl⟩
    exact ⟨⟨i,w,g,rfl⟩,(d.killed (w.plays.live E.good)).mpr h⟩
  · rintro ⟨⟨i,w,g,rfl⟩,h⟩
    exact ⟨i,w,⟨g,(d.killed (w.plays.live E.good)).mp h⟩,rfl⟩

/-- Rank-nullity. Length of image via output test corresponds in the original ticket
to the extra test in the kernel ticket. -/
theorem dim_move (E : H.Ticket A) :
    H.dim (E.move d.mod) = H.dim E - H.dim (H.kernel E d) := by
  have k : H.Knows ⊤ (E.full (H.eye A)) {see (H.eye A) (-d.val) E.x} :=
    (Knows.of_le (E.ok_full (H.sense_eye A)) le_sup_right).earlier d.neg_mod (neg_nonpos.mpr d.nonneg)
  rw [kernel,dim_plus k,sub_sub_cancel]
  unfold delta
  rw [← H.move (E.ok.sup k.right) (Socket.id s) d.mod,
    ← H.move E.ok (Socket.id s) d.mod]
  simp [dim,width,Card.move,Card.full,Guard.move]

theorem tiny_ker_zero (tiny : G.Tiny d.val) (p : H.model.Pin o A)
    (h : d.run p = 0) : p = 0 := by
  obtain ⟨x,hx,rfl⟩ := H.rep_pin p
  rw [d.killed hx] at h
  exact hx.pin_eq_zero.mpr (h.trans ((Knows.refl h.ok).close (by trop)))
