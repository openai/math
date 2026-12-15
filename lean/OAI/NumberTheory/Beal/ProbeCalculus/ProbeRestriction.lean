module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeTap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Probe
open World
variable {P Q : Probe L I X}
@[simp] theorem res_self (P : Probe L I X) : P.res I = P :=
  mk_rep P

theorem res_res (P : Probe L I X) (h : J ≤ I) (k : K ≤ J) :
    (P.res J).res K = P.res K := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_res _ h, ← mk_res _ k, ← mk_res _ (k.trans h)]

theorem res_mono (h : J ≤ I) (hle : P ≤ Q) : P.res J ≤ Q.res J := by
  rw [le_iff]
  intro W x
  rw [has_res h, has_res h]
  exact fun hx => ⟨hx.1,hx.2.mono hle⟩

theorem res_tapSeq (s : ι → Plane) (h : J ≤ I) :
    (tapSeq s : Probe L I X).res J = tapSeq s :=
  (mk_res (Raw.tap s) h).symm

theorem res_tap (a : Plane) (h : J ≤ I) :
    (tap a : Probe L I X).res J = tap a := res_tapSeq _ h

variable [Costs]

theorem defect_res_le (P Q : Probe L I X) (h : J ≤ I) :
    (P.res J).defect (Q.res J) ≤ P.defect Q := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  obtain ⟨Q,rfl⟩ := mk_surjective Q
  rw [← mk_res _ h, ← mk_res _ h, defect_mk]
  exact Ctx.inc_le_defect ((Q.typed_port J).mono (fun _ ht => ht.mono h)) (Q.supplies_port J)

theorem res_sup (P Q : Probe L I X) (h : J ≤ I) :
    (P ⊔ Q).res J = P.res J ⊔ Q.res J := by
  refine ext fun W x => ?_
  rw [has_res h, has_sup, has_sup, has_res h, has_res h]
  tauto

theorem res_shiftSeq (P : Probe L I X) (s : ι → Plane) (h : J ≤ I) :
    (P.shiftSeq s).res J = (P.res J).shiftSeq s := by
  obtain ⟨P,rfl⟩ := mk_surjective P
  rw [← mk_shift, ← mk_res _ h, ← mk_res _ h, mk_shift]

theorem res_shift (P : Probe L I X) (a : Plane) (h : J ≤ I) :
    (P.shift a).res J = (P.res J).shift a := res_shiftSeq P _ h

theorem res_ask (P : Probe L I X) (Q : Probe L I Y) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (P.ask Q f).res J = (P.res J).ask (Q.res J) f := by
  refine ext fun W x => ?_
  rw [has_res h, has_ask le_rfl, has_ask le_rfl, has_res h, has_res h]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩, h.1.send _, h.2.2⟩,
    fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f := by
  rw [pull, res_ask _ _ _ h, res_tap _ h]
  rfl

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
