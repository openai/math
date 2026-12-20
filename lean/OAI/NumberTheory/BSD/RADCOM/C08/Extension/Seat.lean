module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Anchor
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.Pencil.Lattice
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.MapAdd

namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here] [D.Linear KB]
variable {G : QGroup} {T : Tower} [T.Laws]
variable {L : Joint U W D} {p : Loom L G}
variable {x : ℕ} {K : ZSeq G ι → Pen T D.C} {A : HMat ℕ → Part L}

/-- Recovering exactness from lifting of sections. -/
theorem seat
    (h : Anchor x K A) (hp : p.Sound) (X : HMat ℕ → D.C.Ob)
    (lift : ∀ {u : HMat ℕ}, u.Width {x} → p.lifts (A u) (fun z => (K z).obj u) (X u)) :
    ∃ F, p.Seated x K A F ∧ F.obj = X := by
  have h₁ := h.unary 1
  have width {u} : u ∈ (K 1).dom → u.Width {x} := h₁.mem_iff.mp
  let V := (K 1).gen.tensL p.base
  let F := V.form X
  have ve : V.Ex := (h₁.toEx.pushT D.η).tensL p.base.flat
  have vl : V.Linear := (h₁.toLinear.pushT D.η).tensL _
  have wire {u v s} (hu : u ∈ (K 1).dom) (hv : v ∈ (K 1).dom) (hs : s ∈ T.H (v-u)) :
      Loom.Wired (A u) (fun z => (K z).obj u) (A v) (fun z => (K z).obj v)
        ((K 1).map u v s) :=
    ⟨(K 1).map_on .., h.graph (width hu) (width hv) hs⟩
  have r : V.Realizes X := {
    bundle hu := hp.bundle (lift (width hu))
    obj hu := by
      rw [hp.eta (lift (width hu)), ← (h.placed (width hu)).eta 1]
      rfl
    integral hu hv hs :=
      hp.wire (lift (width hu)) (lift (width hv)) (wire hu hv hs) }
  refine ⟨F,
    ⟨⟨⟨?_, r.linear vl, r.bun, h₁.dom⟩, h₁.supp⟩, fun hu => lift hu,
      fun hu hv _ hs => r.map (h₁.mem hu) (h₁.mem hv) hs⟩, rfl⟩
  have act : F.Act := r.act ve.toAct
  refine Pen.ex_iff.mpr ⟨ve.toDomain, act, ?_⟩
  intro u d s t hu hd step pen
  have hv := h₁.toDomain.add_step hu hd step
  have hw := h₁.toDomain.add_step hv hd step
  have old := h₁.toEx.exAt hu hd step pen
  have gen := (r.ex_gen ve).exAt hu hd step pen
  refine r.bun.exAt hu hw gen ?_ ?_
  · have rank := D.r_shortExact old
    have deg := D.d_shortExact old
    rw [Pen.tgt_col, Pen.src_col, Pen.tgt_row, D.r_plus] at rank
    rw [Pen.tgt_col, Pen.src_col, Pen.tgt_row, D.d_plus] at deg
    have degree {v} (h : v ∈ (K 1).dom) :
        D.d ((V.form X).obj v) = p.bill (D.r ((K 1).obj v)) (D.d ((K 1).obj v)) :=
      hp.degree (lift (width h))
    rw [degree hu, degree hv, degree hw]
    unfold Loom.bill
    linear_combination (D.d p.slot) * rank + (p.ρ * p.profile.comass) * deg
  · have ht := pen.right_at (u+d)
    have hs := pen.left_at (u+d)
    have e := old.epi
    rw [Pen.row, ← h₁.toAct.map_neg hv hw ht] at e
    change (F.row u d s t).Epi
    rw [Pen.row, ← act.map_neg hv hw ht]
    have arr {s'} (h' : s' ∈ T.H (u+d+d-(u+d))) :
        p.Arrow (X (u+d)) (X (u+d+d))
          ((K 1).map (u+d) (u+d+d) s') (F.map (u+d) (u+d+d) s') :=
      ⟨F.map_on .., r.map hv hw h'⟩
    have ht' := (T.H _).neg_mem ht
    exact hp.epi (lift (width hv)) (lift (width hw))
      (wire hv hw ht') (wire hv hw hs) e (arr ht') (arr hs)

theorem seatNeutral [D.Here] [FreeUl U] [Pack.Theory.{u}] (h : Anchor x K A) :
    ∃ J : Pen T D.C, Unary x J ∧ J.obj = (fun u => (A u).tgt) ∧
      ∀ {u v : HMat ℕ}, u.Width {x} → v.Width {x} → ∀ {s}, s ∈ T.H (v-u) →
        D.η.arr (J.map u v s) = D.η.arr ((K 1).map u v s) := by
  have h₁ := h.unary 1
  have width {u} : u ∈ (K 1).dom → u.Width {x} := h₁.mem_iff.mp
  let V := (K 1).gen
  let X u := (A u).tgt
  let J := V.form X
  have r : V.Realizes X := {
    bundle _ := Pack.bundle _
    obj hu := ((h.placed (width hu)).eta 1).symm
    integral hu hv hs := (h.graph (width hu) (width hv) hs).integral }
  have neutral : J.All D.Neutral :=
    fun _ hu => (h.placed (width hu)).nl.neutral
  have ex := Pen.neutral_ex neutral (r.ex_gen (h₁.toEx.pushT D.η))
  exact ⟨J, ⟨⟨ex, r.linear (h₁.toLinear.pushT D.η), r.bun, h₁.dom⟩, h₁.supp⟩, rfl,
    fun hu hv _ hs => r.map (h₁.mem hu) (h₁.mem hv) hs⟩

end

public theorem seatTheory [Pack.Theory.{u}] : SeatTheory.{u} where
  seat h _ hp X lift := seat h hp X lift
  neutral := seatNeutral

end OAI.NumberTheory.BSD.RADCOM.Renew
