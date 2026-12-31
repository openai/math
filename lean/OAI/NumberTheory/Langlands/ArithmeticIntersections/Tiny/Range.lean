module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Recipe.Seen
public import OAI.NumberTheory.Langlands.BT.Limit

/-! # Smaller sites contain seen points -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

theorem Recipe.ref_small (p : Recipe P i) (j : P.Ix i) (A) :
    (p.small j).has (j.ref A) :=
  (p.dish _).in_small (p.ref _ _) _

theorem Recipe.Cooked.small {p : Recipe P i} {a : P.Table} {x : P.Data i a} (hc : p.Cooked x) :
    ∀ᶠ j in P.big i, (p.small j).has (x j) := by
  rw [eventually_big]
  filter_upwards [hc] with r hr
  exact (p.dish r).in_small hr

namespace Slice

variable {H : Receiver R i} {sub : ∀ j : P.Ix i, j.src.Subsys} (s : Slice H sub)

theorem in_range (e) {a A} (ha : H.rows.Rep a A)
    (x : ∀ r, (seed e r).src (a r)) {z}
    (hx : ((H.lim e).row ha).Strong (fun r => H.f _ (x r)) z)
    (hm : ∀ᶠ r in P.V.f, (sub _).has (x r)) :
    ∃ z', s.inc e z' = z := by
  classical
  let x' (r) : (sub (seed e r)).system (a r) :=
    if h : (sub _).has (x r) then ⟨x r,h⟩ else 0
  obtain ⟨_,_,he⟩ := (s.strong e ha x' z).mp (hx.congr (by
    filter_upwards [hm] with r hr
    unfold x'
    erw [dite_eq_left hr]
    rfl))
  exact ⟨_,he⟩

theorem sees {p : Recipe P i} (s : Slice H p.small) {A} {u : H.Points A}
    (hu : p.Seen H u) : ∃ u' : ∀ e, s.site e A, (fun e => s.inc e (u' e)) = u := by
  obtain ⟨a,ha,x,hc,hx⟩ := hu
  have hm e := (seed_tendsto e).eventually hc.small
  choose u' hu' using fun e =>
    s.in_range e (H.row_rep ha) (fun r => x (seed e r)) (hx e) (hm e)
  exact ⟨u', funext hu'⟩

end Slice

theorem pure_of_embedding {S T : LMS C} [T.Pure] (emb : S.Embedding T) : S.Pure := by
  constructor
  intro A x hx
  unfold Centered
  rw [← emb.dist_map (S.mul x x), ← emb.dist_map x, emb.map_mul,
    emb.map_zero, emb.map_zero]
  exact Pure.centered (emb x) ((emb.rk_map x).trans hx)

theorem rx_agrees {D : Console R i} {H : D.Playback}
    {a A} {ha : R.Rep a A} {x u z}
    (hr : H.receiver.Rx ha x u) (hl : D.Link ha x z) : D.d.Rel z u := by
  obtain ⟨v,hv,hz⟩ := H.link_iff.mp hl
  have : v = u := funext fun e => (hv e).rep.unique (hr e).rep
  exact this ▸ hz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
