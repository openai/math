module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Trip
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Carried

/-! # Issue arithmetic tickets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
open Spike ED Poles ArithmeticGeometry.Langlands.Script Compiler
open scoped Scalar

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  {n : ℕ}

variable {C : Ac.{0}} [Abel C] [Scalar C] [Division] [TorsionData]
  [AddCommGroup V] {b : Board C (Fin n) P V} {D : Desk b}
  {s : Setup P V} {m : Motor D s.h n}

namespace Travel
variable {d : Ruler}

private abbrev Fleet (s : Setup P V) (D : Desk b) :=
  ∀ e c, s.Triggered (up (n := n) e) c → Coach D c

private def Reserved (m : Motor D s.h n) (f : Fleet s D) :
    Token P V → Stencil (Fin n) D.R → Prop
  | .scalar x, u => u.total = algebraMap K0 D.R x
  | .move i p, u => ∀ hi, u.total = (m.mv ⟨i,hi⟩).t p
  | .correction i p q, u => ∀ hi, u.total = (m.mv ⟨i,hi⟩).correction p q
  | .eval i v w g, u => ∀ hi, u.total = (m.ev ⟨i,hi⟩).eval v w g
  | .tag i p v w g, u => ∀ hi, u.total = m.tag ⟨i,hi⟩ p v w g
  | .x e c j, u => ∀ h hc, u = (f (down e h) c hc).x j
  | .z e c j, u => ∀ h hc, u = (f (down e h) c hc).z j
  | .inv e c, u => ∀ h hc, u = (f (down e h) c hc).inv
  | _, _ => True

variable [Nonempty (Fin n)]

omit [AddCommGroup V] in
private theorem vacant {t} : Ticket s D d t 0 :=
  ⟨.zero, Stencil.thin_zero.narrow, fun _ => Stencil.thin_zero⟩

section
omit [AddCommGroup V]

private theorem guard {t} {p : Prop}
    {q : Stencil (Fin n) D.R → p → Prop}
    (h : ∀ hp : p, ∃ u, Ticket s D d t u ∧ q u hp) :
    ∃ u, Ticket s D d t u ∧ ∀ hp, q u hp := by
  by_cases hp : p
  · obtain ⟨u,h1,h2⟩ := h hp
    exact ⟨u,h1,fun _ => h2⟩
  · exact ⟨0, vacant, fun x => (hp x).elim⟩

omit [Nonempty (Fin n)] in
private theorem pair {t : Token P V} {e : Bool ↪ Fin n} {q} {u}
    (hn : ¬ t.cab)
    (ht : charge s.h t = doublet (up e) q)
    (hu : D.Hem d (flat e q) u) :
    ∃ y, Ticket s D d t y ∧ y = u :=
  ⟨u, ⟨by rwa [fare_pair _ ht], (pair_hem hu false).narrow,
    fun h => (hn h).elim⟩, rfl⟩
end

variable [IsOrderedAddMonoid P]

section
omit [AddCommGroup V]

omit [Nonempty (Fin n)] in
private theorem axis {t} (i : Fin n) {w} {x}
    (ht : fare s.h n t = axial i w) (hx : D.Fine (axial i w) x) :
    ∃ u, Ticket s D d t u ∧ u.total = x := by
  obtain ⟨u,hu,he⟩ := hx.hem d
  have thin := (hu.onAxis (i := i) (by intro k hk; simp [hk])).thin
  exact ⟨u, ⟨by rwa [ht], thin.narrow, fun _ => thin⟩, he⟩

private theorem free {t} {x} (ht : charge s.h t = 0) (hx : D.Fine 0 x) :
    ∃ u, Ticket s D d t u ∧ u.total = x :=
  axis (w := 0) Classical.ofNonempty (by rw [map_zero, fare_zero _ ht])
    (by rwa [map_zero])

end

private theorem issue {f : Fleet s D} (hf : ∀ e c h, Carries m e d c (f e c h))
    (t : Token P V) : ∃ u, Ticket s D d t u ∧ Reserved m f t u := by
  cases t <;> simp only [Reserved]
  case scalar x => exact free rfl (Desk.Fine.of_neutral (.scalar x))
  case correction => exact guard (fun _ => free rfl (Desk.Carriage.correction_fine _ _ _))
  case move i p =>
    exact guard (fun hi => axis ⟨i,hi⟩ (fare_axial _ rfl) ((m.mv ⟨i,hi⟩).fine p))
  case eval i v w g =>
    refine guard (fun hi => axis ⟨i,hi⟩ ?_ ((m.ev ⟨i,hi⟩).fine v w g))
    rw [fare_axial _ (i := ⟨i,hi⟩) rfl, cover_strip]
  case tag i p v w g =>
    refine guard (fun hi => axis ⟨i,hi⟩ ?_ (m.tag_fine ⟨i,hi⟩ p v w g))
    rw [fare_axial _ (i := ⟨i,hi⟩) rfl, cover_box]
  case x e c j => exact guard (fun h => guard (fun hc =>
    pair (e := down e h) (fun k => k) rfl ((hf (down e h) c hc).x j)))
  case z e c j => exact guard (fun h => guard (fun hc =>
    pair (e := down e h) (fun k => k) rfl ((hf (down e h) c hc).z j)))
  case inv e c => exact guard (fun h => guard (fun hc =>
    pair (e := down e h) (fun k => k) rfl (hf (down e h) c hc).inv))
  all_goals exact ⟨0,vacant,trivial⟩

end Travel

theorem travel [Measured C] [Module Torsion.P V] [IsOrderedAddMonoid P]
    (hb : b.Valid s.h) (hn : 0 < n)
    (book : ∀ e c, s.Triggered (up e) c → Bookable b e c)
    (m : Motor D s.h n) (d : Ruler) :
    ∃ r, Trip s m d r := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  choose f hf using fun e c hc => carries m e hb d (book e c hc)
  choose r ticket hr using Travel.issue hf
  refine ⟨r, ticket, fun x => hr (.scalar x),
    fun i h p => hr (.move i p) h, fun i h p q => hr (.correction i p q) h,
    fun i h v w g => hr (.eval i v w g) h, fun i h p v w g => hr (.tag i p v w g) h, ?_⟩
  intro e c hc
  have ok : ∀ i, up e i < n := fun i => (e i).isLt
  have eq : readCoach r e c = f e c hc :=
    congr (congr (congrArg Coach.mk
      (funext fun j => hr (.x (up e) c j) ok hc))
      (funext fun j => hr (.z (up e) c j) ok hc))
      (hr (.inv (up e) c) ok hc)
  rw [eq]
  exact hf _ _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
