module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Exhibit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Square
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Align

/-! Positive sensors along pencils. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications _root_.Filter Probe

open scoped Ac

variable {ι σ : Type} [Fintype σ] {U : Studio ι} {b : ℕ} {L : Lab ι} {c : Seal.Mode}
  {d : σ → ℕ} {s : Lab.Stencil σ ι}
  {v : U.seed.Obj} {X} {u : ((U.stage L).gen c).obj v ⟶ X}
  {P : U.test.Pencil d s} {ok : Line ℚ d → Prop}
  {k : ∀ t, Sb ((U.film P).obj v t)}

def Records (P : U.test.Pencil d s) (v : U.seed.Obj)
    (u : ((U.stage L).gen c).obj v ⟶ X)
    (ok : Line ℚ d → Prop) (k : ∀ t, Sb ((U.film P).obj v t)) :=
  ∀ {Y : Mint U.heart} {a}, Y.Good a → ∀ (m : U.Sightline L c Y) t h, ok t →
    Reads Y ((U.seen L c Y (P.f.obj t)).map u) (k t) (m.iso v _ h)

omit [Fintype σ] in
private theorem nat {M : Metal} {C : DGCat.{0}} {G : Graph}
    {R : Roll G (Line ℚ d) M.C.Obj} {j : Light C M d} {g : G.Rep C.Obj}
    (x : Light.Frame j R g) {i k} (e : G.edge i k) (t) (l : R.live i t) (m : R.live k t) :
    (j.trace t).map (g.map e) ≫ (x.iso k t m).hom = (x.iso i t l).hom ≫ R.stroke e t :=
  x.naturality e t l m

theorem On.edge [CanvasLaw] {C : DGCat.{0}} [Stable C] {p} {H : Heart}
    {Y : Mint H} {a r} (y : Y.Good a)
    {G : Graph} {g : G.Rep C.Obj} {j : Light C Y.metal d}
    (sh : Light.Shines j L s p r) (cov : s.Covers L)
    {R : Roll G (Line ℚ d) H.C} {x : Light.Frame j (R.post Y.up) g}
    {v v'} {k k'} {ok ok'} {X Z} {u : g.obj v ⟶ X} {u' : g.obj v' ⟶ Z}
    (h : On x v u ok k) (h' : On x v' u' ok' k') (e : G.edge v v')
    (hi : ∀ᶠ t in probeHigh d, R.live v t ∧ ok t ∧
      R.live v' t ∧ ok' t ∧
      Mor.push (R.stroke e t) (k t) ≤ k' t) :
    ∃! a, u ≫ a = g.map e ≫ u' := by
  refine square sh y.metal cov (hi.mono ?_)
  rintro t ⟨l,o,l',o',le⟩
  have r := h t l o
  have r' := h' t l' o'
  exact ⟨r.pours y,(r'.pours y).tgt,r.square r' (nat x e t l l') le⟩

variable [CanvasLaw]

theorem Records.on (h : Records P v u ok k) {Y : Mint U.heart} {a}
    (y : Y.Good a) (m : U.Sightline L c Y) : On (m.frame P) v u ok k :=
  fun t l o => Align.trans (Align.nat u (U.lampTrace L c Y P t)) (h y m t l o)

theorem Records.exhibits (h : Records P v u ok k) (hv : U.Valid L b) :
    Exhibits (H := U.heart) L s ((U.stage L).sec c).P.price 1
      ((U.stage L).gen c) (U.film P) v u ok k := by
  intro Y a y
  obtain ⟨m⟩ := hv.sightline c y
  rw [one_mul]
  exact ⟨_,hv.shines c y P, _, h.on y m⟩

theorem Records.edge (h : Records P v u ok k)
    {v' : U.seed.Obj} {X'} {u' : ((U.stage L).gen c).obj v' ⟶ X'}
    {ok' : Line ℚ d → Prop} {k' : ∀ t, Sb ((U.film P).obj v' t)}
    (h' : Records P v' u' ok' k')
    (hv : U.Valid L b) (cov : s.Covers L) (e : U.seed.edge v v')
    (hi : ∀ᶠ t in probeHigh d, (U.film P).live v t ∧ ok t ∧
      (U.film P).live v' t ∧ ok' t ∧
      Mor.push ((U.film P).stroke e t) (k t) ≤ k' t) :
    ∃! a, u ≫ a = ((U.stage L).gen c).map e ≫ u' := by
  obtain ⟨Y,m⟩ := MintLaw.rich U.heart
  have y := m.toGood
  obtain ⟨x⟩ := hv.sightline c y
  exact On.edge y (hv.shines c y P) cov (h.on y x) (h'.on y x) e hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
