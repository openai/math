module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Press
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Imprint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Heated
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Stars
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Swig

/-!
# Binding the book to a meromorphic oven
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct


open Studio Oven Function
open scoped Classical

namespace Press

variable {E : Point} {W : Nominal E.R} {B : Album W} (P : Press B)

abbrev mode : P.Kind → Mode
  | .laurent => .laurent
  | .disk _ => .disk

end Press

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {S : Stage K}

structure Codex (B : Album S.nominal) where
  A : Affix S.F B
  fine : A.Illustrated
  primed : S.Primed
  I : Finset ℕ
  z : ℕ
  perm : z ∈ I
  P : Press B
  large : Cardinal.mk (S.F P.M).A ≤ P.size

namespace Codex

variable {B : Album S.nominal} (r : Codex B)

@[instance_reducible]
def F : Oven K where
  I := r.I
  z := r.z
  perm := r.perm
  v := r.P.v
  v' := r.P.other.choose
  other := r.P.other.choose_spec
  E := S.E
  F := S.F r.P.M
  p := S.P
  b := S.b
  pos := r.primed.pos
  k := S.k _
  loom := r.primed.loom _
  boost := r.primed.boost _
  polished := r.primed.polished _
  invoice := r.primed.invoice _
  u := r.P.u
  late := r.P.late
  size := r.P.size
  big := r.large
  T := r.P.T

variable {X Y : Test}

private theorem axes {s : Finset ℕ} {d} (p : Pegs K s d) : d.axes ⊆ s := by
  induction p with
  | zero => simp
  | cons hi _ _ h => exact Twist.axes_add_subset (tack_axes _ hi) h

private def reader (X : Test) (w : r.F.Row X.face) : r.F.Reader where
  face := X.face
  row := w
  root := X.root
  cut := r.A.cut X
  Z := r.A.Z r.P.M X
  port := r.A.port r.P.M X
  C := B.curve r.P.M X
  fil := B.fil r.P.M X
  stamp := r.A.stamp r.P.M X
  lit := r.fine.on _ _
  joins := r.fine.joined _ _
  full := r.P.lfull X
  fin := by rw [r.fine.cut]; exact (forest_cut X).finite
  nn := by rw [r.fine.cut]; exact fun _ h => (forest_cut X).nonneg h
  fresh := by
    intro d p
    rw [r.fine.cut]
    have hd : r.F.Ready X.face d := by
      simpa using (r.F.ready_zero w.sub).plus (axes p)
    exact r.F.fresh hd (forest_cut X).finite (r.F.loom.reg (forest_cut X))
      (fun _ h => cut_axes h)

private def link (u : r.F.Row X.face) (w : r.F.Row Y.face) (p : X ≤ Y) :
    (r.reader Y w).Link (r.reader X u) where
  sub := p.1.1
  f := B.plain r.P.M p
  α := r.A.plain r.P.M p
  sync := r.fine.plain_sync _ _
  converts := r.fine.converts _ p
  fits v := r.fine.fits _ p v

/-- Both Laurent and disk reading, relative to a test. -/
@[no_expose] def look (b : r.P.Kind) (X : Test) (w : r.F.Row X.face) :
    r.F.folio (r.P.mode b) X.face →ₗ[r.P.target.R] r.P.sky X :=
  (r.reader X w).taste _

variable (b : r.P.Kind)

theorem range (X w) : (r.look b X w).range = r.P.basin b X := by
  cases b
  · exact (r.reader X w).range .laurent
  · exact (r.reader X w).range .disk

theorem send (u : r.F.Row X.face) (w : r.F.Row Y.face) (p : X ≤ Y)
    {x} (m n) :
    r.P.plain p (r.look b Y w ⟨x,m⟩) = r.look b X u ⟨x,n⟩ :=
  (r.link u w p).tasting (r.P.mode b) ..

theorem noisy (w) (x) {a : ℝ} (ha : 0 ≤ a) (hx : x.val ∈ r.F.page X.face a) :
    r.look b X w x = 0 ↔ x.val ∈ r.F.noise X (r.F.spray X.face a) := by
  rw [noise,← r.fine.cut]
  exact (r.reader X w).taste_zero _ _ ha hx

theorem zero (X w x) : r.look b X w x = 0 ↔ r.F.Hush X x.val := by
  constructor
  · intro h
    obtain ⟨a,ha,hx⟩ := r.F.pages x.prop
    exact ⟨a,Mode.nn ha,hx,(r.noisy _ _ _ (Mode.nn ha) hx).mp h⟩
  · rintro ⟨a,ha,hx,n⟩
    exact (r.noisy _ _ _ ha hx).mpr n

private theorem base_eq (u : r.F.Row X.face) :
    B.nomL r.P.M X r.P.v =
      ((B.curve _ X).ev _).comp (r.reader X u).initialGlob := by
  have e : B.nom r.P.M X = (r.reader X u).initialGlob :=
    LinearMap.ext fun x => (r.fine.on _ _).mono
      ((r.fine.opens _ _ x).trans ((r.reader X u).first x).symm)
  rw [Album.nomL,e]
  rfl

abbrev title : r.P.seed →ₗ[r.P.target.R] r.F.Y := r.F.title

theorem first (X u y h) :
    r.look b X u ⟨r.title y,h⟩ = r.P.emit X (B.nomL ..) y := by
  rw [r.base_eq u]
  exact (r.reader X u).taste_title (r.P.mode b) y h

theorem stock (api : Point.Completion) (M v) :
    ∃ s, Runs B M v s ∧ Cardinal.mk (S.F M).A ≤ s.size := by
  obtain ⟨κ,h⟩ := runs_large B M v
  obtain ⟨s,g⟩ := Stock.large api S.E (max κ (Cardinal.mk (S.F M).A))
  obtain ⟨u,w⟩ := max_le_iff.mp g
  exact ⟨s,h s u,w⟩

def bind (api : Point.Completion)
    {A : Affix S.F B} {L : B.Library}
    (p : S.Primed) (g : A.Illustrated) (w : S.nominal.Scale) (l : L.Book)
    {M : Coef} {a : Dye M}
    {T H} (scene : Scene T H) (good : a.Good T)
    (v : VPlace) (h) (pos : 0 < h) (le : h ≤ H)
    (I : Finset ℕ) (z : ℕ) (perm : z ∈ I) : Codex B where
  A := A
  fine := g
  primed := p
  I := I
  z := z
  perm := perm
  P := {
    (stock (B:=B) api M v).choose with
    M := M
    a := a
    S := T
    horizon := H
    scene := scene
    good := good
    h := h
    pos := pos
    le := le
    v := v
    other := by have := vplace_nontrivial; exact exists_ne _
    L := L
    book := l
    cont q := (g.shift_sync good.toAction q).awake v
    scale := w
    wfull := (stock (B:=B) api M v).choose_spec.1.wfull
    lfull := (stock (B:=B) api M v).choose_spec.1.lfull
  }
  large := (stock (B:=B) api M v).choose_spec.2

end Codex
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
