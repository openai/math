module
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies
public import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# A triangular prism for diagonal transport

Diagram:

    E  --f-->  C  --T-->  C'
    |          |          |
  H |    s   L |    σ   R |
    V          V          V
    N  --g-->  D  --B-->  D'

and triangles `t` and `b` identifying the composites with given F and G.
The prism (`Fits`) says a given square for F and G is coherent with s,σ,t,b.
We build such a square, including monoidal compatibility. We also show
how the compatibilities of links for the five faces interact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage}
variable {E N C' D' : Stage} {ρ : κ → ι}
variable {T : Transport C C'} {B : Transport D D'}
variable {H : AddFun E N} {L : ∀ j, AddFun (C (ρ j)) (D j)} {R : AddFun C' D'}
variable {f : ∀ i, AddFun E (C i)} {F : AddFun E C'}
variable {g : ∀ j, AddFun N (D j)} {G : AddFun N D'}
variable (σ : Square ρ L R T B) (t : T.Accompanies F f) (b : B.Accompanies G g)
variable (s : ∀ j, AddFun.Square H (L j) (f (ρ j)) (g j))

/-- Postcomposition along a square. -/
def post : B.Accompanies (R.comp F) (fun j => (L j).comp (f (ρ j))) where
  app X := σ.bottom (fun j => (L j).root _) (R.root _) (t.app X)
  rel_map {X Y} v := by
    have h Z := σ.compat_bottom (fun j => (L j).root _) (R.root _) (t.app Z)
    exact ((h X).relHom (h Y) (t.rel_map v) (fun j => (L j).root_rel_map _)).mp
      (R.root_rel_map (F.map v))

theorem compat_post (X : E.Obj) :
    σ.Compat (fun j => (L j).root _) (R.root _) (t.app X) ((σ.post t).app X) :=
  σ.compat_bottom (fun j => (L j).root _) (R.root _) (t.app X)

structure Fits (S : AddFun.Square H R F G) : Prop where
  rel (X : E.Obj) :
    ((σ.post t).app X).relIso ((b.pre H).app X) (fun j => (s j).app X) (S.app X)

def outer : AddFun.Square H R F G :=
  ⟨(σ.post t).mapIso (b.pre H) fun j => (s j).toNatIso⟩

theorem fits_outer : σ.Fits t b s (σ.outer t b s) :=
  ⟨(σ.post t).rel_mapIso_app (b.pre H) (fun j => (s j).toNatIso)⟩

section
variable {σ t b s}
theorem Fits.outer_eq {S} (h : σ.Fits t b s S) : σ.outer t b s = S :=
  AddFun.Square.ext (funext fun X => (h.rel X).eq)

variable {S : AddFun.Square H R F G}
variable {X : E.Obj} {Y : N.Obj} {A : ∀ i, (C i).Obj} {D₀ : ∀ j, (D j).Obj}
variable {x : C'.Obj} {y : D'.Obj}
variable {k : H.Link X Y} {l : ∀ j, (L j).Link (A (ρ j)) (D₀ j)} {r : R.Link x y}
variable {i : ∀ z, (f z).Link X (A z)} {p : F.Link X x} {m : T.Link A x}
variable {o : ∀ j, (g j).Link Y (D₀ j)} {q : G.Link Y y} {n : B.Link D₀ y}

private theorem comp_aux {U V W : Stage} {a : U.Obj} {c : V.Obj} {d : W.Obj}
    {I : AddFun U V} {J : AddFun V W} (p : I.Link a c) (r : J.Link c d) :
    (J.root _).relIso r p.iso (r.comp p).iso := by
  rw [AddFun.Link.comp_iso, ← r.root_change]
  exact (J.root_rel_mapIso p.iso).trans ((J.root _).rel_change r)

theorem post_compat (ht : t.Compat i p m) (hr : σ.Compat l r m n) :
    (σ.post t).Compat (fun j => (l j).comp (i (ρ j))) (r.comp p) n :=
  ((σ.compat_post t X).relIso hr ht.rel (fun _ => comp_aux _ _)).mp (comp_aux _ _)

theorem Fits.outer_iff_right (h : σ.Fits t b s S)
    (hs : ∀ j, (s j).Compat k (l j) (i (ρ j)) (o j))
    (ht : t.Compat i p m) (hb : b.Compat o q n) :
    S.Compat k r p q ↔ σ.Compat l r m n := by
  have hc : (σ.post t).Compat (fun j => (l j).comp (i (ρ j)))
      ((q.comp k).pull S.toNatIso) n := by
    rw [funext fun j => (hs j).eq]
    exact (h.rel X).trans (hb.pre k).rel
  constructor
  · intro hr
    rw [← hr.eq] at hc
    exact hc.bottom_unique (post_compat ht (σ.compat_bottom l r m)) ▸ σ.compat_bottom l r m
  · intro hr
    exact (post_compat ht hr).right_unique hc

theorem Fits.bottom (h : σ.Fits t b s S)
    (hs : ∀ j, (s j).Compat k (l j) (i (ρ j)) (o j))
    (ht : t.Compat i p m) (hr : σ.Compat l r m n) (hS : S.Compat k r p q) :
    b.Compat o q n := by
  have hr' := (h.outer_iff_right hs ht (b.compat_link o q)).mp hS
  rw [hr.bottom_unique hr']
  exact b.compat_link o q

end

section

variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [E.Tensor] [C'.Tensor] [D'.Tensor]
variable [∀ i, (f i).Monoidal] [F.Monoidal] [∀ j, (L j).Monoidal] [R.Monoidal]
variable [T.Monoidal] [B.Monoidal]

private theorem tens_aux {U V : Stage} [U.Tensor] [V.Tensor] (J : AddFun U V)
    [J.Monoidal] (X Y : U.Obj) :
    (J.root X).tens (J.root Y) = ⟨J.tensIso X Y⟩ := by
  apply AddFun.Link.ext
  change (J.tensIso X Y).trans ((Iso.refl _).tens (Iso.refl _)) = J.tensIso X Y
  rw [Iso.refl_tens_refl, Iso.trans_refl]

variable {σ t b}

theorem IsMonoidal.post (h : σ.IsMonoidal) (ht : t.IsMonoidal) : (σ.post t).IsMonoidal where
  rel_unit := (post_compat ht.unit h.unit).rel
  rel_tens X Y := by
    have hr := h.tens (σ.compat_post t X) (σ.compat_post t Y)
    have hw := ht.tens (t.compat_app X) (t.compat_app Y)
    simp only [tens_aux] at hr hw
    exact (post_compat hw hr).rel

variable [N.Tensor] [H.Monoidal] [∀ j, (g j).Monoidal] [G.Monoidal]

theorem IsMonoidal.outer (h : σ.IsMonoidal) (ht : t.IsMonoidal) (hb : b.IsMonoidal)
    (hs : ∀ j, (s j).IsMonoidal) :
    (σ.outer t b s).IsMonoidal :=
  (h.post ht).mapIso (hb.pre H) hs

end
end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
