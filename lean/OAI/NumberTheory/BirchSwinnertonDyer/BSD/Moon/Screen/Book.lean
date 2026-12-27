module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Test

/-! # Comparison by dimension shifting -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

variable {X : Land}

/--
A book of coefficient objects with cohomology functors,
each embedded (`i`) into another (`I`) with quotient (`J`),
all we need being:
* embedding short exact on tests (in sheaf sense);
* `I` injective on tests (even as a presheaf);
* dimension shift via δ (`I` acyclic).
-/
structure Book (X : Land) where
  Obj : Type 2
  S : Obj → Sheet X
  sep (F) : (S F).Sep
  I : Obj → Obj
  J : Obj → Obj
  i (F) : Path .id (S F) (S (I F))
  p (F) : Path .id (S (I F)) (S (J F))
  pair (F) : Pair (i F) (p F)
  H : Obj → ℕ → AddCommGrpCat.{1}
  gl (F) : H F 0 ≃+ (S F).sec .id
  δ (F) (n) : H (J F) n →+ H F (n+1)
  acyc (F n) : Subsingleton (H (I F) (n+1))
  onto (F n) : Function.Surjective (δ F n)
  exact (F) (x) : δ F 0 x = 0 ↔ gl _ x ∈ Set.range ((p F).app .id)
  inj (F n) : Function.Injective (δ F (n+1))

structure Page (X : Land) where
  book : Book X
  obj : book.Obj

namespace Page

variable (F : Page X)

def S := F.book.S F.obj

theorem sep : F.S.Sep := F.book.sep _

def I : Page X := ⟨_, F.book.I F.obj⟩

def J : Page X := ⟨_, F.book.J F.obj⟩

def i : Path .id F.S F.I.S := F.book.i _

def p : Path .id F.I.S F.J.S := F.book.p _

theorem pair : Pair F.i F.p := F.book.pair _

theorem fills : F.S.Fills := F.pair.fills F.J.sep

def H := F.book.H F.obj

def gl : F.H 0 ≃+ F.S.sec .id := F.book.gl _

def δ (n) : F.J.H n →+ F.H (n+1) := F.book.δ ..

theorem onto (n) : Function.Surjective (F.δ n) := F.book.onto _ _

theorem exact (x) : F.δ 0 x = 0 ↔ F.J.gl x ∈ Set.range (F.p.app .id) := F.book.exact ..

end Page

variable {F G K : Page X} {a b : Slide X}

/-- Lift of a path to the embedding and quotient. -/
structure Lift (u : Path a F.S G.S) where
  mid : Path a F.I.S G.I.S
  last : Path a F.J.S G.J.S
  left (T : Test X) (x) : mid.app T (F.i.app (T.post a) x) = G.i.app T (u.app T x)
  right (T : Test X) (x) : last.app T (F.p.app (T.post a) x) = G.p.app T (mid.app T x)

namespace Lift

theorem exists_lift (u : Path a F.S G.S) : Nonempty (Lift u) := by
  obtain ⟨m,h⟩ := F.pair.extend G.pair.soft (show Path a _ _ from u.seq G.i)
  obtain ⟨w,k⟩ := F.pair.desc G.J.fills (show Path a _ _ from m.seq G.p)
    (fun T x ↦ (congrArg (G.p.app T) (h T x)).trans (G.pair.zero T _))
  exact ⟨⟨m,w,h,k⟩⟩

def id : Lift (Path.id (F := F.S)) :=
  ⟨Path.id, Path.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

variable {u v : Path a F.S G.S} {w : Path b G.S K.S}

def sub (L : Lift u) (M : Lift v) : Lift (u - v) where
  mid := L.mid - M.mid
  last := L.last - M.last
  left T x := (congrArg₂ (· - ·) (L.left T x) (M.left T x)).trans (map_sub ..).symm
  right T x := (congrArg₂ (· - ·) (L.right T x) (M.right T x)).trans (map_sub ..).symm

def seq (L : Lift u) (M : Lift w) : Lift (u.seq w) where
  mid := L.mid.seq M.mid
  last := L.last.seq M.last
  left T x := (congrArg _ (L.left (T.post b) x)).trans (M.left T _)
  right T x := (congrArg _ (L.right (T.post b) x)).trans (M.right T _)

/-- Difference factors. -/
theorem factors (L M : Lift u) :
    ∃ q : Path a F.J.S G.I.S, L.last - M.last = q.seq G.p := by
  obtain ⟨q,h⟩ := F.pair.desc G.I.fills (L.mid - M.mid)
    (fun T x ↦ sub_eq_zero.mpr ((L.left T x).trans (M.left T x).symm))
  exact ⟨q, F.pair.epi.cancel G.J.sep
    (fun T x ↦ ((L.sub M).right T x).trans (congrArg _ (h T x).symm))⟩

end Lift

/-- Action of paths on cohomology, respecting composition and subtraction. -/
structure Action (X : Land) (n : ℕ) where
  t {F G : Page X} {a : Slide X} (u : Path a F.S G.S) : F.H n →+ G.H n
  id {F : Page X} (x : F.H n) : t Path.id x = x
  seq {F G K : Page X} {a b : Slide X} (u : Path a F.S G.S) (w : Path b G.S K.S) (x) :
    t (u.seq w) x = t w (t u x)
  sub {F G : Page X} {a : Slide X} (u v : Path a F.S G.S) (x) :
    t (u - v) x = t u x - t v x
  exact (F : Page X) : Function.Exact (t F.p) (F.δ n)

namespace Action

def glob (u : Path a F.S G.S) : F.H 0 →+ G.H 0 :=
  (G.gl.symm : _ →+ _).comp (u.global.comp F.gl)

theorem gl_glob (u : Path a F.S G.S) (x) : G.gl (glob u x) = u.global (F.gl x) :=
  G.gl.apply_symm_apply _

def base : Action X 0 where
  t := glob
  id {F} x := F.gl.injective ((gl_glob ..).trans (Path.global_id ..))
  seq {_ _ K _ _} u w x := by
    apply K.gl.injective
    rw [gl_glob, gl_glob, gl_glob, Path.global_seq]
  sub {_ G _} u v x := by
    apply G.gl.injective
    rw [map_sub, gl_glob, gl_glob, gl_glob]
    rfl
  exact F x := by
    rw [F.exact]
    constructor
    · rintro ⟨y,h⟩
      refine ⟨F.I.gl.symm y, F.J.gl.injective ?_⟩
      erw [gl_glob, F.I.gl.apply_symm_apply, Path.global_id]
      exact h
    · rintro ⟨x,rfl⟩
      rw [gl_glob, Path.global_id]
      exact ⟨_,rfl⟩

variable {n : ℕ} (A : Action X n) {u : Path a F.S G.S}

theorem zero (G : Page X) (x) : G.δ n (A.t G.p x) = 0 :=
  (A.exact G _).2 ⟨_,rfl⟩

theorem indep (L M : Lift u) (x) :
    G.δ n (A.t L.last x) = G.δ n (A.t M.last x) := by
  obtain ⟨q,h⟩ := L.factors M
  rw [← sub_eq_zero, ← map_sub, ← A.sub, h]
  exact (congrArg _ (A.seq q G.p x)).trans (A.zero ..)

theorem ker (L : Lift u) :
    (F.δ n).ker ≤ ((G.δ n).comp (A.t L.last)).ker := by
  intro x e
  obtain ⟨z,rfl⟩ := (A.exact F x).1 e
  have r : F.p.seq L.last = L.mid.seq G.p :=
    Path.ext (fun T w ↦ L.right T w)
  change G.δ n (A.t L.last (A.t F.p z)) = 0
  rw [← A.seq, r]
  exact (congrArg _ (A.seq L.mid G.p z)).trans (A.zero ..)

def t' (u : Path a F.S G.S) : F.H (n+1) →+ G.H (n+1) :=
  (F.δ n).liftOfSurjective (F.onto n) ⟨_, A.ker (Lift.exists_lift u).some⟩

theorem t'_δ (L : Lift u) (x) : A.t' u (F.δ n x) = G.δ n (A.t L.last x) := by
  unfold t'
  rw [AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
  exact A.indep _ L x

def step : Action X (n+1) where
  t := A.t'
  id {F} x := by
    obtain ⟨y,rfl⟩ := F.onto n x
    rw [A.t'_δ Lift.id]
    exact congrArg _ (A.id y)
  seq {F _ _ _ _} u w x := by
    obtain ⟨L⟩ := Lift.exists_lift u
    obtain ⟨M⟩ := Lift.exists_lift w
    obtain ⟨y,rfl⟩ := F.onto n x
    rw [A.t'_δ (L.seq M), A.t'_δ L, A.t'_δ M]
    exact congrArg _ (A.seq L.last M.last y)
  sub {F _ _} u v x := by
    obtain ⟨L⟩ := Lift.exists_lift u
    obtain ⟨M⟩ := Lift.exists_lift v
    obtain ⟨y,rfl⟩ := F.onto n x
    rw [A.t'_δ (L.sub M), A.t'_δ L, A.t'_δ M, ← map_sub]
    exact congrArg _ (A.sub L.last M.last y)
  exact F x := by
    constructor
    · intro e
      have i : Function.Injective (F.δ (n+1)) := F.book.inj _ _
      exact ⟨0, (map_zero _).trans (i ((map_zero _).trans e.symm))⟩
    · rintro ⟨y,rfl⟩
      have : y = 0 := (F.book.acyc _ n).allEq _ _
      rw [this, map_zero, map_zero]

end Action

def act : (n : ℕ) → Action X n
  | 0 => .base
  | n+1 => (act n).step

def transfer (n : ℕ) (u : Path a F.S G.S) := (act n).t u

theorem transfer_gl (u : Path a F.S G.S) (x) :
    G.gl (transfer 0 u x) = u.global (F.gl x) :=
  Action.gl_glob u x

theorem transfer_δ (n : ℕ) {u : Path a F.S G.S} (L : Lift u) (x) :
    transfer (n+1) u (F.δ n x) = G.δ n (transfer n L.last x) :=
  (act n).t'_δ L x

namespace Constant

variable {D : AddCommGrpCat.{1}} (c : Constant D F.S) (d : Constant D G.S)

def compare := (c.exists_id d G.sep G.fills).choose

theorem compare_pres : c.Pres d (c.compare d) := (c.exists_id d G.sep G.fills).choose_spec

theorem compare_compare (n) (x) :
    transfer n (d.compare c) (transfer n (c.compare d) x) = x := by
  have h : (c.compare d).seq (d.compare c) = Path.id :=
    ((c.compare_pres d).seq (d.compare_pres c)).uniq pres_id F.sep
  exact ((act n).seq _ _ _).symm.trans
    ((congrArg (fun u : Path .id F.S F.S ↦ transfer n u x) h).trans ((act n).id x))

/-- Comparison for constant coefficients. -/
def iso (n) : F.H n ≃+ G.H n where
  __ := transfer n (c.compare d)
  invFun := transfer n (d.compare c)
  left_inv := c.compare_compare d n
  right_inv := d.compare_compare c n

theorem iso_natural (n) {u : Path a F.S F.S} {v : Path a G.S G.S}
    (hu : c.Pres c u) (hv : d.Pres d v) (x) :
    c.iso d n (transfer n u x) = transfer n v (c.iso d n x) := by
  have h : u.seq (c.compare d) = (c.compare d).seq v :=
    (hu.seq (c.compare_pres d)).uniq ((c.compare_pres d).seq hv) G.sep
  exact ((act n).seq u _ _).symm.trans
    ((congrArg (fun w : Path a F.S G.S ↦ transfer n w x) h).trans
      ((act n).seq _ v x))

end Constant

end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
