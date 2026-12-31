module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Basis.Thread

/-!
# Vertex witnessing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open LatticeModifications

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {G : Graph} {J : Type} {m : Seal.Mode} {p : J → Price A.triCat}
  {q : J → Price B.triCat} {r : J → Price C.triCat} {v : G.Rep A.Obj} {k l : ℝ}

open DG.Brand

section
variable {X Y : Type} [SmallCategory X] [SmallCategory Y]

/-- A word-labelled isomorphism through a quiver. -/
structure Path (u v : G.Rep X) (t : G.Obj → Brand X) : Prop where
  fits : ∀ i, (t i).Fits (u.obj i) (v.obj i)
  natural {i j} (e : G.edge i j) : Across (t i) (t j) (u.map e) (v.map e)

namespace Path
variable {u v w : G.Rep X} {s t : G.Obj → Brand X}

def iso (a : Path u v s) : u ≅ v := Graph.Rep.isoMk (fun i => (a.fits i).iso)
  fun e => (a.natural e).comm

lemma ofIso (e : u ≅ v) : Path u v (fun i => sig (Graph.Rep.isoAt e i)) :=
  ⟨fun _ => Brand.fits _, fun h => (across _ _).mpr (e.hom.naturality h)⟩

lemma refl (u : G.Rep X) : Path u u (fun _ => 1) := ⟨fun _ => .refl _, fun _ => .refl _⟩

lemma symm (a : Path u v s) : Path v u (fun i => (s i)⁻¹) :=
  ⟨fun i => (a.fits i).symm, fun h => (a.natural h).symm⟩

lemma trans (a : Path u v s) (b : Path v w t) : Path u w (fun i => s i * t i) :=
  ⟨fun i => (a.fits i).trans (b.fits i), fun h => (a.natural h).trans (b.natural h)⟩


lemma post (a : Path u v s) (F : X ⥤ Y) :
    Path (u.post F) (v.post F) (fun i => Brand.map F (s i)) :=
  ⟨fun i => (a.fits i).map _, fun h => (a.natural h).map _⟩

end Path
end

section
omit [Stable A] [Stable B] [Stable C]

lemma nest (v : G.Rep A.Obj) (F : Enh A B) (H : Enh B C) :
    v.post (H.comp F).h = (v.post F.h).post H.h := by
  rw [H.comp_h]; rfl

lemma Path.push {v w : G.Rep A.Obj} {t} (a : Path v w t) (F : Enh A B) :
    Path (v.post F.h) (w.post F.h) (fun i => Brand.push F (t i)) := a.post F.h

lemma Path.vertex {F H : Enh A B} {w} (h : Fits w F H) (v : G.Rep A.Obj) :
    Path (v.post F.h) (v.post H.h) (fun i => Brand.vertex (v.obj i) w) :=
  ⟨fun _ => h.vertex _, fun _ => vertex_natural h _⟩

end

/-- A priced solution for sending one pack of generators to another
with pointwise witness. -/
structure Runner (p : J → Price A.triCat) (q : J → Price B.triCat) (k : ℝ)
    (v : G.Rep A.Obj) (y : G.Rep B.Obj) (F : Enh A B)
    (t : G.Obj → Brand B.Obj) : Prop where
  speed : Speed p q k F
  path : Path (v.post F.h) y t

namespace Runner

variable {y : G.Rep B.Obj} {F : Enh A B} {t : G.Obj → Brand B.Obj}

lemma post (a : Runner p q k v y F t) {D : Enh B C} (d : Speed q r 1 D) :
    Runner p r k v (y.post D.h) (D.comp F) (fun i => push D (t i)) :=
  ⟨a.speed.post d, by rw [nest]; exact a.path.push D⟩

end Runner

namespace Basis

variable (b : Basis m p v) (c : Rich m q)
include b c

variable {y : G.Rep B.Obj} {F F' : Enh A B} {t t' : G.Obj → Brand B.Obj}

/-- Uniqueness of priced solutions. -/
lemma compare (a : Runner p q k v y F t) (a' : Runner p q l v y F' t') :
    ∃ z, Fits z F F' ∧ ∀ i, vertex (v.obj i) z * t' i = t i := by
  have h := a.path.trans a'.path.symm
  obtain ⟨z,f,e⟩ := b.word c a.speed a'.speed _ h.fits (fun _ _ e => h.natural e)
  exact ⟨z,f, fun i => by rw [e]; exact inv_mul_cancel_right ..⟩

/-- To send one pack to another it suffices to solve after one display. -/
lemma solution (d : Rich m r)
    {D : Enh B C} (e : Speed q r 1 D)
    {H : Enh A C} {u : G.Obj → Brand C.Obj} (a : Runner p r k v (y.post D.h) H u) :
    ∃ F t, Runner p q k v y F t := by
  obtain ⟨F,s,⟨i⟩⟩ := b.lift c d e a.speed ⟨a.path.iso.symm⟩
  exact ⟨F, _, s, Path.ofIso i⟩

end Basis

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
