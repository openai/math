module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job.JobNet

/-!
# Portraits

Identify representations on the job net (before root-tier haze),
their link actions and paintings. After haze, a readable factorization
commutes with these actions and extends to the rigged marker.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
open _root_.CategoryTheory CategoryTheory P2 Log Short Net
open scoped NNReal
variable {α β γ I : Type} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {b : Budget α} (C : Catalog R M n)
    (j : Job R M n b I Φ) [Fintype I] [LinearOrder I]
    (L : ℝ≥0)


variable {K K' J : Type} (B : Walls α K)

abbrev Face := ∀ i : j.net.Pt, i.hall R B
variable {B}

structure Portrait (x : Face j B) where
  paint (i) : Paint (x i)
  hike (e : j.net.Link) : e.gate.obj (x e.src) ⟶ x e.tgt
  d {D} (h : j.Wide D) : x (j.here h) ⟶ x (j.here h)
  bg (a : BrushAll ∅ j.O j.O) {D} (h : j.Wide D) : x (j.here h) ⟶ x (j.here h)

variable {L j} {X : j.net.Gallery R B}

structure Fits (m : Mural (j.ears L) X) (p : Portrait j (B:=B) X.val) : Prop where
  bright (i w) : (m.paint i w).Bright (p.paint i) (.refl _)
  hike (e) : j.Rest e → X.act e = p.hike e
  d {D} (h : j.Wide D) : X.act (j.hit h) = p.d h
  bg (a) {D} (h : j.Wide D) : X.act (j.tap a h) = p.bg a h

variable {x : Face j B} {B' : Walls α K'} {A : Walls α J}
    {x' : Face j B'} (k : Fork B B' A)

abbrev faceProd (x : Face j B) (x' : Face j B') : Face j A :=
  fun i => (Seen.tensor (k.here i)).obj (x i) (x' i)

def Portrait.times (p : Portrait j x) (p' : Portrait j x') :
    Portrait j (faceProd k x x') where
  paint i := (p.paint i).times (k.here i) (p'.paint i)
  hike e := (Seen.tensor (k.here e.tgt)).map (p.hike e) (p'.hike e)
  d h := (Seen.tensor (k.here (j.here h))).map (p.d h) (p'.d h)
  bg a _ h := (Seen.tensor (k.here (j.here h))).map (p.bg a h) (p'.bg a h)

variable {m : Mural (j.ears L) X} {p q : Portrait j (B:=B) X.val}
    {X' : j.net.Gallery R B'} {m' : Mural (j.ears L) X'} {p' : Portrait j (B:=B') X'.val}

omit [Fintype I] [LinearOrder I] in
lemma Fits.times [Fintype I] [LinearOrder I] {L : ℝ≥0} {K K' J : Type} {B : Walls α K}
    {X : j.net.Gallery R B} {B' : Walls α K'} {A : Walls α J} (k : Fork B B' A)
    {m : Mural (j.ears L) X} {p : Portrait j (B := B) X.val} {X' : j.net.Gallery R B'}
    {m' : Mural (j.ears L) X'} {p' : Portrait j (B := B') X'.val}
    (f : Fits m p) (g : Fits m' p') :
    Fits (m.times k m') (p.times k p') := by
  constructor
  · intro i w
    have hid : (Seen.tensor (k.here i)).iso (.refl (i.there.obj X)) (.refl (i.there.obj X')) = .refl _ :=
      Iso.ext (by simp)
    have t := (f.bright i w).times (k.here i) (g.bright i w)
    erw [hid] at t
    exact t
  · intro e h
    exact congrArg₂ (Seen.tensor (k.here e.tgt)).map (f.hike e h) (g.hike e h)
  · intro _ h
    exact congrArg₂ (Seen.tensor (k.here (j.here h))).map (f.d h) (g.d h)
  · intro a _ h
    exact congrArg₂ (Seen.tensor (k.here (j.here h))).map (f.bg a h) (g.bg a h)

structure Like (r s : Portrait j x) : Prop where
  bright (i) : (r.paint i).Bright (s.paint i) (.refl _)
  hike (e) : r.hike e = s.hike e
  d {D} (h : j.Wide D) : r.d h = s.d h
  bg (a) {D} (h : j.Wide D) : r.bg a h = s.bg a h

omit [Fintype I] [LinearOrder I] in
lemma Fits.like [Fintype I] [LinearOrder I] {L : ℝ≥0} {K : Type} {B : Walls α K}
    {X : j.net.Gallery R B} {m : Mural (j.ears L) X} {p q : Portrait j (B := B) X.val}
    (f : Fits m p) (e : Like p q) :
    Fits m q where
  bright i w := by simpa using (f.bright i w).trans (e.bright i)
  hike _ h := (f.hike _ h).trans (e.hike _)
  d h := (f.d h).trans (e.d h)
  bg a _ h := (f.bg a h).trans (e.bg a h)

variable (B)

abbrev blur (i : j.net.Pt) := Φ.haze i.budget (i.pre B)

variable {B}

abbrev Brushstroke (x y : Face j B) :=
  ∀ i, (blur B i).obj (x i) ⟶ (blur B i).obj (y i)

variable {y z : Face j B} (L)

structure Preserves (r : Portrait j x) (s : Portrait j y) (u : Brushstroke x y) : Prop where
  read (i) (_ : j.ears L i) :
    (Φ.hazy (r.paint i).rig).Reads (Φ.hazy (s.paint i).rig)
      ((blur B i).map (r.paint i).read) (u i ≫ (blur B i).map (s.paint i).read)
  hike (e) (h : j.Rest e) :
    (blur B e.tgt).map (r.hike e) ≫ u e.tgt =
      (Φ.pull e.s).map (u e.src) ≫ (blur B e.tgt).map (s.hike e)
  d {D} (h : j.Wide D) :
    (blur B (j.here h)).map (r.d h) ≫ u _ =
      u _ ≫ (blur B (j.here h)).map (s.d h)
  bg (a) {D} (h : j.Wide D) :
    (blur B (j.here h)).map (r.bg a h) ≫ u _ =
      u _ ≫ (blur B (j.here h)).map (s.bg a h)

def Through (r : Portrait j x) (s : Portrait j y) (t : Portrait j z)
    (w : Brushstroke x z) :=
  ∃ u v, Preserves L r s u ∧ Preserves L s t v ∧ ∀ i, u i ≫ v i = w i

abbrev top (j : Job R M n b I Φ) (B : Walls α K) := Tier.root j.net Φ B

def asMural (X : j.net.Gallery R B) (p : Portrait j (B:=B) X.val) : Mural (j.ears L) X :=
  ⟨fun i _ => p.paint i⟩

variable {L}

omit [Fintype I] [LinearOrder I] in
lemma Fits.both [Fintype I] [LinearOrder I] {L : ℝ≥0} {K : Type} {B : Walls α K}
    {X : j.net.Gallery R B} {m : Mural (j.ears L) X} {p : Portrait j (B := B) X.val}
    (f : Fits m p) :
    (m.lens (top j B)).Both ((asMural L X p).lens (top j B)) (.refl _) := by
  have h : m.Bright (asMural L X p) (.refl _) := f.bright
  simpa using h.lens (top j B)

variable {Y Z : j.net.Gallery R B} {l : Mural (j.ears L) Y} {n' : Mural (j.ears L) Z}
  {r : Portrait j (B:=B) Y.val} {s : Portrait j (B:=B) Z.val}
  {u : (top j B).send.obj X ⟶ (top j B).send.obj Y}
  {w : (top j B).send.obj X ⟶ (top j B).send.obj Z}

omit [Fintype I] [LinearOrder I] in
lemma knock_square [Fintype I] [LinearOrder I] {K : Type} {B : Walls α K}
    {X Y : j.net.Gallery R B} (u : (top j B).send.obj X ⟶ (top j B).send.obj Y)
    (k a) {D} (h : j.Wide D) :
    (blur B (j.here h)).map (X.act (j.knock k a h)) ≫ u.app (j.here h) =
      u.app (j.here h) ≫ (blur B (j.here h)).map (Y.act (j.knock k a h)) :=
  (u.naturality (j.knock k a h)).symm.trans
    (congrArg (· ≫ _) (Φ.pull_id_map _))

lemma Fits.preserves (f : Fits m p) (g : Fits l r)
    (h : (m.lens (top j B)).Reads (l.lens (top j B)) u) :
    Preserves L p r u.app := by
  constructor
  · intro i a
    have s := f.both.inv.comp (h.comp g.both.hom)
    simp only [Iso.refl_inv,Iso.refl_hom,Category.comp_id,Category.id_comp] at s
    exact s ⟨i,a⟩
  · intro e he
    rw [← f.hike e he, ← g.hike e he]
    exact (u.naturality e).symm
  · intro _ h
    rw [← f.d h, ← g.d h]
    exact knock_square u _ _ h
  · intro a _ h
    rw [← f.bg a h, ← g.bg a h]
    exact knock_square u _ _ h

lemma through (f : Fits m p) (g : Fits l r) (i : Fits n' s)
    (h : Via (m.lens (top j B)) (l.lens (top j B)) (n'.lens (top j B)) w) :
    Through L p r s w.app := by
  obtain ⟨_,_,hu,hv,rfl⟩ := h
  exact ⟨_,_,f.preserves g hu,g.preserves i hv,fun _ => rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
