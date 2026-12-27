module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntegralOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational

/-!
# Making a column from a triangular system of insertions

Given band-indexed arrows ("bleach") from the scalar to the marked band,
we extract the local column. For naturality we only ask for
squares with starting depth **zero** on one star and any sufficiently
low starting depth (enough to accommodate the fee) on the other.
Such squares also encode the compatibility of the original insertions
under shortening.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Filter

namespace Wide.Band

variable {A : Type*} [Category* A] [Preadditive A]
variable {X Y X' Y' T : Band A}

/-- Bleaching family from one band to another. -/
abbrev Bleach (X Y : Band A) :=
  ∀ k l, X.B k l ⟶ Y.B k l

namespace Bleach

/-- Square for transport at depth zero to depth k. -/
def Square (L : Bleach X Y) (L' : Bleach X' Y') (m : X ⟶ X') (n : Y ⟶ Y') (k : ℝ) : Prop :=
  ∀ l, ∀ᶠ t in atTop, ∃ (a : m.Allows 0 k) (b : n.Allows 0 k)
    (c : m.Allows t l) (d : n.Allows t l),
    L 0 t ≫ n.app b d = m.app a c ≫ L' k l

/-- Projection relation at depth zero. -/
def Projects (L : Bleach X Y) (m : X ⟶ T) (n : Y ⟶ T) : Prop :=
  ∀ l, ∃ (a : m.Allows 0 0) (b : n.Allows 0 0)
    (c : m.Allows l l) (d : n.Allows l l),
    L 0 l ≫ n.app b d = m.app a c

variable {L : Bleach X Y} {L' : Bleach X' Y'}

def Regular (L : Bleach X Y) : Prop := ∀ k ≤ 0, Square L L (𝟙 _) (𝟙 _) k

lemma Regular.tr (h : Regular L) {k t l : ℝ} (hk : k ≤ 0) (hl : l ≤ t) :
    L 0 t ≫ Y.tr hk hl = X.tr hk hl ≫ L k l := by
  obtain ⟨s, hs, ⟨a,b,c,d,e⟩, ⟨a',b',c',d',e'⟩⟩ :=
    ((eventually_ge_atTop t).and ((h k hk l).and (h 0 le_rfl t))).exists
  rw [Hom.app_id _ hk (hl.trans hs), Hom.app_id _ hk (hl.trans hs)] at e
  rw [Hom.app_id _ le_rfl hs, Hom.app_id _ le_rfl hs] at e'
  have := X.epi_tr 0 hs
  rw [← cancel_epi (X.tr (le_refl 0) hs), ← Category.assoc, ← e',
    Category.assoc, Y.tr_tr, X.tr_tr_assoc, e]

variable {U U' : A} {x : X.Local U}

structure Dyes (L : Bleach X Y) {U : A} (x : X.Local U) (y : Y.Local U) : Prop where
  x_depth : x.Depth 0
  y_depth : y.Depth 0
  app {k} (hk : k ≤ 0) (l) :
    y.app (y_depth.mono hk) l = x.app (x_depth.mono hk) l ≫ L k l

lemma Regular.dyes (h : Regular L) (hx : x.Depth 0) :
    ∃ y, Dyes L x y := by
  let f t := x.app hx t ≫ L 0 t
  have hf : Local.Coherent f := by
    intro l t hl
    dsimp only [f]
    rw [Category.assoc, h.tr, Local.app_tr_assoc]
  refine ⟨Local.of f hf, hx, Local.of_depth .., ?_⟩
  intro k hk l
  rw [← Local.app_tr _ (Local.of_depth f hf) hk le_rfl, Local.of_app]
  dsimp only [f]
  rw [Category.assoc, h.tr, Local.app_tr_assoc]

variable {y : Y.Local U}

lemma Dyes.pre (h : Dyes L x y) (f : U' ⟶ U) : Dyes L (x.pre f) (y.pre f) where
  x_depth := h.x_depth.pre _
  y_depth := h.y_depth.pre _
  app hk l := by
    rw [Local.pre_app (h.y_depth.mono hk), Local.pre_app (h.x_depth.mono hk), h.app hk, Category.assoc]

lemma Dyes.projects (h : Dyes L x y) {m : X ⟶ T} {n : Y ⟶ T}
    (e : L.Projects m n) : y.map n = x.map m := by
  apply Local.ext
  intro l
  obtain ⟨a,b,c,d,w⟩ := e l
  refine ⟨0,h.y_depth.map b,h.x_depth.map a,?_⟩
  rw [Local.map_app h.y_depth b d, Local.map_app h.x_depth a c,
      h.app le_rfl, Category.assoc, w]

lemma Dyes.switch (h : Dyes L x y) {m : X ⟶ X'} {n : Y ⟶ Y'}
    {k} (hk : k ≤ 0) (e : Square L L' m n k)
    {y' : Y'.Local U} (h' : Dyes L' (x.map m) y') : y.map n = y' := by
  apply Local.ext
  intro l
  obtain ⟨t,a,b,c,d,w⟩ := (e l).exists
  refine ⟨k,h.y_depth.map b,h'.y_depth.mono hk,?_⟩
  rw [Local.map_app h.y_depth b d, h.app le_rfl, h'.app hk,
      Local.map_app h.x_depth a c, Category.assoc, w, Category.assoc]

end Bleach
end Wide.Band

open Wide Ribbon

namespace Ribbon

/-- Finite band, rationalized. -/
abbrev flake (C : Context) (p : Nat.Primes) (X : Ribbon) :=
  (X.wideQ C).band (.finite p)

abbrev goFlake (C : Context) (p : Nat.Primes) (X X' : Ribbon) :
    X.flake C p ⟶ X'.flake C p :=
  (res C X X').toQ.localMap (.finite p)

lemma goFlake_self {C} {X} (hx : Valid X C) (p : Nat.Primes) :
    goFlake C p X X = 𝟙 _ := by
  rw [goFlake, res_self hx]
  simp [Hom.toQ]

end Ribbon

namespace Marking

variable {Y : Primary} (B : Marking Y) (C : Context) (p : Nat.Primes)

abbrev Formula :=
  ∀ (X : Ribbon) (q : ℝ),
    Band.Bleach ((X.tag 1).flake C p) ((X.prim B.E q).flake C p)

abbrev project (X : Ribbon) (q : ℝ) :
    (X.prim B.E q).flake C p ⟶ (X.prim .unit q).flake C p :=
  (arrow C (X.prim B.E q) (X.prim .unit q) B.π.hom.matrix).toQ.localMap (.finite p)

variable {B C p}

structure Bright (L : B.Formula C p) : Prop where
  over {X : Ribbon} (hx : X.Valid C) (q k l : ℝ) :
    (L X q k l).over (C.inBlockQ (X.axes C))
  projects {X : Ribbon} (hx : X.Valid C) (q) :
    (L X q).Projects (goFlake C p _ _) (B.project C p X q)
  square {X X' : Ribbon} (hx : X.Valid C) (hx' : X'.Valid C) {q q' : ℝ}
    (s : X.star ≤ X'.star) (d : X.base ≤ X'.base) (w : X.star.CanSwitch X'.star q q')
    {k : ℝ} (hk : (X.prim B.E q).charge (X'.prim B.E q') (.finite p) ≤ -k) :
    (L X q).Square (L X' q') (goFlake C p _ _) (goFlake C p _ _) k

lemma Bright.regular {L : B.Formula C p} (h : Bright L) {X : Ribbon} (hx : X.Valid C) (q : ℝ) :
    (L X q).Regular := by
  intro k hk
  simpa only [goFlake_self (hx.tag 1), goFlake_self (show (X.prim B.E q).Valid C from hx.tag _)] using
    h.square hx hx (q := q) le_rfl le_rfl (P3.Stars.Aster.canSwitch_same rfl le_rfl)
      (k := k) (by simpa using hk)

end Marking
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
