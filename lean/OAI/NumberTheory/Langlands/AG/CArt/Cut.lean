module

public import OAI.NumberTheory.Langlands.AG.CArt.Restrict
public import OAI.NumberTheory.Langlands.AG.CArt
public import OAI.NumberTheory.Langlands.AG.Net
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.AG.GD.Trim
public import OAI.NumberTheory.Langlands.AG.GD.FF
public import OAI.NumberTheory.Langlands.IsBC.Res

/-!
# Cut quotient as Kan extension index
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

variable (s)

abbrev I (x : X A) := s.ideal.val x

structure Cut (x : X A) where
  Q : CommAlgCat.{0} k
  q : A ⟶ Q
  sur : Surjective q
  ker : RingHom.ker q.hom = I s x

def cut (x : X A) : Cut s x :=
  Classical.choice (by obtain ⟨Q, q, h, e⟩ := exists_quotient (I s x); exact ⟨⟨Q, q, h, e⟩⟩)

abbrev Q (x : X A) := (cut s x).Q
abbrev q (x : X A) := (cut s x).q

def pt (x : X A) : s.cut (Q s x) := ⟨X.map (q s x) x, by
  rw [s.ideal.mem_zeros, s.ideal.naturality, ideal_map_bot_iff, (cut s x).ker]⟩

def proj (x : X A) : G.Step (q s x) x (s.inc.app (pt s x)) := G.step rfl

lemma ideal (a : G.Step φ x y) : (I s x).map φ.hom = I s y :=
  (s.ideal.naturality ..).symm.trans (s.invariant.edge a.edge)

variable {s} {w : s.cut B} {w' : s.cut C}

lemma ff : s.incGD.FF := G.ff_restrict _

structure Factor (a : G.Step φ x (s.inc.app w)) where
  f : Q s x ⟶ B
  step : s.cutGD.Step f (pt s x) w
  ring : q s x ≫ f = φ
  val : s.incGD.arr.app step.val = a.val

def fac (a : G.Step φ x (s.inc.app w)) : Factor a :=
  Classical.choice (by
    obtain ⟨f, e⟩ := (ker_le_iff_factor (cut s x).sur φ).mp (by
      rw [(cut s x).ker, ←ideal_map_bot_iff, ideal s a]; exact w.property)
    have ew : s.inc.app (s.cut.map f (pt s x)) = X.map φ x := by
      rw [s.inc.naturality]
      exact (X.map_comp ..).symm.trans (congrArg (fun g => X.map g x) e)
    obtain ⟨b, t, v⟩ := ff.surj (x := s.cut.map f (pt s x)) (y := w)
      (a := a.val) (by rw [ew]; exact a.edge)
    exact ⟨⟨f, ⟨b, t⟩, e, v⟩⟩)

abbrev forward (s : EStamp G) (a : G.Step φ x y) := fac (a.trans (proj s y))

lemma forward_val (s : EStamp G) (a : G.Step φ x y) :
    s.incGD.arr.app (forward s a).step.val = G.arr.map (q s y) a.val := by
  rw [(forward s a).val]
  simp only [proj, GD.step, GD.Step.trans, G.comp_id]

lemma map_cmp (P : CD s.cutGD.mesh) {g g' : Q s x ⟶ B}
    {a : s.cutGD.Step g (pt s x) w} {a' : s.cutGD.Step g' (pt s x) w}
    (e : q s x ≫ g = q s x ≫ g')
    (v : s.incGD.arr.app a.val = s.incGD.arr.app a'.val) :
    P.map a ≈ₘ P.map a' := by
  obtain rfl : g = g' := by
    ext r
    obtain ⟨r, rfl⟩ := (cut s x).sur r
    exact congrArg (· r) e
  obtain rfl : a = a' := GD.Step.ext (ff.inj a.edge a'.edge v)
  exact .refl _

lemma forward_comp (P : CD s.cutGD.mesh) (a : G.Step φ x y) (b : G.Step ψ y z) :
    (P.map (forward s b).step).comp (P.map (forward s a).step) ≈ₘ
    P.map (forward s (a.trans b)).step := by
  refine (Cmp.intro (P.comp _ _)).trans (map_cmp P (a := (forward s a).step.trans _) ?_ ?_)
  · rw [←Category.assoc, (forward s a).ring, Category.assoc,
      (forward s b).ring, (forward s (a.trans b)).ring, Category.assoc]
  · simp only [forward_val, GD.Step.trans, s.incGD.comp, s.incGD.arr.naturality, G.map_comp]
    apply G.comp_congr _ rfl
    rw [←G.arr.map_comp, ←G.arr.map_comp, (forward s b).ring]

-- To restrict cartesian complex maps along this square we record it as
-- a pushout of rings. Elementary proof from WK.Ambient.Push.
private lemma pushout {A B C D : CommRingCat.{0}}
    {q : A ⟶ C} {φ : A ⟶ B} {l : C ⟶ D} {p : B ⟶ D}
    (w : q ≫ l = φ ≫ p)
    (hq : Function.Surjective q.hom) (hp : Function.Surjective p.hom)
    (e : (RingHom.ker q.hom).map φ.hom = RingHom.ker p.hom) :
    IsPushout q φ l p := by
  refine .mk' w ?_ ?_
  · intro _ _ _ _ a
    ext r
    obtain ⟨r, rfl⟩ := hp r
    exact congrArg (·.hom r) a
  intro T f g a
  have k : RingHom.ker p.hom ≤ RingHom.ker g.hom := by
    rw [← e, Ideal.map_le_iff_le_comap]
    intro r (n : q.hom r = 0)
    change (φ ≫ g).hom r = 0
    rw [← a]
    exact (congrArg f.hom n).trans (map_zero _)
  let d : D ⟶ T := CommRingCat.ofHom (p.hom.liftOfSurjective hp ⟨g.hom, k⟩)
  have b : p ≫ d = g := CommRingCat.hom_ext (RingHom.liftOfSurjective_comp ..)
  have c : q ≫ l ≫ d = q ≫ f := by rw [← Category.assoc, w, Category.assoc, b, a]
  refine ⟨d, ?_, b⟩
  ext r
  obtain ⟨r, rfl⟩ := hq r
  exact congrArg (·.hom r) c

abbrev drop (φ : A ⟶ B) : CommRingCat.of A ⟶ CommRingCat.of B :=
  CommRingCat.ofHom (ring φ)

lemma forward_sq (s : EStamp G) (a : G.Step φ x y) :
    IsPushout (drop (q s x)) (drop φ) (drop (forward s a).f) (drop (q s y)) := by
  refine pushout (congrArg drop (forward s a).ring) (cut s x).sur (cut s y).sur ?_
  change (RingHom.ker (cut s x).q.hom).map φ.hom = RingHom.ker (cut s y).q.hom
  rw [(cut s x).ker, (cut s y).ker, ideal s a]

lemma comm (s : EStamp G) (a : G.Step φ x y) (r : A) :
    ring (forward s a).f (ring (q s x) r) = ring (q s y) (ring φ r) :=
  congrArg (· r) (forward s a).ring

end CArt
end OAI.NumberTheory.Langlands.AG
