module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor.FloorFunctor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film.Results.Runner
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.GaussMix

/-!
# Recovery pulled up from the floor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped Ac
open Filter Patchwork Film

namespace Floor

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N D : Type}
variable {C : Ac.{0}} [Tensor C] {r : Epoch p N}
variable {L : LabelCat C (Shelf D)}
variable (R : LabelCat C Floor) (w : Stand L r)

@[instance_reducible] def hall : Stand R r := ⟨w.F⟩

variable [Finite D] [Rows C] [L.Law] [R.Law]
variable {A B : Row L.cat}

local notation "T" => take L R

lemma screen (f : Mor A.obj B.obj) (s) :
    ((hall R w).film.proj s).map ((T).row A) ((T).row B) ((T).map f) = (w.film.proj s).map A B f := by
  induction f using L.mor_induction A.pure B.pure with
  | zero => rw [AF.map_zero, map_zero, map_zero]
  | add _ _ i j =>
    rw [AF.map_add, map_add, map_add]
    exact congrArg₂ (· + ·) i j
  | single g f =>
    have h : (T).map (L.single A.pure B.pure g f) =
          R.single ((T).row A).pure ((T).row B).pure (door g) f :=
      (imprint_pure R A.pure B.pure _).trans (gloss_single ..)
    rw [h, Projection.map_single, Projection.map_single]
    rfl

variable {w}

@[instance_reducible] def pitfall (x : w.film.Strip A) : (hall R w).film.Strip ((T).row A) :=
  ⟨x.patch⟩

lemma route {x : w.film.Strip A} {y : w.film.Strip B} {f} (h : x.Route f y) :
    (pitfall R x).Route ((T).map f) (pitfall R y) := by
  refine ⟨h.src,h.tgt,?_⟩
  simp only [Strip.Move, screen]
  exact h.move

lemma val (x : w.film.Strip A) (f) (y : w.film.Strip B) (J) :
    (pitfall R x).val ((T).map f) (pitfall R y) J = x.val f y J := by
  have e : (pitfall R x).raw ((T).map f) (pitfall R y) J = x.raw f y J := by
    funext s
    unfold Strip.raw Strip.block
    rw [screen]
    rfl
  rw [Strip.val, e]
  rfl

lemma val_id (x y : w.film.Strip A) (J) :
    (pitfall R x).val (aid _) (pitfall R y) J = x.val (aid _) y J := by
  have h := val R x (aid _) y J
  rw [AF.map_aid] at h
  exact h

lemma admissible {x : w.film.Strip A} (h : x.Admissible) :
    (pitfall R x).Admissible where
  good := h.good
  partner := fun _ hj => by rw [val_id]; exact h.partner hj
  lower hj := (val_id R x (w.film.origin A) _).trans_lt (h.lower hj)
  upper hj := (val_id R (w.film.origin A) x _).trans_lt (h.upper hj)

variable (res : w.film.Results)

@[instance_reducible]
def lower (x : w.film.charts A) : (hall R w).film.charts ((T).row A) :=
  (admissible R (res.admissible x)).chart

lemma cost (x y : w.film.charts A) (J) :
    (hall R w).film.price.Q (lower R res x) (lower R res y) J = w.film.price.Q x y J := by
  exact congrArg (fun z => (expAt J z).toReal / A.dim) (val_id R x.strip y.strip J)

variable (law : w.film.Lawful) (ok : (hall R w).film.Lawful)
open Strip

include law ok in
lemma split (h : A.Same B) (x : w.film.charts A) (y : w.film.charts B) :
    ((pitfall R x.strip).sum ((T).same h) (pitfall R y.strip)).Both ((T).sumIso h)
      (pitfall R (x.strip.sum h y.strip)) := by
  have hx := x.good law
  have hy := y.good law
  exact
    ⟨(route R (Route.inl law h hx hy)).desc ok (route R (Route.inr law h hx hy)) _,
     (route R (Route.fst law h hx hy)).lift ok (route R (Route.snd law h hx hy)) _⟩

include res ok in
lemma join (x : w.film.charts A) (y : w.film.charts B) :
    ((pitfall R x.strip).mul (pitfall R y.strip)).Both ((T).mulIso A B)
      (pitfall R (x.strip.mul y.strip)) := by
  have h := Route.id ok (((lower R res x).good ok).mul ok ((lower R res y).good ok))
  exact ⟨⟨h.src,h.tgt,h.move⟩, ⟨h.src,h.tgt,h.move⟩⟩


/-- Drawer recovery using the full raw systems. -/
@[instance_reducible] def pull (law : w.film.Lawful) (res : w.film.Results)
    (ok : (hall R w).film.Lawful) (results : (hall R w).film.Results) (k : (hall R w).film.price.Recovery) : w.film.price.Recovery where
  S := k.S.pull T
  map x := k.map (lower R res x)
  map_origin A := k.map_origin _
  map_shift x t := k.map_shift (lower R res x) t
  map_act e x := by
    apply Eq.symm
    apply results.act k ok
    have h := both_act law (x.good law) e
    exact ⟨route R h.1, route R h.2⟩
  map_sum h x y := by
    rw [LMS.pull_sum, ← k.map_sum]
    exact (results.act k ok (split R law ok h x y)).symm
  map_mul x y := by
    rw [LMS.pull_mul, ← k.map_mul]
    exact (results.act k ok (join R res ok x y)).symm
  convolution := by
    intros
    rw [LMS.pull_mul, LMS.pull_mul, k.S.displ_act]
    exact k.convolution ..
  exp_bound {_} x y {_} hj := by rw [← cost R res]; exact k.exp_bound _ _ hj
  expansion x y := by
    have h := k.expansion (lower R res x) (lower R res y)
    simp only [cost] at h
    exact h
  lower {_} x y {_} hj := by rw [← cost R res]; exact k.lower _ _ hj
  upper {_} x y {_} hj := by
    have h := k.upper (lower R res x) (lower R res y) hj
    simp only [cost] at h
    exact h
  order _ _ h := k.order _ _ (fun J hj => by rw [cost]; exact h J hj)

end Floor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
