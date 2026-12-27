module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Raw
import Mathlib.Algebra.FiveLemma

/-!
# Naturality for raw arrows; exact sequences
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Moon.Box

variable {X : Land} {x y : X.Pt} {A B C D E : Box X}

theorem Sections.fly (s : A.sec) (t : Jet x y) : A.fly t (s x) = s y :=
  fly_gl s.gl t

theorem GlMap.fly {u} (h : GlMap A B u) (t : Jet x y) (a : A.stalk x) :
    B.fly t (u x a) = u y (A.fly t a) := by
  induction x, y, t, a using jet_ind with
  | k _ _ _ hs _ _ t => rw [hs.fly]; exact (h hs).fly t

theorem RawMap.fly (u : A.raw B) (t : Jet x y) (a : A.stalk x) :
    B.fly t (u x a) = u y (A.fly t a) :=
  u.gl.fly ..

variable {u : A.raw B} {v : B.raw C} {w : C.raw D} {r : D.raw E}

private theorem fly_square (u : A.raw B) (t : Jet x y) :
    (AddMonoidHomClass.toAddMonoidHom (u y)).comp
      (A.fly t).toAddMonoidHom =
    (B.fly t).toAddMonoidHom.comp
      (AddMonoidHomClass.toAddMonoidHom (u x)) :=
  AddMonoidHom.ext fun a => (u.fly t a).symm

namespace Lives

theorem five (h : u.Exact v) (k : v.Exact w) (m : w.Exact r)
    (a : A.Lives) (b : B.Lives) (d : D.Lives) (e : E.Lives) : C.Lives :=
  fun x y t =>
    AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      _ _ _ _ _ _ _ _ _ _ _ _ _
      (fly_square u t) (fly_square v t) (fly_square w t) (fly_square r t)
      (h x) (k x) (m x) (h y) (k y) (m y) (a t).2 (b t) (d t) (e t).1

theorem kernel (h : u.Monic) (k : u.Exact v) (b : B.Lives) (c : C.Lives) : A.Lives :=
  fun x y t =>
    AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact
      _ _ _ _ _ _ _
      (fly_square u t) (fly_square v t) (k x) (k y) (b t) (c t).1 (h x) (h y)

theorem cokernel (h : u.Exact v) (k : v.Epic) (a : A.Lives) (b : B.Lives) : C.Lives :=
  fun x y t =>
    AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      _ _ _ _ _ _ _
      (fly_square u t) (fly_square v t) (h x) (h y) (a t).2 (b t) (k x) (k y)

theorem extension (h : u.Monic) (k : u.Exact v) (m : v.Epic)
    (a : A.Lives) (c : C.Lives) : B.Lives := by
  refine five (u := 0) (r := 0) ?_ k ?_ a a c c
  · intro x α
    constructor
    · intro e
      exact ⟨0, h x ((map_zero _).trans e.symm)⟩
    · rintro ⟨_, rfl⟩
      exact map_zero _
  · exact fun x γ => ⟨fun _ => m x γ, fun _ => rfl⟩

theorem image (h : u.Epic) (k : v.Monic) (a : A.Lives) (c : C.Lives) : B.Lives := by
  intro x y t
  constructor
  · intro p q e
    exact k x ((c t).1 (by rw [v.fly, v.fly, e]))
  · intro q
    obtain ⟨r, rfl⟩ := h y q
    obtain ⟨p, rfl⟩ := (a t).2 r
    exact ⟨u x p, u.fly ..⟩

end Lives

theorem RawMap.Bij.lives_iff (h : u.Bij) : A.Lives ↔ B.Lives := by
  unfold Lives
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun t => ?_
  rw [← (h y).of_comp_iff', ← (h x).of_comp_iff (B.fly t)]
  exact iff_of_eq (congrArg Bijective (funext fun a => (u.fly t a).symm))

end BSD.Moon.Box

namespace BSD.Moon

variable {X : Land}

/-- A point reachable from everywhere (e.g., over the generic point). -/
@[expose]
def Focus (x : X.Pt) : Prop := ∀ y, Nonempty (Jet y x)

namespace Focus

open Box

variable {x : X.Pt} (h : Focus x) {A B : Box X}
variable {u v : A.raw B}

include h

/-- If B has invertible transports, one germ detects equality of raw
maps from A. No condition on A. -/
theorem detects (b : B.Lives) (e : u x = v x) : u = v :=
  raw.ext' fun y p =>
    let t := (h y).some
    (b t).1 (by rw [u.fly, v.fly, e])

theorem deg (b : B.Lives) {k} (d : (homAt A B x).Deg k (u x)) :
    (A.raw B).Deg k u :=
  h.detects b d

theorem cycle (b : B.Lives) (c : (homAt A B x).Cycle (u x)) :
    (A.raw B).Cycle u :=
  h.detects b c

theorem monic (a : A.Lives) (m : Injective (u x)) : u.Monic :=
  fun y _ _ e =>
    let t := (h y).some
    (a t).1 (m (by rw [← u.fly, ← u.fly, e]))

theorem epic (a : A.Lives) (b : B.Lives) (m : Surjective (u x)) : u.Epic := by
  intro y q
  obtain ⟨t⟩ := h y
  obtain ⟨p, e⟩ := m (B.fly t q)
  obtain ⟨r, rfl⟩ := (a t).2 p
  exact ⟨r, (b t).1 (by rw [u.fly, e])⟩

theorem bij (a : A.Lives) (b : B.Lives) (m : Bijective (u x)) : u.Bij :=
  (h.monic a m.1).bij (h.epic a b m.2)

theorem joint (b : B.Lives) {z} (g : GlMap A B z) :
    Plate.DG.Joint (homAt A B) z := by
  refine Plate.DG.joint_iff.mpr ⟨(homAt A B x).supp (z x), ?_⟩
  intro k nk y
  rw [Plate.DG.mem_supp, not_not] at nk
  ext p
  obtain ⟨t⟩ := h y
  apply (b t).1
  rw [(g.part k).fly, nk]
  exact (map_zero _).symm

/-- Detection of sections by one germ. -/
theorem section_ext (a : A.Lives) {s t : A.sec} (e : s x = t x) : s = t :=
  sec.ext fun y =>
    let r := (h y).some
    (a r).1 (by rw [s.fly, t.fly, e])

end Focus

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
