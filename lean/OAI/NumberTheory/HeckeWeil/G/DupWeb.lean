module
public import OAI.NumberTheory.HeckeWeil.G.DupPoints
public import OAI.NumberTheory.HeckeWeil.G.Embed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # The tape extension web -/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A B S T U : F} {W : Web F}

namespace Aux

def gate (g : A ⟶ᵍ B) (a : Point W A) : Point W B :=
  read fun T => (g ⊠ᵍ F.id T) ▷ᵍ view a T

def tensor : Point W A → Point W B → Point W (A ▣ B) :=
  Quotient.lift₂ (fun x y => put (weave x.val y.val) (Mobile.weave x.mobile y.mobile)) (by
    rintro x y z w ⟨S, p, q, h⟩ ⟨T, r, s, k⟩
    apply Quotient.sound
    refine ⟨S ▣ T, p.par r, q.par s, ?_⟩
    dsimp
    rw [Pad.run_weave, Pad.run_weave, h, k])

end Aux
open Aux

variable {a : Point W A} {b : Point W B} {x : W (A ▣ S)} {y : W (B ▣ T)}

lemma Rep.gate (hx : Rep x a) (g : A ⟶ᵍ B) :
    Rep ((g ⊠ᵍ F.id S) ▷ᵍ x) (gate g a) :=
  rep_read fun U p => by rw [Pad.run_act, hx.run p]

lemma Rep.tensor (hx : Rep x a) (hy : Rep y b) :
    Rep (weave x y) (tensor a b) := by
  rw [← hx.val, ← hy.val]
  exact rep_put _ (Mobile.weave hx.mobile hy.mobile)

@[implicit_reducible] def web (W : Web F) : Web F where
  Pt := Point W
  act := gate
  ten := tensor
  act_id a := by
    obtain ⟨_, x, hx⟩ := one a
    exact (hx.gate _).eq hx (by simp)
  act_seq g h a := by
    obtain ⟨_, x, hx⟩ := one a
    exact (hx.gate _).eq ((hx.gate g).gate h) (by route_via)
  act_par g h a b := by
    obtain ⟨_, x, hx⟩ := one a
    obtain ⟨_, y, hy⟩ := one b
    exact ((hx.tensor hy).gate _).eq ((hx.gate g).tensor (hy.gate h)) (by
      unfold weave; route_via)
  act_swap a b := by
    obtain ⟨_, x, hx⟩ := one a
    obtain ⟨_, y, hy⟩ := one b
    exact ((hx.tensor hy).gate _).eq ((hy.tensor hx).iso (F.swap ..)) (by
      unfold weave; route_via F.swap ..)
  act_assoc a b c := by
    obtain ⟨_, x, hx⟩ := one a
    obtain ⟨_, y, hy⟩ := one b
    obtain ⟨_, z, hz⟩ := one c
    exact ((((hx.tensor hy).tensor hz).gate _).iso (F.assoc ..)).eq
      (hx.tensor (hy.tensor hz)) (by unfold weave; route_via F.assoc ..)
  act_unitor a := by
    obtain ⟨_, x, hx⟩ := one a
    exact (((hx.tensor rep_zero).gate _).iso (F.unitor _)).eq hx (by
      unfold weave; route_via F.id _ ⊠ᵍ F.unitor _ ≫ᵍ F.unitor _)
  act_zero g := ((rep_zero (T := F.unit)).gate g).eq rep_zero (by simp)
  dist_act g a b := by
    obtain ⟨_, x, y, hx, hy⟩ := two a b
    rw [(hx.gate g).dist (hy.gate g), hx.dist hy, dist_act]
  ten_zero A B :=
    ((rep_zero (T := A)).tensor (rep_zero (T := B))).eq rep_zero (by simp [weave])
  dist_ten_r a b c := by
    obtain ⟨_, x, y, hx, hy⟩ := two a b
    obtain ⟨_, z, hz⟩ := one c
    rw [(hx.tensor hz).dist (hy.tensor hz), hx.dist hy]
    simp [weave]

section
variable {a : web W A} {b : web W B}

lemma Rep.act (hx : Rep x a) (g : A ⟶ᵍ B) :
    Rep ((g ⊠ᵍ F.id S) ▷ᵍ x) (g ▷ᵍ a) := hx.gate g

lemma Rep.ten (hx : Rep x a) (hy : Rep y b) :
    Rep (weave x y) (a ⊗ᵍ b) := hx.tensor hy

lemma Rep.center (hx : Rep x a) : Center a ↔ Center x := by
  unfold Center
  rw [(hx.ten hx).size, hx.size]
  simp [weave]
end

def feed (x : W A) : web W A :=
  read fun T => x ⊗ᵍ W.o T

lemma rep_feed (x : W A) (T : F) : Rep (x ⊗ᵍ W.o T) (feed x) :=
  rep_read fun U p => by simp [o]

/-- Canonical embedding. -/
@[implicit_reducible] def inject (W : Web F) : Emb W (web W) where
  map := feed
  zero A := (rep_feed _ A).eq rep_zero (by simp [o])
  dist {A} x y := ((rep_feed x A).dist (rep_feed y A)).trans (W.dist_ten_r ..)
  ten {A B} x y := (rep_feed _ _).eq ((rep_feed x A).ten (rep_feed y B))
    (by simp [weave, o])
  act {A} _ g x := (rep_feed _ _).eq ((rep_feed x A).act g) (by simp)

lemma rep_inject (x : W A) (T : F) : Rep (x ⊗ᵍ W.o T) ((inject W) x) := rep_feed ..

lemma Rep.ten_front {b : web W B} (hy : Rep y b) (x : W A) :
    Rep ((F.assoc A B T)⁻¹ᵍ ▷ᵍ (x ⊗ᵍ y)) ((inject W) x ⊗ᵍ b) := by
  let g := F.swap F.unit T ≫ᵍ F.unitor T
  have h := ((rep_inject x F.unit).ten hy).iso g
  unfold g weave at h
  convert h using 1
  symm
  route_via F.unitor _ ⊠ᵍ F.id _

lemma Rep.ten_O {b : web W B} (hy : Rep y b) (A : F) :
    Rep ((F.assoc A B T)⁻¹ᵍ ▷ᵍ (0 ⊗ᵍ y)) (0 ⊗ᵍ b) := by
  simpa using hy.ten_front (0 : W A)

/-- A representative actually gives an identity at the larger register. -/
lemma Rep.realize {a : web W A} (hx : Rep x a) :
    (inject W) x = a ⊗ᵍ 0 := by
  rw [← act_swap]
  apply (rep_feed x S).eq ((hx.ten_O S).act (F.swap S A))
  have h := (mobile_iff x).mp hx.mobile
  rw [Pad.run_left, Pad.run_right] at h
  apply (W.act_isometry (F.assoc A S S)).injective
  refine h.trans ?_
  route_via F.swap _ _

/-- Mobile points are already there. -/
class Idempotent (W : Web F) : Prop where
  pure {A T : F} (x : W (A ▣ T)) (h : Mobile x) : ∃ y : W A, x = y ⊗ᵍ 0

lemma pad_emb {W' : Web F} (e : Emb W W') (x : W (A ▣ T)) (p : Pad T U) :
    p.run (e x) = e (p.run x) := by simp [Pad.run, Pad.flow, e.act, e.ten]

lemma mobile_emb {W' : Web F} (e : Emb W W') (x : W (A ▣ T)) :
    Mobile (e x) ↔ Mobile x := by simp [Mobile, pad_emb]

instance : Idempotent (web W) where
  pure := by
    intro A T b h
    obtain ⟨U, x, hx⟩ := one b
    have m : Mobile (F.assoc A T U ▷ᵍ x) := by
      rw [← mobile_emb (inject W), (inject W).act, hx.realize, ← Pad.run_left]
      exact Mobile.pad h _
    let a : web W A := put _ m
    have e := (rep_put _ m).realize
    rw [(inject W).act, hx.realize] at e
    refine ⟨a, (isometry_ten_r (0 : (web W) U)).injective ?_⟩
    apply ((web W).act_isometry (F.assoc A T U)).injective
    rw [act_assoc, ten_zero]
    exact e

end OAI.NumberTheory.HeckeWeil.G.Dup
