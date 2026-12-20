module
public import OAI.NumberTheory.HeckeWeil.G.Pad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Direct limit of mobile points

Equality of points on tapes means equality up on some common tape.
`Rep x a` means x represents a. `view a T` is the representative
on tape T, or zero if not available. This makes it easy to define
operations by how they work on sufficiently big tapes. See
`rep_read`; `finalVal` for when the output type is fixed.
-/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T U : F} {W : Web F}

structure Raw (W : Web F) (A : F) where
  tape : F
  val : W (A ▣ tape)
  mobile : Mobile val

instance : Setoid (Raw W A) where
  r a b := ∃ T, ∃ p : Pad a.tape T, ∃ q : Pad b.tape T, p.run a.val = q.run b.val
  iseqv := {
    refl a := ⟨_, Pad.iso (F.id _), Pad.iso (F.id _), rfl⟩
    symm := by rintro a b ⟨T, p, q, e⟩; exact ⟨_, q, p, e.symm⟩
    trans := by
      rintro a b c ⟨S, p, q, e⟩ ⟨T, r, s, d⟩
      refine ⟨_, p.trans (Pad.left S T), s.trans (Pad.right S T), ?_⟩
      rw [Pad.run_trans, Pad.run_trans, e, ← d, ← Pad.run_trans, ← Pad.run_trans]
      exact b.mobile ..
  }

def Point (W : Web F) (A : F) := Quotient (inferInstance : Setoid (Raw W A))

variable {x y : W (A ▣ T)} {a b : Point W A}

def put (x : W (A ▣ T)) (h : Mobile x) : Point W A :=
  Quotient.mk' ⟨_, x, h⟩

/-- Representation on the given tape. -/
structure Rep (x : W (A ▣ T)) (a : Point W A) : Prop where
  mobile : Mobile x
  val : put x mobile = a

lemma rep_put (x : W (A ▣ T)) (h : Mobile x) : Rep x (put x h) := ⟨h, rfl⟩

/-- Uniqueness of representation on a given tape. -/
lemma irreducible_rep (hx : Rep x a) (hy : Rep y a) : x = y := by
  obtain ⟨U, p, q, e⟩ := Quotient.exact (hx.val.trans hy.val.symm)
  exact (p.after A).inj (e.trans (hy.mobile q p))

namespace Rep

lemma eq_iff (hx : Rep x a) (hy : Rep y b) : a = b ↔ x = y :=
  ⟨by rintro rfl; exact irreducible_rep hx hy,
    by rintro rfl; exact hx.val.symm.trans hy.val⟩

lemma eq (hx : Rep x a) (hy : Rep y b) (e : x = y) : a = b :=
  (hx.eq_iff hy).mpr e

lemma pad (hx : Rep x a) (p : Pad T U) : Rep (p.run x) a := by
  refine ⟨Mobile.pad hx.mobile p, Eq.trans ?_ hx.val⟩
  apply Quotient.sound
  exact ⟨_, Pad.iso (F.id U), p, by simp⟩

lemma iso (hx : Rep x a) (g : T ⟶ᵍ U) : Rep ((F.id _ ⊠ᵍ g) ▷ᵍ x) a := by
  simpa using hx.pad (Pad.iso g)

end Rep

lemma one (a : Point W A) : ∃ (T : F) (x : W (A ▣ T)), Rep x a :=
  Quotient.inductionOn a (fun x => ⟨_, x.val, rep_put _ x.mobile⟩)

def view (a : Point W A) (T : F) : W (A ▣ T) := by
  classical
  exact if h : ∃ x : W (A ▣ T), Rep x a then h.choose else 0

lemma Rep.view (hx : Rep x a) : Rep (Dup.view a T) a := by
  rw [Dup.view, dite_eq_left (by exact ⟨_, hx⟩)]
  exact (show ∃ x : W (A ▣ T), Rep x a from ⟨_, hx⟩).choose_spec

lemma ev (a : Point W A) : ∀ᶠ T in atTop, Rep (view a T) a := by
  obtain ⟨T, x, h⟩ := one a
  filter_upwards [eventually_ge_atTop T] with U hU
  obtain ⟨p⟩ := hU
  exact (h.pad p).view

lemma ev_all {ι : Type*} [Finite ι] (a : ι → Point W A) :
    ∀ᶠ T in atTop, ∀ i, Rep (view (a i) T) (a i) :=
  eventually_all.mpr fun _ => ev _

lemma many {ι : Type*} [Finite ι] (a : ι → Point W A) :
    ∃ (T : F) (x : ι → W (A ▣ T)), ∀ i, Rep (x i) (a i) :=
  (ev_all a).exists.imp fun _ h => ⟨_, h⟩

lemma two (a b : Point W A) :
    ∃ (T : F) (x y : W (A ▣ T)),
      Rep x a ∧ Rep y b := by
  obtain ⟨T, h⟩ := ((ev a).and (ev b)).exists
  exact ⟨_, _, _, h⟩

lemma three (a b c : Point W A) :
    ∃ (T : F) (x y z : W (A ▣ T)),
      Rep x a ∧ Rep y b ∧ Rep z c := by
  obtain ⟨T, h⟩ := ((ev a).and ((ev b).and (ev c))).exists
  exact ⟨_, _, _, _, h⟩

lemma four (a b c d : Point W A) :
    ∃ (T : F) (x y z w : W (A ▣ T)),
      Rep x a ∧ Rep y b ∧ Rep z c ∧ Rep w d := by
  obtain ⟨T, h⟩ := ((ev a).and ((ev b).and ((ev c).and (ev d)))).exists
  exact ⟨_, _, _, _, _, h⟩

lemma ev_seq [Rich F] (a : ℕ → Point W A) :
    ∀ᶠ T in atTop, ∀ n, Rep (view (a n) T) (a n) := by
  choose S h using fun n => eventually_atTop.1 (ev (a n))
  obtain ⟨U, g⟩ := Rich.bound S
  filter_upwards [eventually_ge_atTop U] with T hT n
  exact h n T ((g n).trans hT)

lemma Rep.run (hx : Rep x a) (p : Pad T U) : p.run x = Dup.view a U :=
  irreducible_rep (hx.pad p) (hx.pad p).view

instance : Nonempty (Point W A) := ⟨put (W.o A ⊗ᵍ W.o A) (pure_mobile _)⟩

/-- Reading an eventually coherent family as a point. -/
def read (f : ∀ T, W (A ▣ T)) : Point W A :=
  Classical.epsilon fun a => ∀ᶠ T in atTop, Rep (f T) a

lemma rep_read {f : ∀ T, W (A ▣ T)}
    (h : ∀ U (p : Pad T U), p.run x = f U) :
    Rep x (read f) := by
  have m : Mobile x := fun {U} p q => (h U p).trans (h U q).symm
  have e : ∀ᶠ U in atTop, Rep (f U) (put x m) := by
    filter_upwards [eventually_ge_atTop T] with U hU
    obtain ⟨p⟩ := hU
    exact h U p ▸ (rep_put x m).pad p
  have r : ∀ᶠ U in atTop, Rep (f U) (read f) :=
    Classical.epsilon_spec (show ∃ a, ∀ᶠ U in atTop, Rep (f U) a from ⟨_, e⟩)
  obtain ⟨U, g, k⟩ := (e.and r).exists
  exact ⟨m, g.eq k rfl⟩

def finalVal {α : Type*} [Nonempty α] (f : F → α) : α :=
  Classical.epsilon fun r => ∀ᶠ T in atTop, f T = r

lemma final_eq {α : Type*} [Nonempty α] (T : F) {f : F → α} {r : α}
    (h : ∀ U (_ : Pad T U), r = f U) :
    finalVal f = r := by
  have e : ∀ᶠ U in atTop, f U = r := by
    filter_upwards [eventually_ge_atTop T] with U hU
    obtain ⟨p⟩ := hU
    exact (h U p).symm
  have g : ∀ᶠ U in atTop, f U = finalVal f :=
    Classical.epsilon_spec (show ∃ s, ∀ᶠ U in atTop, f U = s from ⟨_, e⟩)
  obtain ⟨U, d, t⟩ := (e.and g).exists
  exact t.symm.trans d

instance : Zero (Point W A) := ⟨read (fun _ => 0)⟩

lemma rep_zero : Rep (0 : W (A ▣ T)) 0 :=
  rep_read fun _ p => (p.after A).flow_zero

instance : Dist (Point W A) := ⟨fun a b => finalVal fun T => dist (view a T) (view b T)⟩

lemma Rep.dist (hx : Rep x a) (hy : Rep y b) : dist a b = dist x y := by
  refine final_eq T fun U p => ?_
  rw [← hx.run p, ← hy.run p]
  exact ((p.after A).dist_flow x y).symm

instance : MetricSpace (Point W A) where
  dist_self a := by
    obtain ⟨_, x, h⟩ := one a
    rw [h.dist h, dist_self]
  dist_comm a b := by
    obtain ⟨_, x, y, h, k⟩ := two a b
    rw [h.dist k, k.dist h, dist_comm]
  dist_triangle a b c := by
    obtain ⟨_, x, y, z, h, k, l⟩ := three a b c
    rw [h.dist l, h.dist k, k.dist l]
    exact dist_triangle ..
  eq_of_dist_eq_zero := by
    intro a b
    obtain ⟨_, x, y, h, k⟩ := two a b
    rw [h.dist k, h.eq_iff k, dist_eq_zero]
    exact id

lemma Rep.size (hx : Rep x a) : size a = size x :=
  hx.dist rep_zero

lemma Rep.pair (hx : Rep x a) (hy : Rep y b) : pair a b = pair x y := by
  rw [AR.pair, AR.pair, hx.size, hy.size, hx.dist hy]

end OAI.NumberTheory.HeckeWeil.G.Dup
