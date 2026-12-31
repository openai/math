module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level

/-!
# Systems of scale balls on submodules
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

variable {R : Type} [Ring R]
variable {V : Type} [AddCommGroup V] [Module R V]
variable (hz : HZ →+* Module.End R V) (W : Submodule R V) (b : HR → Submodule R V)

/-- Image of W at one prime-power level (we allow composite base). -/
def levelImage (p : ℕ) : Submodule R V := W.map (hz (Level p))

/-- Ball properties and synchronization of kernels for W inside V. -/
structure Ruler : Prop where
  hz_mem (a : HZ) {v} : v ∈ W → hz a v ∈ W
  le (r) : b r ≤ W
  clip (r) : b (max r 1) = b r
  small {r s c : HR} {a : HZ} {v : V} (hr : 1 ≤ r) (hs : 1 ≤ s) (hc : QP c)
    (h : |a.intReal| * r ≤ c * s) : v ∈ b r → hz a v ∈ b s
  reflect {d : HZ} (hd : Den d) {r : HR} (hr : 1 ≤ r) {v : V} (hv : v ∈ W) :
    hz d v ∈ b (d.intReal * r) → v ∈ b r
  cover {d : HZ} (hd : Den d) {v : V} (hv : v ∈ W) : ∃ y ∈ W, v - hz d y ∈ b d.intReal
  gap {p : ℕ} (hp : 1 < p) :
    b topCut ⊓ levelImage hz W p ≤ b 1
  sync {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    b topCut ⊓ levelImage hz W p ≤ levelImage hz W q

/-- Extra property on bounded widths. -/
structure Plumb : Prop where
  low {p : ℕ} (hp : 1 < p) : b 1 ≤ levelImage hz W p
  high {p : ℕ} (hp : 1 < p) : W ≤ b topCut ⊔ levelImage hz W p

namespace Ruler

variable {hz W b}

def ball (h : Ruler hz W b) : Ball R W where
  hz := {
    toFun := fun a => (hz a).restrict (fun _ => h.hz_mem a)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp
  }
  b r := (b r).submoduleOf W
  small hr hs hc he _hv := h.small hr hs hc he _hv
  reflect hd _ hr v hv := h.reflect hd hr v.property hv
  cover hd v := by
    obtain ⟨y,hy,k⟩ := h.cover hd v.property
    exact ⟨⟨y,hy⟩,k⟩

def full (h : Ruler hz ⊤ b) : Ball R V where
  hz := hz
  b := b
  small hr hs hc he hv := h.small hr hs hc he hv
  reflect hd _ hr _ := h.reflect hd hr trivial
  cover hd v := by
    obtain ⟨y,-,k⟩ := h.cover hd (v := v) trivial
    exact ⟨y,k⟩

end Ruler

variable {V' : Type} [AddCommGroup V'] [Module R V']
variable (hz' : HZ →+* Module.End R V') (W' : Submodule R V') (b' : HR → Submodule R V')

/-- Certificate transporting a ruler along isomorphisms of W.
One-way zero test plus joint membership tests suffice.
-/
structure Dial (rel : V → V' → Prop) : Prop where
  le (r) : b r ≤ W
  right {v} : v ∈ W → ∃ v' ∈ W', rel v v'
  left {v'} : v' ∈ W' → ∃ v ∈ W, rel v v'
  null {v} : rel v 0 → v = 0
  sub {v₁ v₂ v₁' v₂'} : rel v₁ v₁' → rel v₂ v₂' → rel (v₁-v₂) (v₁'-v₂')
  hz_mem (a : HZ) {v} : v ∈ W → hz a v ∈ W
  act (a : HZ) {v v'} : rel v v' → rel (hz a v) (hz' a v')
  match_b {v v'} : rel v v' → ∀ r, (v ∈ b r ↔ v' ∈ b' r)

namespace Dial

variable {hz W b hz' W' b'} {rel : V → V' → Prop}
variable (f : Dial hz W b hz' W' b' rel)
include f

theorem lift_image {v v'} (h : rel v v') (a : HZ) (k : v' ∈ W'.map (hz' a)) :
    v ∈ W.map (hz a) := by
  obtain ⟨w',hw',rfl⟩ := k
  obtain ⟨w,hw,e⟩ := f.left hw'
  exact ⟨w,hw,sub_eq_zero.mp (f.null (by simpa using f.sub (f.act a e) h))⟩

theorem ruler (h : Ruler hz' W' b') : Ruler hz W b where
  hz_mem := f.hz_mem
  le := f.le
  clip r := by
    ext v
    by_cases hv : v ∈ W
    · obtain ⟨w,-,e⟩ := f.right hv
      rw [f.match_b e (max r 1),h.clip,← f.match_b e]
    · exact iff_of_false (fun k => hv (f.le _ k)) (fun k => hv (f.le _ k))
  small hr hs hc he hv := by
    obtain ⟨w,-,e⟩ := f.right (f.le _ hv)
    exact (f.match_b (f.act _ e) _).mpr (h.small hr hs hc he ((f.match_b e _).mp hv))
  reflect hd _ hr _ hv k := by
    obtain ⟨w,hw,e⟩ := f.right hv
    exact (f.match_b e _).mpr (h.reflect hd hr hw ((f.match_b (f.act _ e) _).mp k))
  cover hd _ hv := by
    obtain ⟨w,hw,e⟩ := f.right hv
    obtain ⟨y',hy',k⟩ := h.cover hd hw
    obtain ⟨y,hy,g⟩ := f.left hy'
    exact ⟨y,hy,(f.match_b (f.sub e (f.act _ g)) _).mpr k⟩
  gap {p} hp := by
    rintro _ ⟨hv,w,hw,rfl⟩
    obtain ⟨w',hw',e⟩ := f.right hw
    have s := f.match_b (f.act (Level p) e)
    exact (s _).mpr (h.gap hp ⟨(s _).mp hv,w',hw',rfl⟩)
  sync {p q} hp hq := by
    rintro _ ⟨hv,w,hw,rfl⟩
    obtain ⟨w',hw',e⟩ := f.right hw
    have k := f.act (Level p) e
    exact f.lift_image k _ (h.sync hp hq ⟨(f.match_b k _).mp hv,w',hw',rfl⟩)

theorem plumb (h : Plumb hz' W' b') : Plumb hz W b where
  low hp _ hv := by
    obtain ⟨w,-,e⟩ := f.right (f.le _ hv)
    exact f.lift_image e _ (h.low hp ((f.match_b e _).mp hv))
  high {p} hp v hv := by
    obtain ⟨w,hw,e⟩ := f.right hv
    obtain ⟨x,hx,_,⟨y',hy',rfl⟩,rfl⟩ := Submodule.mem_sup.mp (h.high hp hw)
    obtain ⟨y,hy,g⟩ := f.left hy'
    have m := f.match_b (f.sub e (f.act (Level p) g)) topCut
    exact Submodule.mem_sup.mpr
      ⟨_,m.mpr (by simpa),_,⟨y,hy,rfl⟩,sub_add_cancel ..⟩

end Dial
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
