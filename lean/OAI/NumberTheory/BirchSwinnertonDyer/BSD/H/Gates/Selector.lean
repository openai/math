module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Sign

@[expose] public section
noncomputable section

/-!
# Selector kernel

The common formula that holds across finite families of executions,
regardless of wire size/cost/bin range. On listening in thin band I,
the selector wire will equal this kernel (after listening). The filter
means "for n sufficiently large and then δ sufficiently small."

It is bilinear lace with axes the selector tripod. On a mode at
output horizontal r in I it is like a product but the first input's
frequency has to be at least about t·r. Symmetrically the complementary
part (product minus kernel) requires at most about t·r.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

open Filter Topology Spectral

abbrev Cue := ℕ × ℝ

def cues : Filter Cue := (atTop : Filter ℕ).curry (𝓝[>] 0)

def Thin (h : ℝ) (I : Band) := I.b ≤ (1+h)*I.a

/-- Selector threshold and precision. -/
structure Knob where
  t : ℝ
  h : ℝ
  left : 1/3 ≤ t
  right : t ≤ 4/5
  pos : 0 < h
  tiny : h ≤ 1/10000

instance : cues.NeBot := by
  constructor
  rw [Ne, ← empty_mem_iff_bot, cues, mem_curry_iff]
  intro h
  obtain ⟨_,h⟩ := h.exists
  obtain ⟨_,h⟩ := h.exists
  exact h

lemma cues_small {p : ℝ → Prop} (hp : ∀ᶠ δ in 𝓝[>] 0, p δ) :
    ∀ᶠ c in cues, p c.2 := eventually_curry_iff.mpr (Eventually.of_forall fun _ => hp)

namespace Knob
variable (k : Knob)

/-- Middle bands. -/
def mid (I : Band) : Band :=
  ⟨(k.t-10*k.h)*I.a, (k.t+10*k.h)*I.a,
   mul_pos (by linarith [k.tiny,k.left]) I.pos,
   mul_lt_mul_of_pos_right (by linarith [k.pos]) I.pos⟩

def other (I : Band) : Band :=
  ⟨(1-k.t-20*k.h)*I.a, (1-k.t+20*k.h)*I.a,
   mul_pos (by linarith [k.tiny,k.right]) I.pos,
   mul_lt_mul_of_pos_right (by linarith [k.pos]) I.pos⟩

/-- Geometric knots. -/
def plus (i : ℤ) := Real.exp (i*k.h)
def minus (i : ℤ) := -(k.plus (-i))

def slope (i j : ℤ) := k.t * k.plus i + (1-k.t) * k.minus j

def axis : Fin 7 := 6

def first : Line := ⟨axis,default⟩

def next (p : Bool) : Line := (first.dir p).other

def both (p q : Bool) : Line := (first.dir p).paired q

variable {R : Type} [CommRing R] [Spectra R]

def core (l : Line) (c : Cue) (x y : R) :=
  ∑ i ∈ bins c.1, ∑ j ∈ bins c.1, up l (k.slope i j) c.2
    (piece l k.plus c.1 c.2 i x * piece l k.minus c.1 c.2 j y)

def heart (c : Cue) (x y : R) :=
  ∑ p : Bool, ∑ q : Bool,
    k.core (both p q) c (signCut first c.2 p x) (signCut (next p) c.2 q y)

/-- The selector kernel. -/
def kernel (I : Band) (c : Cue) (x y : R) :=
  upper (k.mid I).b x * y + k.heart c (listen (k.mid I) x) (listen (k.other I) y)

lemma core_lace (l : Line) (c) (hl : l.axis = axis) :
    Lace {axis} (R := R) (k.core l c) :=
  .sum fun _ _ => .sum fun _ _ =>
    .basic (.piece _ _ _ _ _ hl) (.piece _ _ _ _ _ hl) (.up _ _ _ hl)

lemma heart_lace (c) : Lace {axis} (R := R) (k.heart c) :=
  .sum fun p _ => .sum fun q _ =>
    (k.core_lace (both p q) c (by simp [both,first])).pre
      (.signCut _ _ _ rfl) (.signCut _ _ _ (by simp [next,first]))

lemma lace (I c) : Lace {axis} (R := R) (k.kernel I c) :=
  (Lace.basic (.upper _) .id .id).add
    ((k.heart_lace c).pre (.listen _) (.listen _))

/-- Wire/execution contract in a given spectral ring. -/
def Selects (x y z : R) :=
  ∀ I, Thin k.h I → ∀ᶠ c in cues, listen I z = listen I (k.kernel I c x y)

variable [Spectral R]

lemma kernel_live {L} (hL : Free L {axis})
    {I c} {x y : R} {z} (v : Live L (k.kernel I c x y) z) :
    ∃ u w, Live L x u ∧ Live L y w ∧ Sums L z u w ∧ (k.mid I).a ≤ u.r := by
  rcases live_add v with a | b
  · obtain ⟨u,w,hx,hy,e⟩ := live_mul a
    obtain ⟨hx,r⟩ := live_upper hx
    exact ⟨_,_,hx,hy,e,(k.mid I).lt.le.trans r⟩
  · obtain ⟨u,w,hx,hy,e⟩ := (k.heart_lace c).live hL b
    obtain ⟨hx,r,-⟩ := live_listen hx
    exact ⟨_,_,hx,(live_listen hy).1,e,r⟩

lemma sub_kernel_live {L} (hL : Free L {axis})
    {I c} {x y : R} {z} (v : Live L (x*y - k.kernel I c x y) z) :
    ∃ u w, Live L x u ∧ Live L y w ∧ Sums L z u w ∧ u.r ≤ (k.mid I).b := by
  rw [kernel, ← sub_sub, ← sub_mul, upper_apply, sub_sub_cancel] at v
  rcases live_sub v with a | b
  · obtain ⟨u,w,hx,hy,e⟩ := live_mul a
    exact ⟨_,_,(live_lo hx).1,hy,e,(live_lo hx).2⟩
  · obtain ⟨u,w,hx,hy,e⟩ := (k.heart_lace c).live hL b
    obtain ⟨hx,-,r⟩ := live_listen hx
    exact ⟨_,_,hx,(live_listen hy).1,e,r⟩

end Knob
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
