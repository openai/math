module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Msg.Peels
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Loom

/-!
# Local transfer API
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

structure Braid where
  M : Lab finiteKit
  U : Lab finiteKit
  V : Lab finiteKit

namespace Braid
variable (b : Braid)

abbrev Y := b.M.prod (b.U.prod b.V)

abbrev loom (A N : Lab finiteKit) : Loom finiteKit := ⟨A,N,b.M,b.U,b.V⟩

def read (H : Geo finiteKit) (t : ℝ) : Readout H b.Y (State H b.M) :=
  fun {A N} => (b.loom A N).read t

end Braid

structure Dial (ι : Type) (H : Geo finiteKit) where
  D : ALab finiteKit
  J : Mark ι Unit D
  t : ℝ
  x : State H D.lab

variable {ι : Type} {H : Geo finiteKit}

namespace Dial
variable (d : Dial ι H)

structure Good (w : ℝ) : Prop where
  geo : Compression.Good H w
  valid : d.J.Valid
  caps : Caps d.D d.x 0 d.t

def scale (w : ℝ) := d.t * √w

/-- Can shorten to a less precise digit with this period coverage. -/
def Dawn [Fintype ι] (R : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ (D : ALab finiteKit) (J : Mark ι Unit D) (x : State H D.lab),
    J.Valid ∧ Caps D x 0 (r * d.t) ∧
    Refines d.J J (r * d.t) (interp 0 d.x r) x ∧
    ∀ z : V ι, ∃ j ∈ J.J0, dist z j.1 ≤ R

variable [Fintype ι]

def YA (b : Braid) (m : Msg ι Unit b.Y) : State H b.M :=
  observe (b.read H d.t) m d.J d.t d.x

end Dial

def tug (ι : Type) (e : ℝ) := realC * dimCost ι * e ^ (1/3 : ℝ)

namespace Braid

structure Part (b b' : Braid) where
  m : Piece b.M b'.M
  u : Piece b.U b'.U
  v : Piece b.V b'.V

def Part.y {b b'} (p : Part b b') : Piece b.Y b'.Y :=
  p.m.prod (p.u.prod p.v)

variable {C : Lab finiteKit}

/-- Reading all but a prefix of shifts. -/
def Early (b : Braid) (p : Piece b.Y C) : Prop :=
  (∃ e : Gate p.rest b.U, ∀ y, e (p.compl y) = y.2.1) ∨
    (∃ e : Gate p.rest (b.U.prod b.V), ∀ y, e (p.compl y) = y.2)

abbrev solo (M : Lab finiteKit) : Braid := ⟨M,finiteKit.unit,finiteKit.unit⟩

end Braid

variable {Y C : Lab finiteKit}

/-- Adding an independent shift. -/
def sew (p : Piece Y C) (m : Msg ι Unit C) (f : p.rest → G ι Unit) :=
  (m.pad p.rest f).pull (M' := Y) p.coord

class BraidAPI : Prop where
  probe (H : Geo finiteKit) (w : ℝ) (g : Compression.Good H w) (t : ℝ) (ht : 0 ≤ t)
    (b : Braid) : IsProbe H t b.Y (b.read H t)
  stretch {ι : Type} [Fintype ι] {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}
    (g : d.Good w) {b b' : Braid} (p : Braid.Part b b') {m : Msg ι Unit b'.Y} (hm : m.Valid) :
    push p.m.coord (d.YA b (m.pull p.y)) = d.YA b' m ⊗ₑ 0
  peel {ι : Type} [Fintype ι] {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}
    (g : d.Good w) {R : ℝ} (net : d.Dawn R)
    {b : Braid} {C : Lab finiteKit} {p : Piece b.Y C} (first : b.Early p)
    {m : Msg ι Unit C} (hm : m.Valid) {e h : ℝ} (he : 0 ≤ e) (pe : m.Peels R e h)
    (f : p.rest → G ι Unit) :
    dist (d.YA b (sew p m f)) (d.YA b (m.pull p)) ≤ 2 * tug ι e * d.scale w
  solo {ι : Type} [Fintype ι] {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}
    (g : d.Good w) {M : Lab finiteKit} {m : Msg ι Unit M} (hm : m.Valid)
    {δ : ℝ} (hd : 0 ≤ δ) (c : cost m d.J d.t d.x ≤ δ * d.t * w) :
    dist (d.YA (.solo M) (m.pull Prod.fst)) (compress m d.J d.t d.x)
      ≤ 20 * pairFactor M δ * d.scale w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Message calculus
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression

variable {ι : Type} {M N P : Lab finiteKit} {m : Msg ι Unit M}

lemma pull_valid (h : m.Valid) (p : Piece N M) : (m.pull p).Valid := by
  refine ⟨h.pos,?_⟩
  intro s hs
  obtain ⟨s,h',rfl⟩ := Option.map_eq_some_iff.mp hs
  have k (b) : Nat.card {i // s.bit (p i) = b} =
      Nat.card {j // s.bit j = b} * Nat.card p.rest := by
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact {
      toFun := fun i => (⟨_,i.property⟩,p.compl i)
      invFun := fun j => ⟨p.coord.symm (j.1,j.2), by simpa using j.1.property⟩
      left_inv := fun _ => Subtype.ext (p.coord.symm_apply_apply _)
      right_inv := fun j => Prod.ext (Subtype.ext (p.apply_symm _))
        (congrArg (fun x : M × p.rest => x.2) (p.coord.apply_symm_apply _)) }
  change Nat.card {i // s.bit (p i) = true} = Nat.card {i // s.bit (p i) = false}
  rw [k, k, (h.fair s h' : Nat.card _ = _)]

lemma pull_pull (f : P → N) (g : N → M) (m : Msg ι Unit M) :
    (m.pull g).pull f = m.pull (g ∘ f) := by
  cases m with | mk σ s a => cases s <;> rfl

lemma pad_valid (h : m.Valid) (f : P → G ι Unit) : (m.pad P f).Valid :=
  ⟨h.pos,(pull_valid h (.fst M P)).fair⟩

section
variable (p : Piece N M) (m : Msg ι Unit M)

lemma sew_smooth (f) : (sew p m f).smooth = (m.pull p).smooth :=
  by cases m with | mk σ s a => cases s <;> rfl

lemma sew_zero : sew p m 0 = m.pull p :=
  Msg.ext rfl (sew_smooth ..) (funext fun _ => add_zero _)

end

lemma sew_valid (h : m.Valid) (p : Piece N M) (f) : (sew p m f).Valid := by
  refine ⟨h.pos,?_⟩
  rw [sew_smooth]
  exact (pull_valid h p).fair

lemma supports_pull {b : Box ι} (f : N → M) :
    b.Supports (m.pull f).smooth ↔ b.Supports m.smooth := by
  constructor
  · intro h s e
    exact h ⟨_,_,s.bit ∘ f⟩ (Option.map_eq_some_iff.mpr ⟨s,e,rfl⟩)
  · intro h s e
    obtain ⟨_,he,rfl⟩ := Option.map_eq_some_iff.mp e
    exact h _ he

variable {D : ALab finiteKit} {s : Stage ι Unit} {J : Mark ι Unit D}

lemma pull_stage (h : s.Valid m J) (f : N → M) : s.Valid (m.pull f) J :=
  ⟨h.covers,(supports_pull _).mpr h.supports,fun _ => h.mem _⟩

lemma shift_stage (h : s.Valid m J) (f : P → G ι Unit)
    (hf : ∀ j, f j ∈ grid (s.b.mesh m.σ) Unit) : s.Valid (m.pad P f) J :=
  ⟨h.covers,(pull_stage (N := M.prod P) h Prod.fst).supports,
   fun _ => add_mem (h.mem _) (hf _)⟩

lemma sew_stage (h : s.Valid m J) (p : Piece N M) (f)
    (hf : ∀ j, f j ∈ grid (s.b.mesh m.σ) Unit) : s.Valid (sew p m f) J :=
  pull_stage (shift_stage h f hf) _

namespace Dial

variable {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}

lemma Good.ok (h : d.Good w) (hm : m.Valid) : OK w m d.J d.t d.x :=
  ⟨h.geo,hm,h.valid,h.caps⟩

lemma Good.nt (h : d.Good w) : 0 ≤ d.t := h.caps.le
lemma Good.pos (h : d.Good w) : 0 < w := h.geo.pos
lemma Good.scale (h : d.Good w) : 0 ≤ d.scale w := mul_nonneg h.nt (Real.sqrt_nonneg _)

end Dial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
