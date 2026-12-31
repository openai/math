module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Vertical
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Elements of bounded vertical spectrum and their transport
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} [Law d] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

variable {s : ℝ}

lemma Compact.rename (hx : d.Compact w x) (ρ) :
    d.Compact (d.renameW ρ w) (d.renameZ ρ x) := by
  obtain ⟨_, _, _, _, l, r⟩ := hx
  exact ⟨_, _, _, _, l.rename ρ, r.rename ρ⟩

lemma Compact.null_time [Nontrivial N] (hx : d.Compact w x) (h : d.Null w s x) (t) :
    d.Null w t x := by
  obtain ⟨_, c, C, l, r⟩ := hx.at_time s
  obtain ⟨a⟩ := (inferInstance : Nonempty (Apt N))
  intro b
  rcases le_total t s with ht | ht
  · simpa using Left.of_ray (l.ray a) (h (b+(t-s)*c)) (fun _ _ => hx.live _) t ht
  · simpa using Right.of_ray (r.ray a) (h (b+(t-s)*C)) (fun _ _ => hx.live _) t ht

namespace Name

def CRep (X : d.Name w t) (u : d.W) (x : d.Z) : Prop :=
  X.Rep u x ∧ d.Compact u x

/-- Has bounded vertical spectrum, i.e., is representable by a compact
signal in a free extension. -/
def Bound (X : d.Name w t) : Prop :=
  ∃ u, d.Free w u ∧ ∃ x, X.CRep u x

variable {X Y : d.Name w t}

omit [Law d] in
lemma CRep.bound (hx : X.CRep u x) (c : d.Free w u) : Bound X :=
  ⟨_, c, _, hx⟩

lemma CRep.extend (hx : X.CRep u x) (h : u ≤ v) : X.CRep v x :=
  ⟨hx.1.extend h, hx.2.extend h⟩

lemma CRep.rename (hx : X.CRep u x) {ρ} (fix : d.Fixes ρ w) :
    X.CRep (d.renameW ρ u) (d.renameZ ρ x) :=
  ⟨hx.1.rename fix, hx.2.rename _⟩

lemma CRep.image (hx : X.CRep v x) (h : w ≤ u) (k : u ≤ v) : (map h X).CRep v x :=
  ⟨hx.1.map h k, hx.2⟩

lemma CRep.preimage {h : w ≤ u} (hx : (map h X).CRep v x) : X.CRep v x :=
  ⟨hx.1.2, hx.2⟩

lemma Bound.eventually (hx : Bound X) : ∀ᶠ u in generic w, ∃ x, X.CRep u x := by
  obtain ⟨_, c, _, hx⟩ := hx
  exact replay_generic c fun _ f _ h => ⟨_, (hx.rename f).extend h⟩

lemma Bound.both (hx : Bound X) (hy : Bound Y) :
    ∃ u, d.Free w u ∧ (∃ x, X.CRep u x) ∧ (∃ y, Y.CRep u y) :=
  free_get (hx.eventually.and hy.eventually)

lemma Bound.extend (hx : Bound X) (h : w ≤ u) : Bound (map h X) := by
  obtain ⟨_, c, _, hx⟩ := free_get (hx.eventually.filter_mono (generic_le h))
  exact (hx.image h c.le).bound c

lemma crep_val (hx : d.Compact w x) (t) : (val w t x).CRep w x :=
  ⟨rep_val (hx.live t), hx⟩

lemma bound_val (hx : d.Compact w x) (t) : Bound (val w t x) :=
  (crep_val hx t).bound cost_refl

lemma bound_scalar (r : Cp p) : Bound (algebraMap _ (d.Name w t) r) :=
  bound_val (compact_sc r) t

lemma bound_zero : Bound (0 : d.Name w t) := bound_val compact_zero t

lemma bound_one : Bound (1 : d.Name w t) := bound_val compact_one t

lemma CRep.neg (hx : X.CRep u x) : (-X).CRep u (-x) :=
  ⟨hx.1.neg, hx.2.neg⟩

lemma Bound.neg (hx : Bound X) : Bound (-X) :=
  let ⟨_, c, _, hx⟩ := hx; hx.neg.bound c

variable [Nontrivial N]

lemma CRep.add (hx : X.CRep u x) (hy : Y.CRep u y) : (X+Y).CRep u (x+y) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩

lemma Bound.add (hx : Bound X) (hy : Bound Y) : Bound (X+Y) := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := hx.both hy
  exact (hx.add hy).bound c

lemma CRep.sub (hx : X.CRep u x) (hy : Y.CRep u y) : (X-Y).CRep u (x-y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

lemma Bound.sub (hx : Bound X) (hy : Bound Y) : Bound (X-Y) := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := hx.both hy
  exact (hx.sub hy).bound c

lemma CRep.mul (hx : X.CRep u x) (hy : Y.CRep u y) : (X*Y).CRep u (x*y) :=
  ⟨hx.1.mul hy.1, hx.2.mul hy.2⟩

lemma Bound.mul (hx : Bound X) (hy : Bound Y) : Bound (X*Y) := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := hx.both hy
  exact (hx.mul hy).bound c

lemma CRep.pow (hx : X.CRep u x) (n : ℕ) : (X^n).CRep u (x^n) :=
  ⟨hx.1.pow n, hx.2.pow n⟩

lemma Bound.pow (hx : Bound X) (n : ℕ) : Bound (X^n) :=
  let ⟨_, c, _, hx⟩ := hx; (hx.pow n).bound c

lemma Bound.smul (hx : Bound X) (r : Cp p) : Bound (r • X) := by
  rw [Algebra.smul_def]; exact (bound_scalar r).mul hx

lemma trunc_bound (X : d.Name w t) (n) : Bound (trunc n X) := by
  obtain ⟨_, c, _, hx⟩ := X.realize
  obtain ⟨_, k, _, hy, h⟩ := realize_trunc hx.live n
  exact ⟨_, c.trans_free k, _, h (hx.extend k.le), hy⟩

/-! ## Transport -/

/-- The transport relation: the names have a common compact
representative in some free extension. -/
def Rel (X : d.Name w t) (Z : d.Name w s) : Prop :=
  ∃ u, d.Free w u ∧ ∃ x, X.CRep u x ∧ Z.CRep u x

variable {Z Z' : d.Name w s}

omit [Law d] [Nontrivial N] in
lemma Rel.symm (h : Rel X Z) : Rel Z X :=
  let ⟨_, c, _, hx, hz⟩ := h; ⟨_, c, _, hz, hx⟩

omit [Law d] [Nontrivial N] in
lemma Rel.bound (h : Rel X Z) : Bound X :=
  let ⟨_, c, _, hx, _⟩ := h; hx.bound c

omit [Nontrivial N] in
lemma Rel.eventually (h : Rel X Z) :
    ∀ᶠ u in generic w, ∃ x, X.CRep u x ∧ Z.CRep u x := by
  obtain ⟨_, c, _, hx, hz⟩ := h
  exact replay_generic c fun _ f _ k => ⟨_, (hx.rename f).extend k, (hz.rename f).extend k⟩

/-- Any compact representative works across times. -/
lemma Rel.transfer (h : Rel X Z) (hx : X.CRep u x) : Z.CRep u x := by
  obtain ⟨_, c, _, hy, hz⟩ := free_get (h.eventually.filter_mono (generic_le hx.1.le))
  refine ⟨Z.replete hx.1.le (hx.2.live _) c hz.1 ?_, hx.2⟩
  have hx := hx.extend c.le
  exact (hx.2.sub hy.2).null_time (hx.1.unique hy.1) _

lemma Rel.unique (h : Rel X Z) (k : Rel X Z') : Z = Z' := by
  obtain ⟨_, c, _, hx, hz⟩ := h
  exact eq_of_rep c hz.1 (k.transfer hx).1

lemma Bound.rel (hx : Bound X) (s : ℝ) : ∃ Z : d.Name w s, Rel X Z := by
  have pR : Proto w s X.CRep := {
    valid := fun hx => ⟨hx.1.le, hx.2.live s⟩
    extend := CRep.extend
    rename := fun hx f => hx.rename f
    realize := hx
    unique := fun hx hy => (hx.2.sub hy.2).null_time (hx.1.unique hy.1) _
  }
  obtain ⟨_, c, _, hx⟩ := hx
  exact ⟨pR.name, _, c, _, hx, pR.rep hx, hx.2⟩

omit [Nontrivial N] in
lemma rel_val (hx : d.Compact w x) (t s) : Rel (val w t x) (val w s x) :=
  ⟨_, cost_refl, _, crep_val hx _, crep_val hx _⟩

omit [Nontrivial N] in
lemma rel_scalar (r : Cp p) :
    Rel (algebraMap _ (d.Name w t) r) (algebraMap _ (d.Name w s) r) :=
  rel_val (compact_sc _) _ _

omit [Nontrivial N] in
lemma rel_zero : Rel (0 : d.Name w t) (0 : d.Name w s) :=
  rel_val compact_zero _ _

lemma Rel.add (h : Rel X Z) (k : Rel Y Z') : Rel (X+Y) (Z+Z') := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := h.bound.both k.bound
  exact ⟨_, c, _, hx.add hy, (h.transfer hx).add (k.transfer hy)⟩

lemma Rel.sub (h : Rel X Z) (k : Rel Y Z') : Rel (X-Y) (Z-Z') := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := h.bound.both k.bound
  exact ⟨_, c, _, hx.sub hy, (h.transfer hx).sub (k.transfer hy)⟩

lemma Rel.mul (h : Rel X Z) (k : Rel Y Z') : Rel (X*Y) (Z*Z') := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := h.bound.both k.bound
  exact ⟨_, c, _, hx.mul hy, (h.transfer hx).mul (k.transfer hy)⟩

lemma rel_trunc (c : d.Free w u) (hx : X.Rep u x) (hz : Z.Rep u x) (n) :
    Rel (trunc n X) (trunc n Z) := by
  obtain ⟨_, k, _, hy, h⟩ := realize_trunc hx.live n
  exact ⟨_, c.trans_free k, _, ⟨h (hx.extend k.le), hy⟩, h (hz.extend k.le), hy⟩

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
