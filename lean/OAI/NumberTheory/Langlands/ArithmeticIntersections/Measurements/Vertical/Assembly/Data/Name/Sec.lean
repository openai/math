module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Start

/-!
# Prices and rays on names
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

variable {d : Data p N L} {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

namespace Name

variable {X Y : d.Name w t}

/-- Secured on a bounded element. -/
def Sec (a : Apt N) (X : d.Name w t) (f : Price) : Prop :=
  ∃ u, d.Free w u ∧ ∃ x, X.CRep u x ∧ d.Secured u a x f

/-- Ray on a bounded element. -/
def Beam (a : Apt N) (X : d.Name w t) (f : Price) : Prop :=
  ∃ g, ∀ r : ℝ, 0 ≤ r → Sec a X (g + r • f)

/-- Inclusion of all secured prices. -/
def Pass (a : Apt N) (X : d.Name w t) {s} (Z : d.Name w s) : Prop :=
  ∀ f, Sec a X f → Sec a Z f

variable {a : Apt N} {f g : Price} {s : ℝ} {Z : d.Name w s}

lemma Pass.beam (h : Pass a X Z) (hf : Beam a X f) : Beam a Z f :=
  let ⟨_, hg⟩ := hf; ⟨_, fun r hr => h _ (hg r hr)⟩

lemma Pass.trans (h : Pass a X Y) (k : Pass a Y Z) : Pass a X Z :=
  fun _ hf => k _ (h _ hf)

lemma Sec.bound (hf : Sec a X f) : Bound X :=
  let ⟨_, c, _, hx, _⟩ := hf; hx.bound c

lemma Beam.bound (hf : Beam a X f) : Bound X :=
  let ⟨_, h⟩ := hf; (h 0 le_rfl).bound

lemma CRep.sec (hx : X.CRep u x) (c : d.Free w u) (hf : d.Secured u a x f) :
    Sec a X f :=
  ⟨_, c, _, hx, hf⟩

lemma CRep.beam (hx : X.CRep u x) (c : d.Free w u) (hf : d.Ray u a x f) :
    Beam a X f :=
  let ⟨_, h⟩ := hf; ⟨_, fun r hr => hx.sec c (h r hr)⟩

variable [Law d]

lemma Sec.extend (hf : Sec a X f) (h : w ≤ u) : Sec a (map h X) f := by
  obtain ⟨_, c, _, hx, hf⟩ := hf
  obtain ⟨ρ, _, fix, le, k⟩ := Law.replay c h
  exact (((hx.rename fix).extend le).image h k.le).sec k
    ((hf.rename hx.1.live ρ).extend (hx.1.live.rename ρ) le)

lemma Beam.extend (hf : Beam a X f) (h : w ≤ u) : Beam a (map h X) f :=
  let ⟨_, hg⟩ := hf; ⟨_, fun r hr => (hg r hr).extend h⟩

lemma sec_zero : Sec a (0 : d.Name w t) f :=
  (crep_val compact_zero t).sec cost_refl secured_zero

lemma beam_zero : Beam a (0 : d.Name w t) f := ⟨0, fun _ _ => sec_zero⟩

lemma beam_scalar (z : Cp p) (hf : f.2 ≤ 0) :
    Beam a (algebraMap _ (d.Name w t) z) f :=
  (crep_val (compact_sc z) t).beam cost_refl (ray_sc z hf)

lemma Sec.neg (hf : Sec a X f) : Sec a (-X) f :=
  let ⟨_, c, _, hx, hf⟩ := hf; hx.neg.sec c (hf.neg hx.1.live)

lemma Beam.neg (hf : Beam a X f) : Beam a (-X) f :=
  let ⟨_, h⟩ := hf; ⟨_, fun _ hr => (h _ hr).neg⟩

lemma Sec.drop (hf : Sec a X f) {b} (hb : 0 ≤ b) : Sec a X (lower f b) :=
  let ⟨_, c, _, hx, hf⟩ := hf; hx.sec c (hf.drop hx.1.live hb)

omit [Law d] in
lemma Sec.grade {b} (hf : Sec a X (vert t b)) : Grade X b :=
  let ⟨_, c, _, hx, hf⟩ := hf; hx.1.grade c ⟨hx.1.live, (secured_vert ..).mp hf⟩

variable [Nontrivial N]

lemma Bound.vertical (hx : Bound X) (a) {b} (g : Grade X b) :
    Sec a X (vert t b) :=
  let ⟨_, c, _, hx⟩ := hx; hx.sec c ((hx.1.of_grade g).secured a)

lemma Pass.grade (h : Pass a X Y) (hx : Bound X) {b} (g : Grade X b) :
    Grade Y b :=
  (h _ (hx.vertical a g)).grade

lemma Rel.pass (h : Rel X Z) (a) : Pass a X Z := by
  rintro _ ⟨_, c, _, hx, hf⟩
  exact (h.transfer hx).sec c hf

lemma CRep.of_sec (hx : X.CRep u x) (hf : Sec a X f) :
    d.Secured u a x f := by
  obtain ⟨_, c, _, hy, hf⟩ := hf.extend hx.1.le
  have hx' := hx.extend c.le
  exact hx.1.live.read_of_free c
    (hf.of_null hy.2 hx'.2 (hy.preimage.1.unique hx'.1))

lemma CRep.sec_iff (hx : X.CRep u x) (c : d.Free w u) :
    Sec a X f ↔ d.Secured u a x f :=
  ⟨hx.of_sec, hx.sec c⟩

lemma CRep.of_beam (hx : X.CRep u x) (hf : Beam a X f) : d.Ray u a x f :=
  let ⟨_, h⟩ := hf; ⟨_, fun _ hr => hx.of_sec (h _ hr)⟩

lemma CRep.beam_iff (hx : X.CRep u x) (c : d.Free w u) :
    Beam a X f ↔ d.Ray u a x f :=
  ⟨hx.of_beam, hx.beam c⟩

lemma sec_val_iff (hx : d.Compact w x) :
    Sec a (val w t x) f ↔ d.Secured w a x f :=
  (crep_val hx t).sec_iff cost_refl

lemma beam_val_iff (hx : d.Compact w x) :
    Beam a (val w t x) f ↔ d.Ray w a x f :=
  (crep_val hx t).beam_iff cost_refl

lemma Sec.add (hf : Sec a X f) (hg : Sec a Y f) : Sec a (X+Y) f := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := hf.bound.both hg.bound
  exact (hx.add hy).sec c ((hx.of_sec hf).add (hy.of_sec hg) hx.2 hy.2)

lemma Sec.sub (hf : Sec a X f) (hg : Sec a Y f) : Sec a (X-Y) f := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Sec.along (hf : Sec a X f) (hg : Beam a X g) {r : ℝ} (hr : 0 ≤ r) :
    Sec a X (f + r • g) := by
  obtain ⟨_, c, _, hx, hf⟩ := hf
  exact hx.sec c (hf.along hx.1.live (hx.of_beam hg) hr)

lemma Beam.add (hf : Beam a X f) (hg : Beam a Y f) : Beam a (X+Y) f := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := hf.bound.both hg.bound
  exact (hx.add hy).beam c ((hx.of_beam hf).add_signal (hy.of_beam hg) hx.2 hy.2)

lemma Beam.sub (hf : Beam a X f) (hg : Beam a Y f) : Beam a (X-Y) f := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Beam.mono (hf : Beam a X f) (h : g.1 = f.1) (le : g.2 ≤ f.2) :
    Beam a X g := by
  obtain ⟨_, c, _, hx⟩ := hf.bound
  exact hx.beam c ((hx.of_beam hf).mono hx.1.live h le)

lemma Beam.mul {q b r} (hf : Beam a X (q,b)) (hg : Beam a Y (q,r)) :
    Beam a (X*Y) (q,b+r) := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := hf.bound.both hg.bound
  exact (hx.mul hy).beam c ((hx.of_beam hf).mul (hy.of_beam hg) hx.1.live hy.1.live)

lemma Beam.smul (hf : Beam a X f) (z : Cp p) : Beam a (z • X) f := by
  obtain ⟨q, b⟩ := f
  rw [Algebra.smul_def]
  have hz := beam_scalar (w := w) (t := t) (a := a) (f := (q,0)) z le_rfl
  simpa only [zero_add] using hz.mul hf

lemma Bound.isClosed_beam (hx : Bound X) (a) : IsClosed {f | Beam a X f} := by
  obtain ⟨_, c, _, hx⟩ := hx
  simp only [hx.beam_iff c]
  exact hx.1.live.isClosed_ray a

lemma Bound.sec_of_lower (hx : Bound X) (h : ∀ b, 0 < b → Sec a X (lower f b)) :
    Sec a X f := by
  obtain ⟨_, c, _, hx⟩ := hx
  exact hx.sec c (hx.1.live.secured_of_lower fun b hb => hx.of_sec (h b hb))

lemma Beam.pass {k} (hf : Beam a X f) (hg : Beam a Y (-f)) (hd : f.1 ≠ 0)
    (hk : Beam a X k) (kd : k.1 ≠ 0) (kb : 0 < k.2) :
    Pass a (X+Y) X := by
  obtain ⟨_, c, ⟨_, hx⟩, _, hy⟩ := hf.bound.both hg.bound
  intro _ h
  exact hx.sec c (secant hx.2 hy.2 (hx.of_beam hf) (hy.of_beam hg) hd
    (hx.of_beam hk) kd kb ((hx.add hy).of_sec h)).1

lemma Pass.other (h : Pass a (X+Y) X) : Pass a (X+Y) Y := by
  intro f hf
  simpa using hf.sub (h _ hf)

variable {S : Set Plane}

lemma Sec.of_fence (hf : Sec a X f) (hS : Fence (Beam a X) S)
    (le : ∀ q ∈ S, eval g q ≤ eval f q) : Sec a X g := by
  obtain ⟨_, c, _, hx, hf⟩ := hf
  exact hx.sec c (hf.of_fence hx.1.live (hS.mono fun _ => hx.of_beam) le)

lemma Bound.beam_of_fence (hx : Bound X) (hS : Fence (Beam a X) S)
    (le : ∀ q ∈ S, eval f q ≤ 0) : Beam a X f := by
  obtain ⟨_, c, _, hx⟩ := hx
  exact hx.beam c (hx.1.live.ray_of_fence (hS.mono fun _ => hx.of_beam) le)

lemma zero_of_fence (hS : Fence (Beam a X) ∅) : X = 0 := by
  obtain ⟨_, _, _, hb, _⟩ := hS.guard (by simp)
  obtain ⟨_, c, _, hx⟩ := hb.bound
  apply eq_of_rep_null c hx.1 (rep_zero c.le)
  rw [sub_zero]
  exact hx.1.live.null_of_fence (hS.mono fun _ => hx.of_beam)

lemma Beam.zero (hf : Beam a X f) (hg : Beam a X (-f)) (hd : f.1 ≠ 0) (hb : f.2 ≠ 0) :
    X = 0 := by
  apply zero_of_fence (a := a)
  rw [← (disjoint_side_neg f).inter_eq]
  exact (Fence.single hf hd hb).inter (.single hg (neg_ne_zero.mpr hd) (neg_ne_zero.mpr hb))

lemma close_fence (hS : Fence (Beam a X) S) (hz : 0 ∉ S)
    {b} (g : Grade X b) {b' ε} (he : ENNReal.ofReal (b'-b) * Λ Plane S < ENNReal.ofReal ε) :
    Close ε b' X := by
  obtain ⟨_, _, _, hb, _⟩ := hS.guard hz
  obtain ⟨_, c, _, hx⟩ := hb.bound
  exact close_fence_rep (hx.1.of_grade g) hx.1 c (hS.mono fun _ => hx.of_beam) hz he

omit [Nontrivial N] in
lemma Bound.rails (hx : Bound X) (a) : ∃ n, Rails (Beam a X) n := by
  obtain ⟨_, c, _, hx⟩ := hx
  obtain ⟨_, r, l⟩ := hx.2.rails a
  exact ⟨_, hx.beam c r, hx.beam c l⟩

lemma Beam.low_eq {c} (hf : Beam a X (vert 1 (-c))) (hc : c ≠ 0) : low hc X = X := by
  obtain ⟨_, k, _, hx⟩ := hf.bound
  obtain ⟨_, g⟩ := hx.1.live.has
  exact hx.1.low_eq k (Right.of_ray (hx.of_beam hf) g (fun _ _ => hx.2.live _)).low hc

lemma Beam.low_eq_zero {c} (hf : Beam a X (vert (-1) c)) (hc : c ≠ 0) : low hc X = 0 := by
  obtain ⟨_, k, _, hx⟩ := hf.bound
  obtain ⟨_, g⟩ := hx.1.live.has
  exact hx.1.low_eq_zero k (Left.of_ray (hx.of_beam hf) g (fun _ _ => hx.2.live _)).high hc

lemma trunc_eq_of_rails {n} (h : Rails (Beam a X) n) : trunc n X = X := by
  rw [trunc_eq, h.1.low_eq, h.2.low_eq_zero, sub_zero]

lemma Limits.bound_of_pass {seq} (h : Limits seq Y)
    (hx : Bound X) (k : ∀ i, Pass a X (seq i)) :
    Bound Y := by
  obtain ⟨n, r, l⟩ := hx.rails a
  have e := (h.trunc_map n).eq h (Eventually.of_forall fun i =>
    trunc_eq_of_rails ⟨(k i).beam r, (k i).beam l⟩)
  exact e ▸ trunc_bound Y n

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
