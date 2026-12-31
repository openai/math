module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Seats.Seat

/-!
# Restoring across the veil

A correction works on an assembly regime with a baseline and
a hole (separated tuples). On hole tuples the correction must
vanish; moreover a tuple can avoid the hole only if every input
has positive mark.

To remove bins at one seat, replace the correction with the sum
over formal bin choices. Vanishing on the hole is preserved.
For rendering, we can instead sum **baseline plus correction**
on actual bin pieces, using two facts:

* The actual pieces sum exactly to the input.
* Using actual pieces in a correction is indistinguishable
  on positive shards: they and formal cuts differ only at
  nonpositive frequency, thus invoking the hole.

Mask bookkeeping: for seats awaiting bin removal, rendering
requires actual binned wires and vanishing requires binned
inputs. After removal, vanishing requires nothing there, while
rendering may still require a coarse slope bound there.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

namespace Seats

open Function (update)
open Air Mesh

structure Regime where
  μ : ℝ
  nn : 0 ≤ μ
  s : Finset ℕ
  base : Loom
  solid : Solid s base
  hole : Rack ℝ → Prop
  escape {f} {c : Pixel} {x : Rack (Air c.D)} :
    Rowed c.v s f x → ¬hole f → ∀ a, used s a → 0 < read f a

structure Patch (K : Regime) (m : Masks) (d : ℕ) (g : Loom) : Prop where
  solid : Solid K.s g
  hole {c : Pixel} {f x} :
    Rowed c.v K.s f x → K.hole f → Soft K.s m x → say c g x = 0
  render : Display K.μ K.s (fun i => (m (some i)).firm) (m none).firm d (K.base + g)


namespace Patch

variable {K : Regime} {m : Masks} {d : ℕ} {a : Seat} {g : Loom}

lemma mono (h : Patch K m d g) {e} (l : d ≤ e) : Patch K m e g :=
  ⟨h.solid,h.hole,h.render.mono l⟩

/-- Corrections ignore input behind the veil. -/
lemma veil (h : Patch K m d g) (ha : used K.s a)
    {c : Pixel} {x : Rack (Air c.D)}
    (soft : Soft K.s m x)
    (up : ∀ b, used K.s b → Rises c.D (read x b)) :
    pick c.D c.w (solo c g x a (front c.D (read x a))) = pick c.D c.w (say c g x) := by
  let z := back c.D (read x a)
  suffices pick c.D c.w (solo c g x a z) = 0 by
    obtain ⟨r,e⟩ := add_solo h.solid ha c x
    rw [← zero_add (pick _ _ (solo ..)),← this, ← map_add, e,e,
      ← map_add, back_front, ← e, solo, put_read]
  apply Seats.detect h.solid
  · intro b hb
    by_cases e : b = a
    · subst b; rw [read_put]; exact (up _ ha).cut ..
    rw [read_ne e]; exact up _ hb
  intro y f slots row
  by_cases k : K.hole f
  · refine h.hole row k ?_
    intro b hb
    obtain ⟨r,e⟩ := slots b hb
    rw [e]
    apply (m b).piece
    by_cases e : b=a
    · subst b; rw [read_put]; exact (m a).back (soft _ ha)
    rw [read_ne e]; exact soft _ hb

  refine mute h.solid ha ?_
  have hi : Bound .ab c.D.v 0 (read y a) := by
    obtain ⟨r,e⟩ := slots a ha
    rw [e,read_put]
    exact (back_bound c.D _).axial_cut (.inl rfl) .ab _
  exact hi.eq_zero (row_pure row ha).lo (by
    linarith [mul_pos (K.escape (c := c) row k _ ha) c.pos])


variable {T : Type 2} {D : T → Tube} {r : Room D} {X : Rack (Lampion D)}

lemma show_play (h : Patch K m d g) (hr : Hall K.μ r) (hx : Firm K.s m r X) :
    r.Render d (play (K.base+g) X) :=
  h.render hr (fun i hi => hx (some i) hi) (hx none trivial)

lemma firm_pair {s : Finset ℕ} {x z}
    (hx : ∀ i ∈ s, Good r (m (some i)).firm (x i))
    (hz : Good r (m none).firm z) :
    Firm s m r (x,z) := by
  intro b hb
  cases b with
  | none => exact hz
  | some i => exact hx _ hb

variable {J : Type}

/-- Sum over formal cuts. -/
def stitch (t : ℕ → Finset J) (g : J → Loom) (a : Seat) (u : J → Trick) : Loom :=
  fun D k w x z => ∑ j ∈ t k, via (g j) a (u j) D k w x z

structure Thread (K : Regime) (m : Masks) (d : ℕ) (a : Seat)
    (g : J → Loom) (n : J → Mask) (u : J → Trick) : Prop where
  here : used K.s a
  ok (j) : TrickOk (u j)
  soft (j d z : _) : (n j).soft d (u j d z)
  patch (j) : Patch K (update m a (n j)) d (g j)

namespace Thread
variable {G : J → Loom} {n : J → Mask} {u : J → Trick} (h : Thread K m d a G n u)
include h


lemma solid (t) : Solid K.s (stitch t G a u) :=
  fun D k => Clean.sum _ _ (fun j => via_solid (h.patch j).solid (h.ok j) h.here D k)

lemma hole {c : Pixel} {f x} (row : Rowed c.v K.s f x) (k : K.hole f)
    (soft : Soft K.s m x) {t} : say c (stitch t G a u) x = 0 := by
  unfold say Pixel.eval stitch
  apply Finset.sum_eq_zero
  intro j _
  exact (h.patch j).hole
    (put_row row ((h.ok j).pure (row_pure row h.here))) k (put_soft soft (h.soft ..))

omit h in
private lemma twice {α : Type*} (x : Rack α) (b y z) : put (put x b y) b z = put x b z := by
  cases b <;> simp [put]

lemma piece (hr : Hall K.μ r) (hx : Firm K.s m r X)
    (j : J) {y} (hy : Good r (n j).firm y)
    {p : T} (hp : r.sees p)
    (eq : u j (D p) (read X a p) = front (D p) (y p))
    {k w} (hw : bright (D p) w) :
    pick (D p) w (play (via (G j) a (u j)) X p k w) =
      pick (D p) w (play (G j) (put X a y) p k w) := by
  obtain ⟨v,hv,e⟩ := hw
  let c : Pixel := ⟨D p,k,w,v,hv,e⟩
  have firm := hx.put (a := a) (n := n j) hy
  refine Eq.trans ?_ ((h.patch j).veil h.here (c := c) (firm.soft hp) (firm.rises hr hp))
  rw [solo,cast_put,read_put,twice, ← eq,← read_cast]
  rfl


lemma restore (hr : Hall K.μ r) (hx : Firm K.s m r X)
    (t : ℕ → Finset J) (s : Finset J) (large : ∀ᶠ k in atTop, s ⊆ t k)
    {y : J → Lampion D} (hy : ∀ j, Good r (n j).firm (y j))
    (total : ∀ p, r.sees p → ∑ j ∈ s, y j p = read X a p)
    (tail : ∀ p, r.sees p → ∀ j ∉ s, y j p = 0)
    (eq : ∀ p, r.sees p → ∀ j, u j (D p) (read X a p) = front (D p) (y j p)) :
    Match r.sees (play (K.base+stitch t G a u) X)
      (∑ j ∈ s, play (K.base + G j) (put X a (y j))) := by
  filter_upwards [large] with k hk
  intro p hp w hw
  obtain ⟨v,hv,e⟩ := hw
  let c : Pixel := ⟨D p,k,w,v,hv,e⟩
  simp only [Finset.sum_apply]
  change pick _ _ (play K.base X p k w + ∑ j ∈ t k, play (via (G j) a (u j)) X p k w) =
    pick _ _ (∑ j ∈ s, (play K.base (put X a (y j)) p k w + play (G j) (put X a (y j)) p k w))
  have b : play K.base X p k w = ∑ j ∈ s, play K.base (put X a (y j)) p k w := by

    obtain ⟨l,f⟩ := add_solo K.solid h.here c (cast X p)
    change say c K.base (cast X p) = ∑ j ∈ s, say c K.base (cast (put X a (y j)) p)
    unfold solo at f
    simp_rw [cast_put,f]
    rw [← map_sum,total p hp, ← read_cast,← f,put_read]
  rw [Finset.sum_add_distrib,b,map_add,map_add,add_right_inj,map_sum,map_sum]
  refine Eq.trans (Finset.sum_congr (show t k = t k from rfl) (fun j _ =>
    h.piece hr hx j (hy j) hp (eq p hp j) ⟨v,hv,e⟩)) ?_
  refine (Finset.sum_subset hk ?_).symm
  intro j _ n
  rw [show play (G j) (put X a (y j)) p k w = 0 from
    mute (h.patch j).solid h.here (c := c) (x := cast (put X a (y j)) p)
      (by rw [read_cast,read_put,tail p hp j n]), map_zero]

end Thread


lemma slit_ok (μ i b j) : TrickOk (fun d x => slit μ d i b j x) where
  pure {d _ x} h := by
    rw [slit,AddMonoidHom.sub_apply,sub_eq_add_neg]
    have f (k) : Pure _ (cap d i (rung μ b k) b x) := h.cut ..
    exact ⟨(f _).up.add (f _).up.neg,(f _).lo.add (f _).lo.neg⟩
  ok C _ _ h := sub_mem (C.cap h _ _ _) (C.cap h _ _ _)

/-- Remove a bin. Only actual inputs need to be in the right half. -/
lemma bin (ha : used K.s a) (i b)
    (high : ∀ E x, Hand K.μ E x → (m a).firm E x → Palm E i (rung K.μ b 0) b x)
    {G : ℕ → Loom}
    (h : ∀ j, Patch K (update m a (localBin K.μ i b j)) d (G j)) :
    Patch K m (d+1) (stitch Finset.range G a (fun j E x => slit K.μ E i b j x)) := by
  have t := Thread.mk ha (slit_ok K.μ i b) (fun j E x => bin_slit K.nn E i b j x) h
  refine ⟨t.solid _,fun row off soft => t.hole row off soft, ?_⟩
  intro T D r hr x z hx hz
  have firm := firm_pair (m := m) hx hz
  have w := firm a ha
  refine hr.ops.bins w.wire i b (fun _ hp =>
    high _ _ (hr.ops.hand w.wire _ hp) (w.holds _ hp)) ?_

  intro s hs e n y hy pieces
  have good (j) : Good s (localBin K.μ i b j).firm (y j) :=
    ⟨hy j,fun p hp => (pieces p hp).bin _⟩
  refine ⟨_,fun j => (h j).show_play hs ((firm.grow e).put (good j)),
    t.restore hs (firm.grow e) _ _ ((eventually_ge_atTop n).mono fun _ hk =>
      Finset.range_mono hk) good (fun p hp => (pieces p hp).total) ?_
      (fun p hp => (pieces p hp).agree)⟩
  exact fun p hp j hj => (pieces p hp).tail j (by simpa using hj)


def dark (μ : ℝ) (b : Bool) : Mask :=
  lax (fun E => Palm E (aisle b) (μ/2) false)

lemma cap_ok (i t b) : TrickOk (fun E x => cap E i t b x) where
  pure h := h.cut ..
  ok C _ _ h := C.cap h ..

lemma cross (ha : used K.s a) {G : Bool → Loom}
    (h : ∀ b, Patch K (update m a (dark K.μ b)) d (G b)) :
    Patch K m (d+2)
      (stitch (fun _ => Finset.univ) G a (fun b E x => cap E .bc (K.μ/2) b x)) := by
  have t := Thread.mk ha (cap_ok .bc (K.μ/2)) (fun _ _ _ => trivial) h
  refine ⟨t.solid _,fun row off soft => t.hole row off soft, ?_⟩
  intro T D r hr x z hx hz
  have firm := firm_pair (m := m) hx hz
  refine hr.ops.split (firm a ha).wire .bc (K.μ/2) (le_abs_self _) ?_
  intro s hs e y hy pieces
  have good (b) : Good s (dark K.μ b).firm (y b) :=
    ⟨hy b,fun p hp => (hs.ops.hand (hy b) p hp).low b ((pieces p hp).palm b)⟩
  refine hs.ops.eqv ?_ (t.restore hs (firm.grow e) _ Finset.univ
    (.of_forall fun _ => le_rfl) good ?_ (by simp) (fun p hp => (pieces p hp).agree))

  · rw [Fintype.sum_bool]
    have both (b) := (h b).show_play hs ((firm.grow e).put (good b))
    exact hs.ops.add (both _) (both _)
  · intro p hp; rw [Fintype.sum_bool]; exact (pieces p hp).total

end Patch

end Seats

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
