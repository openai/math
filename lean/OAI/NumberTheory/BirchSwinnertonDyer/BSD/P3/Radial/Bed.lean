module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bounds


@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open scoped Classical
open Function

variable {ι : Type} {V : Type*} [AddCommGroup V]

abbrev Op (V : Type*) [AddCommGroup V] := AddMonoid.End V

lemma op_mul (a b : Op V) (x) : (a * b) x = a (b x) := rfl

lemma op_one (x) : (1 : Op V) x = x := rfl

lemma op_add (a b : Op V) (x) : (a + b) x = a x + b x := rfl

lemma op_sub (a b : Op V) (x) : (a - b) x = a x - b x := rfl

lemma op_zero (x) : (0 : Op V) x = 0 := rfl

lemma op_sum {α : Type*} (s : Finset α) (f : α → Op V) (x) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, op_zero]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, op_add, ih]

namespace Edge

def Balanced (e : Edge ι) (f : Form ι) := coeff f e.i = coeff f e.j

lemma pair_balanced (e : Edge ι) : e.Balanced e.pair := by simp [Balanced]

lemma total_balanced [Fintype ι] (e : Edge ι) : e.Balanced total := by simp [Balanced]

lemma Away.bal {e : Edge ι} {k : ι} (h : e.Away k) : e.Balanced (ax k) := by
  simp [Balanced, h.1, h.2]

lemma Apart.bal {e d : Edge ι} (h : e.Apart d) : d.Balanced e.pair :=
  (coeff_pair_away h.1).trans (coeff_pair_away h.2).symm

/-- Condition on the pair total and spectators. -/
inductive Flat (e : Edge ι) : Zone ι → Prop
| top : e.Flat ⊤
| high {f} (hf : e.Balanced f) (a : ℝ) : e.Flat (high f a)
| compl {s} (h : e.Flat s) : e.Flat sᶜ
| inf {s t} (hs : e.Flat s) (ht : e.Flat t) : e.Flat (s ⊓ t)

lemma Balanced.slab {e : Edge ι} {f} (hf : e.Balanced f) (a b : ℝ) : e.Flat (Radial.slab f a b) :=
  .inf (.high hf a) (.compl (.high hf b))

lemma Balanced.cut {e : Edge ι} {f} (hf : e.Balanced f) (I : Band) : e.Flat (I.cut f) :=
  hf.slab _ _

end Edge

/-- A graded radial system on `V` indexed by `ι` (in applications finite),
without the length condition yet. Boolean projections P and
idempotent rewrites W with image the piece for that leaf band,
kernel independent of orientation and depending on the band by width alone
(decreasing). Rewrites respect cuts by balanced forms.
Kernel inclusions and leaf preservation encoded by equations;
triangle in the form for pivoting an endpoint.
We don't need a no-hyperplane-mass axiom; we use half-open intervals throughout. -/
structure Bed (ι : Type) (V : Type*) [AddCommGroup V] where
  P : Zone ι → Op V
  W : Edge ι → Band → Op V
  top (x) : P ⊤ x = x
  compl (s x) : P sᶜ x = x - P s x
  comp (s t x) : P s (P t x) = P (s ⊓ t) x
  bounded (x) : ∃ s : Zone ι, s.Bdd ∧ P s x = x

  proj (e : Edge ι) (I : Band) (x) : P (I.cut (ax e.i)) (W e I x) = W e I x
  incl (e : Edge ι) (I : Band) (x) : W e I (P (I.cut (ax e.i)) x) = P (I.cut (ax e.i)) x
  shrink (e f : Edge ι) (I J : Band) (h : f = e ∨ f = e.rev)
    (hw : J.width ≤ I.width) (x) : W f J (W e I x) = W f J x
  leaf (e f : Edge ι) (I J : Band) (h : f.Away e.i) (x) :
    W f J (W e I (W f J x)) = W f J (W e I x)
  triangle (e f g : Edge ι) (I J K : Band)
      (hi : f.i = e.i) (hj : g.i = e.j) (hk : f.j = g.j)
      (hw : J.width + K.width ≤ I.width) (x) :
    W g K (W f J (W e I x)) = W g K (W f J x)
  level (e : Edge ι) (I : Band) (f) (h : e.Balanced f) (a) (x) :
    W e I (P (high f a) x) = P (high f a) (W e I x)

namespace Bed

variable (R : Bed ι V)
variable {e d : Edge ι} {I J : Band} {f : Form ι} {s t : Zone ι} {x y : V}

/-- Supported in `s`. -/
def On (s : Zone ι) (x : V) : Prop := R.P s x = x

lemma bound (x) : ∃ s : Zone ι, s.Bdd ∧ R.On s x := R.bounded _

lemma bot (x) : R.P ⊥ x = 0 := by simpa [R.top] using R.compl ⊤ x

lemma cut (s x) : R.On s (R.P s x) := by rw [On, R.comp, inf_idem]

lemma comm (s t x) : R.P s (R.P t x) = R.P t (R.P s x) := by rw [R.comp, R.comp, inf_comm]

lemma split (s x) : R.P s x + R.P sᶜ x = x := by rw [R.compl, add_sub_cancel]

lemma level_flat (h : e.Flat s) (I x) :
    R.W e I (R.P s x) = R.P s (R.W e I x) := by
  induction h generalizing x with
  | top => rw [R.top, R.top]
  | high hf a => exact R.level _ _ _ hf a x
  | compl _ ih => rw [R.compl, R.compl, map_sub, ih]
  | inf _ _ i j => rw [← R.comp, i, j, R.comp]

variable {R}

namespace On

lemma eq (h : R.On s x) : R.P s x = x := h

lemma top : R.On ⊤ x := R.top x

lemma zero : R.On s 0 := map_zero _

lemma add (h : R.On s x) (k : R.On s y) : R.On s (x+y) := by rw [On, map_add, h.eq, k.eq]

lemma neg (h : R.On s x) : R.On s (-x) := by rw [On, map_neg, h.eq]

lemma sub (h : R.On s x) (k : R.On s y) : R.On s (x-y) := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma mono (h : R.On s x) (le : s ≤ t) : R.On t x := by
  rw [On, ← h.eq, R.comp, inf_eq_right.mpr le]

lemma inf (h : R.On s x) (k : R.On t x) : R.On (s ⊓ t) x := by rw [On, ← R.comp, k.eq, h.eq]

lemma cut (h : R.On s x) (t) : R.On s (R.P t x) := by rw [On, R.comm, h.eq]

lemma wr (h : R.On s x) (he : e.Flat s) (I) : R.On s (R.W e I x) := by
  rw [On, ← R.level_flat he, h.eq]

lemma exists_mem (h : R.On s x) (hx : x ≠ 0) : ∃ z, z ∈ s := by
  by_contra! n
  have := h.mono (t := ⊥) (fun z => n z)
  exact hx (this.eq.symm.trans (R.bot _))

end On

@[simp] lemma on_inf : R.On (s ⊓ t) x ↔ R.On s x ∧ R.On t x :=
  ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.inf h.2⟩

lemma on_compl : R.On sᶜ x ↔ R.P s x = 0 := by rw [On, R.compl, sub_eq_self]

variable (R)

/-- Constrained to band I on f. -/
abbrev In (f : Form ι) (I : Band) := R.On (I.cut f)

abbrev clip (f : Form ι) (I : Band) := R.P (I.cut f)

lemma clip_in (f I x) : R.In f I (R.clip f I x) := R.cut ..

lemma out (e I x) : R.In (ax e.i) I (R.W e I x) := R.proj ..

lemma wr_clip (h : e.Balanced f) (I J x) :
    R.W e I (R.clip f J x) = R.clip f J (R.W e I x) :=
  R.level_flat (h.cut _) _ _

variable {R}

namespace On

lemma clip (h : R.On s x) (g J) : R.On s (R.clip g J x) := h.cut _

lemma wider (h : R.In f I x) (le : ∀ t ∈ I, t ∈ J) : R.In f J x :=
  h.mono fun _ hx => Band.mem_cut.mpr (le _ (Band.mem_cut.mp hx))

lemma inter (h : R.In f I x) (k : R.In f J x) (hn : x ≠ 0) : ∃ t ∈ I, t ∈ J := by
  obtain ⟨_, a, b⟩ := (h.inf k).exists_mem hn
  exact ⟨_, Band.mem_cut.mp a, Band.mem_cut.mp b⟩

lemma fix (h : R.In (ax e.i) I x) : R.W e I x = x := by rw [← h.eq, R.incl]

lemma spec {k} (h : R.In (ax k) I x) (a : e.Away k) (J) :
    R.In (ax k) I (R.W e J x) :=
  h.wr (a.bal.cut _) _

lemma pair (h : R.In e.pair I x) (J) : R.In e.pair I (R.W e J x) :=
  h.wr (e.pair_balanced.cut _) _

end On

variable (R)

lemma clip_eq (I : Band) (f x) :
    R.clip f I x = R.P (high f I.lo) x - R.P (high f I.hi) x := by
  rw [clip, Band.cut, slab, sdiff_eq, ← R.comp, R.compl, map_sub, R.comp,
    inf_eq_right.mpr (high_anti f (show I.lo ≤ I.hi from le_add_of_nonneg_right I.pos.le))]

variable [Fintype ι]

lemma in_band (f : Form ι) (x) : ∃ I, R.In f I x := by
  obtain ⟨s, b, h⟩ := R.bound x
  obtain ⟨a, c, k⟩ := b.form f
  refine ⟨⟨a, max (c-a) 1, zero_lt_one.trans_le (le_max_right ..)⟩, h.mono ?_⟩
  intro z hz
  obtain ⟨l, u⟩ := k _ hz
  refine Band.mem_cut.mpr ⟨l, u.trans_le ?_⟩
  dsimp
  linarith [le_max_left (c-a) 1]

/-- Reduce to narrow pieces for any additive goal. -/
lemma narrow (x : V) (f : Form ι) {w : ℝ} (hw : 0 < w) (q : V → Prop)
    (zero : q 0) (add : ∀ y z, q y → q z → q (y+z))
    (band : ∀ I : Band, I.width = w → q (R.clip f I x)) : q x := by
  obtain ⟨J, j⟩ := R.in_band f x
  let t (n : ℕ) := J.hi - n * w
  have h (n : ℕ) : q (R.P (high f (t n)) x) := by
    induction n with
    | zero =>
      have : R.On (high f J.hi)ᶜ x := j.mono inf_le_right
      rw [show t 0 = J.hi by simp [t], on_compl.mp this]
      exact zero
    | succ n ih =>
      let I : Band := ⟨t (n+1), w, hw⟩
      have k := add _ _ (band I rfl) ih
      have ht : I.hi = t n := by simp [Band.hi, I, t]; ring
      rw [R.clip_eq, ht, sub_add_cancel] at k
      exact k
  obtain ⟨n, hn⟩ := exists_nat_gt (J.width/w)
  have k : t n ≤ J.lo := by rw [div_lt_iff₀ hw] at hn; unfold t Band.hi; linarith
  have v := j.mono (inf_le_left.trans (high_anti f k))
  exact v.eq ▸ h n

lemma narrow_zero (x : V) (f : Form ι) {w : ℝ} (hw : 0 < w)
    (band : ∀ I : Band, I.width = w → R.clip f I x = 0) : x = 0 :=
  R.narrow x f hw (· = 0) rfl (by rintro _ _ rfl rfl; exact zero_add _) band

lemma exists_narrow (f : Form ι) {w : ℝ} (hw : 0 < w) (hx : x ≠ 0) :
    ∃ I : Band, I.width = w ∧ R.clip f I x ≠ 0 := by
  by_contra! h
  exact hx (R.narrow_zero x f hw h)

end Bed
end BSD.P3.Radial

/-!
# Slots in a graded radial system

A **slot** is the quotient associated with an edge and a thickness.
Use its congruence Same. We **pivot** one endpoint by rewriting:
congruence transfers to a new slot, at cost in thickness.

Also: the two-interval conclusion, and matches on separated squares.
-/

namespace BSD.P3.Radial
open scoped Classical
open Function

variable {ι : Type} {V : Type*} [AddCommGroup V]

namespace Bed

variable (R : Bed ι V)

/-- Agreement in slot `e` through thickness `r`. -/
def Same (e : Edge ι) (r : ℝ) (x y : V) : Prop :=
  ∀ (I : Band), I.width ≤ r → R.W e I x = R.W e I y

variable {R} {e d : Edge ι} {I J : Band} {f : Form ι} {i : ι} {r : ℝ} {x y u v : V}

lemma Same.refl (x) : R.Same e r x x := fun _ _ => rfl

lemma Same.symm (h : R.Same e r x y) : R.Same e r y x := fun I w => (h I w).symm

lemma Same.trans (h : R.Same e r x y) (k : R.Same e r y v) :
    R.Same e r x v := fun I w => (h I w).trans (k I w)

lemma Same.down (h : R.Same e r x y) {c} (le : c ≤ r) : R.Same e c x y :=
  fun I w => h I (w.trans le)

lemma Same.add (h : R.Same e r x y) (k : R.Same e r u v) :
    R.Same e r (x+u) (y+v) := by intro I w; rw [map_add, map_add, h I w, k I w]

lemma Same.sub (h : R.Same e r x y) (k : R.Same e r u v) :
    R.Same e r (x-u) (y-v) := by intro I w; rw [map_sub, map_sub, h I w, k I w]

lemma Same.add_zero (h : R.Same e r x 0) (k : R.Same e r u 0) :
    R.Same e r (x+u) 0 := (zero_add (0 : V)) ▸ h.add k

lemma same_iff_sub : R.Same e r x y ↔ R.Same e r (x-y) 0 := by
  simp only [Same, map_zero, map_sub, sub_eq_zero]

lemma same_one : R.Same e I.width x y ↔ R.W e I x = R.W e I y :=
  ⟨fun h => h I le_rfl, by
    intro h J w
    rw [← R.shrink e e I J (.inl rfl) w x, h, R.shrink _ _ _ _ (.inl rfl) w]⟩

lemma Same.rev (h : R.Same e r x y) : R.Same e.rev r x y := by
  intro I w
  have k := R.shrink e e.rev I I (.inr rfl) le_rfl
  rw [← k x, h I w, k]

variable (R) in
lemma same_wrt (e I x) : R.Same e I.width (R.W e I x) x :=
  same_one.mpr (R.out e I x).fix

lemma Same.eq (h : R.Same e r x y) (w : I.width ≤ r)
    (i : R.In (ax e.i) I x) (j : R.In (ax e.i) I y) : x = y := by
  rw [← i.fix, ← j.fix, h I w]

lemma Same.rewrite (h : R.Same e r x y) (w : I.width ≤ r)
    (i : R.In (ax e.i) I y) : R.W e I x = y := (h I w).trans i.fix

lemma Same.wrt (h : R.Same e r x y) (away : e.Away d.i) (J) :
    R.Same e r (R.W d J x) (R.W d J y) := by
  intro I w
  have k := R.leaf d e J I away
  rw [← k x, h I w, k]

lemma Same.clip (h : R.Same e r x y) (bal : e.Balanced f) (J) :
    R.Same e r (R.clip f J x) (R.clip f J y) := by
  intro I w
  rw [R.wr_clip bal, R.wr_clip bal, h I w]

variable (R) in
lemma wrt_ne (e : Edge ι) (I) (h : R.In (ax e.j) J x)
    (w : J.width ≤ I.width) (hx : x ≠ 0) : R.W e I x ≠ 0 := by
  intro k
  have := R.same_wrt e I x
  rw [k] at this
  exact hx (this.rev.symm.eq w h .zero)

/-- Move one endpoint by rewriting there. -/
lemma Same.pivot (h : R.Same e r x y) (d g : Edge ι) (di : d.i=e.i)
    (gi : g.i=e.j) (gj : g.j=d.j) (J : Band) (c : ℝ) (w : J.width+c≤r) :
    R.Same g c (R.W d J x) (R.W d J y) := by
  intro I i
  let H : Band := ⟨0, r, by linarith [J.pos, I.pos]⟩
  have k := R.triangle e d g H J I di gi gj.symm (by dsimp [H]; linarith)
  rw [← k x, h H le_rfl, k]

lemma Same.clip_zero (h : R.Same e r x 0) (bal : e.Balanced f) (J) :
    R.Same e r (R.clip f J x) 0 := by
  simpa only [map_zero] using h.clip bal J

variable (R)

lemma comm_w (a : e.Apart d) (I J x) : R.W e I (R.W d J x) = R.W d J (R.W e I x) :=
  ((R.same_wrt _ _ _).symm.wrt a.1 J).rewrite le_rfl ((R.out ..).spec a.symm.1 _)

/-- Rewrite identifies representatives in a union of two strips with those
in a single strip: each slot class has a unique representative there. -/
def Two (e : Edge ι) (K I J : Band) :=
  ∀ x : V, ∃! y : V, R.On (I.cut (ax e.i) ⊔ J.cut (ax e.i)) y ∧ R.Same e K.width y x

def Interpolates :=
  ∀ (e : Edge ι) (K I J : Band), I.hi ≤ J.lo → I.width + J.width = K.width → R.Two e K I J

end Bed

namespace Edge
variable {e d : Edge ι}

/-- Link between first endpoints. -/
abbrev Apart.firstLink (h : e.Apart d) : Edge ι := ⟨e.i, d.i, h.1.1.symm⟩

/-- Link between second endpoints. -/
abbrev Apart.lastLink (h : e.Apart d) : Edge ι := ⟨e.j, d.j, h.2.2.symm⟩

lemma Apart.cross (h : e.Apart d) : h.firstLink.Apart h.lastLink :=
  ⟨⟨e.ne.symm, h.1.2.symm⟩, ⟨h.2.1, d.ne.symm⟩⟩

variable [Fintype ι]

lemma exists_spare (s : Finset ι) (lt : s.card < Fintype.card ι) : ∃ x, x ∉ s := by
  by_contra! h
  have := Finset.eq_univ_of_forall h
  simp [this] at lt

lemma spares (h : 7 ≤ Fintype.card ι) (e d : Edge ι) :
    ∃ (g : Edge ι) (k : ι), e.Apart g ∧ d.Apart g ∧ e.Away k ∧ d.Away k ∧ g.Away k := by
  classical
  let s : Finset ι := {e.i, e.j, d.i, d.j}
  have hs : s.card ≤ 4 :=
    (Finset.card_insert_le ..).trans <| Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans <| Nat.add_le_add_right
        (by simpa using Finset.card_insert_le d.i {d.j}) 1) 1
  obtain ⟨a, ha⟩ := exists_spare s (by omega)
  obtain ⟨b, hb⟩ := exists_spare (insert a s) (by rw [Finset.card_insert_of_notMem ha]; omega)
  obtain ⟨k, hk⟩ := exists_spare (insert b (insert a s)) (by
    rw [Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem ha]; omega)
  simp [s] at ha hb hk
  exact ⟨⟨a, b, Ne.symm hb.1⟩, k,
    ⟨⟨ha.1, ha.2.1⟩, ⟨hb.2.1, hb.2.2.1⟩⟩, ⟨ha.2.2, hb.2.2.2⟩,
    ⟨hk.2.2.1, hk.2.2.2.1⟩, hk.2.2.2.2, ⟨hk.2.1, hk.1⟩⟩

end Edge

lemma Bed.Same.both {R : Bed ι V} {e d : Edge ι} {r} {x y}
    (h : R.Same e r x y) (a : e.Apart d) (I J : Band)
    (c : ℝ) (w : I.width+J.width+c ≤ r) :
    R.Same d c (R.W a.lastLink J (R.W a.firstLink I x))
      (R.W a.lastLink J (R.W a.firstLink I y)) :=
  (h.pivot a.firstLink ⟨_, _, a.1.2.symm⟩ rfl rfl rfl I (J.width+c) (by linarith)).pivot
    a.lastLink d rfl rfl rfl J c le_rfl

namespace Band

/-- Translate a band. -/
def shift (I : Band) (s : ℝ) : Band := I.move (I.lo+s)

@[simp] lemma shift_lo (I : Band) (s) : (I.shift s).lo = I.lo+s := rfl

@[simp] lemma shift_width (I : Band) (s) : (I.shift s).width = I.width := rfl

end Band

/-- Putative separated agreement parameters. Two squares in exponents of `e`:
`(a, b)` and `(a+s, b-s)` plus bands of width `h`. Thickness for matching `2r`. -/
structure Twin (ι : Type) where
  e : Edge ι
  a : ℝ
  b : ℝ
  s : ℝ
  h : ℝ
  r : ℝ
  pos : 0 < h
  tiny : 16*h ≤ r
  gap : 2*h < s

namespace Twin
variable (t : Twin ι)

lemma rp : 0 < t.r := by linarith [t.pos, t.tiny]

lemma sp : 0 < t.s := by linarith [t.pos, t.gap]

def A : Band := ⟨t.a, t.h, t.pos⟩

def B : Band := ⟨t.b, t.h, t.pos⟩

def A' : Band := t.A.shift t.s

def B' : Band := t.B.shift (-t.s)

/-- Band for rewriting, wide enough to test agreement. -/
def target : Band := ⟨t.a+t.s, 2*t.r, by linarith [t.rp]⟩

lemma subset {x} (hx : x ∈ t.A') : x ∈ t.target := by
  simp only [A', Band.mem, Band.shift_lo, Band.shift_width, A] at hx
  exact ⟨hx.1, hx.2.trans_le (by dsimp [target]; linarith [t.pos, t.tiny])⟩

end Twin

namespace Bed
variable (R : Bed ι V)

abbrev switch (t : Twin ι) : Op V := R.W t.e t.target

/-- `x` bounded and supported in the first square, with a match (equivalent
representative) in the second. -/
structure Match (t : Twin ι) (x : V) : Prop where
  i : R.In (ax t.e.i) t.A x
  j : R.In (ax t.e.j) t.B x
  i' : R.In (ax t.e.i) t.A' (R.switch t x)
  j' : R.In (ax t.e.j) t.B' (R.switch t x)

/-- A pair of separated representatives, on squares displaced by (s, −s). -/
def Squares (e : Edge ι) (δ s h : ℝ) :=
  ∃ (A B : Band), A.width = h ∧ B.width = h ∧
    ∃ x y, x ≠ 0 ∧ R.Same e δ x y ∧
      R.In (ax e.i) A x ∧ R.In (ax e.j) B x ∧
      R.In (ax e.i) (A.shift s) y ∧ R.In (ax e.j) (B.shift (-s)) y

end Bed
end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
