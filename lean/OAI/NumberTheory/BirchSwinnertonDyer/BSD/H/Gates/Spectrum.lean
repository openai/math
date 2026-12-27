module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HBand

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

/-- One oriented transverse coordinate. -/
@[ext]
structure Line where
  axis : Fin 7
  line : TLine

def Line.rev (l : Line) : Line := ⟨l.axis, l.line.rev⟩

@[simp] lemma Line.rev_axis (l : Line) : l.rev.axis = l.axis := rfl
@[simp] lemma Line.rev_rev (l : Line) : l.rev.rev = l := rfl

/-- The empty chart asks only about horizontal frequency; larger ones ask
for additional coordinates *jointly*. -/
def Compat (L : Set Line) := Set.InjOn Line.axis L

@[simp] lemma compat_empty : Compat ∅ := Set.injOn_empty _
@[simp] lemma compat_singleton (l : Line) : Compat {l} := Set.injOn_singleton _ _

/-- Frequency data. -/
structure Tone where
  r : ℝ
  s : Line → EReal

/-- Meaning of `z=x+y` for modes on a given chart; the only instance
we'll rely on for marks is when the inputs are finite. -/
structure Sums (L : Set Line) (z x y : Tone) : Prop where
  r_eq : z.r = x.r + y.r
  s_eq (l : Line) (hl : l ∈ L) (a b : ℝ)
      (ha : x.s l = a) (hb : y.s l = b) : z.s l = ((a+b : ℝ) : EReal)

/-- Cut keeps the same mode provided the given chart is compatible with
the cut's line. In incompatible charts we won't claim anything.
`Live L x z` will be automatically false if `L` itself is incompatible.
-/
class Spectra (R : Type) [CommRing R] where
  Live : Set Line → R → Tone → Prop
  /-- horizontal frequency below threshold -/
  lo : ℝ → R →+ R
  /-- slope above threshold: s_l > a r + δ. Laws only for δ positive. -/
  up : Line → ℝ → ℝ → R →+ R

export Spectra (Live lo up)

def upper {R : Type} [CommRing R] [Spectra R] (t : ℝ) : R →+ R :=
  (.id R : R →+ R) - lo t

def down {R : Type} [CommRing R] [Spectra R] (l : Line) (a δ : ℝ) : R →+ R :=
  (.id R : R →+ R) - up l a δ

section
variable {R : Type} [CommRing R] [Spectra R]

/-- Lower slope bound. -/
def Below (l : Line) (x : R) (a : ℝ) :=
  ∀ z, Live {l} x z → ((a*z.r : ℝ) : EReal) ≤ z.s l

/-- Upper slope bound. -/
def Above (l : Line) (x : R) (a : ℝ) :=
  ∀ z, Live {l} x z → z.s l ≤ ((a*z.r : ℝ) : EReal)
end

class Spectral (R : Type) [CommRing R] [Spectra R] : Prop where
  live_compat : ∀ {L} {x : R} {z}, Live L x z → Compat L
  live_nonneg : ∀ {L} {x : R} {z}, Live L x z → 0 ≤ z.r
  live_zero : ∀ {L z}, ¬ Live L (0 : R) z
  live_one : ∀ {L z}, Live L (1 : R) z → z.r = 0
  live_neg : ∀ {L} {x : R} {z}, Live L (-x) z → Live L x z
  live_add : ∀ {L} {x y : R} {z}, Live L (x+y) z → Live L x z ∨ Live L y z
  live_mul : ∀ {L} {x y : R} {z}, Live L (x*y) z →
    ∃ u v, Live L x u ∧ Live L y v ∧ Sums L z u v
  live_restrict : ∀ {L M} {x : R} {z}, M ⊆ L → Live L x z → Live M x z
  live_congr : ∀ {L} {x : R} {z w}, Live L x z → z.r = w.r → L.EqOn z.s w.s → Live L x w
  live_extend : ∀ {L M} {x : R} {z}, Live L x z → L ⊆ M → Compat M →
    ∃ u, u.r = z.r ∧ L.EqOn u.s z.s ∧ Live M x u
  lo_lo : ∀ (a b) (x : R), lo a (lo b x) = lo (min a b) x
  lo_up : ∀ (t l a δ) (x : R), lo t (up l a δ x) = up l a δ (lo t x)
  lo_eq_zero : ∀ (t) (x : R), (∀ z, ¬ Live ∅ x z) → lo t x = 0
  live_lo : ∀ {L t} {x : R} {z}, Live L (lo t x) z → Live L x z ∧ z.r ≤ t
  live_upper : ∀ {L t} {x : R} {z}, Live L (upper t x) z → Live L x z ∧ t ≤ z.r
  live_of_up : ∀ {L l a δ} {x : R} {z},
    Live L (up l a δ x) z → Compat (insert l L) → Live L x z
  live_up_bound : ∀ {l a δ} {x : R} {z}, Live {l} (up l a δ x) z →
    0 < δ → ((a*z.r + δ : ℝ) : EReal) ≤ z.s l
  live_down_bound : ∀ {l a δ} {x : R} {z}, Live {l} (down l a δ x) z →
    0 < δ → z.s l ≤ ((a*z.r + δ : ℝ) : EReal)
  below_rev : ∀ {l} {x : R} {a}, Below l.rev x (-a) ↔ Above l x a
  /-- Lower bound transfers when keeping the *negative* ray (so upper bound
transfers with the positive ray). This is the frequency choice of sign:
the range for the CUT <⟨q,x⟩ < c> is common when x is common. -/
  below_transfer : ∀ {l l' : Line} {x : R} {a},
    Below l x a → l'.axis = l.axis → l'.line.neg = l.line.neg → Below l' x a

open Spectral
variable {R : Type} [CommRing R] [Spectra R]

/-- Horizontal projection to a band. -/
def listen (I : Band) : R →+ R := lo I.b - lo I.a

lemma listen_apply (I : Band) (x : R) : listen I x = lo I.b x - lo I.a x := rfl

lemma upper_apply (t : ℝ) (x : R) : upper t x = x - lo t x := rfl
lemma down_apply (l a δ) (x : R) : down l a δ x = x - up l a δ x := rfl

variable [Spectral R]

@[simp] lemma live_neg_iff {L} {x : R} {z} : Live L (-x) z ↔ Live L x z := by
  refine ⟨live_neg, ?_⟩
  intro hx
  apply live_neg
  simpa

lemma live_sub {L} {x y : R} {z}
    (h : Live L (x-y) z) : Live L x z ∨ Live L y z := by
  rw [sub_eq_add_neg] at h
  simpa using live_add h

lemma live_sum {L z} {ι : Type*} {s : Finset ι} {f : ι → R}
    (h : Live L (∑ i ∈ s, f i) z) : ∃ i ∈ s, Live L (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [live_zero] at h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    rcases live_add h with a | b
    · exact ⟨i, by simp, a⟩
    · obtain ⟨j, hj, v⟩ := ih b
      exact ⟨j, Finset.mem_insert_of_mem hj, v⟩

lemma live_of_down {L l a δ} {x : R} {z} (h : Live L (down l a δ x) z)
    (hL : Compat (insert l L)) : Live L x z := by
  rw [down_apply] at h
  exact (live_sub h).elim id fun e => live_of_up e hL

lemma listen_eq (I : Band) (x : R) : listen I x = lo I.b (upper I.a x) := by
  rw [listen_apply, upper_apply, map_sub, lo_lo, min_eq_right I.lt.le]

lemma live_listen {L I} {x : R} {z} (h : Live L (listen I x) z) :
    Live L x z ∧ z.r ∈ Set.Icc I.a I.b := by
  rw [listen_eq] at h
  obtain ⟨h, hb⟩ := live_lo h
  obtain ⟨h, ha⟩ := live_upper h
  exact ⟨h, ha, hb⟩

lemma listen_up (I : Band) (l a δ) (x : R) :
    listen I (up l a δ x) = up l a δ (listen I x) := by
  simp [listen_apply, lo_up]

lemma listen_down (I : Band) (l a δ) (x : R) :
    listen I (down l a δ x) = down l a δ (listen I x) := by
  simp [down_apply, listen_up]

@[simp] lemma lo_b_listen (I : Band) (x : R) :
    lo I.b (listen I x) = listen I x := by
  rw [listen_eq, lo_lo, min_self]

lemma live_extend_chart {x : R} {z} (h : Live ∅ x z) {L} (hL : Compat L) :
    ∃ u, u.r = z.r ∧ Live L x u := by
  obtain ⟨u,e,-,v⟩ := live_extend h (Set.empty_subset _) hL
  exact ⟨u,e,v⟩

lemma listen_live {x : R} {I L} (hL : Compat L) (h : listen I x ≠ 0) :
    ∃ z, Live L x z ∧ z.r ∈ Set.Icc I.a I.b := by
  by_contra hf
  apply h
  rw [← lo_b_listen]
  apply lo_eq_zero
  intro z hz
  obtain ⟨u,-,hu⟩ := live_extend_chart hz hL
  exact hf ⟨u,live_listen hu⟩

lemma lo_listen (I : Band) (t) (x : R) :
    lo t (listen I x) = listen I (lo t x) := by
  simp only [listen_apply, map_sub, lo_lo]
  simp only [min_comm t]

lemma listen_listen (I J : Band) (x : R) :
    listen I (listen J x) = listen J (listen I x) := by
  simp only [listen_apply I, lo_listen, map_sub]

lemma listen_of_sub {I J : Band} (h : I.sub J) (x : R) :
    listen I (listen J x) = listen I x := by
  obtain ⟨a,b⟩ := h
  simp only [listen_apply, map_sub, lo_lo, min_eq_left b,
    min_eq_right (a.trans I.lt.le), min_eq_left (I.lt.le.trans b), min_eq_right a]
  abel

@[simp] lemma listen_idem (I : Band) (x : R) : listen I (listen I x) = listen I x :=
  listen_of_sub ⟨le_rfl,le_rfl⟩ x

lemma listen_eq_zero {x : R} {I L} (hL : Compat L)
    (h : ∀ z, Live L x z → z.r ∉ Set.Icc I.a I.b) : listen I x = 0 := by
  by_contra h'
  obtain ⟨z,hz,hr⟩ := listen_live hL h'
  exact h z hz hr

lemma live_rest {L z} {x : R} {I : Band} (h : Live L (x - listen I x) z) :
    Live L x z ∧ (z.r ≤ I.a ∨ I.b ≤ z.r) := by
  rw [show x - listen I x = lo I.a x + upper I.b x by rw [listen_apply,upper_apply]; abel] at h
  rcases live_add h with h|h
  · obtain ⟨v,r⟩ := live_lo h
    exact ⟨v,.inl r⟩
  · obtain ⟨v,r⟩ := live_upper h
    exact ⟨v,.inr r⟩

lemma listen_up_zero {x : R} {I : Band} {l a δ} (hδ : 0 < δ)
    (h : ∀ z, Live {l} x z → z.r ∈ Set.Icc I.a I.b →
      z.s l < ((a*z.r + δ : ℝ) : EReal)) :
    listen I (up l a δ x) = 0 := by
  refine listen_eq_zero (compat_singleton l) ?_
  intro z hz hr
  exact (live_up_bound hz hδ).not_gt (h z (live_of_up hz (by simp)) hr)

lemma listen_down_zero {x : R} {I : Band} {l a δ} (hδ : 0 < δ)
    (h : ∀ z, Live {l} x z → z.r ∈ Set.Icc I.a I.b →
      ((a*z.r + δ : ℝ) : EReal) < z.s l) :
    listen I (down l a δ x) = 0 := by
  refine listen_eq_zero (compat_singleton l) ?_
  intro z hz hr
  exact (live_down_bound hz hδ).not_gt (h z (live_of_down hz (by simp)) hr)

lemma listen_up_full {x : R} {I : Band} {l a δ} (hδ : 0 < δ)
    (h : ∀ z, Live {l} x z → z.r ∈ Set.Icc I.a I.b →
      ((a*z.r + δ : ℝ) : EReal) < z.s l) :
    listen I (up l a δ x) = listen I x := by
  symm
  rw [← sub_eq_zero, ← map_sub]
  exact listen_down_zero hδ h

/-! Mode inclusions -/

omit [Spectral R] in
lemma Below.zero_of_empty {l x a} (h : ∀ z, ¬ Live {l} (x : R) z) :
    Below l x a :=
  fun z hz => (h z hz).elim

lemma Below.bound {l} {x : R} {a} (h : Below l x a)
    {L z} (v : Live L x z) (hl : l ∈ L) :
    ((a*z.r : ℝ) : EReal) ≤ z.s l :=
  h _ (live_restrict (Set.singleton_subset_iff.mpr hl) v)

lemma Above.bound {l} {x : R} {a} (h : Above l x a)
    {L z} (v : Live L x z) (hl : l ∈ L) :
    z.s l ≤ ((a*z.r : ℝ) : EReal) :=
  h _ (live_restrict (Set.singleton_subset_iff.mpr hl) v)

lemma Below.mono {l} {x : R} {a b} (h : Below l x b) (hab : a ≤ b) : Below l x a :=
  fun z hz => (EReal.coe_le_coe_iff.mpr <| mul_le_mul_of_nonneg_right hab
    (live_nonneg hz)).trans (h z hz)

lemma Above.mono {l} {x : R} {a b} (h : Above l x a) (hab : a ≤ b) : Above l x b :=
  fun z hz => (h z hz).trans (EReal.coe_le_coe_iff.mpr <| mul_le_mul_of_nonneg_right hab
    (live_nonneg hz))

lemma Below.rev {l} {x : R} {a} (h : Below l x a) : Above l.rev x (-a) := by
  simpa only [← below_rev, Line.rev_rev, neg_neg] using h

lemma Above.rev {l} {x : R} {a} (h : Above l x a) : Below l.rev x (-a) :=
  below_rev.mpr h

lemma Below.transfer {l l' : Line} {x : R} {a} (h : Below l x a)
    (ha : l'.axis = l.axis) (hn : l'.line.neg = l.line.neg) : Below l' x a :=
  below_transfer h ha hn

lemma Above.transfer {l l' : Line} {x : R} {a} (h : Above l x a)
    (ha : l'.axis = l.axis) (hp : l'.line.pos = l.line.pos) : Above l' x a :=
  below_rev.mp (below_transfer h.rev ha hp)

/-- Every mode at l has slope in [a,b]. -/
def Zone (l : Line) (x : R) (a b : ℝ) := Below l x a ∧ Above l x b

lemma Zone.mono {l} {x : R} {a b c d}
    (h : Zone l x a b) (hca : c ≤ a) (hbd : b ≤ d) : Zone l x c d :=
  ⟨h.1.mono hca, h.2.mono hbd⟩

lemma Zone.zero (l a b) : Zone l (0 : R) a b :=
  ⟨fun _ h => (live_zero h).elim, fun _ h => (live_zero h).elim⟩

lemma Zone.rev {l} {x : R} {a b}
    (h : Zone l x a b) : Zone l.rev x (-b) (-a) :=
  ⟨h.2.rev,h.1.rev⟩

omit [Spectral R] in
lemma Zone.of_live {l} {x y : R} {a b}
    (h : Zone l x a b) (v : ∀ z, Live {l} y z → Live {l} x z) :
    Zone l y a b :=
  ⟨fun _ hy => h.1 _ (v _ hy),fun _ hy => h.2 _ (v _ hy)⟩

lemma Zone.add {l} {x y : R} {a b}
    (h : Zone l x a b) (g : Zone l y a b) : Zone l (x+y) a b :=
  ⟨fun z v => (live_add v).elim (h.1 z) (g.1 z),
   fun z v => (live_add v).elim (h.2 z) (g.2 z)⟩

lemma Zone.neg {l} {x : R} {a b} (h : Zone l x a b) : Zone l (-x) a b :=
  h.of_live fun _ => live_neg

lemma Zone.sub {l} {x y : R} {a b}
    (h : Zone l x a b) (g : Zone l y a b) : Zone l (x-y) a b := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma Zone.real {l} {x : R} {a b}
    (h : Zone l x a b) {L z} (v : Live L x z) (hl : l ∈ L) :
    ∃ s : ℝ, z.s l = s ∧ a*z.r ≤ s ∧ s ≤ b*z.r := by
  obtain h₁ := h.1.bound v hl
  obtain h₂ := h.2.bound v hl
  have top := h₂.trans_lt (EReal.coe_lt_top _)
  have bot := (EReal.bot_lt_coe _).trans_le h₁
  obtain ⟨s,e⟩ : ∃ s : ℝ, z.s l = s :=
    ⟨_, (EReal.coe_toReal top.ne bot.ne').symm⟩
  rw [e, EReal.coe_le_coe_iff] at h₁ h₂
  exact ⟨_,e,h₁,h₂⟩

lemma Zone.mul {l} {x y : R} {a b}
    (h : Zone l x a b) (g : Zone l y a b) : Zone l (x*y) a b := by
  have t (z) (v : Live {l} (x*y) z) :
      ((a*z.r : ℝ) : EReal) ≤ z.s l ∧ z.s l ≤ ((b*z.r : ℝ) : EReal) := by
    obtain ⟨s,t,vs,vt,q⟩ := live_mul v
    obtain ⟨u,es,lo,up⟩ := h.real vs rfl
    obtain ⟨w,et,lo',up'⟩ := g.real vt rfl
    rw [q.s_eq l rfl u w es et, q.r_eq, mul_add, mul_add]
    exact ⟨EReal.coe_le_coe_iff.mpr (add_le_add lo lo'),
      EReal.coe_le_coe_iff.mpr (add_le_add up up')⟩
  exact ⟨fun z v => (t z v).1, fun z v => (t z v).2⟩

/-- Compact on every line with common bound. -/
def Short (x : R) (T : ℝ) := ∀ l, Zone l x (-T) T

lemma Short.zero (T) : Short (0 : R) T := fun _ => .zero _ _ _

lemma Short.mono {x : R} {T V} (h : Short x T) (e : T ≤ V) : Short x V :=
  fun l => (h l).mono (neg_le_neg e) e

lemma Short.sub {x y : R} {T} (h : Short x T) (g : Short y T) : Short (x-y) T :=
  fun l => (h l).sub (g l)

lemma Short.inherit {x y : R} {l a b T}
    (h : Short y T) (g : Zone l x a b)
    (v : ∀ z, Live {l} y z → 0 < z.r → Live {l} x z) :
    Zone l y a b := by
  constructor
  · intro z hz
    rcases (live_nonneg hz).eq_or_lt with e | p
    · simpa [← e] using (h l).1 z hz
    · exact g.1 _ (v z hz p)
  · intro z hz
    rcases (live_nonneg hz).eq_or_lt with e | p
    · simpa [← e] using (h l).2 z hz
    · exact g.2 _ (v z hz p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
