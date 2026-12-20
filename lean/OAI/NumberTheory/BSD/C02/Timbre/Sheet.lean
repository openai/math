module

public import OAI.NumberTheory.BSD.C02.Timbre.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Reading signals at one center

A `Sheet` records available requests for a signal at a site with an
intercept. Here sites are expressed relative to a center, so zero is
the center. The center seminorm reads the supremum of the available
intercepts at zero.

We will also use an *additive*, not multiplicative, localization at
each frequency in an apartment. This will make projection identities
checkable frequency by frequency.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open RankCircuits Spectrum
open Set Filter
open Real (exp)
open scoped RealInnerProductSpace

structure Sheet (S : Scene) (K A : Type) [NormedField K] [CommRing A] [Algebra K A] where
  Read : A → S.Site → ℝ → Prop
  scalar (c : K) (z) {a} (h : ‖c‖ ≤ exp (-a)) : Read (algebraMap K A c) z a
  sum {x y z a} : Read x z a → Read y z a → Read (x+y) z a
  prod {x y z a b} : Read x z a → Read y z b → Read (x*y) z (a+b)
  root {x z b n} : (∃ a, Read x z a) → 0 < (n : ℕ) → Read (x^n) z (n*b) → Read x z b
  down {x z a b} : Read x z a → b ≤ a → Read x z b

/-- Convert a set of intercepts to a real norm when nonempty. -/
def loudness (r : ℝ → Prop) : ℝ := sInf ((fun a => exp (-a)) '' {a | r a})

lemma loudness_le {r : ℝ → Prop} {a} (h : r a) : loudness r ≤ exp (-a) :=
  csInf_le ⟨0, by rintro _ ⟨_,_,rfl⟩; exact (Real.exp_pos _).le⟩ ⟨_, h, rfl⟩

lemma le_loudness {r : ℝ → Prop} (h : ∃ a, r a) {c : ℝ}
    (hc : ∀ a, r a → c ≤ exp (-a)) : c ≤ loudness r :=
  le_csInf ((show {a | r a}.Nonempty from h).image _) <| by
    rintro _ ⟨_,ha,rfl⟩; exact hc _ ha

lemma exp_probe {x y : ℝ} (hy : 0 ≤ y) (h : ∀ a, y < exp (-a) → x ≤ exp (-a)) : x ≤ y := by
  by_contra! hxy
  obtain ⟨c,hc,hc'⟩ := exists_between hxy
  have H := h (-Real.log c)
  rw [neg_neg, Real.exp_log (hy.trans_lt hc)] at H
  exact hc'.not_ge (H hc)

namespace Sheet

variable {S : Scene} {K A : Type} [NormedField K] [CommRing A] [Algebra K A]
variable (s : Sheet S K A) {x y : A} {a b : ℝ} {z : S.Site}

def Live (x : A) : Prop := ∃ a, s.Read x 0 a

def gain (x : A) : ℝ := loudness (s.Read x 0)

lemma zero (z) (a) : s.Read 0 z a := by
  simpa using s.scalar 0 z (a := a) (by simp [Real.exp_nonneg])

lemma one (z) : s.Read 1 z 0 := by
  simpa using s.scalar 1 z (a := 0) (by simp)

lemma exists_scalar (c : K) : ∃ a, ‖c‖ ≤ exp (-a) :=
  ⟨-Real.log (‖c‖ + 1), by rw [neg_neg, Real.exp_log (by positivity)]; cash⟩

lemma live_scalar (c : K) : s.Live (algebraMap K A c) := by
  obtain ⟨a,ha⟩ := exists_scalar c
  exact ⟨_, s.scalar _ _ ha⟩

lemma live_zero : s.Live 0 := ⟨0,s.zero ..⟩

lemma live_one : s.Live 1 := ⟨_,s.one ..⟩

variable {s}

lemma negate (hx : s.Read x z a) : s.Read (-x) z a := by
  simpa using s.prod (s.scalar (-1) z (a := 0) (by simp)) hx

lemma Live.neg (hx : s.Live x) : s.Live (-x) :=
  hx.imp fun _ => negate

lemma Live.add (hx : s.Live x) (hy : s.Live y) : s.Live (x+y) := by
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  exact ⟨_, s.sum (s.down hx (min_le_left ..)) (s.down hy (min_le_right ..))⟩

lemma Live.sub (hx : s.Live x) (hy : s.Live y) : s.Live (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma Live.mul (hx : s.Live x) (hy : s.Live y) : s.Live (x*y) := by
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  exact ⟨_, s.prod hx hy⟩

lemma Live.pow (hx : s.Live x) (n : ℕ) : s.Live (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact s.live_one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma Live.nonneg (hx : s.Live x) : 0 ≤ s.gain x :=
  le_loudness hx fun _ _ => (Real.exp_pos _).le

lemma gain_le (hx : s.Read x 0 a) : s.gain x ≤ exp (-a) :=
  loudness_le hx

lemma Live.read (hx : s.Live x) (h : s.gain x < exp (-a)) : s.Read x 0 a := by
  by_contra hh
  exact h.not_ge (le_loudness hx fun b hb => Real.exp_le_exp.mpr
    (neg_le_neg (le_of_not_ge fun g => hh (s.down hb g))))

lemma gain_scalar (s : Sheet S K A) (c : K) : s.gain (algebraMap K A c) ≤ ‖c‖ :=
  exp_probe (norm_nonneg _) fun _ h => gain_le (s.scalar _ _ h.le)

lemma gain_zero (s : Sheet S K A) : s.gain 0 = 0 :=
  le_antisymm (by simpa using s.gain_scalar 0) s.live_zero.nonneg

lemma Live.ultra (hx : s.Live x) (hy : s.Live y) :
    s.gain (x+y) ≤ max (s.gain x) (s.gain y) :=
  exp_probe (le_max_of_le_left hx.nonneg) fun _ h =>
    gain_le (s.sum (hx.read (max_lt_iff.mp h).1) (hy.read (max_lt_iff.mp h).2))

lemma gain_neg (s : Sheet S K A) (x : A) : s.gain (-x) = s.gain x := by
  have h : s.Read (-x) 0 = s.Read x 0 := by
    ext; exact ⟨fun h => by simpa using negate h, negate⟩
  rw [gain,gain,h]

private lemma Live.closed (hx : s.Live x) {P : ℝ → Prop} (c : IsClosed {r | P r})
    (p : ∀ a, s.Read x 0 a → P (exp (-a))) : P (s.gain x) := by
  apply closure_minimal (s := (fun a => exp (-a)) '' {a | s.Read x 0 a}) _ c
  · exact csInf_mem_closure ((show {a | s.Read x 0 a}.Nonempty from hx).image _)
      ⟨0, by rintro _ ⟨_,_,rfl⟩; exact (Real.exp_pos _).le⟩
  · rintro _ ⟨_,ha,rfl⟩; exact p _ ha

lemma Live.gain_mul (hx : s.Live x) (hy : s.Live y) :
    s.gain (x*y) ≤ s.gain x * s.gain y := by
  refine hx.closed (P := fun r => _ ≤ r * _) (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a ha
  refine hy.closed (P := fun r => _ ≤ _ * r) (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro b hb
  rw [← Real.exp_add, ← neg_add]
  exact gain_le (s.prod ha hb)

lemma Live.gain_pow (hx : s.Live x) (n : ℕ) (hn : 0 < n) :
    s.gain (x^n) = s.gain x ^ n := by
  apply le_antisymm
  · clear hn
    induction n with
    | zero => simpa using s.gain_scalar 1
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact ((hx.pow n).gain_mul hx).trans (mul_le_mul_of_nonneg_right ih hx.nonneg)
  · refine le_loudness (hx.pow n) fun a ha => ?_
    have pos : 0 < (n:ℝ) := by positivity
    have read := s.root (b := a/n) hx hn (by rw [mul_div_cancel₀ _ pos.ne']; exact ha)
    refine (pow_le_pow_left₀ hx.nonneg (gain_le read) n).trans ?_
    rw [← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ pos.ne']

variable (s)

/-- Strict local reading at a frequency. -/
inductive Clear (F : Frame S) (q : F.M) (a : ℝ) : A → Prop
| single {x : A} {z : F.M} {b : ℝ} (r : s.Read x (F.site z) b) (h : a < ⟪z,q⟫ + b) : Clear F q a x
| plus {x y : A} : Clear F q a x → Clear F q a y → Clear F q a (x+y)

variable {s} {F : Frame S} {q : F.M}

lemma Clear.down (h : s.Clear F q a x) (lt : b ≤ a) : s.Clear F q b x := by
  induction h with
  | single r h => exact .single r (lt.trans_lt h)
  | plus _ _ ih jh => exact .plus ih jh

lemma Clear.neg (h : s.Clear F q a x) : s.Clear F q a (-x) := by
  induction h with
  | single r h => exact .single (negate r) h
  | plus _ _ ih jh => rw [neg_add]; exact .plus ih jh

lemma Clear.shift (h : s.Clear F q a x) {c : K} (hc : ‖c‖ ≤ exp (-b)) :
    s.Clear F q (a+b) (c • x) := by
  induction h with
  | single r h =>
    rw [Algebra.smul_def]
    exact .single (s.prod (s.scalar c _ hc) r) (by cash)
  | plus _ _ ih jh => rw [smul_add]; exact .plus ih jh

lemma Live.clear (hx : s.Live x) (h : s.gain x < exp (-a)) (F : Frame S) (q) :
    s.Clear F q a x := by
  obtain ⟨r,m,l⟩ := exists_between h
  have p := Real.exp_log (hx.nonneg.trans_lt m)
  refine .single (z := 0) (b := -Real.log r) ?_ ?_
  · rw [Frame.site, Scene.Apt.site_zero]
    exact hx.read (by rwa [neg_neg,p])
  · rw [inner_zero_left, zero_add, ← neg_lt_neg_iff, neg_neg, ← Real.exp_lt_exp, p]
    exact l

variable (s)

/-- Read arbitrarily high. -/
def mute (F : Frame S) (q : F.M) : Submodule K A where
  carrier := {x | ∀ a, s.Clear F q a x}
  zero_mem' a := s.live_zero.clear (by rw [gain_zero]; exact Real.exp_pos _) _ _
  add_mem' hx hy a := .plus (hx a) (hy a)
  smul_mem' c _ hx a := by
    obtain ⟨b,hb⟩ := exists_scalar c
    exact ((hx (a-b)).shift hb).down (by cash)

/-- Frequency reading modulo the signals read arbitrarily high. -/
def note (F : Frame S) (q : F.M) := (s.mute F q).mkQ

lemma note_zero_iff : s.note F q x = 0 ↔ ∀ a, s.Clear F q a x :=
  Submodule.Quotient.mk_eq_zero _

lemma clear_of_note {s : Sheet S K A} (h : s.note F q x = s.note F q y)
    (hy : s.Clear F q a y) : s.Clear F q a x := by
  have z := s.note_zero_iff.mp (show s.note F q (x-y) = 0 by rw [map_sub, h, sub_self]) a
  simpa using z.plus hy

/-- If a signal can be read frequency-by-frequency at a given level, so it
can at the center (at any strictly lower level). This is the form of the
DCT upgrade we'll need most. -/
def Coherent : Prop :=
  ∀ {x}, s.Live x → ∀ (F : Frame S) (a),
    (∀ᶠ q in ears F.M, s.Clear F q a x) → s.gain x ≤ exp (-a)

/-- A difference costing nothing to arbitrarily high level at center. -/
def Near (x y : A) : Prop := ∀ a, s.Read (x-y) 0 a

lemma near_refl (x) : s.Near x x :=
  fun _ => by rw [sub_self]; exact s.zero ..

variable {s}

lemma Near.symm (h : s.Near x y) : s.Near y x :=
  fun a => by rw [← neg_sub]; exact negate (h a)

lemma Near.trans {z : A} (h : s.Near x y) (g : s.Near y z) : s.Near x z :=
  fun a => by simpa using s.sum (h a) (g a)

lemma Near.add {z w : A} (h : s.Near x y) (g : s.Near z w) : s.Near (x+z) (y+w) :=
  fun a => by rw [add_sub_add_comm]; exact s.sum (h a) (g a)

lemma Near.mul_left (h : s.Near x y) {z : A} (hz : s.Live z) : s.Near (z*x) (z*y) := by
  obtain ⟨b,hb⟩ := hz
  intro a
  rw [← mul_sub, show a = b+(a-b) by ring]
  exact s.prod hb (h _)

lemma Near.mul {z w : A} (h : s.Near x y) (g : s.Near z w) (hx : s.Live x)
    (hw : s.Live w) : s.Near (x*z) (y*w) := by
  refine (g.mul_left hx).trans ?_
  rw [mul_comm x, mul_comm y]
  exact h.mul_left hw

lemma Near.center (h : s.Near x y) (hy : s.Read y 0 a) : s.Read x 0 a := by
  simpa using s.sum (h _) hy

lemma Near.gain (h : s.Near x y) : s.gain x = s.gain y :=
  congrArg loudness (funext fun _ => propext ⟨h.symm.center, h.center⟩)

lemma Near.note (h : s.Near x y) (F : Frame S) (q) : s.note F q x = s.note F q y := by
  rw [← sub_eq_zero, ← map_sub, note_zero_iff]
  intro a
  refine .single (z := 0) (b := a+1) ?_ ?_
  · rw [Frame.site, Scene.Apt.site_zero]
    exact h _
  · rw [inner_zero_left]; cash

lemma Coherent.near (hc : s.Coherent) (hx : s.Live x) (hy : s.Live y)
    (F : Frame S) (h : ∀ᶠ q in ears F.M, s.note F q x = s.note F q y) :
    s.Near x y := by
  intro a
  refine (hx.sub hy).read ((hc (hx.sub hy) F (a+1) (h.mono fun q hq => ?_)).trans_lt
    (Real.exp_lt_exp.mpr (by cash)))
  rw [← sub_eq_zero, ← map_sub, note_zero_iff] at hq
  exact hq _

open scoped Classical in
/-- Note of a projected signal. -/
def Projects (s : Sheet S K A) (F : Frame S) (U : Set F.M) (x y : A) : Prop :=
  ∀ᶠ q in ears F.M, s.note F q y = if q ∈ U then s.note F q x else 0

variable {U V : Set F.M}

lemma Projects.congr {x' y' : A} (h : s.Projects F U x y) (hx : s.Near x x')
    (hy : s.Near y y') : s.Projects F U x' y' :=
  h.mono fun q hq => by rw [← hx.note, ← hy.note]; exact hq

lemma Projects.contraction (h : s.Projects F U x y) (hc : s.Coherent)
    (hx : s.Live x) (hy : s.Live y) : s.gain y ≤ s.gain x := by
  refine exp_probe hx.nonneg fun a ha => hc hy F a (h.mono fun q hq => ?_)
  split at hq
  · exact clear_of_note hq (hx.clear ha F q)
  · exact s.note_zero_iff.mp hq a

lemma Projects.add {w z} (h : s.Projects F U x y) (g : s.Projects F U w z) :
    s.Projects F U (x+w) (y+z) := by
  filter_upwards [h,g] with q h g
  rw [map_add, map_add, h, g]
  split <;> simp

lemma Projects.smul (h : s.Projects F U x y) (c : K) : s.Projects F U (c • x) (c • y) := by
  filter_upwards [h] with q h
  rw [map_smul, map_smul, h]
  split <;> simp

lemma Projects.coequal {w z} (h : s.Projects F U x y) (g : s.Projects F U w z)
    (hc : s.Coherent) (hy : s.Live y) (hz : s.Live z) (hx : s.Near x w) : s.Near y z := by
  refine hc.near hy hz F ?_
  filter_upwards [h,g] with q h g
  rw [h, g, hx.note]

lemma projects_univ (s : Sheet S K A) (F : Frame S) (x) : s.Projects F univ x x := by
  simp [Projects]

lemma projects_empty (s : Sheet S K A) (F : Frame S) (x) : s.Projects F ∅ x 0 := by
  simp [Projects]

lemma Projects.inter {z} (h : s.Projects F V x y) (g : s.Projects F U y z) :
    s.Projects F (U ∩ V) x z := by
  filter_upwards [h,g] with q h g
  rw [g, h]
  by_cases e : q ∈ U <;> by_cases d : q ∈ V <;> simp [e,d]

lemma Projects.cut {u d z} (h : s.Projects F (U ∩ half u d) x y)
    (g : s.Projects F (U ∩ half (-u) (-d)) x z) (c : IsCut U u d) :
    s.Projects F U x (y+z) := by
  filter_upwards [h,g,ears_cut c] with q h g w
  rw [map_add, h, g]
  by_cases e : q ∈ U
  · rcases (w e).lt_or_gt with lt|lt <;>
      simp only [mem_inter_iff, e, true_and, mem_half, inner_neg_left, neg_lt_neg_iff,
        lt, asymm lt, ↓reduceIte, add_zero, zero_add]
  · simp [e]

lemma note_one (s : Sheet S K A) (F : Frame S) {q} (h : q ≠ 0) : s.note F q 1 = 0 := by
  refine s.note_zero_iff.mpr fun a => ?_
  have p := real_inner_self_pos.mpr h
  refine .single (z := ((a+1)/⟪q,q⟫) • q) (s.one _) ?_
  rw [real_inner_smul_left]
  cash

lemma projects_one (s : Sheet S K A) (F : Frame S) {U} (h : 0 ∈ U) :
    s.Projects F U 1 1 := by
  refine Eventually.of_forall fun q => ?_
  split
  · rfl
  · exact s.note_one _ (by rintro rfl; contradiction)

lemma projects_one_zero (s : Sheet S K A) (F : Frame S) {U} (h : 0 ∉ U) :
    s.Projects F U 1 0 := by
  refine Eventually.of_forall fun q => ?_
  rw [map_zero]
  split
  · exact (s.note_one _ (by rintro rfl; contradiction)).symm
  · rfl

/-- Support certificate: any affine pair below a level on the region
is available. No sharpness in the level is needed. -/
def Guard (s : Sheet S K A) (F : Frame S) (U : Set F.M) (x : A) : Prop :=
  ∃ a, ∀ v d, (∀ q ∈ U, ⟪v,q⟫ + d ≤ a) → s.Read x (F.site v) d

lemma Guard.live (h : s.Guard F U x) : s.Live x := by
  obtain ⟨a,h⟩ := h
  exact ⟨a, by simpa [Frame.site] using h 0 a (by simp)⟩

lemma guard_zero (s : Sheet S K A) (F : Frame S) (U) : s.Guard F U 0 :=
  ⟨0, fun _ _ _ => s.zero ..⟩

lemma Live.guard (hx : s.Live x) (F : Frame S) : s.Guard F univ x := by
  obtain ⟨a,hx⟩ := hx
  refine ⟨a, fun v d h => ?_⟩
  have ev : v = 0 := by
    by_contra hv
    have pos := real_inner_self_pos.mpr hv
    specialize h (((a-d+1)/⟪v,v⟫) • v) trivial
    rw [real_inner_smul_right] at h
    cash
  rw [ev, Frame.site, Scene.Apt.site_zero]
  exact s.down hx (by simpa using h 0 trivial)

open scoped Pointwise in
lemma Guard.mul (h : s.Guard F U x) (g : s.Guard F V y)
    (hu : U.Nonempty) (hv : V.Nonempty) {W} (hW : U + V ⊆ W) :
    s.Guard F W (x*y) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  refine ⟨a+b, fun v d hd => ?_⟩
  obtain ⟨c,hc,hc'⟩ := split_intercept hu hv (fun q hq => hd q (hW hq))
  simpa using s.prod (h _ _ hc) (g _ _ hc')

lemma note_zero_of_ray {a b} {u : F.M}
    (h : ∀ t : ℝ, 0 ≤ t → s.Read x (F.site (t • u)) (a - t*b))
    (hq : b < ⟪u,q⟫) : s.note F q x = 0 := by
  refine s.note_zero_iff.mpr fun r => ?_
  let t := max 0 ((r-a+1)/(⟪u,q⟫-b))
  refine .single (h t (le_max_left ..)) ?_
  rw [real_inner_smul_left]
  unfold t
  cash

lemma Guard.projects (h : s.Guard F U x) (hu : IsCell U) : s.Projects F U x x := by
  obtain ⟨a,h⟩ := h
  filter_upwards [ears_gap hu] with q g
  split
  · rfl
  · rename_i hx
    obtain ⟨u,b,hb,hq⟩ := g hx
    refine note_zero_of_ray (a := a) (fun t ht => h _ _ fun r hr => ?_) hq
    rw [real_inner_smul_left]
    cash [hb r hr]

lemma Guard.cross (h : s.Guard F U x) {G V} (hg : Tandem false F G U V) :
    s.Projects G V x x := by
  obtain ⟨a,h⟩ := h
  filter_upwards [ears_cross hg] with q g
  split
  · rfl
  · rename_i hx
    obtain ⟨u,v,b,e,hb,hq⟩ := g hx
    refine note_zero_of_ray (a := a) (fun t ht => ?_) hq
    have e' : F.site (t • u) = G.site (t • v) := by
      unfold Frame.site at *
      rw [F.apt.site_smul ht, G.apt.site_smul ht, e]
    rw [← e']
    refine h _ _ fun r hr => ?_
    rw [real_inner_smul_left]
    cash [hb r hr]

/-- The desired gain in available intercepts for one side of a split:
we can add any nonnegative multiple of the cutting form, minus one. -/
def Boost (s : Sheet S K A) (F : Frame S) (u : F.M) (d : ℝ) (x y : A) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ v a, s.Read x (F.site v) a →
    s.Read y (F.site (v + t • u)) (a - t*d - 1)

structure Image (s : Sheet S K A) (F : Frame S) (U : Set F.M) (x y : A) : Prop where
  projects : s.Projects F U x y
  guard : s.Guard F U y

lemma Live.image (hx : s.Live x) (F : Frame S) : s.Image F univ x x :=
  ⟨s.projects_univ F x, hx.guard F⟩

lemma image_empty (s : Sheet S K A) (F : Frame S) (x) : s.Image F ∅ x 0 :=
  ⟨s.projects_empty F x, s.guard_zero _ _⟩

lemma Image.live (h : s.Image F U x y) : s.Live y := h.guard.live

variable {u : F.M} {d : ℝ}

lemma Boost.guard (h : s.Boost F u d x y) (hu : IsCell U)
    (he : (U ∩ half u d).Nonempty) (g : s.Guard F U x) :
    s.Guard F (U ∩ half u d) y := by
  obtain ⟨a,g⟩ := g
  refine ⟨a-1, fun v b hv => ?_⟩
  obtain ⟨t,ht,lt⟩ := relax_half hu.convex he hv
  have call := g (v - t • u) (b+1+t*d) (fun r hr => by
    rw [inner_sub_left, real_inner_smul_left]
    cash [lt r hr])
  simpa using h t ht _ _ call

lemma Boost.quiet (h : s.Boost F u d x y) (hx : s.Live x)
    (hq : d < ⟪u,q⟫) : s.note F q y = 0 := by
  obtain ⟨a,hx⟩ := hx
  refine note_zero_of_ray (a := a-1) (fun t ht => ?_) hq
  rw [show a-1-t*d = a-t*d-1 by ring, ← zero_add (t • u)]
  exact h t ht _ _ (by simpa [Frame.site])

lemma Image.cut (h : s.Image F U x y) (hc : IsCut U u d) (he : (U ∩ half u d).Nonempty)
    {l r} (e : l + r = y) (hl : s.Boost F u d y l) (hr : s.Boost F (-u) (-d) y r) :
    s.Image F (U ∩ half u d) x l := by
  have g := hl.guard hc.cell he h.guard
  refine ⟨?_, g⟩
  filter_upwards [h.projects, g.projects hc.left] with q p t
  split
  · rename_i hq
    have z := hr.quiet h.live (q := q)
      (by rw [inner_neg_left, neg_lt_neg_iff]; exact hq.2)
    rwa [ite_eq_left hq.1, ← e, map_add, z, add_zero] at p
  · exact t.trans (ite_eq_right ‹_›)

variable {B : Type} [CommRing B] [Algebra K B] {s' : Sheet S K B} {f : A →ₐ[K] B}

/-- An algebra map preserving readings. -/
def Push (s : Sheet S K A) (s' : Sheet S K B) (f : A →ₐ[K] B) : Prop :=
  ∀ ⦃x z a⦄, s.Read x z a → s'.Read (f x) z a

lemma Live.push (hx : s.Live x) (hf : s.Push s' f) : s'.Live (f x) :=
  hx.imp fun _ h => hf h

lemma Guard.push (h : s.Guard F U x) (hf : s.Push s' f) : s'.Guard F U (f x) :=
  h.imp fun _ h v d hd => hf (h v d hd)

lemma Clear.push (h : s.Clear F q a x) (hf : s.Push s' f) : s'.Clear F q a (f x) := by
  induction h with
  | single r h => exact .single (hf r) h
  | plus _ _ ih jh => rw [map_add]; exact ih.plus jh

lemma Push.note_zero (hf : s.Push s' f) (h : s.note F q x = 0) :
    s'.note F q (f x) = 0 :=
  s'.note_zero_iff.mpr fun a => (s.note_zero_iff.mp h a).push hf

lemma Push.note_eq (hf : s.Push s' f) (h : s.note F q x = s.note F q y) :
    s'.note F q (f x) = s'.note F q (f y) := by
  rw [← sub_eq_zero, ← map_sub] at h ⊢
  rw [← map_sub]
  exact hf.note_zero h

lemma Projects.push (h : s.Projects F U x y) (hf : s.Push s' f) :
    s'.Projects F U (f x) (f y) := by
  filter_upwards [h] with q h
  split
  · apply hf.note_eq; exact h.trans (ite_eq_left ‹_›)
  · apply hf.note_zero; exact h.trans (ite_eq_right ‹_›)

lemma Image.push (h : s.Image F U x y) (hf : s.Push s' f) :
    s'.Image F U (f x) (f y) :=
  ⟨h.projects.push hf, h.guard.push hf⟩

variable {t : Sheet S K A}

/-- A change of center inside an apartment subtracts the same linear form
on all readings. -/
def Move (s t : Sheet S K A) (F : Frame S) (z : F.M) : Prop :=
  ∀ ⦃x v a⦄, s.Read x (F.site v) a → t.Read x (F.site (v-z)) a

lemma Clear.move {z : F.M} (h : s.Clear F q a x) (ht : s.Move t F z) :
    t.Clear F q (a - ⟪z,q⟫) x := by
  induction h with
  | single r h =>
    exact .single (ht r) (by rw [inner_sub_left]; cash)
  | plus _ _ ih jh => exact ih.plus jh

lemma Image.transport (h : s.Image F U x y) {z : F.M}
    (ht : s.Move t F z) (hc : t.Coherent) (hy : t.Live y)
    {loss} (hl : ∀ q ∈ U, ⟪z,q⟫ ≤ loss) :
    t.gain y ≤ exp loss * s.gain y := by
  refine exp_probe (mul_nonneg (Real.exp_pos _).le h.live.nonneg) fun a ha =>
    hc hy F a ?_
  filter_upwards [h.projects] with q eq
  suffices p : s.Clear F q (a + ⟪z,q⟫) y by simpa only [add_sub_cancel_right] using p.move ht
  split at eq
  · rename_i hq
    apply h.live.clear
    rw [← mul_lt_mul_iff_right₀ (Real.exp_pos loss), ← Real.exp_add]
    exact ha.trans_le (Real.exp_le_exp.mpr (by cash [hl _ hq]))
  · exact s.note_zero_iff.mp eq _

/-- Usual valuation estimate from a lower reading. -/
lemma Image.bound (h : s.Image F U x y) (hc : s.Coherent)
    (high : ∀ q ∈ U, ∀ r < a, s.Clear F q r x) :
    s.gain y ≤ exp (-a) := by
  refine exp_probe (Real.exp_pos _).le fun r hr => hc h.live F r ?_
  rw [Real.exp_lt_exp, neg_lt_neg_iff] at hr
  filter_upwards [h.projects] with q eq
  split at eq
  · exact clear_of_note eq (high _ ‹_› r hr)
  · exact s.note_zero_iff.mp eq _

end Sheet
end OAI.NumberTheory.BSD.C02.Timbre
