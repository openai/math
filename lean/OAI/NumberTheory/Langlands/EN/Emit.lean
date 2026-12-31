module

public import OAI.NumberTheory.Langlands.AddCursor
public import OAI.NumberTheory.Langlands.EN.UltraGeo
public import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
import OAI.NumberTheory.Langlands.EN.CapPair

/-!
# Ultralimits of caps and emitters

Representing sequences of emitters with bounded temperature windows. Also
operations on plain states (`L.Rep`): preservation of caps, emission etc.

* `c : E.AddCursor A` — additive labels `c.seq i` representing `A`;
  typically `R.addCursor` or `U.fixedCursor A`.
* `hx : L.EmRep c xs x` — bounded representing sequence of emitters.
  `hx.state` gives `L.RepAt c.cursor ...`, hence `L.Rep` for these examples.
* `L.exists_em c xs ...`, `L.em_c c ht`.
* `hx.le hy ...`, `hx.translate ht`; for `hx.inf hy`, `hx.sup hy` see `GeoUL.EmitSort`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab _root_.Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K} {s : ULScale I}
  {Gs : (i : I) → Geo (F.K i)} {G : Geo K} {A B : ALab K}

lemma ULScale.tendsto_T (s : ULScale I) {f : Filter I} (t : ℝ) :
    Tendsto (fun i => t * s.T i / s.T i) f (𝓝 t) :=
  tendsto_const_nhds.congr fun i => (mul_div_cancel_right₀ t (s.T_pos i).ne').symm

namespace GeoUL

variable {L : GeoUL E s Gs G}

namespace RepAt

variable {C : Lab K} {d : E.Cursor C}

lemma displacement {xs x} (hx : L.RepAt d xs x) (e : Gate C C)
    (es : (i : I) → Gate (d.seq i) (d.seq i)) (he : d.Reps d e (fun i => es i)) :
    Tendsto (fun i => displacement (es i) (xs i) / s.D i) F.U.f (𝓝 (displacement e x)) :=
  (hx.pushAt d e es he).dist hx

lemma disp (c : E.AddCursor A) {xs x ys y} (hx : L.RepAt d xs x)
    (hy : L.RepAt c.cursor ys y) (f : Map C A.lab)
    (fs : (i : I) → Map (d.seq i) (c.seq i).lab) (hf : d.Reps c.cursor f (fun i => fs i)) :
    Tendsto (fun i => disp _ (fs i) (xs i) (ys i) / s.D i) F.U.f (𝓝 (disp A f x y)) :=
  (hx.tens hy).displacement _ _ (c.reps_shear f fs hf)


lemma emit (c : E.AddCursor A) {xs x ys y} (hx : L.RepAt d xs x)
    (hy : L.RepAt c.cursor ys y) (f : Map C A.lab)
    (fs : (i : I) → Map (d.seq i) (c.seq i).lab) (hf : d.Reps c.cursor f (fun i => fs i))
    (h : ∀ᶠ i in F.U.f, Emit _ (fs i) (xs i) (ys i)) :
    Emit A f x y :=
  (((hx.tens hy).pushAt _ _ _ (c.reps_shear f fs hf)).congr h).unique (hx.tens hy)

lemma emits (c : E.AddCursor A) {xs x ys y} (hx : L.RepAt c.cursor xs x)
    (hy : L.RepAt c.cursor ys y)
    (h : ∀ᶠ i in F.U.f, Emits (c.seq i) (xs i) (ys i)) :
    Emits A x y :=
  hx.emit c hy _ (fun _ => .id _) (fun _ => rfl) h

lemma isEven (c : E.AddCursor A) {xs x} (hx : L.RepAt c.cursor xs x)
    (h : ∀ᶠ i in F.U.f, IsEven (c.seq i) (xs i)) :
    IsEven A x :=
  ((hx.pushAt _ _ _ c.reps_neg).congr h).unique hx

lemma low (c : E.AddCursor A) {xs x} (hx : L.RepAt d xs x)
    (f : Map C A.lab) (fs : (i : I) → Map (d.seq i) (c.seq i).lab)
    (hf : d.Reps c.cursor f (fun i => fs i))
    {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t))
    (h : ∀ᶠ i in F.U.f, Low _ (fs i) (xs i) (ts i)) :
    Low A f x t :=
  hx.emit c (L.anchorAt _ ht) f fs hf h

lemma caps (c : E.AddCursor A) {xs x} (hx : L.RepAt c.cursor xs x)
    {as' bs' : I → ℝ} {a b}
    (ha : Tendsto (fun i => as' i / s.T i) F.U.f (𝓝 a))
    (hb : Tendsto (fun i => bs' i / s.T i) F.U.f (𝓝 b))
    (h : ∀ᶠ i in F.U.f, Caps (c.seq i) (xs i) (as' i) (bs' i)) :
    Caps A x a b where
  le := le_of_tendsto_of_tendsto ha hb <| h.mono fun i hi =>
    div_le_div_of_nonneg_right hi.le (s.T_pos i).le
  low := hx.emits c (L.anchorAt _ ha) (h.mono fun _ hi => hi.low)
  high := (L.anchorAt _ hb).emits c hx (h.mono fun _ hi => hi.high)

end RepAt

variable (L)

lemma exists_lim_of_le {C : Lab K} {d : E.Cursor C}
    {xs : (i : I) → State (Gs i) (d.seq i)} {ys y} (hy : L.RepAt d ys y)
    {bs : I → ℝ} {b} (hb : Tendsto bs F.U.f (𝓝 b))
    (h : ∀ᶠ i in F.U.f, dist (xs i) (ys i) / s.D i ≤ bs i) :
    ∃ x, L.RepAt d xs x := by
  obtain ⟨r, hr⟩ := exists_gt (b + dist y 0)
  refine L.exists_limAt _ ⟨r, ?_⟩
  filter_upwards [h, (hb.add (hy.dist (L.zeroAt _))).eventually (ge_mem_nhds hr)]
    with i hi hi'
  exact le_trans (div_le_div_of_nonneg_right (dist_triangle _ _ _) (s.D_pos i).le) (by
    rw [add_div]; exact le_trans (add_le_add hi le_rfl) hi')

lemma exists_caps (c : E.AddCursor A) (xs : (i : I) → State (Gs i) (c.seq i).lab)
    {as' bs' : I → ℝ} {a b}
    (ha : Tendsto (fun i => as' i / s.T i) F.U.f (𝓝 a))
    (hb : Tendsto (fun i => bs' i / s.T i) F.U.f (𝓝 b))
    (h : ∀ᶠ i in F.U.f, Caps (c.seq i) (xs i) (as' i) (bs' i)) :
    ∃ x, L.RepAt c.cursor xs x ∧ Caps A x a b := by
  suffices ∃ x, L.RepAt c.cursor xs x from
    let ⟨_, hx⟩ := this; ⟨_, hx, hx.caps c ha hb h⟩
  apply L.exists_lim_of_le (L.anchorAt _ ha) ((hb.sub ha).mul (L.rateAt c.cursor).sqrt)
  filter_upwards [h] with i hi
  rw [← sub_div, Real.sqrt_div' _ (s.R_pos i).le, div_mul_div_comm]
  exact div_le_div_of_nonneg_right hi.dist_anchor_le (s.D_pos i).le

/-- Representing emitters with a uniform cap window. -/
structure EmRep (c : E.AddCursor A) (xs : (i : I) → Em (Gs i) (c.seq i)) (x : Em G A) :
    Prop where
  state : L.RepAt c.cursor (fun i => (xs i).state) x.state
  bounded : ∃ a b, ∀ᶠ i in F.U.f, Caps (c.seq i) (xs i).state (a * s.T i) (b * s.T i)

namespace EmRep

variable {L} {c : E.AddCursor A} {xs ys : (i : I) → Em (Gs i) (c.seq i)} {x y : Em G A}

lemma unique (hx : L.EmRep c xs x) (hy : L.EmRep c xs y) : x = y :=
  Em.ext (hx.state.unique hy.state)

lemma congr (hx : L.EmRep c xs x) (h : ∀ᶠ i in F.U.f, xs i = ys i) :
    L.EmRep c ys x where
  state := hx.state.congr (h.mono fun _ => congrArg Em.state)
  bounded :=
    let ⟨_, _, hh⟩ := hx.bounded
    ⟨_, _, (hh.and h).mono fun _ p => p.2 ▸ p.1⟩

lemma dist (hx : L.EmRep c xs x) (hy : L.EmRep c ys y) :
    Tendsto (fun i => dist (xs i) (ys i) / s.D i) F.U.f (𝓝 (dist x y)) :=
  hx.state.dist hy.state

lemma le (hx : L.EmRep c xs x) (hy : L.EmRep c ys y) (h : ∀ᶠ i in F.U.f, xs i ≤ ys i) :
    x ≤ y :=
  hy.state.emits c hx.state h

lemma of_caps (hx : L.RepAt c.cursor (fun i => (xs i).state) x.state)
    {as' bs' : I → ℝ} {a b}
    (ha : Tendsto (fun i => as' i / s.T i) F.U.f (𝓝 a))
    (hb : Tendsto (fun i => bs' i / s.T i) F.U.f (𝓝 b))
    (h : ∀ᶠ i in F.U.f, Caps (c.seq i) (xs i).state (as' i) (bs' i)) :
    L.EmRep c xs x where
  state := hx
  bounded := by
    obtain ⟨a', ha'⟩ := exists_lt a
    obtain ⟨b', hb'⟩ := exists_gt b
    refine ⟨a', b', ?_⟩
    filter_upwards [h, ha.eventually (le_mem_nhds ha'), hb.eventually (ge_mem_nhds hb')]
      with i hi hai hbi
    exact hi.mono ((le_div_iff₀ (s.T_pos i)).mp hai) ((div_le_iff₀ (s.T_pos i)).mp hbi)

lemma translate (hx : L.EmRep c xs x)
    {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.EmRep c (fun i => (xs i).translate (ts i)) (x.translate t) := by
  have add (a : ℝ) :
      Tendsto (fun i => (a * s.T i + ts i) / s.T i) F.U.f (𝓝 (a + t)) := by
    simp only [add_div]; exact (s.tendsto_T a).add ht
  obtain ⟨a, b, h⟩ := hx.bounded
  exact of_caps (hx.state.warm ht) (add a) (add b) (h.mono fun _ hi => hi.warm _)


lemma joint_bounded (hx : L.EmRep c xs x)
    {d : E.AddCursor B} {zs : (i : I) → Em (Gs i) (d.seq i)} {z : Em G B}
    (hz : L.EmRep d zs z) :
    ∃ a b, (∀ᶠ i in F.U.f, Caps (c.seq i) (xs i).state (a * s.T i) (b * s.T i)) ∧
      (∀ᶠ i in F.U.f, Caps (d.seq i) (zs i).state (a * s.T i) (b * s.T i)) := by
  obtain ⟨a, b, h⟩ := hx.bounded
  obtain ⟨a', b', h'⟩ := hz.bounded
  exact ⟨min a a', max b b',
    h.mono fun i hi => hi.mono
      (mul_le_mul_of_nonneg_right (min_le_left ..) (s.T_pos i).le)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (s.T_pos i).le),
    h'.mono fun i hi => hi.mono
      (mul_le_mul_of_nonneg_right (min_le_right ..) (s.T_pos i).le)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (s.T_pos i).le)⟩

end EmRep

lemma em_c (c : E.AddCursor A)
    {ts : I → ℝ} {t} (ht : Tendsto (fun i => ts i / s.T i) F.U.f (𝓝 t)) :
    L.EmRep c (fun i => Em.c (Gs i) (c.seq i) (ts i)) (Em.c G A t) :=
  EmRep.of_caps (L.anchorAt _ ht) ht ht <|
    Eventually.of_forall fun _ => (Em.caps_iff ..).mpr ⟨le_rfl, le_rfl, le_rfl⟩

lemma em_zero (c : E.AddCursor A) :
    L.EmRep c (fun _ => 0) 0 := by
  simpa only [zero_mul, Em.c_zero] using L.em_c c (s.tendsto_T 0)

lemma exists_em_caps (c : E.AddCursor A) (xs : (i : I) → Em (Gs i) (c.seq i))
    {as' bs' : I → ℝ} {a b}
    (ha : Tendsto (fun i => as' i / s.T i) F.U.f (𝓝 a))
    (hb : Tendsto (fun i => bs' i / s.T i) F.U.f (𝓝 b))
    (h : ∀ᶠ i in F.U.f, Caps (c.seq i) (xs i).state (as' i) (bs' i)) :
    ∃ x, L.EmRep c xs x ∧ Caps A x.state a b := by
  obtain ⟨x, hx, hc⟩ := L.exists_caps c (fun i => (xs i).state) ha hb h
  have he := hx.emits c hx (Eventually.of_forall fun i => (xs i).emits)
  exact ⟨⟨x, hc.capped, he⟩, EmRep.of_caps hx ha hb h, hc⟩

lemma exists_em (c : E.AddCursor A) (xs : (i : I) → Em (Gs i) (c.seq i))
    {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᶠ i in F.U.f,
      xs i ∈ Set.Icc (Em.c _ _ (a * s.T i)) (Em.c _ _ (b * s.T i))) :
    ∃ x, L.EmRep c xs x ∧ x ∈ Set.Icc (Em.c G A a) (Em.c G A b) := by
  obtain ⟨x, hx, hc⟩ := L.exists_em_caps c xs (s.tendsto_T a) (s.tendsto_T b)
    (h.mono fun i hi => (Em.caps_iff ..).mpr ⟨mul_le_mul_of_nonneg_right hab (s.T_pos i).le, hi⟩)
  exact ⟨x, hx, ((Em.caps_iff ..).mp hc).2⟩

end GeoUL

end OAI.NumberTheory.Langlands.EN
