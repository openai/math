module

public import OAI.NumberTheory.BSD.C10.Scan.Pick
public import OAI.NumberTheory.BSD.C10.Sec.Raw
public import OAI.NumberTheory.BSD.C10.Stage.Power
public import OAI.NumberTheory.BSD.C10.Query.Fresh
public import OAI.NumberTheory.BSD.C10.Query.Matrix
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

public import OAI.NumberTheory.BSD.C10.Shadow.Defs
public import OAI.NumberTheory.BSD.C10.Query.API
import OAI.NumberTheory.BSD.C10.Stage.ExpansionExists

/-!
# Anchor pins and waves for reading pressure

A set of fresh anchors in an extension allows reading pressure at a
slot of sites. We use two successive extensions for each site, each
with its fresh anchor, first vertical then horizontal. In particular the
latter can still read pressure on a template constructed using the
former. Also, mixed queries (may choose vertical or horizontal across
sites) use the corresponding selection of anchors.

We package also the correction to the shift: the fresh diagonal entry
times the squared norm of the probe (added across sites; multiplied
by a in the shift itself). Needed:
independence of internal sample, but not of stage/selection!
-/

@[expose] public section
noncomputable section

open Function
open scoped Quaternion
namespace OAI.NumberTheory.BSD.C10.Scan

variable {Ω : Sample} {I : Idx}

/-- Fresh anchors and their costs. -/
structure Pins (t : XStage I Ω) where
  anc : I ↪ t.A
  b : I → ℝ
  nonneg : ∀ k, 0 ≤ b k

namespace Pins

variable {s t u : XStage I Ω} (p : Pins t)

/-- Pins suitable for reading pressure at the earlier stage. -/
structure Reads (f : s.Emb t) : Prop where
  fresh : f.emb.Fresh p.anc
  cost : ∀ x, (t.X x).submatrix p.anc = QHerm.diagonal p.b
  cross : ∀ x, (t.X x).off f.anc p.anc = s.B

def push (e : t.Emb u) : Pins u :=
  ⟨p.anc.trans e.anc, p.b, p.nonneg⟩

def cost (x : QCol I) : ℝ := ∑ k : I, p.b k * ‖x k ()‖^2

theorem cost_nonneg (x) : 0 ≤ p.cost x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (p.nonneg k) (sq_nonneg _)

@[fun_prop] theorem continuous_cost : Continuous p.cost := by
  unfold cost; fun_prop

@[simp] theorem cost_zero : p.cost 0 = 0 := by simp [cost]

/-- Shoot given atoms at this stage. -/
def shot (q : I → QAtom) : Shot.At t.A :=
  ⟨⟨I, q⟩, p.anc⟩

section Push
variable (e : t.Emb u)

theorem shot_push (q) : (p.push e).shot q = (p.shot q).push e.anc := rfl

@[simp] theorem cost_push : (p.push e).cost = p.cost := rfl

end Push

namespace Reads

variable {p} {f : s.Emb t} (h : p.Reads f)
include h

theorem pre (e : u.Emb s) : p.Reads (e.trans f) where
  fresh := h.fresh.pre _
  cost := h.cost
  cross x := (congrArg (fun M => M.submatrix e.anc id) (h.cross x)).trans e.B

theorem push (e : t.Emb u) : (p.push e).Reads (f.trans e) where
  fresh := h.fresh.post _
  cost x := (congrArg (fun M => M.submatrix p.anc) (e.X x)).trans (h.cost x)
  cross x := (congrArg (fun M => M.off f.anc p.anc) (e.X x)).trans (h.cross x)

section
variable (q : I → QAtom) (x : QCol I) (hx : ∀ k, (q k).q = x k ())
include hx

theorem eval (ω) : (t.X ω).eval (p.shot q).col = p.cost x := by
  have col : (p.shot q).s.col = x := Matrix.ext fun k _ => hx k
  rw [Shot.At.eval_col, col]
  change ((t.X ω).submatrix p.anc).eval x = _
  rw [h.cost, QHerm.eval_diagonal]
  rfl

theorem link (ω) :
    ((t.X ω).m * (p.shot q).col).submatrix f.anc id = s.B * x := by
  have col : (p.shot q).s.col = x := Matrix.ext fun k _ => hx k
  rw [Shot.At.link_col, col]
  change (t.X ω).off f.anc p.anc * x = _
  rw [h.cross]

end

end Reads

section Word
variable {s t u : XStage .unit Ω}

/-- Place pins across a word. -/
def word (p : I → Pins t) : Pins (t.pow I) where
  anc := ⟨fun k => (k, (p k).anc ()), fun _ _ h => congrArg Prod.fst h⟩
  b k := (p k).b ()
  nonneg k := (p k).nonneg _

variable (p : I → Pins t)

theorem word_push (e : t.Emb u) :
    word (fun k => (p k).push e) = (word p).push (e.pow I) := rfl

theorem word_anc (k : I) : (word p).anc k = (k, (p k).anc ()) := rfl

theorem cost_word (x : QCol I) :
    (word p).cost x = ∑ k : I, (p k).b () * ‖x k ()‖^2 := rfl

theorem reads_word {f : s.Emb t} (h : ∀ k, (p k).Reads f) :
    (word p).Reads (f.pow I) where
  fresh := ⟨by
    rintro k ⟨i, a⟩ hh
    exact (h k).fresh.apart _ a (congrArg Prod.snd hh), by
    rintro k ⟨i, g⟩ a hh
    exact (h k).fresh.aux _ g a (congrArg Prod.snd hh)⟩
  cost x := by
    ext i j : 2
    rw [QHerm.submatrix_m, Matrix.submatrix_apply, word_anc, word_anc,
      XStage.pow_X_apply, QHerm.diagonal_m, Matrix.diagonal_apply]
    split
    · next he =>
      subst j
      simpa using! congrArg (fun M => M.m () ()) ((h i).cost (x i))
    · rfl
  cross x := by
    apply Matrix.ext
    rintro ⟨i,a⟩ j
    rw [QHerm.off_apply, word_anc, show (f.pow I).anc (i,a) = (i, f.anc a) from rfl,
      XStage.pow_X_apply, XStage.pow_B_apply]
    split
    · next he =>
      subst j
      exact congrArg (fun M => M a ()) ((h i).cross (x i))
    · rfl

end Word
end Pins

/-- The choice of two successive extensions, with pins. -/
structure Keys (s : XStage .unit Ω) where
  v : XStage .unit Ω
  h : XStage .unit Ω
  ev : s.Emb v
  eh : v.Emb h
  pv : Pins v
  ph : Pins h
  rv : pv.Reads ev
  rh : ph.Reads eh

namespace Keys

variable {s : XStage .unit Ω} (k : Keys s)

abbrev ext : s.Emb k.h := k.ev.trans k.eh

def pin : Facet → Pins k.h
  | .ver => k.pv.push k.eh
  | .hor => k.ph

theorem reads (f : Facet) : (k.pin f).Reads k.ext := by
  cases f with
  | ver => exact k.rv.push _
  | hor => exact k.rh.pre _

def word (f : I → Facet) : Pins (k.h.pow I) :=
  Pins.word fun i => k.pin (f i)

theorem reads_word (f : I → Facet) : (k.word f).Reads (k.ext.pow I) :=
  Pins.reads_word _ (fun _ => k.reads _)

def early (I : Idx) : Pins (k.v.pow I) :=
  Pins.word fun _ => k.pv

theorem reads_early (I : Idx) : (k.early I).Reads (k.ev.pow I) :=
  Pins.reads_word _ (fun _ => k.rv)

theorem early_push : (k.early I).push (k.eh.pow I) = k.word fun _ => .ver :=
  rfl

theorem reads_hor : (k.word fun _ => .hor).Reads (k.eh.pow I) :=
  Pins.reads_word _ (fun _ => k.rh)

end Keys

end OAI.NumberTheory.BSD.C10.Scan

/-!
## Query waves

The pulse (wave and actual probe) at each inner index. For chosen site
picks, over one selection/quadrature slice:

* the resulting pulses, at *any* choice of the inner indices, are
  described by a shot on the original spreading-centering sequence,
  with the limiting probe unchanged;
* vertical pulses are independent of the inner index;
* for horizontal pulses wave mass tends to zero with inner index.

Here the translations in the picks can vary through the slice;
this feature matters for the synchronization conditions later on.
-/

open Function Filter
open scoped Topology Quaternion
open Real (sqrt)
namespace OAI.NumberTheory.BSD.C10.Scan

/-- One coordinate of input to a query. -/
@[ext]
structure Pulse where
  wave : WaveSum
  x : ℍ

namespace Pulse

instance : Zero Pulse := ⟨⟨0,0⟩⟩

def tr (a : Pulse) {G : PhaseGroup} (z : Z G) : Pulse :=
  ⟨a.wave.tr z, a.x * z.mark⟩

/-- Pulse from an atom. -/
def ofAtom (q : QAtom) (i : Ind) : Pulse :=
  ⟨q.wave i, q.actual i⟩

/-- Plain pulse (vertical or horizontal), at inner index j. -/
def plain (f : Facet) (x : ℍ) (i : Ind) (j : ℕ) : Pulse :=
  ⟨windowWave i (if f = .hor then j else 0 : ℝ)
    ((1 / sqrt (spanN i)) • x), x⟩

theorem plain_ver (x i j) :
    plain .ver x i j = ofAtom (.const x) i :=
  rfl

theorem plain_zero (f i j) : plain f 0 i j = 0 := by
  unfold plain
  rw [smul_zero, windowWave_zero]
  rfl

theorem mass_plain_hor (x i) :
    Tendsto (fun j => (plain .hor x i j).wave.mass) free (𝓝 0) := by
  let q := (1 / sqrt (spanN i)) • x
  change Tendsto (fun j : ℕ =>
    (WaveSum.single q (win i + j) (2 * win i + j)).mass) free (𝓝 0)
  have width (c : ℝ) : 2 * win i + c - (win i + c) = win i := by ring
  rcases lt_or_ge 1 (win i) with h | h
  · simp_rw [fun c => WaveSum.mass_single q (lt_of_lt_of_eq h (width c).symm), width]
    have hh (a : ℝ) :
        Tendsto (fun j : ℕ => Real.exp (-(a + j) / 2)) free (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_add_const_left _ a
            (tendsto_natCast_atTop_atTop.mono_left free_le))).atBot_div_const
              (by norm_num))
    simpa using ((hh (win i)).sub (hh (2 * win i))).const_mul 2 |>.const_mul (8 * ‖q‖ / win i)
  · simp_rw [fun c => WaveSum.single_short q ((width c).le.trans h)]
    simp

variable {G : PhaseGroup}

theorem tr_one (a : Pulse) : a.tr (1 : Z G) = a := by simp [tr]

/-- Pulses on a slice. -/
def asked (c : Pick G Ind) (i : Ind) (j : ℕ) : Pulse :=
  (plain c.mode c.x i j).tr (c.z i)

theorem asked_plain (f x i j) :
    asked (Pick.plain (G := G) f x) i j = plain f x i j :=
  tr_one (G := G) _

theorem asked_ver {c : Pick G Ind} (h : c.mode = .ver) (i j) :
    asked c i j = asked c i 0 := by
  rw [asked, asked, h, plain_ver, plain_ver]

theorem asked_hor {c : Pick G Ind} (h : c.mode = .hor) (i) :
    Tendsto (fun j => (asked c i j).wave.mass) free (𝓝 0) := by
  simpa [asked, h, tr] using mass_plain_hor c.x i

/-- A single query atom describes all selected pulses on this slice. -/
theorem exists_atom (c : Pick G Ind) (j : Ind → ℕ) :
    ∃ a : QAtom, a.q = c.probe indFilter ∧
      ∀ i, ofAtom a i = asked c i (j i) := by
  obtain ⟨K,cp,hK⟩ := c.z.compact
  let a : QAtom := {
    q := c.probe indFilter
    actual := c.actual
    offset i := (if c.mode = .hor then j i else 0 : ℝ) + Z.t (c.z i)
    lim := c.tendsto _
    actual_bound := by
      obtain ⟨b,hb⟩ := (cp.image (continuous_const (y := c.x) |>.mul Z.continuous_mark |>.norm)).bddAbove
      exact ⟨b, fun i => hb ⟨_, hK i, rfl⟩⟩
    offset_bound := by
      obtain ⟨b,hb⟩ := (cp.image Z.continuous_t).bddBelow
      exact ⟨b, fun i => (hb ⟨_, hK i, rfl⟩).trans
        (le_add_of_nonneg_left (by split <;> positivity))⟩
  }
  refine ⟨a, rfl, fun i => ?_⟩
  simp [ofAtom, a, Pick.actual, asked, plain, tr, QAtom.wave, windowWave,
    add_assoc]

end Pulse

variable {G : PhaseGroup} {Ω : Sample} {I : Idx}

namespace Pulse
variable {J A : Type}

/-- Routed waves, supported on pinned anchors. -/
def route (e : J ↪ A) (a : J → Pulse) : A → WaveSum :=
  extend e (fun k => (a k).wave) 0

theorem route_emb (e : J ↪ A) (a k) :
    route e a (e k) = (a k).wave :=
  e.injective.extend_apply _ _ _

theorem route_off (e : J ↪ A) (a) {i} (h : i ∉ Set.range e) :
    route e a i = 0 :=
  Function.extend_apply' _ _ _ h

theorem route_zero (e : J ↪ A) : route e 0 = 0 := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    exact route_emb e _ k
  · exact route_off e _ h

theorem route_tr (e : J ↪ A) (a : J → Pulse) (z : Z G) :
    route e (fun k => (a k).tr z) = fun i => (route e a i).tr z := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    rw [route_emb, route_emb]
    rfl
  · rw [route_off _ _ h, route_off _ _ h, WaveSum.tr_zero]

theorem route_atom (q : Shot.At A) (i : Ind) :
    route q.emb (fun k => ofAtom (q.s.atom k) i) = fun r => (q.atom r).wave i := by
  funext r
  by_cases h : r ∈ Set.range q.emb
  · obtain ⟨k,rfl⟩ := h
    rw [route_emb, q.atom_emb]
    rfl
  · rw [route_off _ _ h, q.atom_of_notMem h, QAtom.wave_zero]

theorem sum_route [Fintype J] [Fintype A] (e : J ↪ A) (a : J → Pulse)
    (f : WaveSum → ℝ) (h : f 0 = 0) :
    ∑ i, f (route e a i) = ∑ k, f (a k).wave :=
  Eq.symm (Fintype.sum_of_injective e e.injective _ _
    (fun i hi => by rw [route_off _ _ hi, h])
    (fun k => by rw [route_emb]))

/-- Actual column. -/
def col (a : J → Pulse) : QCol J :=
  QCol.ofFun fun k => (a k).x

theorem col_apply (a : J → Pulse) (k u) : col a k u = (a k).x := rfl

theorem col_zero : col (0 : J → Pulse) = 0 := rfl

/-- Correction for this site's diagonal. -/
def toll (a : Pulse) (b : ℝ) : ℝ := b * ‖a.x‖ ^ 2

theorem toll_tr (a : Pulse) (b) (z : Z G) :
    (a.tr z).toll b = z.freq * a.toll b := by
  rw [toll, tr, toll]
  dsimp
  rw [norm_mul, mul_pow, Z.norm_mark, Z.rho_sq]
  ring

theorem tendsto_col (q : J → QAtom) (x : QCol J) (hx : ∀ k, (q k).q = x k ()) :
    Tendsto (fun i => col fun k => ofAtom (q k) i) indFilter (𝓝 x) :=
  tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun _ => by
    rw [← hx]
    exact (q k).lim

/-- A drift of pulses, admitting shot descriptions across every selection. -/
def Drift (a : Ind → ℕ → J → Pulse) (x : QCol J) : Prop :=
  ∀ j : Ind → ℕ, ∃ q : J → QAtom, (∀ k, (q k).q = x k ()) ∧
    ∀ i, a i (j i) = fun k => ofAtom (q k) i

theorem drift_asked (c : J → Pick G Ind) :
    Drift (fun i j k => asked (c k) i j) (QCol.ofFun fun k => (c k).probe indFilter) := by
  intro j
  choose q h e using (fun k => exists_atom (c k) j)
  exact ⟨q,h,fun i => funext fun k => (e k i).symm⟩

structure Pure (a : Ind → ℕ → J → Pulse) (f : Facet) : Prop where
  ver : f = .ver → ∀ i j, a i j = a i 0
  hor : f = .hor → ∀ i k, Tendsto (fun j => (a i j k).wave.mass) free (𝓝 0)

theorem pure_asked (c : J → Pick G Ind) {f} (h : ∀ k, (c k).mode = f) :
    Pure (fun i j k => asked (c k) i j) f where
  ver e i j := funext fun k => asked_ver ((h k).trans e) i j
  hor e i k := asked_hor ((h k).trans e) i

theorem Pure.mass_route {a : Ind → ℕ → J → Pulse} (h : Pure a .hor) (e : J ↪ A) (i r) :
    Tendsto (fun j => (route e (a i j) r).mass) free (𝓝 0) := by
  by_cases hr : r ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hr
    simp_rw [route_emb]
    exact h.hor rfl i k
  · simp [route_off _ _ hr]

end Pulse

namespace Pins

variable {t : XStage I Ω} (p : Pins t)

theorem cost_col (a : I → Pulse) :
    p.cost (Pulse.col a) = ∑ k : I, (a k).toll (p.b k) := rfl

theorem cost_col_tr (a : I → Pulse) (z : Z G) :
    p.cost (Pulse.col fun k => (a k).tr z) = z.freq * p.cost (Pulse.col a) := by
  simp [cost_col, Pulse.toll_tr, Finset.mul_sum]

end Pins

end OAI.NumberTheory.BSD.C10.Scan

end
end

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage
open scoped NNReal Transport.External Quaternion

namespace OAI.NumberTheory.BSD.C10.Scan

variable {Ω : Sample} {I : Idx}

/-- Gate extending stage s to t, with pins for reading pressure at s. -/
structure Gate (s t : XStage I Ω) where
  step : s.Emb t
  pins : Pins t
  reads : pins.Reads step

variable {s t u : XStage I Ω}

def Gate.pre (k : Gate s t) (f : u.Emb s) : Gate u t :=
  ⟨f.trans k.step, k.pins, k.reads.pre f⟩

def Gate.post (k : Gate s t) (f : t.Emb u) : Gate s u :=
  ⟨k.step.trans f, k.pins.push f, k.reads.push f⟩

namespace Keys

variable {s : XStage .unit Ω} (k : Keys s)

def gate (f : Facet) : Gate s k.h := ⟨k.ext, k.pin f, k.reads f⟩

def across (f : I → Facet) : Gate (s.pow I) (k.h.pow I) :=
  ⟨k.ext.pow I, k.word f, k.reads_word f⟩

def earlyGate (I : Idx) : Gate (s.pow I) (k.v.pow I) :=
  ⟨k.ev.pow I, k.early I, k.reads_early I⟩

def lateGate (I : Idx) : Gate (k.v.pow I) (k.h.pow I) :=
  ⟨k.eh.pow I, k.word fun _ => .hor, k.reads_hor⟩

end Keys

open Filter in
theorem Gate.exists (s : XStage I Ω) :
    ∃ t, Nonempty (Gate s t) := by
  obtain ⟨b, ⟨e⟩, hb⟩ :=
    ((s.eventually_expansion I 1 0).and (eventually_ge_atTop 0)).exists
  refine ⟨e.stage, ⟨⟨e.emb, ⟨e.fresh, fun _ => b, fun _ => hb⟩,
    e.clean, fun x => ?_, e.cross_one⟩⟩⟩
  refine (e.diag x).trans ?_
  ext i j : 2
  simp [QHerm.diagonal_m, Matrix.diagonal_apply, Matrix.one_apply, Algebra.smul_def]

theorem Keys.nonempty (s : XStage .unit Ω) : Nonempty (Keys s) := by
  obtain ⟨v, ⟨g⟩⟩ := Gate.exists s
  obtain ⟨h, ⟨k⟩⟩ := Gate.exists v
  exact ⟨⟨_, _, g.step, k.step, _, _, g.reads, k.reads⟩⟩

/-- Settings for a shadow test at s. -/
structure Test (e : Engine) (s : XStage I Ω) (E : e.External) where
  x : QCol I
  level : ℝ
  l : ℝ
  pos : 0 < l
  lt : l < level
  p : Penalty (Formula e s.cfg E)

variable {e : Engine} {E : e.External}
namespace Test
variable (T : Test e s E) (k : Gate s t)

def lenNN : ℝ≥0 := ⟨T.l, T.pos.le⟩

def shot : Shot.At t.A :=
  k.pins.shot fun i => .const (T.x i ())

def diag : ℝ := T.level / e.a + k.pins.cost T.x

def exit : Exit ((T.shot k).s.pack (T.diag k)) :=
  (T.shot k).s.exit (T.diag k) (.front T.lenNN)

def out : e.External := e.out (T.exit k)

def target : Formula e t.cfg (E ⊗ₓ T.out k) :=
  project t.cfg (T.shot k) (T.diag k) (T.p.push (·.tr k.step.hom)) T.lenNN

def penalty : Penalty (Formula e t.cfg (E ⊗ₓ T.out k)) :=
  T.p.push fun U => (U.tr k.step.hom).cyl _

def shadow (ω : Ω) : ℝ :=
  sh (t.p.W (t.X ω) (t.B * T.x)) (t.p.rank (t.X ω)) T.level T.l (T.penalty k) (T.target k)
    / T.l

theorem diag_pos : 0 < T.diag k :=
  add_pos_of_pos_of_nonneg (div_pos (T.pos.trans T.lt) e.N.a_pos) (k.pins.cost_nonneg _)

theorem width : (e.a : ℝ) * T.diag k - e.a * k.pins.cost T.x = T.level := by
  rw [diag, mul_add, add_sub_cancel_right, mul_div_cancel₀ _ e.N.a_pos.ne']

theorem fits : (T.exit k).Fits e.a := by
  apply Shot.exit_fits _ (T.diag_pos k)
  rw [Portion.len_front]
  exact T.lt.le.trans (by
    rw [← T.width k]
    exact sub_le_self _ (mul_nonneg e.N.a_pos.le (k.pins.cost_nonneg _)))

theorem weight : (T.exit k).weight e.a = T.l := by rw [exit, Shot.exit_weight, Portion.len_front]; rfl

variable [e.Coherent]

theorem out_fin_vol (i) : ((T.out k).fin i).vol = T.l :=
  (Engine.Coherent.out_fin_vol (T.fits k) i).trans (T.weight k)

theorem out_lim_vol : (T.out k).lim.vol = T.l :=
  (Engine.Coherent.out_lim_vol (T.fits k)).trans (T.weight k)

end Test

/-- One realization of a point on a stage. -/
structure Spot (t : XStage I Ω) where
  x : Ω
  model : t.p.Model (t.X x)

namespace Spot
variable (r : Spot t)

abbrev q : PConfig := r.model.q
abbrev view : t.p.View r.q := r.model.view
abbrev hom (f : s.Emb t) : s.cfg.Hom r.q.cfg := f.hom.trans r.view.hom
abbrev sec (e : Engine) : e.External := e.sec r.q.cfg

/-- Evaluate an earlier template here. -/
def stare (f : s.Emb t) (i : Ind) (U : Formula e s.cfg E) :
    ((r.sec e).fin i ⊗ₒ E.fin i).Cut :=
  (U.eval (r.hom f)).fin i

theorem stare_tr (f : s.Emb t) (g : u.Emb s) (i) (U : Formula e u.cfg E) :
    r.stare f i (U.tr g.hom) = r.stare (g.trans f) i U :=
  rfl

theorem stare_cyl (f : s.Emb t) (i) (U : Formula e s.cfg E) (F) :
    r.stare f i (U.cyl F) = (r.stare f i U).incR (F.fin i) :=
  rfl

end Spot

namespace Test
variable (T : Test e s E) (k : Gate s t) (h : t.Emb u) (r : Spot u)

def play : Shot.At r.q.A :=
  (T.shot k).push (r.hom h).anc

theorem stare_target [FormulaLaws] [e.Coherent] (i) :
    r.stare h i (T.target k) =
      e.projectFin r.q.cfg (T.play k h r) (T.diag k) i
        (T.p.push (r.stare (k.post h).step i)) T.lenNN := by
  erw [Spot.stare, target, eval_project, Engine.projectCut_fin, Penalty.push_push, Penalty.push_push]
  rfl

theorem stare_penalty (i) :
    (T.penalty k).push (r.stare h i) =
      (T.p.push (r.stare (k.post h).step i)).push (·.incR ((T.out k).fin i)) := by
  rw [penalty, Penalty.push_push, Penalty.push_push]
  rfl

end Test

open Filter Topology

namespace Spot

variable (r : Spot t) (p : Pins t)

/-- Location in realization to shoot at. -/
def anc : I ↪ r.q.A := p.anc.trans r.view.anc

def route (a : I → Pulse) : r.q.A → WaveSum :=
  Pulse.route (r.anc p) a

/-- Description of query waves along one selection of inner indices. -/
structure Signal (k : Gate s t) (a : Ind → I → Pulse) (x : QCol I) where
  shot : Shot.At t.A
  fresh : k.step.emb.Fresh shot.emb
  link : ((t.X r.x).m * shot.col).submatrix k.step.anc id = s.B * x
  wave (i) : r.route k.pins (a i) =
    fun l => ((shot.push r.view.anc).atom l).wave i
  cost : Tendsto (fun i => k.pins.cost (Pulse.col (a i)))
      indFilter (𝓝 ((t.X r.x).eval shot.col))

theorem signal (k : Gate s t) {a : Ind → ℕ → I → Pulse} {x}
    (ha : Pulse.Drift a x) (j : Ind → ℕ) :
    Nonempty (r.Signal k (fun i => a i (j i)) x) := by
  obtain ⟨q,hq,h⟩ := ha j
  exact ⟨{
    shot := k.pins.shot q
    fresh := k.reads.fresh
    link := k.reads.link q x hq _
    wave i := by
      rw [h]
      exact Pulse.route_atom ((k.pins.shot q).push _) i
    cost := by
      simp_rw [h, k.reads.eval q x hq]
      exact k.pins.continuous_cost.continuousAt.tendsto.comp (Pulse.tendsto_col q x hq)
  }⟩

theorem Signal.cost_floor {r : Spot t} {k : Gate s t} {a x}
    (h : r.Signal k a x) :
    Tendsto (fun i => k.pins.cost (Pulse.col (a i)))
      indFilter (𝓝 (r.q.floor.eval (h.shot.push r.view.anc).col)) := by
  have cov : r.q.floor.submatrix r.view.anc = t.X r.x := r.model.cov
  rw [Shot.At.eval_push, cov]
  exact h.cost

end Spot

/-- Untranslated plain probes. -/
def plain (f : Facet) (x : QCol I) (i : Ind) (j : ℕ) (k : I) : Pulse :=
  Pulse.plain f (x k ()) i j

theorem drift_plain (G : PhaseGroup) (f : Facet) (x : QCol I) :
    Pulse.Drift (plain f x) x := by
  have eq : QCol.ofFun (fun k => x k ()) = x := rfl
  simpa only [Pulse.asked_plain, Pick.plain_probe, eq] using!
    Pulse.drift_asked (fun k : I => Pick.plain (G := G) f (x k ()))

theorem pure_plain (f : Facet) (x : QCol I) :
    Pulse.Pure (plain f x) f where
  ver h i j := by subst f; rfl
  hor h i k := by subst f; exact Pulse.mass_plain_hor ..

theorem col_plain (f : Facet) (x : QCol I) (i j) :
    Pulse.col (plain f x i j) = x := rfl

namespace Test
variable (T : Test e s E) (k : Gate s t) (h : t.Emb u) (r : Spot u)

theorem route_ver (i j) :
    r.route (k.post h).pins (plain .ver T.x i j) =
      fun l => ((T.play k h r).atom l).wave i :=
  Pulse.route_atom (T.play k h r) i

end Test
end OAI.NumberTheory.BSD.C10.Scan
