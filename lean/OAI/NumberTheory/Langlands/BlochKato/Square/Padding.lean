module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Reader
public import OAI.NumberTheory.Langlands.BlochKato.Square.Probe
import OAI.NumberTheory.Langlands.BlochKato.Square.BouquetLimit
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Padding readers to the axes

Sw-slopes S1–3 simplification. Raw seam readers available only for positive
increments in both coordinates can be padded to all nonnegative increments.
We approach zero from positive increments, measuring all outputs in a fixed
larger chart via shifts. The images decrease by exterior movement; their limit
is in range of the full shift, hence pulls back exactly. Taking decreasing
limits preserves finite (binary) comparisons. Regularization then makes the
readers continuous for arbitrary joins without losing the comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

open Filter Topology

def Wide (w : Width) : Prop := ∀ i, 0 < w i

structure GaugePath (C : Canopy) where
  full : C.P
  small : ℕ → C.P
  back : ℕ → C.P
  sum (n) : back n + small n = full
  grows {n m} (h : n ≤ m) : ∃ p, back m = back n + p ∧ small n = small m + p
  wide (n) : Wide (C.wt (small n))
  limit : Tendsto (fun n => C.wt (back n)) atTop (𝓝 (C.wt full))

/-- Raw seam readers. `raw` may be set to zero off positive increments. -/
structure FirstRead (C : Canopy) where
  raw (e) : Probe C.b e
  comm (e p x) : raw e (C.shift p x) = C.shift p (raw e x)
  move (e p x) : C.shift p (raw e x) ≤ raw (e+C.wt p) x
  path : GaugePath C
  gauge (n x) : C.shift (path.small n) x ≤ raw (C.wt (path.small n)) x

variable {C : Canopy}

/-- Range continuity along a gauge path. -/
theorem GaugePath.bound (G : GaugePath C) {x} (h : ∀ n, x ≤ C.shift (G.back n) ⊤) :
    x ≤ C.shift G.full ⊤ := by
  intro w
  rw [← sup_eq_right]
  symm
  apply eq_of_le_of_rk_ge le_sup_right
  rw [C.rk_shift', Pi.top_apply, C.b.whole]
  have cv : Continuous vol := by unfold vol; fun_prop
  apply ge_of_tendsto ((cv.tendsto _).comp (tendsto_const_nhds.sub G.limit))
  filter_upwards with n
  change _ ≤ vol (w-C.wt (G.back n))
  have h' : C.shift G.full ⊤ ≤ C.shift (G.back n) ⊤ := by
    rw [← G.sum n, C.add]
    exact C.mono _ le_top
  refine le_trans (rk_mono (sup_le (h n w) (h' w))) ?_
  rw [C.rk_shift', Pi.top_apply, C.b.whole]

namespace FirstRead

variable (F : FirstRead C)

def lag (n) := C.wt (F.path.small n)

def padded (e x n) :=
  C.shift (F.path.back n) (F.raw (e + F.lag n) x)

theorem decreasing (e x) : Antitone (F.padded e x) := by
  intro n m h
  obtain ⟨p,hb,hs⟩ := F.path.grows h
  unfold padded lag
  rw [hb,hs,map_add,C.add,← add_assoc]
  exact C.mono _ (F.move _ _ _)

def pad (e x) :=
  C.pull F.path.full (⨅ n, F.padded e x n)

theorem shift_pad (e x) :
    C.shift F.path.full (F.pad e x) = ⨅ n, F.padded e x n := by
  rw [pad, C.shift_pull, inf_eq_left]
  exact F.path.bound fun n => (iInf_le _ n).trans (C.mono _ le_top)

theorem pad_sup (e x y) : F.pad e (x ⊔ y) = F.pad e x ⊔ F.pad e y := by
  apply C.injective F.path.full
  rw [C.shift_sup, shift_pad, shift_pad, shift_pad,
    sup_decreasing (F.decreasing e x) (F.decreasing e y)]
  simp only [padded, Probe.sup, C.shift_sup]

theorem pad_bot (e) : F.pad e ⊥ = ⊥ := by
  apply C.injective F.path.full
  simp [shift_pad, padded]

theorem pad_homogeneous (e) : Homogeneous (F.pad e) e := by
  intro v x hx
  rw [← C.here_shift F.path.full, shift_pad]
  refine Here.mono ?_ (iInf_le _ 0)
  have h : Here (v + (e+F.lag 0) + C.wt (F.path.back 0)) (F.padded e x 0) :=
    C.homogeneous _ ((F.raw _).homogeneous hx)
  rw [← F.path.sum 0, add_comm (F.path.back 0), map_add,
    ← add_assoc, add_assoc v e]
  exact h

/-- Padded probe before regularization. -/
def probe (e) : Probe C.b e :=
  ⟨_, F.pad_bot e, F.pad_sup e, F.pad_homogeneous e⟩

theorem pad_comm (e p x) : F.pad e (C.shift p x) = C.shift p (F.pad e x) := by
  apply C.injective F.path.full
  rw [shift_pad, C.comm _ p, shift_pad, C.shift_iInf]
  simp only [padded, F.comm]
  exact iInf_congr fun _ => C.comm ..

theorem raw_le_pad (e x) : F.raw e x ≤ F.pad e x := by
  rw [← C.shift_le_shift F.path.full, shift_pad]
  refine le_iInf fun n => ?_
  rw [← F.path.sum n, C.add]
  exact C.mono _ (F.move _ _ _)

theorem shift_le_pad (p x) : C.shift p x ≤ F.pad (C.wt p) x := by
  rw [← C.shift_le_shift F.path.full, shift_pad]
  refine le_iInf fun n => ?_
  rw [← F.path.sum n, C.add, C.comm (F.path.small n), padded, add_comm (C.wt p)]
  exact C.mono _ ((C.mono p (F.gauge n x)).trans (F.move _ _ _))

def reader : Reader C where
  read e := (F.probe e).reg
  homogeneous e := (F.probe e).reg_homogeneous
  comm e p x := by
    refine (F.probe e).reg_comm (C.gc p) ?_ _ (C.gap_shift p) (F.pad_comm e p) x
    intro z y h
    obtain ⟨t,rfl⟩ := C.range p (h.trans (C.mono _ le_top))
    exact ⟨_, (C.shift_le_shift ..).mp h, rfl⟩
  dominates p x := (F.probe _).le_reg _ (C.gc p) (F.shift_le_pad p) x

theorem test (e x) :
    Discard x (fun z => F.raw e z ≤ F.reader.read e x) :=
  ((F.probe e).discard_reg x).mono fun z _ h => (F.raw_le_pad e z).trans h

theorem pad_cover (p q r : C.P) (a b c : Width)
    (h : ∀ {δ}, Wide δ → ∀ x,
      C.shift p (F.raw (a+δ) x) ≤
        C.shift q (F.raw (b+δ) x) ⊔ C.shift r (F.raw (c+δ) x)) (x) :
    C.shift p (F.pad a x) ≤
      C.shift q (F.pad b x) ⊔ C.shift r (F.pad c x) := by
  have anti s e : Antitone fun n => C.shift s (F.padded e x n) :=
    fun _ _ k => C.mono _ (F.decreasing e x k)
  rw [← C.shift_le_shift F.path.full, C.shift_sup,
    C.comm F.path.full p, C.comm F.path.full q, C.comm F.path.full r]
  simp only [shift_pad, C.shift_iInf]
  rw [sup_decreasing (anti q b) (anti r c)]
  refine iInf_mono fun n => ?_
  unfold padded
  rw [C.comm p _, C.comm q _, C.comm r _, ← C.shift_sup]
  exact C.mono _ (h (F.path.wide n) x)

theorem read_le_pad (a x) : F.reader.read a x ≤ F.pad a x :=
  (F.probe a).reg_le x

theorem discard (a x) : Discard x (fun z => F.pad a z ≤ F.reader.read a x) :=
  (F.probe a).discard_reg x

theorem pad_mono (a) : Monotone (F.pad a) := (F.probe a).mono

/-- Binary comparisons transfer to final readers. -/
theorem cover (p q r : C.P) (a b c : Width)
    (h : ∀ {δ}, Wide δ → ∀ x,
      C.shift p (F.raw (a+δ) x) ≤
        C.shift q (F.raw (b+δ) x) ⊔ C.shift r (F.raw (c+δ) x)) (x) :
    C.shift p (F.reader.read a x) ≤
      C.shift q (F.reader.read b x) ⊔ C.shift r (F.reader.read c x) := by
  rw [C.gc]
  apply ((F.probe a).reg_test ..).mpr
  refine (F.discard b x).trans fun z hz hb => ?_
  refine (F.discard c z).mono fun t ht hc => ?_
  have hb' := (F.pad_mono _ ht).trans hb
  have hc' := hc.trans (OrderHomClass.mono (F.reader.read c) hz)
  exact (C.gc p _ _).mp
    ((F.pad_cover p q r a b c h t).trans
      (sup_le_sup (C.mono q hb') (C.mono r hc')))

/-- Criterion for, in particular, external constants to be natural. -/
theorem natural (x) (h : ∀ {e}, Wide e → F.raw e x ≤ x)
    (k : ∀ p, C.shift p x = x ⊓ C.shift p ⊤) :
    F.reader.Natural x := by
  intro e he
  refine (F.read_le_pad e x).trans ?_
  rw [← C.shift_le_shift F.path.full, k]
  refine le_inf ?_ (C.mono _ le_top)
  rw [shift_pad]
  refine (iInf_le _ 0).trans ?_
  have hw : Wide (e + F.lag 0) :=
    fun i => add_pos_of_nonneg_of_pos (he i) (F.path.wide _ i)
  refine (C.mono _ (h hw)).trans ?_
  rw [k]
  exact inf_le_left

/-- Symmetries transfer to final readers. -/
theorem read_iso (ι : C.Crown ≃o C.Crown)
    (hgap : ∀ x y w, gap (ι x w) (ι y w) = gap (x w) (y w))
    (hs : ∀ p x, C.shift p (ι x) = ι (C.shift p x))
    (hr : ∀ e x, F.raw e (ι x) = ι (F.raw e x))
    (e x) : F.reader.read e (ι x) = ι (F.reader.read e x) := by
  refine (F.probe e).reg_comm ι.to_galoisConnection ?_ 0 ?_ ?_ x
  · intro z y h
    exact ⟨ι.symm y, ι.symm_apply_le.mpr h, ι.apply_symm_apply y⟩
  · intro z t w
    rw [add_zero, hgap]
  · intro z
    change F.pad e _ = ι (F.pad e z)
    apply C.injective F.path.full
    rw [shift_pad, hs, shift_pad, ι.map_iInf]
    simp only [padded, hr, hs]

end FirstRead

end OAI.NumberTheory.Langlands.BlochKato.Square
