module
public import OAI.NumberTheory.HeckeWeil.G.ArrayBar
public import OAI.NumberTheory.HeckeWeil.G.Padding
public import OAI.NumberTheory.HeckeWeil.AR.Idempotent

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Screen

open AR Web
open Dup (Pad)

variable {F : Frame} {A B : F} {W : Web F} [Lat W]

/-- Meet (false) or join (true) of cylinders. -/
def event (b : Bool) (x : W A) (y : W B) :=
  if b then x ⊗ᵍ W.o B ⊔ W.o A ⊗ᵍ y else x ⊗ᵍ W.o B ⊓ W.o A ⊗ᵍ y

/-- Predictor coefficient determined by the opposite mean. -/
def rateAt (b : Bool) (r : ℝ) := if b then 1 - r else r

/-- Predictor constant term. -/
def offset (b : Bool) (r s : ℝ) := if b then r * s else -(r * s)

/-- Predictor. -/
def fit [Conic W] (b : Bool) (x : W A) (y : W B) :=
  shift (dil (rateAt b (len y)) x ⊗ᵍ dil (rateAt b (len x)) y)
    (offset b (len x) (len y))

lemma event_flow {C D : F} (p : Pad A C) (q : Pad B D) (b : Bool) (x : W A) (y : W B) :
    event b (p.flow x) (q.flow y) = (p.par q).flow (event b x y) := by
  cases b <;> simp [event, o, Pad.flow_sup, Pad.flow_inf, Pad.flow_par]

variable [Conic W] [AllTight W] {x x' : W A} {y y' : W B}

lemma rate_nonneg (hx : IsInd x) (b : Bool) :
    0 ≤ rateAt b (len x) := by
  cases b
  · simpa [rateAt] using len_mono hx.1
  · apply sub_nonneg.mpr
    simpa [Lat.rate_one] using len_mono hx.2.1

lemma len_nonneg (hx : IsInd x) : 0 ≤ len x := rate_nonneg hx false

lemma _root_.OAI.NumberTheory.HeckeWeil.G.Dup.Pad.flow_ind (p : Pad A B) (hx : IsInd x) :
    IsInd (p.flow x) :=
  ⟨by simpa using p.mono hx.1, by simpa [p.flow_anchor] using p.mono hx.2.1,
   by rw [p.size_flow, p.len_flow]; exact hx.2.2⟩

lemma ind_l (hx : IsInd x) : IsInd (x ⊗ᵍ W.o B) := by
  rw [show x ⊗ᵍ W.o B = _ from (Pad.flow_left ..).symm]
  exact Pad.flow_ind _ hx

lemma ind_r (hy : IsInd y) : IsInd (W.o A ⊗ᵍ y) := by
  rw [show W.o A ⊗ᵍ y = _ from (Pad.flow_right ..).symm]
  exact Pad.flow_ind _ hy

lemma ind_rect (hx : IsInd x) (hy : IsInd y) : IsInd (event false x y) :=
  (ind_l hx).inf (ind_r hy)

section Rank

variable [TrivialCenter W]

lemma len_rect (hx : IsInd x) (hy : IsInd y) :
    len (event false x y) = len x * len y := by
  rw [show event false x y = x ⊗ᵍ W.o B ⊓ W.o A ⊗ᵍ y from rfl,
    ← (ind_l hx).pair_len (ind_r hy), pair_ten]
  simp [o]

lemma rect_pair (hx : IsInd x) (hy : IsInd y) (hu : IsInd x') (hv : IsInd y') :
    pair (event false x y) (event false x' y') = pair x x' * pair y y' := by
  rw [(ind_rect hx hy).pair_len (ind_rect hu hv), hx.pair_len hu, hy.pair_len hv,
    ← len_rect (hx.inf hu) (hy.inf hv)]
  congr 1
  simp only [event, Bool.false_eq_true, ↓reduceIte, Lat.inf_ten, ten_inf]
  ac_rfl

lemma l_pair (hx : IsInd x) (hu : IsInd x') (hv : IsInd y') :
    pair (x ⊗ᵍ W.o B) (event false x' y') = pair x x' * len y' := by
  rw [(ind_l hx).pair_len (ind_rect hu hv), hx.pair_len hu,
    ← len_rect (hx.inf hu) hv]
  simp [event, Lat.inf_ten, inf_assoc]

lemma r_pair (hy : IsInd y) (hu : IsInd x') (hv : IsInd y') :
    pair (W.o A ⊗ᵍ y) (event false x' y') = len x' * pair y y' := by
  rw [(ind_r hy).pair_len (ind_rect hu hv), hy.pair_len hv,
    ← len_rect hu (hy.inf hv)]
  simp [event, ten_inf, inf_left_comm]

end Rank

/-- Cylinders in a common flat. -/
structure Cell (S : Set (W (A ▣ B))) (x : W A) (y : W B) : Prop where
  flat : MaxFlat S
  hx : IsInd x
  hy : IsInd y
  l : x ⊗ᵍ W.o B ∈ S
  r : W.o A ⊗ᵍ y ∈ S

omit [AllTight W] in
lemma fit_eq (b : Bool) (x : W A) (y : W B) :
    fit b x y =
    shift (cadd (dil (rateAt b (len y)) (x ⊗ᵍ W.o B))
      (dil (rateAt b (len x)) (W.o A ⊗ᵍ y))) (offset b (len x) (len y)) := by
  simp [fit, o, ← ten_dil, ← ten_cadd]

variable {S : Set (W (A ▣ B))}
  (c : Cell S x y) (c' : Cell S x' y')
include c

lemma Cell.mem_event (b : Bool) : event b x y ∈ S := by
  cases b
  · exact c.flat.inf_mem c.l c.r
  · exact c.flat.sup_mem c.l c.r

lemma Cell.mem_fit (b : Bool) : fit b x y ∈ S := by
  rw [fit_eq]
  exact c.flat.shift_mem (c.flat.flat.cadd_mem (c.flat.flat.dil_mem c.l _)
    (c.flat.flat.dil_mem c.r _)) _

lemma Cell.pair_fit {z} (hz : z ∈ S) (b : Bool) :
    pair (fit b x y) z = rateAt b (len y) * pair (x ⊗ᵍ W.o B) z +
      rateAt b (len x) * pair (W.o A ⊗ᵍ y) z + offset b (len x) (len y) * len z := by
  rw [fit_eq, pair_shift_left,
    c.flat.flat.linear (c.flat.flat.dil_mem c.l _) (c.flat.flat.dil_mem c.r _) hz,
    pair_dil_left (rate_nonneg c.hy _), pair_dil_left (rate_nonneg c.hx _)]

lemma Cell.flip {z} (hz : z ∈ S) :
    pair (event true x y) z - pair (fit true x y) z =
      -(pair (event false x y) z - pair (fit false x y) z) := by
  rw [c.pair_fit hz, c.pair_fit hz]
  simp only [rateAt, offset, event, Bool.false_eq_true, ↓reduceIte]
  linarith only [c.flat.flat.pair_sort c.l c.r hz]

lemma Cell.flip' {z} (hz : z ∈ S) :
    pair z (event true x y) - pair z (fit true x y) =
      -(pair z (event false x y) - pair z (fit false x y)) := by
  simpa only [pair_comm _ z] using c.flip hz

variable [TrivialCenter W]
include c'

lemma Cell.rect_fit :
    pair (fit false x y) (event false x' y') =
      len y * len y' * pair x x' + len x * len x' * pair y y'
        - len x * len y * len x' * len y' := by
  rw [c.pair_fit (c'.mem_event _), l_pair c.hx c'.hx c'.hy, r_pair c.hy c'.hx c'.hy,
    len_rect c'.hx c'.hy]
  simp only [rateAt, offset, Bool.false_eq_true, ↓reduceIte]
  ring

lemma Cell.fit_fit :
    pair (fit false x y) (fit false x' y') =
      len y * len y' * pair x x' + len x * len x' * pair y y'
        - len x * len y * len x' * len y' := by
  unfold fit
  rw [pair_shift_left, pair_shift_right, len_shift, Lat.rate_one, len_ten, len_ten, pair_ten,
    pair_dil_left (rate_nonneg c.hy _), pair_dil_right (rate_nonneg c'.hy _),
    pair_dil_left (rate_nonneg c.hx _), pair_dil_right (rate_nonneg c'.hx _),
    len_dil (rate_nonneg c.hy _), len_dil (rate_nonneg c.hx _),
    len_dil (rate_nonneg c'.hy _), len_dil (rate_nonneg c'.hx _)]
  simp only [rateAt, offset, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Interaction covariance factors. In particular, if either
coordinate decorrelates, the interaction decorrelates. -/
lemma Cell.orth (b : Bool) :
    pair (event b x y) (event b x' y') + pair (fit b x y) (fit b x' y') -
    pair (event b x y) (fit b x' y') - pair (fit b x y) (event b x' y') =
      (pair x x' - len x * len x') * (pair y y' - len y * len y') := by
  suffices hb : pair (event false x y) (event false x' y') +
      pair (fit false x y) (fit false x' y') -
      pair (event false x y) (fit false x' y') -
      pair (fit false x y) (event false x' y') =
        (pair x x' - len x * len x') * (pair y y' - len y * len y') by
    cases b
    · exact hb
    · linear_combination hb + c.flip (c'.mem_event true) - c.flip (c'.mem_fit true)
        - c'.flip' (c.mem_event false) + c'.flip' (c.mem_fit false)
  rw [rect_pair c.hx c.hy c'.hx c'.hy, c.fit_fit c', c.rect_fit c',
    pair_comm (event ..), c'.rect_fit c, pair_comm x' x, pair_comm y' y]
  ring

end OAI.NumberTheory.HeckeWeil.G.Screen
