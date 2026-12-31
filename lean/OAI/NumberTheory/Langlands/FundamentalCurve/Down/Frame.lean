module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Twin
import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Amber
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.AtlasLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-! Making a framed scene: corners, spectator and edge. Framed views. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Spec Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {J₀ : PrimePlaces R} {n : PrimeMotion J₀ H} {v : Place R}
    {r : Track l} {p : House l n.D v}

variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet n.D M X}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
section
variable {N : Type} [Fintype N]

/-- Chosen corner, of positive length. -/
structure Corner (a : Atlas M Λ X) (i : Atlas.Index N) (e : Set (Ward M Λ N)) where
  B : Clear U R
  j : Mor B (i.w.eval X)
  ok : On j (a.atIndex i) e
  pos : 0 < len _ B

variable {i : Atlas.Index N} {e : Set (Ward M Λ N)}

theorem Atlas.Woven.corner_exists [Nonempty N] (w : a.Woven)
    (i : Atlas.Index N) (he : MeasurableSet e) (pos : 0 < a.law N e) :
    Nonempty (Corner a i e) := by
  let K := (a.atIndex i).cell e
  refine ⟨K.obj, K.incl, ⟨K.incl_monic,he,K.range_incl⟩, ?_⟩
  rw [← w.mu i, Meter.measure_apply _ he, Sb.rk_bot, sub_zero, ENNReal.ofReal_pos] at pos
  exact pos

/-- Inclusion in Raw. -/
abbrev Corner.ι (O : Corner a i e) := (amber U R).map O.j

variable {N' : Type} [Fintype N'] {i' : Atlas.Index N'} {e' : Set (Ward M Λ N')}

abbrev Corner.pair (O : Corner a i e) (O' : Corner a i' e') (h : a.Woven) :
    Corner a (i.pair i') (Ward.pull .inl ⁻¹' e ∩ Ward.pull .inr ⁻¹' e') where
  B := O.B ⊗ₒ O'.B
  j := O.j ⊗ₐ O'.j
  ok := h.corner O.ok O'.ok
  pos := by rw [len_tObj]; exact mul_pos O.pos O'.pos

end


variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {q : TimeMode H} {π : q.Mat →ₗ[ℝ] M.Mat} {d : ℕ} [NeZero d]
    {i : Atlas.Index (Fin d)} {f : Gram.Frames d (a.data π)}
    {O : Corner a i f.good} {b : r.Visit O.B}

/-- Setup upon choosing the frame, good corner and idle spectator. -/
structure Backstage (p : House l n.D v) (s : Scalar T) (c : Compass (amber U R X))
    (k : Cabinet n.D M X) (O : Corner a i f.good) (b : r.Visit O.B) : Prop
    extends Panorama r p s c k (π ∘ q.S) a where
  one : π 1 = 1
  unit (t) : π (q.ρ t) ∈ unitary M.Mat
  frames : Gram.ValidFrames q.ρ f
  spectator : r.Fit p (.idle n.D O.B) b

namespace Backstage

variable (h : Backstage (f := f) p s c k O b)
include h

theorem exposed :
    r.Exposed p (Panel.dark (M := M) |>.set i).root O.j b.lens.i :=
  (h.factory O.ok O.pos ((Panel.lit_dark k _).offer i)).idle
    (Panel.idle_dark _) h.spectator

theorem meas_R : Measurable f.R :=
  Spec.Rotation.measurable_iff.mpr h.frames.meas_R

theorem meas_yref : Measurable (yref f) := by
  have : Continuous (fun y : Gram.BasisLabel d q.Mat => fun j => y j 1) := by fun_prop
  exact this.measurable.comp h.frames.meas_Y

theorem edge : ∃ m, Seen (a.cube π i).raw r.trace O.ι b.lens.i f m ∧
    FrameBridge.ClearCutLift h.spectator.idle m := by
  have hx := Panel.lit_dark (N := Fin d) k (π ∘ q.S)
  let O' := O.pair O h.woven
  have f' := h.factory O'.ok O'.pos ((hx.pair hx).offer _)
  obtain ⟨m,hm,hclear⟩ := f'.label h.meas_R (Track.Exposed.tensor h.venue h.exposed h.exposed)
  refine ⟨m, ⟨O.ok.amber_map, ?_, hclear,
    (h.factory O.ok O.pos (hx.offer _)).neutral h.exposed⟩, ?_⟩
  · unfold Corner.ι
    rw [← amber_map_tensor]
    exact hm.shows
  intro E _
  obtain ⟨z,hz⟩ := h.venue.lawn h.spectator _ _ (hm E)
  exact ⟨_,fun i => R.clear_sub_nGen (z i),hz⟩

end Backstage

namespace Backstage

variable (h : Backstage (f := f) p s c k O b)
variable {e : Set (Ward M Λ (Fin d))} {P : Corner a i e}
    {Y : Type} [MeasurableSpace Y] {y : Ward M Λ (Two d) → Y} {hy : Measurable y}
    {J : Type} [Fintype J] {μ : J ↪ Fin d}
    {x : Tap n.D X M} {t : q.Mat}
    {A : Spec.FramedList b.obj J Y} {g : r.Spot (A.A 0) P.B}

/-- A panel on a two-block with a spectator in second position. -/
abbrev splitPanel (d : ℕ) (x : Tap n.D X M) : Panel n.D X M (Two d) :=
  (Panel.const x).pair .dark

/-- A leaf sourced in a view, with the label identified over the clear corner. -/
structure Print (P : Corner a i e) (hy : Measurable y)
    (x : Tap n.D X M) (t : q.Mat) (μ : J ↪ Fin d)
    (A : Spec.FramedList b.obj J Y) (g : r.Spot (A.A 0) P.B) : Prop where
  lit : x.Lit k (π ∘ q.S)
  force : x.knob.force = π t
  view : View r p s c i ((Panel.const x).set i) P.j μ A.A g
  paints : A.full.Paints A.m
  proj : r.Projects (extract (P.pair O h.woven).ok hy) (r.trace.pair g b.lens.i) A.m

omit [Division] [TorsionData] [Code.Phases] [NeZero d] in
private theorem lit_pair (hx : x.Lit k (π ∘ q.S)) :
    (splitPanel d x).Lit k (π ∘ q.S) := Panel.Lit.pair (fun _ => hx) (Panel.lit_dark _ _)

theorem stamp (P : Corner a i e) (hy : Measurable y)
    (hx : x.Lit k (π ∘ q.S)) (force : x.knob.force = π t)
    {A : Diagram J T.B} {g : r.Spot (A 0) P.B}
    (v : View r p s c i ((Panel.const x).set i) P.j μ A g) :
    ∃ m, h.Print P hy x t μ ⟨A,m⟩ g := by
  let O' := P.pair O h.woven
  obtain ⟨m,pj,paint,-⟩ := (h.factory O'.ok O'.pos ((lit_pair hx).offer _)).price
    (h.right v O.pos h.exposed) hy
  exact ⟨m,hx,force,v,paint,pj⟩

namespace Print

variable {h} (hp : h.Print P hy x t μ A g)
include hp

theorem leaf : Leaf (a.cube π i).raw s r.trace O.ι b.lens.i e P.ι y A g where
  horiz := hp.view.horiz
  paints := hp.paints
  neutral := by
    have hx : (Panel.const (N := Fin d) x).Lit k (π ∘ q.S) := fun _ => hp.lit
    exact (h.factory P.ok P.pos (hx.offer _)).neutral hp.view.exposed
  corner := P.ok.amber_map
  shows := by
    rw [Corner.ι,Corner.ι,← amber_map_tensor]
    exact hp.proj.shows

theorem full :
    View r p s c (i.pair i) ((splitPanel d x).set _) (P.pair O h.woven).j
      (μ.trans .inl) A.full (r.trace.pair g b.lens.i) :=
  h.right hp.view O.pos h.exposed

theorem lit_full : (splitPanel d x).Lit k (π ∘ q.S) := lit_pair hp.lit

end Print

/-- Reference framed list on the given side. -/
abbrev PrintRef (side : Bool) (A : Ref b.obj d) (g : r.Spot (A.A 0) O.B) :=
  h.Print O h.meas_yref (.day k side) 1 (.refl _) A g

theorem ref (side : Bool) : ∃ A g, h.PrintRef side A g := by
  have hx := Tap.lit_day k (π ∘ q.S) side
  have hl : (Panel.const (N := Fin d) (.day k side)).Lit _ _ := fun _ => hx
  obtain ⟨A,g,hv⟩ := h.view O.ok O.pos (hl.offer _) (.refl _)
  obtain ⟨m,hm⟩ := h.stamp O h.meas_yref hx (Knob.force_one.trans h.one.symm) hv
  exact ⟨_,_,hm⟩

open Gram

section
omit [Serre.Available] [Division] [TorsionData] [Code.Phases]
private theorem pad_sum {U V W Z : Type} (f : U ↪ V) (g : W ↪ Z) (x : U ⊕ W → ℤ) :
    pad (f.sumMap g) x = Sum.elim (pad f (x ∘ Sum.inl)) (pad g (x ∘ Sum.inr)) := by
  apply funext
  apply pad_induct (f.sumMap g)
  · intro i
    rw [pad_apply]
    cases i with
    | inl i => exact (pad_apply f (x ∘ Sum.inl) i).symm
    | inr i => exact (pad_apply g (x ∘ Sum.inr) i).symm
  intro j hj
  rw [pad_zero _ _ _ hj]
  symm
  cases j with
  | inl j =>
    apply pad_zero
    rintro ⟨i,rfl⟩
    exact hj ⟨.inl i,rfl⟩
  | inr j =>
    apply pad_zero
    rintro ⟨i,rfl⟩
    exact hj ⟨.inr i,rfl⟩

private theorem pad_pair {U V : Type} (f : U ↪ V) (x : U → ℤ) :
    pad (f.trans .inl) x = here (pad f x) := by
  rw [← pad_pad]
  apply funext
  rintro (i|i)
  · exact pad_apply .inl (pad f x) i
  rw [pad_zero _ _ _ (by rintro ⟨_,h⟩; cases h)]
  rfl
end

include h in
theorem meas_window (hy : Measurable y) : Measurable (window f y) :=
  ((hy.comp (Ward.meas_pull _)).prodMk (h.meas_yref.comp (Ward.meas_pull _))).prodMk
    (h.meas_R.comp (Ward.meas_pull _))

variable {h} {F : Ref b.obj d} {g₀ : r.Spot (F.A 0) O.B}

namespace Print
variable (hp : h.Print P hy x t μ A g)
include hp

private theorem phases (j) :
    ((splitPanel d x).knobs j).force = π (here (fun _ => t) j) := by
  cases j with
  | inl _ => exact hp.force
  | inr _ => exact Knob.force_zero.trans (map_zero π).symm

/-- Quad price by taking a product view and reading the window label there. -/
theorem paired (F₀ : h.PrintRef false F g₀) :
    Paired (a.cube π i).raw s r.trace O.ι b.lens.i f F g₀ e P.ι y A g t (pad μ) := by
  refine ⟨hp.leaf, ?_⟩
  let C := P.pair O h.woven
  let C' := O.pair O h.woven
  obtain ⟨Z,splay,hZ⟩ := h.product C.ok C.pos hp.lit_full hp.full
    C'.ok C'.pos F₀.lit_full F₀.full
  let K := C.pair C' h.woven
  obtain ⟨m,pm,-,price⟩ := (h.factory K.ok K.pos ((hp.lit_full.pair F₀.lit_full).offer _)).price
    hZ (h.meas_window hy)
  refine ⟨Z,splay,m,hZ.horiz,?_,?_⟩
  · simp only [Corner.ι, ← amber_map_tensor]
    exact pm.shows
  intro z E hE
  refine (price _ (Panel.hit ..) z E hE).trans ?_
  rw [pad_sum,pad_pair,pad_pair,pad_id]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun w => ?_)
  symm
  apply Ward.atFee_eq
  rintro (j|j)
  · exact hp.phases j
  exact F₀.phases j

end Print

variable {F' : Ref b.obj d} {g₀' : r.Spot (F'.A 0) O.B}

theorem partner (hf : h.PrintRef false F g₀) {side} (hf' : h.PrintRef side F' g₀') :
    Partner (a.cube π i).raw s r.trace O.ι b.lens.i f F g₀ F' g₀' := by
  have m := hf'.paired hf
  rw [show pad _ = id from funext fun _ => pad_id _] at m
  exact m

theorem vis (hf : h.PrintRef false F g₀) (hf' : h.PrintRef true F' g₀') :
    Vis r.trace b.lens.i f F g₀ F' g₀'
      {x | Plain (X := O.B ⊗ₒ O.B) n.D x} {x | ClearCut (X := O.B ⊗ₒ O.B) x} := by
  let K := O.pair O h.woven
  have gl := (h.factory K.ok K.pos (hf.lit_full.offer _)).glint hf.full hf'.full
    (hf'.lit_full.offer _) (Panel.duo _ _ _ (by
      rintro (_|_)
      · exact Tap.twin_day k false
      · exact Tap.twin_dark k) _)
  intro z hz q hq
  obtain ⟨m,m',dense⟩ := gl _ (Panel.hit ..) z hz q hq
  refine ⟨m,m',dense.mono (fun u hu he => ⟨(hu he).1, ?_⟩)⟩
  rintro rfl warm
  have price := (hu he).2 warm
  rw [pad_pair,pad_id, Rat.cast_neg,Rat.cast_ofNat] at price
  have eq : fee2 (a.data π) z =
      Ward.read (splitPanel d (.day k false)).knobs (here z) :=
    funext fun _ => Ward.atFee_eq π hf.phases _ _
  rw [Bound,eq]
  exact price

def slot (j : Fin d) : Unit ↪ Fin d := ⟨fun _ => j, fun _ _ _ => rfl⟩

theorem shot (hf : h.PrintRef false F g₀)
    {j} {t' : TimeGroup H} {A g}
    (hp : h.Print P h.frames.meas_Y x (q.S t') (slot j) A g) :
    Shot (a.cube π i).raw s r.trace O.ι b.lens.i f F g₀ e j t' A := by
  refine ⟨_,P.ι,g,?_⟩
  have pad : mark j = pad (slot j) := by
    funext z
    apply funext
    apply pad_induct (slot j)
    · rintro ⟨⟩
      rw [pad_apply]
      exact Pi.single_eq_same ..
    · intro n hn
      rw [pad_zero _ _ _ hn]
      exact Pi.single_eq_of_ne (fun he => hn ⟨(),he.symm⟩) _
  rw [pad]
  exact hp.paired hf

end Backstage
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
