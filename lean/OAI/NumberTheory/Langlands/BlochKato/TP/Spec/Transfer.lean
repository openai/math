module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Photo.PhotoOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Kind

/-!
# Transfer of packet models through reduced products
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open Filter

variable {C T I X : Type} [AddCommGroup C] [Lattice C]
    {l : Filter I} {R : I → Type} [∀ i, CommRing (R i)] [CommRing X]

structure Transfer (P : Photo l R X) (N : (i : I) → Model C T (R i))
    (M : Model C T X) : Prop where
  actor : ∀ t, P.Rep (M.actor t) (fun i => (N i).actor t)
  cut : ∀ b {x a}, P.Rep x a → P.Rep (M.B.cut b x) (fun i => (N i).B.cut b (a i))
  box : ∀ p {x a}, P.Rep x a → (x ∈ M.B.box p ↔ ∀ᶠ i in l, a i ∈ (N i).B.box p)

variable {P : Photo l R X} {N : (i : I) → Model C T (R i)} {M : Model C T X}

theorem Transfer.exists_model (ha : ∀ t, ∃ x, P.Rep x (fun i => (N i).actor t))
    (hc : ∀ b, P.Closed (fun i => (N i).B.cut b)) : ∃ M, Transfer P N M := by
  choose actor ha using ha
  have r := P.represents_rep
  let B : Spectrum X :=
    { cut := fun b => (hc b).op
      cut_nonpos := fun h x => (((r x).op (hc _)).eq P.zero).mpr
        (Eventually.of_forall fun i => (N i).B.cut_nonpos h _)
      cut_cut := fun a b x =>
        ((((r x).op (hc b)).op (hc a)).eq ((r x).op (hc _))).mpr
          (Eventually.of_forall fun i => (N i).B.cut_cut a b _)
      cut_one := fun h => ((P.one.op (hc _)).eq P.one).mpr
        (Eventually.of_forall fun i => (N i).B.cut_one h)
      mul_below_pos := by
        intro a b x y h k hx hy
        rw [((r x).op (hc a)).eq (r x)] at hx
        rw [((r y).op (hc b)).eq (r y)] at hy
        have t := (r x).mul (r y)
        rw [(t.op (hc _)).eq t]
        filter_upwards [hx,hy] with i using (N i).B.mul_below_pos h k
      mul_above_nonneg := by
        intro a b x y h k hx hy
        rw [((r x).op (hc a)).eq P.zero] at hx
        rw [((r y).op (hc b)).eq P.zero] at hy
        rw [(((r x).mul (r y)).op (hc _)).eq P.zero]
        filter_upwards [hx,hy] with i using (N i).B.mul_above_nonneg h k }
  let box p := P.sub (fun i => (N i).B.box p)
  have mem (p) {x a} (hx : P.Rep x a) :
      x ∈ box p ↔ ∀ᶠ i in l, a i ∈ (N i).B.box p := hx.sub_mem _
  let budget : Budget X C :=
    { toSpectrum := B
      box := box
      box_inf := by
        intro p q
        ext x
        change _ ↔ x ∈ box p ∧ x ∈ box q
        rw [mem _ (r x),mem _ (r x),mem _ (r x),← eventually_and]
        simp_rw [Budget.box_inf]
        rfl
      one_mem := (mem _ P.one).mpr (Eventually.of_forall fun i => (N i).B.one_mem)
      cut_mem := by
        intro p x b hx
        apply (mem _ ((r x).op (hc b))).mpr
        filter_upwards [(mem _ (r x)).mp hx] with i using (N i).B.cut_mem b
      mul_mem := by
        intro p q x y hx hy
        apply (mem _ ((r x).mul (r y))).mpr
        filter_upwards [(mem _ (r x)).mp hx, (mem _ (r y)).mp hy] with i using (N i).B.mul_mem }
  exact ⟨⟨budget,actor⟩,ha,fun b _ _ h => h.op (hc b), mem⟩

theorem Transfer.slice (h : Transfer P N M) (J : Band) {x a} (hx : P.Rep x a) :
    P.Rep (M.B.slice J x) (fun i => (N i).B.slice J (a i)) :=
  (h.cut _ hx).sub (h.cut _ hx)

theorem Transfer.eval (h : Transfer P N M) {σ : Type} {x : σ → X}
    {a : (i : I) → σ → R i} (hx : ∀ v, P.Rep (x v) (fun i => a i v)) (t) :
    P.Rep (M.eval x t) (fun i => (N i).eval (a i) t) :=
  Photo.eval_term h.actor h.cut hx t

variable {ι : Type} [Module ℝ C] {F : Frame ι C} {charge : T → C}
    {eqs : Set (Word T)} {bits : Prop}

theorem Transfer.packet (h : Transfer P N M) (F : Frame ι C) (Q : Rect ι) {x a} (hx : P.Rep x a) :
    x ∈ M.packet F Q ↔ ∀ᶠ i in l, a i ∈ (N i).packet F Q := by
  simp only [Model.packet, Budget.mem_wire, Spectrum.mem_part]
  rw [(h.slice _ hx).eq hx, h.box _ hx, eventually_and]

theorem Transfer.domain (h : Transfer P N M) {k : Kind ι bits} {x a} (hx : P.Rep x a)
    (ha : ∀ᶠ i in l, a i ∈ (N i).domain F k) : x ∈ M.domain F k := by
  cases k with
  | rect Q => exact (h.packet _ _ hx).mpr ha
  | bit _ b =>
    change ∀ᶠ i in l, (N i).BitCondition F b (a i) at ha
    constructor
    · exact ((h.cut _ hx).eq hx).mpr (ha.mono fun _ hi => hi.below)
    · exact ((h.cut _ (hx.mul hx)).eq hx).mpr (ha.mono fun _ hi => hi.eqn)
    · exact (h.packet _ _ (h.slice _ hx)).mpr (ha.mono fun _ hi => hi.high)
    · exact fun r hr hr' =>
        (h.box _ (h.cut _ hx)).mpr (ha.mono fun _ hi => hi.cone r hr hr')

theorem Transfer.valid (h : Transfer P N M) {e : I → Set (Word T)}
    (hv : ∀ i, (N i).Valid F charge (e i) bits)
    (he : ∀ w ∈ eqs, ∀ᶠ i in l, w ∈ e i) : M.Valid F charge eqs bits := by
  have r := P.represents_rep
  constructor
  · intro x
    rw [((r x).mul (r x)).eq P.zero, (r x).eq P.zero]
    exact fun h => h.mono fun i => (hv i).reduced _
  · intro j p hp x
    rw [h.box _ (r x), (r x).eq P.zero]
    exact fun h => h.mono fun i => (hv i).kill j p hp _
  · exact fun t => (h.box _ (h.actor _)).mpr
      (Eventually.of_forall fun i => (hv i).actor_mem t)
  · intro t b x
    rw [(h.cut _ ((h.actor t).mul (r x))).eq ((h.actor t).mul (h.cut _ (r x)))]
    exact Eventually.of_forall fun i => (hv i).static t b _
  · intro w hw
    rw [(Photo.eval_word h.actor w).eq P.zero]
    exact (he w hw).mono fun i => (hv i).solves w
  · intro hb x hx b hp
    rw [((r x).mul (r x)).eq (r x)] at hx
    rw [(h.cut _ (r x)).eq (r x)]
    exact hx.mono fun i hi => (hv i).idem hb _ hi b hp

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
