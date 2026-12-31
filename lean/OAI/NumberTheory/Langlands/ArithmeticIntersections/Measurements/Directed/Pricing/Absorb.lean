module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent

/-!
# Absorption of an ordinary gate into a palm

Horizontal location zero. The horizontal bath can be made vertical:
box objects have zero band in every color. Then it fuses by the
vertical law. Thus we can absorb such a gate, up to twins.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter MeasureTheory
open scoped Ac NNReal

variable {I : Type} {C : Ac.{0}} [Tensor C]

/-- Recoloring a box is clean. -/
lemma tint_clean {k : Kit C} {s : Scroll C} (h : s.Law k) (b : Box) (c d) :
    s.clean (.leaf (b.obj C) c) (.leaf (b.obj C) d) (aid _) := by
  let μ := s.law (.leaf (b.obj C) c) (.leaf (b.obj C) d) (aid _)
  have z : μ (Set.Ioi 0) = 0 := by
    have u := h.ceiling (Dress.band_leaf le_rfl (k.fits_box b) c)
      (Dress.band_leaf le_rfl (k.fits_box b) d) ((k.free_id _).pays 0)
    simp only [mul_zero, map_zero, add_zero] at u
    exact u
  have le : ∀ᵐ x ∂μ, x ≤ 0 := by
    simp only [ae_iff,not_le]
    exact z
  exact (integral_congr_ae (le.mono fun _ l => max_eq_right (sub_nonpos.mpr l))).trans
    (integral_zero _ _)

/-- Adjoining a block to a tank. -/
abbrev Block.deposit (b : Block I) (X : Tank I C) : Tank I C :=
  ⟨wires (b.obj C) X.obj,b.energy + X.energy⟩

variable {H : Type}

section

variable [QLinear C] [Zero H] (w : World I C H)

/-- From clean isometries on vertical baths. -/
def Link.vertical {A B : Rack I C H} (a : w.Valid A) (b : w.Valid B)
    (bal : A.energy = B.energy) (u : A.Flat) (v : B.Flat)
    (f : ∀ i, IsoA (A.obj i) (B.obj i))
    (free : ∀ i, w.k.Free (f i).hom ∧ w.k.Free (f i).inv)
    (h : ∀ᶠ j in w.b.obs.fl,
      let i := w.b.obs.proj j
      (w.b.obs.read j).isometry (A.dress i) (B.dress i) (f i)) :
    Link w A B :=
  let sx : w.Safe A B (fun i => (f i).hom) :=
    ⟨a,b,bal,.of_free (.of_forall fun i => (free i).1)⟩
  let sy : w.Safe B A (fun i => (f i).inv) :=
    ⟨b,a,bal.symm,.of_free (.of_forall fun i => (free i).2)⟩
  ⟨f,sx,sy,w.clean_flat sx u v (h.mono fun _ r => r.1),w.clean_flat sy v u (h.mono fun _ r => r.2)⟩

lemma deposit_link {b : Block I} {X : Tank I C} (a : b.Valid w.t) (v : X.Valid w.t w.k) (c) :
    ∃ e : Link w ((b.rack 0).pair (X.tintRack c)) ((b.deposit X).tintRack c),
      ∀ i, e.map i = aid _ := by
  have x := Rack.valid_vert (H := H) v c
  have y := Rack.valid_vert (H := H) (WireSize.healthy a w.k) c
  have z := Rack.valid_vert (H := H) ((WireSize.healthy a w.k).tensor v) c
  let e : Link w (b.rack 0) _ := .vertical w a y rfl rfl trivial (fun _ => .refl _)
    (fun _ => ⟨w.k.free_id _,w.k.free_id _⟩) (.of_forall fun j =>
      let g := w.law.observation.reads j
      let B := b.box (w.b.obs.proj j)
      ⟨tint_clean g B 0 c,tint_clean g B c 0⟩)
  let f := Link.vertical w (y.pair x) z rfl ⟨trivial,trivial⟩ trivial (fun _ => .refl _)
    (fun _ => ⟨w.k.free_id _,w.k.free_id _⟩) (by
      filter_upwards [w.law.observation.tendsto.eventually v.stable.good] with j g
      exact (w.law.observation.reads j).fuse_pair (w.k.good_box _) g c)
  exact ⟨(e.tensor (.refl x)).trans f,fun _ => (Mor.seq_aid _).trans (tMap_aid ..)⟩

end

namespace Palm

variable {S L : Label I} {d : Pole} {A : I → C} {p : Palm d (S ×ₗ L) A}

abbrev sum (p : Palm d (S ×ₗ L) A) : Palm d S A :=
  ⟨p.src,p.tgt,p.rate,fun i s => ∑ᶠ l, p.run i (s,l)⟩

lemma Valid.sum {t k} (h : p.Valid t k) : p.sum.Valid t k :=
  ⟨h.src,h.tgt,h.rate,h.free.mono fun _ f _ => k.free_finsum fun _ => f _⟩

variable [QLinear C] [Zero H] {w : World I C H}

lemma Valid.absorb (h : p.Valid w.t w.k) {g : Gate S L} (v : g.Valid w.t) (s c) :
    ∃ q : Palm d (S ×ₗ L) A, q.Valid w.t w.k ∧
      ((p.place s c).prepend (g.offer C (0,s))).Same w (q.place s c) := by
  let y := (p.place (H := H) s c).prepend (g.offer C (0,s))
  refine ⟨⟨g.src.deposit p.src,g.tgt.deposit p.tgt,y.rate,y.run⟩,?_,?_⟩
  · refine ⟨(WireSize.healthy v.src _).tensor h.src,(WireSize.healthy v.tgt _).tensor h.tgt,?_,?_⟩
    · change Rate _ (_+_ - (_+_)) _
      rw [add_sub_add_comm]
      exact v.rate.add h.rate
    · filter_upwards [h.free] with i hi l
      exact Jack.free_prepend (w.k.free_mat ..) (hi l)
  · obtain ⟨e,a⟩ := deposit_link w v.src h.src c
    obtain ⟨f,b⟩ := deposit_link w v.tgt h.tgt c
    refine ⟨(mul_add s _ _).symm,e,f,.of_forall fun i l => ?_⟩
    rw [a,b]
    exact Jack.Tie.refl (y.run i l)

end Palm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
