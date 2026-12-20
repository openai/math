module

public import OAI.NumberTheory.BSD.C10.Match.Interval
public import OAI.NumberTheory.BSD.C10.Match.Tensor
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
public import OAI.NumberTheory.BSD.C10.Match.Numbers
public import OAI.NumberTheory.BSD.Cat.Direct.Tensor
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C08.Slot.CoreProof
public import OAI.NumberTheory.BSD.Cat.Sq
public import OAI.NumberTheory.BSD.C08.Slot.Nary
import OAI.NumberTheory.BSD.Cat.Grid.NCut
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.BSD.C10.Match.SpanOps
import OAI.NumberTheory.BSD.C08.Slot.Action

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR C11
variable {C M : Stage}

namespace Span

/-- Map of intervals in both endpoints. -/
structure Maps {X Y : C.Obj} (s : Span X) (t : Span Y) (f : X ⟶ₒ Y) : Prop where
  lo : f.map s.lo ≤ t.lo
  hi : f.map s.hi ≤ t.hi

section
variable {ι : Type} [Finite ι]
variable {X X' : C.Obj} {Y Y' : ι → C.Obj}
variable (d : Direct X Y) (d' : Direct X' Y')
variable (s : ∀ i, Span (Y i))

lemma map_direct (f : X ⟶ₒ X') (g : ∀ i, Y i ⟶ₒ Y' i)
    (h : ∀ i, f ∘ₒ d.inj i = d'.inj i ∘ₒ g i) :
    (direct d s).map f = direct d' (fun i => (s i).map (g i)) :=
  Span.ext (d.map_cut d' f g h (fun i => (s i).lo))
    (d.map_cut d' f g h (fun i => (s i).hi))

lemma maps_inj (i : ι) : Maps (s i) (direct d s) (d.inj i) where
  lo := d.map_inj_le (fun i => (s i).lo) i
  hi := d.map_inj_le (fun i => (s i).hi) i

lemma maps_proj (i : ι) : Maps (direct d s) (s i) (d.proj i) where
  lo := (d.map_proj_cut _ i).le
  hi := (d.map_proj_cut _ i).le

lemma eq_direct {s : ∀ i, Span (Y i)} {t : Span X}
    (hin : ∀ i, Maps (s i) t (d.inj i))
    (hpr : ∀ i, Maps t (s i) (d.proj i)) :
    t = direct d s := by
  apply Span.ext
  · exact le_antisymm (d.le_cut.mpr (fun i => (hpr i).lo))
      (d.cut_le.mpr (fun i => (hin i).lo))
  · exact le_antisymm (d.le_cut.mpr (fun i => (hpr i).hi))
      (d.cut_le.mpr (fun i => (hin i).hi))

end

section
variable [C.Tensor] {ι : Type} [Finite ι] {X X' : ι → C.Obj}

theorem Maps.tensor {s : ∀ i, Span (X i)} {t : ∀ i, Span (X' i)} {f : ∀ i, X i ⟶ₒ X' i}
    (h : ∀ i, Maps (s i) (t i) (f i)) :
    Maps (Span.tensor s) (Span.tensor t) (Hom.tensor f) := by
  have hh := Hom.map_tensor_le_tensor (fun i => (h i).hi)
  have hl := Hom.map_crossMany_le_crossMany (fun i => (h i).lo)
  exact ⟨le_inf ((Hom.map_mono _ inf_le_left).trans hh)
    ((Hom.map_mono _ inf_le_right).trans hl), hh⟩

theorem tensor_direct {κ : ι → Type} [∀ i, Finite (κ i)] {Y : ∀ i, κ i → C.Obj}
    (d : ∀ i, Direct (X i) (Y i)) (s : ∀ i j, Span (Y i j)) :
    tensor (fun i => direct (d i) (s i)) =
      direct (Direct.tensor d) (fun r => tensor (fun i => s i (r i))) := by
  refine eq_direct _ (fun r => ?_) (fun r => ?_)
  · exact Maps.tensor (fun i => maps_inj (d i) (s i) (r i))
  · exact Maps.tensor (fun i => maps_proj (d i) (s i) (r i))

end

theorem Maps.map {A B X Y : C.Obj} {s : Span A} {t : Span B}
    {l : A ⟶ₒ X} {r : B ⟶ₒ Y} {f : A ⟶ₒ B} {g : X ⟶ₒ Y}
    (h : Maps s t f) (sq : Sq l r f g) : Maps (s.map l) (t.map r) g where
  lo := (sq.w_map s.lo).symm.trans_le (r.map_mono h.lo)
  hi := (sq.w_map s.hi).symm.trans_le (r.map_mono h.hi)

theorem Maps.cyl_left [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Strict]
    {X Y : C.Obj} {s : Span X} {t : Span Y} {f : X ⟶ₒ Y} (h : Maps s t f)
    {G H : C.Obj} (g : G ⟶ₒ H) :
    Maps (s.cyl (Slot.left _ _)) (t.cyl (Slot.left _ _)) (f ⊗ₕ g) := by
  constructor
  · simp only [cyl_lo, Slot.left_cut]
    exact Hom.map_tens_le_tens h.lo le_top
  · simp only [cyl_hi, Slot.left_cut]
    exact Hom.map_tens_le_tens h.hi le_top

end Span

variable [C.Tensor] [M.Tensor]
variable {I R P : Type} {D E : C.Obj}

/-- A tuple of ribbons. -/
def Ribbon.weave [Slot.Core C] (s : Shape I) {Z : s.idx → C.Obj}
    (d : ∀ i, Ribbon D (Z i) P I) :
    Ribbon D (Obj.tensor Z) (s.idx × P) s.axis where
  order := ((Equiv.prodAssoc ..).trans {
      toFun t := (t.1, (d t.1).order t.2)
      invFun t := (t.1, (d t.1).order.symm t.2)
      left_inv _ := by simp
      right_inv _ := by simp
    }).trans s.coord.symm
  atPair ip := (Slot.single Z ip.1).comp ((d ip.1).atPair ip.2)
  joint := by
    let f := fun ip : s.idx × P => (⟨ip.1, ip.2⟩ : Σ _ : s.idx, P)
    have hi : Function.Injective f := by
      exact (Equiv.sigmaEquivProd ..).symm.injective
    exact ((Slot.joint_single Z).sigma (fun i => (d i).joint)).reindex f hi

/-- Tensor power layout along a word shape. -/
def Layout.word [Slot.Core C] [Finite R] (d : Layout D E R P I) (s : Shape I) :
    Layout D (Obj.tensor (fun _ : s.idx => E)) (s.idx → R) (s.idx × P) s.axis :=
  Layout.ofDirect (Direct.tensor (fun _ => d.direct))
    (fun r => Ribbon.weave s (fun i => d.ribbon (r i)))

def Ribbon.pad [Slot.Core C] (d : Ribbon D E P I) (G : C.Obj) :
    Ribbon D (E ⊗ₒ G) P I where
  order := d.order
  atPair p := (Slot.left _ _).comp (d.atPair p)
  joint := Slot.Joint.post d.joint _

namespace Layout

variable [Slot.Core C] [Finite R]

def scale (d : Layout D E R P I) (G : C.Obj) {E' : C.Obj} (e : (E ⊗ₒ G) ≅ₒ E') :
    Layout D E' R P I :=
  ofDirect ((d.direct.tensRight G).pull e.symm) (fun r => (d.ribbon r).pad G)

abbrev pad (d : Layout D E R P I) (G : C.Obj) :=
  d.scale G (.refl _)

def copiesIso (E : C.Obj) (κ : Type) [Finite κ] :
    (E ⊗ₒ C.copies κ C.unit) ≅ₒ C.copies κ E :=
  (E.tensLeft.piIso _).trans (Iso.pi (fun _ => E.unitRight))

def copies (d : Layout D E R P I) (κ : Type) [Finite κ] :
    Layout D (C.copies κ E) R P I :=
  d.scale _ (copiesIso E κ)

omit [Slot.Core C]

private theorem proj_sq (E : C.Obj) (κ : Type) [Finite κ] (i : κ) :
    Sq (copiesIso E κ).hom E.unitRight.hom (E.id ⊗ₕ eval _ i) (eval _ i) :=
  ⟨rfl⟩

private theorem inj_sq (E : C.Obj) (κ : Type) [Finite κ] [DecidableEq κ] (i : κ) :
    Sq E.unitRight.hom (copiesIso E κ).hom (E.id ⊗ₕ single (fun _ => C.unit) i)
      (single (fun _ => E) i) := by
  refine ⟨(Direct.pi _).in_ext (fun j => ?_)⟩
  rw [Direct.proj_pi, ← (proj_sq E κ j).w_assoc]
  rw [← Hom.tens_comp, ← Hom.assoc (eval _ j) (single (fun _ => E) i)]
  by_cases h : j = i
  · subst j
    rw [eval_single, eval_single]
    simp
  · rw [eval_single_of_ne _ h, eval_single_of_ne _ h]
    simp

end Layout

section
variable (c : Carrier C M)

namespace Span

variable {i : Idx} {E' F F' G H : C.Obj}

/-- Stretch a span along a boost. -/
def stretch (s : Span (c.cube i E)) (G : C.Obj) (e : (E ⊗ₒ G) ≅ₒ E') :
    Span (c.cube i E') :=
  (s.cyl (Slot.left _ _)).map (c.map i e.hom ∘ₒ (c.boost i E G).hom)

variable [M.TensorFlat] [M.TensorVol] [M.Full] [C.TensorFlat] [C.TensorVol] [C.Full]
variable [cubeAPI : CubeAPI]
include cubeAPI

theorem Maps.stretch {s : Span (c.cube i E)} {t : Span (c.cube i F)}
    {f : E ⟶ₒ F} {g : G ⟶ₒ H} {k : E' ⟶ₒ F'} {e : (E ⊗ₒ G) ≅ₒ E'} {d : (F ⊗ₒ H) ≅ₒ F'}
    (h : Maps s t (c.map i f)) (sq : Sq e.hom d.hom (f ⊗ₕ g) k) :
    Maps (s.stretch c G e) (t.stretch c H d) (c.map i k) := by
  have v : Sq (c.boost i E G).hom (c.boost i F H).hom
      (c.map i f ⊗ₕ c.F.map g) (c.map i (f ⊗ₕ g)) :=
    ⟨(c.ops.boost_natural i f g).symm⟩
  exact (h.cyl_left (c.F.map g)).map (v.vert (sq.map (c.functor i)))

theorem stretch_refl (s : Span (c.cube i E)) (G : C.Obj) :
    s.stretch c G (.refl _) =
      s.cyl (c.slot i i (.refl _) (Slot.left E G)) := by
  rw [c.ops.slot_boost, cyl_comp, cyl_iso, stretch,
    Iso.refl_hom, Carrier.map_id, Hom.id_comp]

theorem stretch_eq (s : Span (c.cube i E)) (G : C.Obj) (e : (E ⊗ₒ G) ≅ₒ E') :
    s.stretch c G e =
      s.cyl (c.slot i i (.refl _) ((Slot.iso e).comp (Slot.left E G))) := by
  have hb := c.ops.slot_braid i i (.refl _) e
  rw [c.ops.braid_refl] at hb
  rw [show Function.Embedding.refl i =
          (Function.Embedding.refl i).trans (Equiv.refl i).toEmbedding from rfl,
    ← c.ops.slot_comp, hb, cyl_comp, cyl_iso, c.ops.slot_boost, cyl_comp, cyl_iso,
    stretch, map_comp, Carrier.mapIso_hom]

theorem stretch_unit (s : Span (c.cube i E)) :
    s.stretch c C.unit E.unitRight = s := by
  rw [stretch_eq, Slot.iso_unitRight_comp_left, c.ops.slot_id, cyl_id]

theorem stretch_copies (s : Span (c.cube i E)) (κ : Type) [Finite κ] :
    s.stretch c _ (Layout.copiesIso E κ) =
      direct ((Direct.pi _).map (c.functor i)) (fun _ => s) := by
  classical
  have mid : Maps s s (c.map i E.id) := by
    rw [Carrier.map_id]
    constructor <;> rw [Hom.id_map]
  refine eq_direct _ (fun j => ?_) (fun j => ?_)
  · have := Maps.stretch c mid (Layout.inj_sq E κ j)
    rw [stretch_unit] at this
    rw [Direct.inj_map, Direct.inj_pi]
    exact this
  · have := Maps.stretch c mid (Layout.proj_sq E κ j)
    rw [stretch_unit] at this
    exact this

end Span

variable [Fintype I] [DecidableEq I]
variable [M.TensorFlat] [M.TensorVol] [M.Full] [C.TensorFlat] [C.TensorVol] [C.Full]
variable [cubeAPI : CubeAPI]
include cubeAPI
variable (x : Span (c.cube (.of Bool) D))

theorem Ribbon.interval_pad (d : Ribbon D E P I) (G : C.Obj) :
    (d.pad G).interval c x = (d.interval c x).stretch c G (.refl _) := by
  rw [Span.stretch_refl]
  unfold interval
  rw [Span.cyl_box]
  apply congrArg Span.box
  funext p
  rw [← Span.cyl_comp, Ribbon.slot, Ribbon.slot, c.ops.slot_comp]
  rfl

variable [Finite R]

theorem Layout.interval_scale (d : Layout D E R P I) (G : C.Obj) {E' : C.Obj}
    (e : (E ⊗ₒ G) ≅ₒ E') :
    (d.scale G e).interval c x = (d.interval c x).stretch c G e := by
  symm
  refine Span.eq_direct _ (fun r => ?_) (fun r => ?_)
  · change Span.Maps (((d.ribbon r).pad G).interval c x) _
      (c.map _ ((d.scale G e).inc r))
    rw [Ribbon.interval_pad]
    apply Span.Maps.stretch c (f := d.inc r) (g := G.id)
    · exact Span.maps_inj (d.directCube c) (fun r => (d.ribbon r).interval c x) r
    · constructor
      change _ = (e.symm.symm.hom ∘ₒ d.inc r ⊗ₕ G.id) ∘ₒ _
      rw [Iso.symm_symm]
      rfl
  · change Span.Maps _ (((d.ribbon r).pad G).interval c x)
      (c.map _ ((d.scale G e).prj r))
    rw [Ribbon.interval_pad]
    apply Span.Maps.stretch c (f := d.prj r) (g := G.id)
    · exact Span.maps_proj (d.directCube c) (fun r => (d.ribbon r).interval c x) r
    · constructor
      change d.prj r ⊗ₕ G.id = (d.prj r ⊗ₕ G.id ∘ₒ e.symm.hom) ∘ₒ e.hom
      rw [Hom.assoc]
      simp

theorem Layout.interval_pad (d : Layout D E R P I) (G : C.Obj) :
    (d.pad G).interval c x =
      ((d.interval c x).cyl (Slot.left _ _)).map (c.boost (.of I) E G).hom := by
  rw [Layout.pad, Layout.interval_scale, Span.stretch, Iso.refl_hom,
    Carrier.map_id, Hom.id_comp]

theorem Layout.interval_copies (d : Layout D E R P I) (κ : Type) [Finite κ] :
    (d.copies κ).interval c x =
      Span.direct ((Direct.pi _).map (c.functor (.of I))) (fun _ => d.interval c x) := by
  rw [Layout.copies, Layout.interval_scale, Span.stretch_copies]


end

namespace Layout
variable [C.TensorVol] [C.Strict] [Finite R] [Fintype P]

theorem weight_scale (d : Layout D E R P I) (G : C.Obj) {E' : C.Obj} (e : (E ⊗ₒ G) ≅ₒ E')
    (tiny : ℝ) (r : R) :
    (d.scale G e).weight tiny r = d.weight tiny r * G.vol := by
  change tiny ^ Fintype.card P * (d.piece r ⊗ₒ G).vol = _
  rw [TensorVol.vol_tens, Layout.weight, mul_assoc]

theorem weight_copies (d : Layout D E R P I) (κ : Type) [Finite κ] (tiny : ℝ) (r : R) :
    (d.copies κ).weight tiny r = (Nat.card κ : ℝ) * d.weight tiny r := by
  let := Fintype.ofFinite κ
  rw [copies, weight_scale, mul_comm]
  simp [Stage.copies, vol_pi, Nat.card_eq_fintype_card]

theorem weight_word (d : Layout D E R P I) (s : Shape I) (tiny : ℝ) (r : s.idx → R) :
    (d.word s).weight tiny r = ∏ i, d.weight tiny (r i) := by
  change tiny ^ Fintype.card (s.idx × P) * (Obj.tensor (fun i => d.piece (r i))).vol = _
  unfold Layout.weight
  rw [vol_tensor, Fintype.card_prod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← pow_mul, Nat.mul_comm]

variable {d : Layout D E R P (P × Bool)} {tiny : ℝ} {S : Schedule P R}

theorem LetterFit.pad (h : d.LetterFit tiny S) (G : C.Obj) (hg : G.vol = 1) :
    (d.pad G).LetterFit tiny S where
  order := h.order
  weight r := by rw [Layout.pad, weight_scale, h.weight, hg, mul_one]

theorem LetterFit.word (h : d.LetterFit tiny S) (s : Shape (P × Bool)) :
    (d.word s).WordFit tiny S s.coord 1 where
  order r := by
    refine Equiv.ext (fun t => ?_)
    change s.coord.symm (t.1.1, (d.ribbon (r t.1.1)).order (t.1.2,t.2)) = _
    rw [h.order]
    rfl
  weight r := by
    rw [weight_word, one_mul, Schedule.law_weight]
    simp_rw [h.weight]

theorem LetterFit.word_copies (h : d.LetterFit tiny S) (s : Shape (P × Bool))
    (κ : Type) [Finite κ] :
    ((d.word s).copies κ).WordFit tiny S s.coord (Nat.card κ : ℝ) where
  order := (h.word s).order
  weight r := by rw [weight_copies, (h.word s).weight, one_mul]

end Layout
end OAI.NumberTheory.BSD.C10
