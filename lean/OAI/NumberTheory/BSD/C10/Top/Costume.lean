module

public import OAI.NumberTheory.BSD.C10.Top.Layout
public import OAI.NumberTheory.BSD.C10.Local.Letter
public import OAI.NumberTheory.BSD.C10.Reactor.Vertical
public import OAI.NumberTheory.BSD.C10.Local.Slots
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.Cat.NVol

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {N M : Stage} [N.Tensor] [M.Tensor]
variable {pos row : Type} {L : Letter N pos row} {D : N.Obj}

/-- A dressing for the rows of a letter by ribbons over D. -/
structure Costume (L : Letter N pos row) (D : N.Obj) where
  F : AddFun N N
  ribbon : ∀ r, Ribbon D (F.obj (L.coeff r)) pos (pos × Bool)

namespace Costume

variable (d : Costume L D)

@[implicit_reducible] def pad [Slot.Core N] (G : N.Obj) : Costume L D where
  F := G.tensRight.comp d.F
  ribbon r := (d.ribbon r).pad G

variable [Fintype row]

abbrev coeff := d.F.obj (N.pi L.coeff)

def layout : Layout D d.coeff row pos (pos × Bool) :=
  Layout.ofDirect ((Direct.pi _).map d.F) d.ribbon

theorem layout_pad [Slot.Core N] (G : N.Obj) :
    (d.pad G).layout = d.layout.pad G := by
  have h : (Direct.pi L.coeff).map (d.pad G).F =
      (d.layout.direct.tensRight G).pull (Iso.refl _).symm :=
    Direct.ext fun i => by
      rw [Direct.proj_pull, Iso.symm_refl, Iso.refl_hom, Hom.comp_id]
      rfl
  rw [layout, h]
  rfl

variable [Fintype pos] [DecidableEq pos]
variable {c : Carrier N M}
local notation "ax" => Idx.of (pos × Bool)

abbrev ambient (c : Carrier N M) := (c.functor ax).comp d.F

variable (pair : Span (c.cube (.of Bool) D))
variable [M.Full]

abbrev part (r : row) : Span ((d.ambient c).obj (L.coeff r)) :=
  (d.ribbon r).interval c pair

abbrev interval : Span ((d.ambient c).obj (N.pi L.coeff)) :=
  d.layout.interval c pair

private theorem direct_eq_cols
    (u : ∀ r, ((d.ambient c).obj (L.coeff r)).Cut) :
    (d.layout.directCube c).cut u = Test.cols (d.ambient c) u := by
  exact Test.comap_pi (d.ambient c) u

theorem interval_lo :
    (d.interval pair).lo = Test.cols (d.ambient c) (fun r => (d.part pair r).lo) :=
  d.direct_eq_cols _

theorem interval_hi :
    (d.interval pair).hi = Test.cols (d.ambient c) (fun r => (d.part pair r).hi) :=
  d.direct_eq_cols _

variable [N.Full] [Nonempty pos]
variable (s : Sites N)

/-- Lensing is a scored correspondence with the uniformity needed
for each row, for joint endpoints and admissible families including
columns. For exactness ask also the reverse inequality at the
joint endpoints. -/
structure Lensing (π : c.Profile) (scale : ℝ) where
  m : Mirror s (pos × Bool) (d.ambient c) scale
  k (r) : m.R (fun θ => L.rowK s θ r) (d.part pair r).lo
  t (r) : m.R (fun θ => L.rowT s θ r) (d.part pair r).hi
  reg {E} {U : s.Family _ E} {u} : m.R U u → (π.D ax (d.F.obj E)).reg u
  lower {E} {U : s.Family _ E} {u} : m.R U u → ∀ i,
    s.noise.D i (fun θ => len (U θ)) * scale ≤
      ((π.D ax (d.F.obj E)).d u).diag i
  lo (i) : s.noise.D i (fun θ => len ((L.total s θ).pull ⊥)) * scale =
    ((π.D ax d.coeff).d (d.interval pair).lo).diag i
  hi (i) : s.noise.D i (fun θ => len ((L.total s θ).pull ⊤)) * scale =
    ((π.D ax d.coeff).d (d.interval pair).hi).diag i

variable {d pair s} {π : c.Profile} {scale : ℝ}

omit [Nonempty pos] in
theorem reflect_lo {m : Mirror s (pos × Bool) (d.ambient c) scale}
    (h : ∀ r, m.R (fun θ => L.rowK s θ r) (d.part pair r).lo) :
    m.R (fun θ => (L.total s θ).pull ⊥) (d.interval pair).lo := by
  simp only [Letter.total, Test.table_pull_bot, Letter.rowQ_pull_bot, interval_lo]
  exact m.cols h

omit [Nonempty pos] in
theorem reflect_hi {m : Mirror s (pos × Bool) (d.ambient c) scale}
    (h : ∀ r, m.R (fun θ => L.rowT s θ r) (d.part pair r).hi) :
    m.R (fun θ => (L.total s θ).pull ⊤) (d.interval pair).hi := by
  simp only [Letter.total, Test.table_pull_top, Letter.rowQ_pull_top, interval_hi]
  exact m.cols h

end Costume

variable [M.TensorFlat] [M.TensorVol] [M.Full] [N.Full]

namespace Carrier

variable {c : Carrier N M} [c.Good] {i : Idx} {E : N.Obj}

omit [M.Full] [N.Full] in
theorem bst_left_eq (G : N.Obj) (u : (c.cube i E).Cut) :
    (c.bst i E G).left u = (c.boost i E G).hom.map (u ⊗ₛ ⊤) := by
  change (rectOfIso _).left _ = _
  rw [rectOfIso_left, Iso.symm_symm]

theorem comap_bst_left [N.TensorFlat] [N.TensorVol] [CubeAPI]
    (G : N.Obj) {F : N.Obj} (f : E ⟶ₒ F) (u : (c.cube i F).Cut) :
    (c.map i (f ⊗ₕ G.id)).comap ((c.bst i F G).left u) =
      (c.bst i E G).left ((c.map i f).comap u) := by
  rw [bst_left_eq, bst_left_eq,
    ← Hom.map_comap_of_surjective (c.boost i E G).surjective
      ((c.map i (f ⊗ₕ G.id)).comap _),
    ← Hom.comp_comap, c.ops.boost_natural, Hom.comp_comap,
    Hom.comap_map_of_injective (c.boost i F G).injective,
    AddFun.map_id, Hom.comap_tens_top_of_flat _ _ (flat _)]

variable [Nonempty i] {π : c.Profile}

theorem Profile.Vertical.reg_bst_left (h : π.Vertical)
    (G : N.Obj) {u : (c.cube i E).Cut} (hu : (π.D i E).reg u) :
    (π.D i (E ⊗ₒ G)).reg ((c.bst i E G).left u) :=
  (h.grid_boost i E G 0).reg_left hu

theorem Profile.Vertical.d_bst_left (h : π.Vertical)
    (G : N.Obj) {u : (c.cube i E).Cut} (hu : (π.D i E).reg u) :
    (π.D i (E ⊗ₒ G)).d ((c.bst i E G).left u) = G.vol • (π.D i E).d u := by
  apply QHerm.ext_eval
  intro x
  rw [QHerm.eval_smul, mul_comm, ← QDegree.d_probe, ← QDegree.d_probe,
    (h.grid_boost i E G x).d_left hu]
  simp

end Carrier

namespace Costume

variable [Fintype pos] [DecidableEq pos] [Fintype row]
local notation "ax" => Idx.of (pos × Bool)
variable [N.TensorFlat] [N.TensorVol] [CubeAPI]
variable {c : Carrier N M} [c.Good]
variable (d : Costume L D) (pair : Span (c.cube (.of Bool) D)) (G : N.Obj)

theorem interval_pad_lo :
    ((d.pad G).interval pair).lo = (c.bst ax d.coeff G).left (d.interval pair).lo := by
  rw [interval, layout_pad, Layout.interval_pad, Span.map_lo, Span.cyl_lo,
    Slot.left_cut, Carrier.bst_left_eq]

theorem interval_pad_hi :
    ((d.pad G).interval pair).hi = (c.bst ax d.coeff G).left (d.interval pair).hi := by
  rw [interval, layout_pad, Layout.interval_pad, Span.map_hi, Span.cyl_hi,
    Slot.left_cut, Carrier.bst_left_eq]

omit [Fintype row] [c.Good] in
theorem part_pad (r : row) :
    (d.pad G).part pair r =
      ((d.part pair r).cyl (Slot.left _ _)).map (c.boost ax _ G).hom := by
  change ((d.ribbon r).pad G).interval _ _ = _
  rw [Ribbon.interval_pad, Span.stretch, Iso.refl_hom, Carrier.map_id, Hom.id_comp]
  rfl

variable {d pair G} {s : Sites N} {scale : ℝ}

omit [Fintype row] in
/-- Stretch a mirror along a coefficient, multiplying the rank scale. -/
def padMirror (m : Mirror s (pos × Bool) (d.ambient c) scale) (G : N.Obj) :
    Mirror s (pos × Bool) ((d.pad G).ambient c) (scale * G.vol) where
  R {E} U u := ∃ z, m.R U z ∧ u = (c.bst ax (d.F.obj E) G).left z
  bot := ⟨⊥, m.bot, (map_bot _).symm⟩
  top := ⟨⊤, m.top, (map_top _).symm⟩
  inf := by
    rintro E U V _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    exact ⟨_, m.inf h k, ((c.bst ax (d.F.obj E) G).left.map_inf' _ _).symm⟩
  sup := by
    rintro E U V _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    exact ⟨_, m.sup h k, ((c.bst ax (d.F.obj E) G).left.map_sup' _ _).symm⟩
  comap := by
    rintro E D U _ ⟨z, h, rfl⟩ f
    exact ⟨_, m.comap h f, c.comap_bst_left G (d.F.map f) z⟩
  continuous_len := by rintro _ _ _ ⟨_, h, _⟩; exact m.continuous_len h
  len_eq := by
    rintro _ _ _ ⟨_, h, rfl⟩
    rw [Rect.len_left, m.len_eq h, mul_assoc]
    rfl
  total h := by
    obtain ⟨z,hz⟩ := m.total h
    exact ⟨_, z, hz, rfl⟩

variable [Nonempty pos] {π : c.Profile}

/-- Padding a lensing. -/
def Lensing.pad (l : d.Lensing pair s π scale) (v : π.Vertical) (G : N.Obj) :
    (d.pad G).Lensing pair s π (scale * G.vol) where
  m := padMirror l.m G
  k r := by
    refine ⟨_, l.k r, ?_⟩
    rw [part_pad, Span.map_lo, Span.cyl_lo, Slot.left_cut, Carrier.bst_left_eq]
  t r := by
    refine ⟨_, l.t r, ?_⟩
    rw [part_pad, Span.map_hi, Span.cyl_hi, Slot.left_cut, Carrier.bst_left_eq]
  reg := by
    rintro _ _ _ ⟨_, h, rfl⟩
    exact v.reg_bst_left G (l.reg h)
  lower := by
    rintro _ _ _ ⟨_, h, rfl⟩ i
    erw [v.d_bst_left G (l.reg h), QHerm.diag_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm G.vol, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (l.lower h i) G.vol_nonneg
  lo i := by
    erw [interval_pad_lo, v.d_bst_left G (l.reg (reflect_lo l.k)),
      QHerm.diag_smul, Pi.smul_apply, smul_eq_mul, mul_comm G.vol, ← mul_assoc, l.lo]
  hi i := by
    erw [interval_pad_hi, v.d_bst_left G (l.reg (reflect_hi l.t)),
      QHerm.diag_smul, Pi.smul_apply, smul_eq_mul, mul_comm G.vol, ← mul_assoc, l.hi]

end Costume
end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10.Costume
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {N M : Stage} [N.Tensor] [M.Tensor]
variable {pos row : Type} [Fintype pos]
variable (L : Letter N pos row) (S : N.Obj)

/-! ### The standard costume

A single coefficient S at each site;
ribbons given by the matchings themselves.
-/

variable [Slot.Core N]

abbrev standard_slot (E : N.Obj) (i : pos × Bool) :=
  (Slot.left (Obj.tensor (fun _ : pos × Bool => S)) E).comp
    (Slot.single (fun _ => S) i)

theorem joint_standard_slot (E : N.Obj) :
    Slot.Joint (standard_slot (pos := pos) S E) :=
  (Slot.joint_single _).post _

@[implicit_reducible] def standard : Costume L (S ⊗ₒ S) where
  F := (Obj.tensor (fun _ : pos × Bool => S)).tensLeft
  ribbon r := {
    order := L.schedule.reordering r
    atPair p := (joint_standard_slot S (L.coeff r)).pair
      (p, false) (L.mate r p, true) (by simp)
    joint := L.schedule.joint_pairs _ (joint_standard_slot ..)
  }

theorem left_standard (r : row) (p : pos) :
    (((standard L S).ribbon r).atPair p).comp (Slot.left S S) =
      standard_slot S (L.coeff r) (p, false) :=
  Slot.pair_comp_left ..

theorem right_standard (r : row) (p : pos) :
    (((standard L S).ribbon r).atPair p).comp (Slot.right S S) =
      standard_slot S (L.coeff r) (L.mate r p, true) :=
  Slot.pair_comp_right ..

variable [Fintype row]

theorem standard_fit [N.TensorVol] [N.Strict] {L : Letter N pos row} (h : L.Good)
    (hs : S.vol = 1) (tiny : ℝ) (G : N.Obj)
    (hG : tiny ^ Fintype.card pos * L.weight * G.vol = 1) :
    ((standard L S).pad G).layout.LetterFit tiny L.schedule where
  order _ := rfl
  weight r := by
    change tiny ^ Fintype.card pos *
      ((Obj.tensor (fun _ : pos × Bool => S) ⊗ₒ L.coeff r) ⊗ₒ G).vol = _
    rw [TensorVol.vol_tens, TensorVol.vol_tens, vol_tensor, hs,
      Finset.prod_const_one, one_mul, h.vol_coeff,
      mul_assoc, mul_left_comm, ← mul_assoc (tiny ^ _), hG, mul_one]

variable [DecidableEq pos] [N.Full] [M.Full]
variable {L S} {s : Sites N} {c : Carrier N M}
variable (pair : Span (c.cube (.of Bool) (S ⊗ₒ S)))
local notation "ax" => Idx.of (pos × Bool)
variable (m : Mirror s (pos × Bool) ((standard L S).ambient c) 1)

def PairMatch : Prop :=
  ∀ (E : N.Obj) (i : Bool ↪ pos × Bool)
    (p : Slot (S ⊗ₒ S) ((standard L S).F.obj E)),
    p.comp (Slot.left _ _) = standard_slot S E (i false) →
    p.comp (Slot.right _ _) = standard_slot S E (i true) →
    m.R (s.pair false E (i false) (i true))
      ((c.slot _ ax i p).cut pair.lo) ∧
    m.R (s.pair true E (i false) (i true))
      ((c.slot _ ax i p).cut pair.hi)

variable {pair m}

omit [Fintype row] in
theorem PairMatch.parts (h : PairMatch pair m) (r : row) :
    m.R (fun θ => L.rowK s θ r) ((standard L S).part pair r).lo ∧
    m.R (fun θ => L.rowT s θ r) ((standard L S).part pair r).hi := by
  have k p := h (L.coeff r) (((standard L S).ribbon r).sites p)
    _ (left_standard L S r p) (right_standard L S r p)
  have hh : m.R (fun θ => L.rowT s θ r) ((standard L S).part pair r).hi :=
    m.iInf (fun p => (k p).2)
  exact ⟨m.inf hh (m.iSup fun p => (k p).1), hh⟩

theorem PairMatch.lo (h : PairMatch pair m) :
    m.R (fun θ => (L.total s θ).pull ⊥) ((standard L S).interval pair).lo :=
  reflect_lo (fun r => (h.parts r).1)

theorem PairMatch.hi (h : PairMatch pair m) :
    m.R (fun θ => (L.total s θ).pull ⊤) ((standard L S).interval pair).hi :=
  reflect_hi (fun r => (h.parts r).2)

end OAI.NumberTheory.BSD.C10.Costume
