module
public import OAI.NumberTheory.HeckeWeil.EN.Anchors
public import OAI.NumberTheory.HeckeWeil.EN.Parallel
public import OAI.NumberTheory.HeckeWeil.AR.Subspace

/-!
# Entropy geometry of a region of fitting points

The axial structure for the anchor lines comes from `Parallel`. For the tensor
structure we're using the facts that centered points tensor with additive
squared distances, and fitting goes factorwise among centered factors.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.Extract

open AR G

variable {s : Scale} {A B : Reg s}
variable {F : Frame} {W : Web F} [CompleteCat W]
variable {r : Recode (frame s) F} {D : Anchors W r 1}

/-- View anchors as a constant-speed line. -/
abbrev lineOf {κ : ℝ} (D : Anchors W r κ) (A : Reg s) :
    Line (W (r A)) (κ * √A.rate) where
  pt := D.line A
  zero := D.zero A
  speed _ _ := by rw [D.speed]; ring

lemma fits_closed (D : Anchors W r 1) (A : Reg s) :
    IsClosed {x : W (r A) | D.Fits x} := by
  convert isClosed_center.inter (lineOf D A).closed using 1
  ext x; exact ⟨fun h => ⟨h.center, h.defect⟩, fun h => ⟨h.1, h.2⟩⟩

lemma fits_chord {x y : W (r A)} (hx : D.Fits x) (hy : D.Fits y) (t) :
    D.Fits (chord x y t) :=
  ⟨hx.center.chord hy.center t, (lineOf D A).convex hx.defect hy.defect t⟩

lemma fits_factors {x : W (r A)} {y : W (r B)} (hx : Center x) (hy : Center y)
    (h : D.Fits (r.zip A B ▷ᵍ (x ⊗ᵍ y))) : D.Fits x ∧ D.Fits y := by
  refine ⟨⟨hx, fun t => ?_⟩, ⟨hy, fun t => ?_⟩⟩ <;>
    have e := h.defect t
  all_goals
    rw [← D.ten A B, ← D.ten A B, Web.pair_act, Web.pair_act,
      hx.pair_ten (D.center ..), hx.pair_ten (D.center ..)] at e
    linarith [(lineOf D A).pair_nonpos x t, (lineOf D B).pair_nonpos y t]

/-- Family of closed convex regions of fitting points containing the anchors, and
stable under (recoded) entropy gates and tensor. -/
structure Pith (D : Anchors W r 1) where
  /-- Region at each register. -/
  set (A : Reg s) : Set (W (r A))
  fits {A : Reg s} {x} (hx : x ∈ set A) : D.Fits x
  closed (A : Reg s) : IsClosed (set A)
  convex (A : Reg s) : Geoconvex (set A)
  line (A : Reg s) (t) : D.line A t ∈ set A
  act {A B : Reg s} (g : Gate A B) {x} (hx : x ∈ set A) :
    r.map g.up ▷ᵍ x ∈ set B
  ten {A B : Reg s} {x y} (hx : x ∈ set A) (hy : y ∈ set B) :
    r.zip A B ▷ᵍ (x ⊗ᵍ y) ∈ set (A ×ₑ B)

/-- Take all fitting points. -/
def full (D : Anchors W r 1) : Pith D where
  set A := {x : W (r A) | D.Fits x}
  fits h := h
  closed := fits_closed D
  convex _ := fun _ hx _ hy => fits_chord hx hy
  line := D.fits_line
  act g _ hx := Anchors.Fits.act hx g
  ten := Anchors.Fits.ten

namespace Pith

variable (p : Pith D)

instance : Region.Geo (p.set A) := ⟨p.closed _, p.convex _⟩
instance : Region.Pointed (p.set A) := ⟨D.zero A ▸ p.line A 0⟩

/-- Anchor line inside the region. -/
def line' (A) : Line (Region (p.set A)) (√A.rate) where
  pt t := ⟨_, p.line A t⟩
  zero := Region.ext (D.zero A)
  speed t u := (D.speed A t u).trans (one_mul _)

/-- Axial structure from fitting to the anchor line. -/
abbrev axial (A) := (p.line' A).axial (fun x => (p.fits x.mem).defect)

lemma slide (A t) : ((p.line' A).slide 0 t).val = D.line A t := by rw [Line.slide_zero]; rfl

/-- Such a region yields an entropy geometry (not yet considering projection laws). -/
def geo : Geo s where
  Pt A := Region (p.set A)
  axial := p.axial
  rate_eq A := Real.sq_sqrt A.rate_nonneg
  on g x := ⟨_, p.act g x.mem⟩
  cross x y := ⟨_, p.ten x.mem y.mem⟩
  on_refl x := Region.ext ((W.pull r).act_id x.val)
  on_trans g h x := Region.ext ((W.pull r).act_seq g.up h.up x.val)
  dist_on g x y := W.dist_act _ x.val y.val
  dist_cross {A B} x x' y y' :=
    (congrArg (· ^ 2) (W.dist_act (r.zip A B) (x.val ⊗ᵍ y.val) _)).trans
      ((p.fits x.mem).center.dist_sq_ten (p.fits x'.mem).center _ _)
  on_prod g h x y := Region.ext ((W.pull r).act_par g.up h.up x.val y.val)
  on_swap x y := Region.ext ((W.pull r).act_swap x.val y.val)
  on_assoc x y z := Region.ext ((W.pull r).act_assoc x.val y.val z.val)
  on_anchor {A B} g t := Region.ext (by
    change _ ▷ᵍ ((p.line' _).slide 0 _).val = ((p.line' _).slide 0 _).val
    rw [slide, slide, D.act])
  cross_anchor A B t := Region.ext (by
    change _ ▷ᵍ (((p.line' _).slide 0 _).val ⊗ᵍ ((p.line' _).slide 0 _).val) =
      ((p.line' _).slide 0 _).val
    rw [slide, slide, slide, D.ten])
  control {A B} f {t u} h := Region.ext (by
    let x := ((p.line' A).slide 0 t).val
    let y := ((p.line' B).slide 0 u).val
    change _ ▷ᵍ _ ▷ᵍ (x ⊗ᵍ y) = _ ▷ᵍ (x ⊗ᵍ y)
    unfold x y
    rw [slide, slide]
    exact D.control f h)

/-- Return to ambient points. -/
def val (x : p.geo A) : W (r A) := Region.val x
lemma mem (x : p.geo A) : p.val x ∈ p.set A := Region.mem x

/-- Regional point as entropy state. -/
def pack (x : W (r A)) (hx : x ∈ p.set A) : p.geo A := ⟨x, hx⟩

@[simp] lemma val_pack (x : W (r A)) (hx) : p.val (p.pack x hx) = x := rfl

@[simp] lemma dist_val (x y : p.geo A) : dist (p.val x) (p.val y) = dist x y := rfl
lemma iso : Isometry (p.val (A := A)) := Isometry.of_dist_eq p.dist_val
lemma ext {x y : p.geo A} : p.val x = p.val y → x = y := fun h => p.iso.injective h
@[simp] lemma val_zero : p.val (0 : p.geo A) = 0 := rfl
@[simp] lemma size_val (x : p.geo A) : size (p.val x) = size x := rfl
@[simp] lemma pair_val (x y : p.geo A) : pair (p.val x) (p.val y) = pair x y := rfl

@[simp] lemma val_anchor (t) : p.val (anchor t : p.geo A) = D.line A t := p.slide A t

@[simp] lemma val_act (g : Gate A B) (x : p.geo A) :
    p.val (g.act x) = r.map g.up ▷ᵍ p.val x := rfl

@[simp] lemma val_ten (x : p.geo A) (y : p.geo B) :
    p.val (x ⊗ₑ y) = r.zip A B ▷ᵍ (p.val x ⊗ᵍ p.val y) := rfl

open Classical in
/-- Interpret as state if in region (else use zero). -/
def get (x : W (r A)) : p.geo A := if h : x ∈ p.set A then p.pack x h else 0

lemma val_get {x : W (r A)} (hx : x ∈ p.set A) : p.val (p.get x) = x := by simp [get, hx]

variable {F' : Frame} {W' : Web F'} [CompleteCat W']
variable {r' : Recode (frame s) F'} {D' : Anchors W' r' 1} (j : AnchorInc D' D)
variable (inside : ∀ {A : Reg s} {x : W' (r' A)}, D'.Fits x → j.i x ∈ p.set A)

include inside in
/-- Decode another anchored geometry mapping its fitting points into the region. -/
def decode : Decode D' p.geo where
  get x := p.get (j.i x)
  anchor A t := p.ext (by rw [j.line, p.val_get (p.line ..), p.val_anchor])
  act g x hx := p.ext (by rw [p.val_get (inside (hx.act g)), p.val_act,
    p.val_get (inside hx), j.act _ hx.center])
  ten hx hy := p.ext (by rw [p.val_get (inside (hx.ten hy)), p.val_ten, p.val_get (inside hx),
    p.val_get (inside hy), j.ten hx.center hy.center])
  dist hx hy := by
    rw [← p.dist_val, p.val_get (inside hx), p.val_get (inside hy),
      j.dist hx.center hy.center, inv_one, one_mul]

lemma val_decode {x : W' (r' A)} (hx : D'.Fits x) :
    p.val ((p.decode j inside).get x) = j.i x := p.val_get (inside hx)

end Pith

/-- Identity inclusion on anchored centers. -/
abbrev identity (D : Anchors W r 1) : AnchorInc D D where
  i x := x
  line _ _ := rfl
  dist _ _ := rfl
  act _ _ _ := rfl
  ten _ _ := rfl

end OAI.NumberTheory.HeckeWeil.Ent.Extract
