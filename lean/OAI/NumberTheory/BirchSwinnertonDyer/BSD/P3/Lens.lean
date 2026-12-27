module

public import OAI.NumberTheory.BirchSwinnertonDyer.Unary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs
public import Mathlib.Basic.Real.Basic

/-!
# Critical lenses for the unary binary slot calculus

A lens describes a slot together with its presentation on a *critical* wire.
We define evaluation of sections to lenses, including when the source has
different pole data off the support of the slot. This presentation, in the
simplest case of a unary real-valued system at offset zero, is useful for the
archimedean intervals and their sector masks. It also makes the computational
cost clear: a single crossing (wire inclusion followed by a binary projection).

Arrows such as `Lens.read` are defined regardless of hypotheses; their laws
only apply when hypotheses hold.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P2 Rect SharedCat

variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ]

/-- A critical slot, represented directly by the wire at `top`. -/
@[ext]
structure Lens (P : Type*) [AddCommGroup P] [Lattice P] [Mass P ℝ] where
  top : P
  depth : P
  nonneg : 0 ≤ depth
  mass_top : mass top = mass depth

namespace Lens

def base (S : Lens P) : P := S.top - S.depth

@[simp] lemma mass_base (S : Lens P) : mass S.base = 0 := by
  rw [base, map_sub, S.mass_top, sub_self]

/-- `x` is at most `top` on the support of `depth`. -/
def Fits (S : Lens P) (x : P) : Prop := (x - S.top)⁺ ⊓ S.depth = 0

/-- `x` is at most `base` on the support. -/
def Blind (S : Lens P) (x : P) : Prop := S.Fits (x + S.depth)

section Lattice

variable [IsOrderedAddMonoid P]
variable {S : Lens P} {x y : P}

lemma Fits.mono (h : S.Fits y) (hle : x ≤ y) : S.Fits x :=
  (inf_le_inf (posPart_mono (sub_le_sub_right hle _)) le_rfl |>.trans h.le).antisymm
    (le_inf (posPart_nonneg _) S.nonneg)

lemma fits_of_le (hle : x ≤ S.top) : S.Fits x := by
  rw [Fits, posPart_eq_zero.mpr (sub_nonpos.mpr hle), inf_eq_left.mpr S.nonneg]

lemma fits_top (S : Lens P) : S.Fits S.top := fits_of_le le_rfl

lemma Fits.sup (h : S.Fits x) (g : S.Fits y) : S.Fits (x ⊔ y) := by
  let : DistribLattice P := AddCommGroup.toDistribLattice P
  have e (a b : P) : (a ⊔ b)⁺ = a⁺ ⊔ b⁺ := by
    rw [posPart_def, posPart_def, posPart_def, sup_assoc, sup_assoc,
      sup_left_comm 0, sup_idem]
  unfold Fits at *
  rw [sup_sub, e, inf_sup_right, h, g, sup_idem]

lemma Blind.fits (h : S.Blind x) : S.Fits x :=
  Fits.mono h (le_add_of_nonneg_right S.nonneg)

lemma Blind.sup (h : S.Blind x) (g : S.Blind y) : S.Blind (x ⊔ y) := by
  rw [Blind, sup_add]; exact Fits.sup h g

omit [IsOrderedAddMonoid P] in
lemma Fits.blind_sub (h : S.Fits x) : S.Blind (x - S.depth) := by
  rwa [Blind, sub_add_cancel]

lemma Fits.tile (h : S.Fits y) (g : S.top ≤ y) : Tile S.base S.top (y - S.depth) y := by
  rw [Fits, posPart_eq_self.mpr (sub_nonneg.mpr g)] at h
  constructor
  · rw [← sub_eq_zero, inf_sub, base, sub_sub_sub_cancel_right, sub_sub_cancel,
      inf_comm, h]
  · rw [eq_comm, ← sub_eq_zero, sub_sup, sub_sub_cancel, h]

end Lattice

variable {C : Type*} [Category* C]

/-- Wire presenting the slot. -/
abbrev obj (S : Lens P) (W : P ⥤ C) := W.obj S.top

variable [Preadditive C]

section Pair

variable {X Y Z O : C} {i : X ⟶ Z} {j : Y ⟶ Z}

private lemma jointly_epi (h : Duo i j) {f g : Z ⟶ O}
    (h₁ : i ≫ f = i ≫ g) (h₂ : j ≫ f = j ≫ g) : f = g := by
  obtain ⟨p, q, h⟩ := h
  rw [← Category.id_comp f, ← Category.id_comp g, ← h.total, Preadditive.add_comp,
    Preadditive.add_comp]
  simp only [Category.assoc, h₁, h₂]

end Pair

/-- Summand projection in a bigger wire agreeing along the slot.
Its kernel is the wire with the slot depth subtracted. -/
def project (S : Lens P) (W : P ⥤ C) (y : P) : W.obj y ⟶ S.obj W :=
  Classical.epsilon fun p => ∀ h : S.top ≤ y, ∀ k : y - S.depth ≤ y,
    (W.go h ≫ p = 𝟙 _ ∧ W.go k ≫ p = 0)

/-- Read an arbitrary wire to the slot, by inclusion followed by projection.
Only specified when `x` fits the slot. -/
def read (S : Lens P) (W : P ⥤ C) (x : P) : W.obj x ⟶ S.obj W :=
  W.go le_sup_left ≫ S.project W (x ⊔ S.top)

variable {S : Lens P} {W : P ⥤ C} {x y z : P}

lemma read_eq_project (h : S.top ≤ y) : S.read W y = S.project W y := by
  have he : y ⊔ S.top = y := sup_eq_left.mpr h
  suffices ∀ z : P, z = y → ∀ k : y ≤ z, W.go k ≫ S.project W z = S.project W y from
    this _ he _
  rintro z rfl k
  simp

variable [IsOrderedAddMonoid P] (hW : Binary 0 W)
include hW

lemma duo (h : S.Fits y) (g : S.top ≤ y) :
    Duo (W.go g) (W.go (sub_le_self _ S.nonneg)) :=
  hW.duo (h.tile g) (by simp)

lemma project_spec (h : S.Fits y) (g : S.top ≤ y) :
    W.go g ≫ S.project W y = 𝟙 _ ∧ W.go (sub_le_self _ S.nonneg) ≫ S.project W y = 0 := by
  let P (p : W.obj y ⟶ S.obj W) := ∀ h : S.top ≤ y, ∀ k : y - S.depth ≤ y,
    (W.go h ≫ p = 𝟙 _ ∧ W.go k ≫ p = 0)
  have ex : ∃ p, P p := by
    obtain ⟨p, q, e⟩ := duo hW h g
    exact ⟨p, fun _ _ => ⟨e.ll, e.rl⟩⟩
  exact Classical.epsilon_spec ex g _

lemma go_project (h : S.Fits z) (g : S.top ≤ y) (k : y ≤ z) :
    W.go k ≫ S.project W z = S.project W y := by
  obtain ⟨l, r⟩ := project_spec hW (h.mono k) g
  obtain ⟨l', r'⟩ := project_spec hW h (g.trans k)
  apply jointly_epi (duo hW (h.mono k) g)
  · rw [l, W.go_go_assoc, l']
  · rw [r, W.go_go_assoc, W.go_via_assoc _ (sub_le_sub_right k _) (sub_le_self _ S.nonneg), r', comp_zero]

@[reassoc]
lemma go_read (h : S.Fits y) (g : x ≤ y) :
    W.go g ≫ S.read W y = S.read W x := by
  rw [read, read, W.go_go_assoc, W.go_via_assoc (x ⊔ S.top) le_sup_left (sup_le_sup g le_rfl),
    go_project hW (h.sup S.fits_top) le_sup_right]

lemma read_top (S : Lens P) : S.read W S.top = 𝟙 _ := by
  rw [read_eq_project le_rfl]
  simpa using (project_spec hW S.fits_top le_rfl).1

lemma read_zero (h : S.Blind x) : S.read W x = 0 := by
  let y := (x + S.depth) ⊔ S.top
  have hy : S.Fits y := Fits.sup h S.fits_top
  have g : x ≤ y - S.depth := le_sub_iff_add_le.mpr le_sup_left
  have k := sub_le_self y S.nonneg
  rw [← go_read hW hy (g.trans k), read_eq_project le_sup_right,
    W.go_via_assoc _ g k, (project_spec hW hy le_sup_right).2, comp_zero]

/-- A local factorization rule for the slot. -/
lemma factor (h : S.Fits y) (gx : x ≤ y) (gs : S.top ≤ y)
    {A : C} (f : W.obj y ⟶ A) (hf : W.go (sub_le_self _ S.nonneg) ≫ f = 0) :
    S.read W x ≫ W.go gs ≫ f = W.go gx ≫ f := by
  rw [← go_read hW h gx, Category.assoc]
  congr 1
  apply jointly_epi (duo hW h gs)
  · rw [go_read_assoc hW h, read_top hW, Category.id_comp]
  · rw [hf, go_read_assoc hW h, read_zero hW h.blind_sub, zero_comp]

end Lens

/-! ## Shifted arrows -/

namespace Lens

variable {C : Type*} [Category* C] [Preadditive C] [IsOrderedAddMonoid P]
variable {V W : P ⥤ C} {k : P}

/-- Read the result of a saturated natural transformation. Used when `x + k` fits. -/
def send (T : Lens P) (f : Sat V W k) (x : P) : V.obj x ⟶ T.obj W :=
  f.app x (x + k) le_rfl ≫ T.read W (x + k)

/-- Arrow on lenses. Used when `S.top + k` fits. -/
def act (S T : Lens P) (f : Sat V W k) : S.obj V ⟶ T.obj W :=
  T.send f S.top

variable {S T : Lens P} {x y : P}
variable (hV : Binary 0 V) (hW : Binary 0 W)
variable (f : Sat V W k)

include hW

@[reassoc]
lemma send_eq (g : x + k ≤ y) (h : T.Fits y) :
    T.send f x = f.app x y g ≫ T.read W y := by
  rw [send, ← go_read hW h g]
  exact f.post_assoc le_rfl (homOfLE g) _

@[reassoc]
lemma go_send (g : x ≤ y) (h : T.Fits (y + k)) :
    V.go g ≫ T.send f y = T.send f x := by
  rw [send_eq hW f (add_le_add_left g k) h]
  exact f.pre_assoc (homOfLE g) le_rfl _

/-- Along the target slot support, the shifted endpoints are below the target endpoints. -/
structure CanAct (S T : Lens P) (k : P) : Prop where
  fits : T.Fits (S.top + k)
  blind : T.Blind (S.base + k)

include hV

/-- Compare via `S` when the upper (resp. lower) shifted endpoint fits (resp. is blind to)
the target. -/
@[reassoc]
lemma read_act (h : S.CanAct T k) (hs : S.Fits x)
    (ht : T.Fits (x + k)) (b : T.Blind (x - S.depth + k)) :
    S.read V x ≫ S.act T f = T.send f x := by
  let y := x ⊔ S.top
  have hty : T.Fits (y + k) := by
    rw [show y = _ from rfl, sup_add]
    exact ht.sup h.fits
  have hby : T.Blind (y - S.depth + k) := by
    rw [show y = _ from rfl, sup_sub, sup_add]
    exact b.sup h.blind
  rw [act, ← go_send hW f le_sup_right hty,
    ← go_send hW f le_sup_left hty]
  apply factor hV (hs.sup S.fits_top)
  rw [go_send hW f _ hty, send, read_zero hW hby, comp_zero]

omit hV

/-- The case of an identity Sat. -/
@[reassoc]
lemma read_read (h : T.Fits S.top) (b : T.Blind S.base)
    (hs : S.Fits x) (ht : T.Fits x) (bx : T.Blind (x - S.depth)) :
    S.read W x ≫ T.read W S.top = T.read W x := by
  let y := x ⊔ S.top
  have hty : T.Fits y := ht.sup h
  have hby : T.Blind (y - S.depth) := by
    rw [show y = _ from rfl, sup_sub]
    exact bx.sup b
  rw [← go_read hW hty le_sup_right, ← go_read hW hty le_sup_left]
  apply factor hW (hs.sup S.fits_top)
  rw [go_read hW hty, read_zero hW hby]

end Lens

/-! ## Arbitrary presentations -/

namespace Lens

variable {C : Type*} [Category* C] [Preadditive C] [IsOrderedAddMonoid P]
variable {W : P ⥤ C} {x y : P}

/-- `x` agrees with the top on the support. -/
structure Matches (S : Lens P) (x : P) : Prop where
  fits : S.Fits x
  reverse : (S.top - x)⁺ ⊓ S.depth = 0

/-- A change of critical representative (assume `Matches` for laws). -/
def present (S : Lens P) (x : P) (h : mass x = mass S.depth) : Lens P :=
  ⟨x, S.depth, S.nonneg, h⟩

variable {S : Lens P}

/-- At any critical representative, read is an isomorphism; its inverse is itself a read. -/
def readIso (hW : Binary 0 W) (h : S.Matches x) (hx : mass x = mass S.depth) :
    W.obj x ≅ S.obj W := by
  let T := S.present x hx
  have ht : T.Fits S.top := h.reverse
  have hs : S.Fits T.top := h.fits
  exact
    { hom := S.read W x
      inv := T.read W S.top
      hom_inv_id := (read_read hW ht ht.blind_sub hs T.fits_top
        T.fits_top.blind_sub).trans (read_top hW T)
      inv_hom_id := (read_read hW hs hs.blind_sub ht S.fits_top
        S.fits_top.blind_sub).trans (read_top hW S) }

@[simp] lemma readIso_hom (hW : Binary 0 W) (h : S.Matches x) (hx) :
    (readIso hW h hx).hom = S.read W x := rfl

lemma readIso_inv (hW : Binary 0 W) (h : S.Matches x) (hx) :
    (readIso hW h hx).inv = (S.present x hx).read W S.top := rfl

omit [Mass P ℝ] in
private lemma ortho {x d c : P} (hd : 0 ≤ d)
    (h : x⁺ ⊓ c = 0) (g : d ⊓ c = 0) : (x + d)⁺ ⊓ c = 0 := by
  have l : (x + d)⁺ ≤ x⁺ + d :=
    sup_le (add_le_add_left (le_posPart x) _) (add_nonneg (posPart_nonneg x) hd)
  have lx : (x + d)⁺ ⊓ c ≤ d := calc
    _ ≤ (x⁺ + d) ⊓ (c + d) := inf_le_inf l (le_add_of_nonneg_right hd)
    _ = d := by rw [← inf_add, h, zero_add]
  exact ((le_inf lx inf_le_right).trans g.le).antisymm
    (le_inf (posPart_nonneg _) (g.ge.trans inf_le_right))

lemma Matches.sub (h : S.Matches x) {d : P} (hd : 0 ≤ d) (disj : d ⊓ S.depth = 0) :
    S.Matches (x - d) := by
  refine ⟨h.fits.mono (sub_le_self _ hd), ?_⟩
  rw [sub_sub_eq_add_sub]
  rw [add_comm, add_sub_assoc, add_comm]
  exact ortho hd h.reverse disj

lemma Matches.add (h : S.Matches x) {d : P} (hd : 0 ≤ d) (disj : d ⊓ S.depth = 0) :
    S.Matches (x + d) := by
  constructor
  · rw [Fits, add_comm, add_sub_assoc, add_comm]
    exact ortho hd h.fits disj
  · refine ((inf_le_inf ?_ le_rfl).trans h.reverse.le).antisymm
      (le_inf (posPart_nonneg _) S.nonneg)
    exact posPart_mono (sub_le_sub_left (le_add_of_nonneg_right hd) _)

/-- Data for reading two complementary slots from one wire. -/
structure Cover (S T : Lens P) (x : P) : Prop where
  left : S.Matches x
  right : T.Matches x
  disj : T.depth ⊓ S.depth = 0
  mass_eq : mass (x - T.depth) = mass S.depth

namespace Cover

variable {T : Lens P}

omit [IsOrderedAddMonoid P] in
lemma flip (h : S.Cover T x) : T.Cover S x := by
  refine ⟨h.right, h.left, (inf_comm _ _).trans h.disj, ?_⟩
  rw [map_sub, ← h.mass_eq, map_sub, sub_sub_cancel]

/-- A critical presentation of the left lens. -/
def piece (h : S.Cover T x) : Lens P := S.present _ h.mass_eq

/-- Include the left slot into the common wire. -/
def inc (h : S.Cover T x) (W : P ⥤ C) : S.obj W ⟶ W.obj x :=
  h.piece.read W S.top ≫ W.go (show h.piece.top ≤ x from sub_le_self _ T.nonneg)

lemma matches_piece (h : S.Cover T x) : S.Matches (x - T.depth) :=
  h.left.sub T.nonneg h.disj

variable (hW : Binary 0 W)
include hW

lemma go_inc (h : S.Cover T x) :
    S.read W (x - T.depth) ≫ h.inc W = W.go (sub_le_self _ T.nonneg) :=
  (readIso hW h.matches_piece h.mass_eq).hom_inv_id_assoc _

lemma inc_read (h : S.Cover T x) :
    h.inc W ≫ S.read W x = 𝟙 _ := by
  rw [inc, Category.assoc, go_read hW h.left.fits]
  exact (readIso hW h.matches_piece h.mass_eq).inv_hom_id

omit hW [IsOrderedAddMonoid P] in
lemma zero_piece (h : S.Cover T x) : T.Blind h.piece.top := h.right.fits.blind_sub

lemma inc_other (h : S.Cover T x) :
    h.inc W ≫ T.read W x = 0 := by
  rw [inc, Category.assoc, go_read hW h.right.fits, read_zero hW h.zero_piece, comp_zero]

/-- Complementary reads are biproduct projections. -/
lemma sums (h : S.Cover T x) :
    Sums (h.inc W) (h.flip.inc W) (S.read W x) (T.read W x) := by
  refine ⟨inc_read hW h, inc_other hW h, inc_other hW h.flip, inc_read hW h.flip, ?_⟩
  have d : Duo (W.go (sub_le_self x T.nonneg)) (W.go (sub_le_self x S.nonneg)) := by
    -- Use the binary split attached to the left critical presentation.
    apply duo hW (S := h.piece) _ (sub_le_self _ T.nonneg)
    show (x - (x - T.depth))⁺ ⊓ S.depth = 0
    rw [sub_sub_cancel, posPart_eq_self.mpr T.nonneg]
    exact h.disj
  apply jointly_epi d
  · rw [Preadditive.comp_add, Category.comp_id, go_read_assoc hW h.left.fits,
      go_read_assoc hW h.right.fits, read_zero hW h.right.fits.blind_sub, zero_comp, add_zero]
    exact go_inc hW h
  · rw [Preadditive.comp_add, Category.comp_id, go_read_assoc hW h.left.fits,
      go_read_assoc hW h.right.fits, read_zero hW h.left.fits.blind_sub, zero_comp, zero_add]
    exact go_inc hW h.flip

end Cover

/-- A lens is matched by any wire wider than it and agreeing on its support.
The read is split epic with explicit kernel. -/
lemma read_ses [Flexible P] (hW : Binary 0 W) (h : S.Matches x) (hw : mass S.depth ≤ mass x) :
    Ses (W.go (sub_le_self x S.nonneg)) (S.read W x) := by
  obtain ⟨d, hd, hm, hd'⟩ :=
    Flexible.fresh S.depth S.nonneg (mass x - mass S.depth) (sub_nonneg.mpr hw)
  let T : Lens P := ⟨x - S.depth, d, hd, by rw [map_sub, hm]⟩
  have c : T.Cover S x :=
    { left := {
        fits := by
          show (x - (x - S.depth))⁺ ⊓ d = 0
          rw [sub_sub_cancel, posPart_eq_self.mpr S.nonneg, hd']
        reverse := by
          rw [posPart_eq_zero.mpr (sub_nonpos.mpr (sub_le_self _ S.nonneg)), inf_eq_left.mpr hd] }
      right := h
      disj := hd'
      mass_eq := T.mass_top }
  refine ⟨c.flip.inc W, T.read W x, ?_⟩
  have e : c.inc W = W.go (sub_le_self x S.nonneg) := by
    have hc := c.go_inc hW
    rwa [read_top hW T, Category.id_comp] at hc
  rw [← e]
  exact c.sums hW

lemma go_splitMono [Flexible P] (hW : Binary 0 W) (h : x ≤ y) :
    IsSplitMono (W.go h) := by
  rcases le_total (mass x) 0 with hn | hn
  · exact ⟨⟨⟨0, (hW.zero x (by simpa using hn)).eq_of_src _ _⟩⟩⟩
  obtain ⟨d, hd, hm, hdis⟩ := Flexible.fresh (y - x) (sub_nonneg.mpr h) _ hn
  let T : Lens P := ⟨x, d, hd, hm.symm⟩
  have hT : T.Fits y := by
    rw [Fits, posPart_eq_self.mpr (sub_nonneg.mpr h)]
    exact hdis
  exact ⟨⟨⟨T.read W y, (go_read hW hT h).trans (read_top hW T)⟩⟩⟩

lemma read_splitMono [Flexible P] (hW : Binary 0 W) (h : S.Matches x)
    (hw : mass x ≤ mass S.depth) :
    IsSplitMono (S.read W x) := by
  obtain ⟨d, hd, hm, hd'⟩ :=
    Flexible.fresh S.depth S.nonneg (mass S.depth - mass x) (sub_nonneg.mpr hw)
  have hm' : mass (x + d) = mass S.depth := by rw [map_add, hm, add_sub_cancel]
  have m := h.add hd ((inf_comm _ _).trans hd')
  rw [← go_read hW m.fits (le_add_of_nonneg_right hd), ← readIso_hom hW m hm']
  have := go_splitMono hW (show x ≤ x + d from le_add_of_nonneg_right hd)
  infer_instance

end Lens

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
