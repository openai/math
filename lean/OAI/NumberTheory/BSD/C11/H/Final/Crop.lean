module

public import OAI.NumberTheory.BSD.C11.H.Final.Scene
public import OAI.NumberTheory.BSD.C11.H.Final.Folios
public import OAI.NumberTheory.BSD.C11.H.ForwardRep
public import OAI.NumberTheory.BSD.C06.Lex.Push
public import OAI.NumberTheory.BSD.Cat.IsoLink
public import OAI.NumberTheory.BSD.C11.C.Lift.Restriction
public import OAI.NumberTheory.BSD.C12.Action.Slice
import OAI.NumberTheory.BSD.C06.Split.LabelAction
import OAI.NumberTheory.BSD.C12.Amp.Site
import OAI.NumberTheory.BSD.C09.Chart.Split
import OAI.NumberTheory.BSD.C06.XP.Slice
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.C06.LexCut.Pre
import OAI.NumberTheory.BSD.C12.Recover.Aligned
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel
import OAI.NumberTheory.BSD.C11.F.Resolve.Chart
import OAI.NumberTheory.BSD.C11.F.Resolve.Map

/-!
# Camera before focusing

A pair of TapeLeaf realizations as on a scene, before conditioning on
calibration events. The "loft" supplies the site geometry and theta
splitting from a decomposition of rows. Given compatible unary and
binary TapeLeafs and calibration, we obtain such a camera (`exists_ready`).

# Conditioning a realization

For a proper representation (with a label acting) one can slice on any
event. This uses propagation of integrality from the base to the whole
representation. The resulting representation windows depend only on
the input windows (and the sliced cut, which is generic). A theta
score reading restricts. This gives `Camera.Ready.focus`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

section

namespace OAI.NumberTheory.BSD.C11.Focus

open ShaFiniteness Stage Obj Palette
open AG (Line)

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {R : (sheets X).Domain} {T : (sheets Y).Domain} {S : LexChart}
variable {α : Type} [MeasurableSpace α]
variable {D : ColumnChart X} {E : ColumnChart Y} {F : LexMod S C}
variable {A : F.Rep R} {B : F.Rep T}
variable {i : F.base ⟶ₒ X} {p : X ⟶ₒ F.base} {x : Label F.base.Cut α}

variable {r : R ≤ D.chart.domain}

lemma Proper.rebase
    (h : Proper (D.chart.windows r) A i p x)
    (t : T ≤ E.chart.domain) (e : X ≅ₒ Y)
    (hf : D.Forward E e.toLink)
    (hk : (LexMod.Link.id F).relRep e.toLink A B) :
    Proper (E.chart.windows t) B (e.hom ∘ₒ i) (p ∘ₒ e.symm.hom) x where
  valid := h.valid.forward t hf hk
  incl := by
    refine hf.integral t (hk _) (e.toLink.rel_full_one ..) ?_ h.incl
    change e.hom ∘ₒ i ∘ₒ (Iso.refl F.base).symm.hom = _
    simp
  proj := hf.integral t (e.toLink.rel_full_one ..) (hk _) rfl h.proj
  cells s := hf.integral t (hk _) (hk _) (AddFun.Link.id_map _) (h.cells s)

lemma Reads.rebase [Nonempty α] {L : Line S.X} {g : α → ℝ}
    (h : Reads (D.chart.windows r) A x L g)
    (t : T ≤ E.chart.domain) (e : X ≅ₒ Y)
    (hf : D.CallForward E e.toLink)
    (hk : (LexMod.Link.id F).relRep e.toLink A B) :
    Reads (E.chart.windows t) B x L g :=
  Degree.Resolved.forward h (hf.windows r t (hk _))
    (fun _ _ => (AddFun.Link.id_cut _).symm) (fun _ => congrArg HeckeWeil.AR.len (AddFun.Link.id_cut _))

end OAI.NumberTheory.BSD.C11.Focus

namespace OAI.NumberTheory.BSD.C11.Focus

open ShaFiniteness Stage Obj AG
open scoped Quaternion TapeFast

variable {C : Stage} [C.Full] [C.Tensor] {X : C.Obj}
variable {a : ℕ}

structure Camera (s : StageSet a) (X : C.Obj) where
  F : LexMod s.S C
  H : LexMod s.T C
  xp : LexMod.XP₂ s.p s.q F F H
  x : Label F.base.Cut (Tape (BasisRow a))
  y : Label H.base.Cut (Tape (BasisRow a ⊕ BasisRow a))
  e : F.base ≅ₒ X

namespace Camera

variable {s : StageSet a} (c : Camera s X)

def e₂ : c.H.base ≅ₒ X ⊗ₒ X := c.xp.base.trans (c.e.tens c.e)

abbrev Cal := Calibration a X (c.x.iso c.e) (c.y.iso c.e₂)

variable {ι : Type} [Fintype ι]

def bar (p : ℍ → QCol ι) (z z' : ℍ) : QCol (ι ⊕ ι) :=
  Matrix.fromRows (p z) (p z')

structure Ready (k : C.Scalars Kalg)
    (D : QColumn ι X) (E : QColumn (ι ⊕ ι) (X ⊗ₒ X))
    (p : ℍ → QCol ι) : Prop where
  zero : p 0 = 0
  rotate (z q i j) : p (z * q) i j = p z i j * q
  cal : Nonempty c.Cal
  exact : c.F.Exact
  linear : c.F.IsLinear k
  act : c.F.Act c.x
  exact₂ : c.H.Exact
  linear₂ : c.H.IsLinear k
  act₂ : c.H.Act c.y
  unary : ∃ A, ∀ z,
    Proper (D.win.probe (p z)) A c.e.hom c.e.symm.hom c.x ∧
    ∀ t, Reads (D.win.probe (p z)) A c.x (s.theta t)
      (tapeScore (fun _ => z) t)
  pair : ∃ B, ∀ z z',
    Proper (E.win.probe (bar p z z')) B c.e₂.hom c.e₂.symm.hom c.y ∧
    ∀ t t', Reads (E.win.probe (bar p z z')) B c.y (s.theta₂ t t')
      (tapeScore (Sum.elim (fun _ => z) (fun _ => z')) (Sum.elim t t'))

end Camera
end OAI.NumberTheory.BSD.C11.Focus

namespace OAI.NumberTheory.BSD.C11.Focus

open AG AuxGeom

abbrev WindowRow (a : ℕ) := BasisRow a × Fin 2
abbrev WindowPair (a : ℕ) := (BasisRow a ⊕ BasisRow a) × Fin 2

structure Loft (a : ℕ) where
  p : Map (pow (WindowPair a)) (pow (WindowRow a))
  q : Map (pow (WindowPair a)) (pow (WindowRow a))
  geom : LexMod.ProductOK₂ Kalg p.hom q.hom
  sum (t t' : Block a) : Map.row (front (Sum.elim t t')) =
    (Map.row (front t)).comp p + (Map.row (front t')).comp q

namespace Loft

variable {a : ℕ} (l : Loft a)

@[implicit_reducible]
def stage : StageSet a where
  S := powChart (WindowRow a)
  T := powChart (WindowPair a)
  marks i := (Map.proj (i, 0)).raw
  p := l.p.hom
  q := l.q.hom
  geometry := l.geom
  lines := by
    obtain ⟨_, _, _, hs, _⟩ := l.geom
    exact Line.Setup.Good.hasLines (hs false)
  lines₂ := by
    obtain ⟨_, _, _, _, hs⟩ := l.geom
    exact hs.hasLines

private def send (ι : Type) :
    Map (pow ι) M →+ Hom (powChart ι).X (Curve auxCurve) where
  toFun := Map.raw
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma x (t) : l.stage.x t = (Map.row (front t)).raw := by
  change _ = send _ _
  rw [Map.row, Fintype.sum_prod_type, map_sum]
  simp only [Fin.sum_univ_two, front, Fin.isValue, ↓reduceIte, one_ne_zero, zero_smul,
    add_zero, map_zsmul]
  rfl

lemma theta (t) : l.stage.theta t = frontLine t := by
  rw [StageSet.theta, x]
  rfl

lemma theta₂ (t t') : l.stage.theta₂ t t' = frontLine (Sum.elim t t') := by
  rw [StageSet.theta₂, StageSet.x₂, x, x, frontLine, l.sum]
  rfl

end Loft
end OAI.NumberTheory.BSD.C11.Focus

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage Obj Focus AG AuxGeom
open scoped Quaternion TapeFast

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {k : C.Scalars Kalg}

namespace TapeLeaf.Good

variable {ι : Type} [Fintype ι] {D : QColumn (ι × Fin 2) X}
variable {φ : TapeLeaf D} (h : φ.Good k)
include h

lemma proper (z) : Proper (D.win.probe (col1 z)) φ.rep
    φ.g.gaugeBase.hom φ.g.gaugeBase.symm.hom φ.x where
  valid := (h.framed _).valid
  incl := (h.framed _).base.hom
  proj := (h.framed _).base.symm_hom
  cells s := (Chart.splits_iff ..).mp (h.splits z s)

lemma reads (z t) : Reads (D.win.probe (col1 z)) φ.rep φ.x (frontLine t) (tapeScore z t) :=
  h.pos t z

lemma rebase {κ : Type} [Fintype κ] {E : QColumn κ Y} (e : X ≅ₒ Y)
    (h₀ : D.domain.Forward E.domain e.toLink) :
    ∃ B, ∀ z z', (D.probe (col1 z)).CallForward (E.probe z') e.toLink →
      Proper (E.win.probe z') B (φ.g.gaugeBase.trans e).hom
        (φ.g.gaugeBase.trans e).symm.hom φ.x ∧
      ∀ t, Reads (E.win.probe z') B φ.x (frontLine t) (tapeScore z t) := by
  let l := LexMod.Link.id φ.g.F
  refine ⟨φ.rep.forward l h₀, fun z z' hf => ?_⟩
  rw [E.probe_win]
  constructor
  · have hh := h.proper z
    rw [D.probe_win] at hh
    rw [Iso.symm_trans]
    exact hh.rebase _ e hf.forward (φ.rep.rel_forward l h₀)
  · intro t
    have hh := h.reads z t
    rw [D.probe_win] at hh
    exact hh.rebase _ e hf (φ.rep.rel_forward l h₀)

end TapeLeaf.Good

namespace Focus.Loft

variable [C.Tensor] {a : ℕ}

def probe (a : ℕ) (z : ℍ) : QCol (WindowRow a) :=
  col1 (fun _ => z)

lemma probe_zero : probe a 0 = 0 := by
  ext i j : 1
  simp [probe, col1]

lemma probe_rotate (z q : ℍ) (i : WindowRow a) (j : Unit) :
    probe a (z * q) i j = probe a z i j * q := by
  simp [probe, col1]

variable {D : QColumn (WindowRow a) X} {E : QColumn (WindowPair a) Y}
variable {φ : TapeLeaf D} {ψ : TapeLeaf E}

/-- From the unary and binary page, after rebasing the binary column
to one on the actual tensor carrier. -/
theorem exists_ready (l : Loft a) (hu : φ.Good k) (hv : ψ.Good k)
    (B : QColumn (WindowRow a ⊕ WindowRow a) (X ⊗ₒ X))
    (e : Y ≅ₒ X ⊗ₒ X)
    (he : ∀ z z',
      (E.probe (col1 (Sum.elim (fun _ => z) (fun _ => z')))).CallForward
        (B.probe (Camera.bar (probe a) z z')) e.toLink)
    (hc : Nonempty (Calibration a X φ.page (ψ.page.iso e)))
    (xp : LexMod.XP₂ l.p.hom l.q.hom φ.g.F φ.g.F ψ.g.F)
    (hb : xp.base.trans (φ.g.gaugeBase.tens φ.g.gaugeBase) =
      ψ.g.gaugeBase.trans e) :
    ∃ c : Camera l.stage X, c.Ready k D B (probe a) := by
  let c : Camera l.stage X :=
    { F := φ.g.F
      H := ψ.g.F
      xp := xp
      x := φ.x
      y := ψ.x
      e := φ.g.gaugeBase }
  have hb' : c.e₂ = ψ.g.gaugeBase.trans e := hb
  refine ⟨c, probe_zero, probe_rotate, ?_,
    hu.good.exact, hu.good.linear, hu.act, hv.good.exact, hv.good.linear, hv.act, ?_, ?_⟩
  · unfold Camera.Cal
    rw [hb', Label.iso_trans]
    exact hc
  · refine ⟨φ.rep, fun z => ⟨hu.proper _, fun t => ?_⟩⟩
    rw [l.theta]
    exact hu.reads _ _
  · obtain ⟨A, hA⟩ := hv.rebase (E := B) e (he 0 0).forward.domain
    refine ⟨A, fun z z' => ?_⟩
    obtain ⟨h, h'⟩ := hA _ _ (he z z')
    rw [hb']
    refine ⟨h, fun t t' => ?_⟩
    rw [l.theta₂]
    exact h' _

end Focus.Loft
end OAI.NumberTheory.BSD.C11

end

/-! ## Conditioning a realization -/

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage

namespace LexMod.Rep

variable {S : LexChart} {G : Stage} [G.Full] {P : Palette G} {R : P.Domain}
variable {F : LexMod S G} {A : F.Rep R} {D : Chart P} {h : R ≤ D.domain}

variable {e : F.Hom F}

abbrev slice (A : F.Rep R) (e : F.Hom F) (hr : A.Reg e.fixed) : e.slice.Rep R :=
  A.sub e.fixed hr

lemma reg_fixed (he : e.Idem)
    (hi : ∀ U, (D.windows h).Integral (A.obj U).expr (A.obj U).expr (e.app U))
    (heq : D.domain ≤ R) :
    A.Reg e.fixed := by
  intro U
  rw [he.fixed_obj]
  apply heq
  exact (D.reg_window h (A.obj U) _).mp (hi U).reg_range

lemma satMono_sliceIncl (h : R ≤ D.domain) (hr : A.Reg e.fixed) (U) :
    (D.windows h).SatMono ((A.slice e hr).obj U).expr (A.obj U).expr (e.sliceIncl.app U) :=
  A.satMono_incl e.fixed h hr U

lemma strictEpi_sliceProj (he : e.Idem) (hr : A.Reg e.fixed) {U}
    (hi : (D.windows h).Integral (A.obj U).expr (A.obj U).expr (e.app U)) :
    (D.windows h).StrictEpi (A.obj U).expr ((A.slice e hr).obj U).expr (he.sliceProj.app U) := by
  have hi' := satMono_sliceIncl h hr U
  exact .of_comp (by rw [he.sliceProj_sliceIncl_app]; exact Chart.strictEpi_id ..)
    (hi'.integral_comp.mp hi) hi'.integral

lemma Valid.slice (ha : A.Valid (D.windows h)) (he : e.Idem)
    (hi : ∀ U, (D.windows h).Integral (A.obj U).expr (A.obj U).expr (e.app U))
    (hr : A.Reg e.fixed) :
    (A.slice e hr).Valid (D.windows h) where
  integral := ha.sub_integral e.fixed hr
  satMono := ha.sub_satMono e.fixed hr
  strictEpi U V _ hf := by
    apply (strictEpi_sliceProj he hr (hi U)).strictEpi_comp.mp
    rw [← Hom.naturality]
    exact (strictEpi_sliceProj he hr (hi V)).comp (ha.strictEpi U V hf)

end LexMod.Rep
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C11.Focus

open ShaFiniteness ShaFiniteness.Stage Palette LexMod MeasureTheory
open Filter

variable {C : Stage} [C.Full] {X : C.Obj} {S : LexChart}
variable {R : (sheets X).Domain} {F : LexMod S C}
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
variable {A : F.Rep R} {x : Label F.base.Cut α}
variable {i : F.base ⟶ₒ X} {p : X ⟶ₒ F.base}

section

variable {D : Chart R.palette}

lemma Proper.map (h : Proper D A i p x) {f : α → β} (hf : Measurable f) :
    Proper D A i p (x.map f) where
  valid := h.valid
  incl := h.incl
  proj := h.proj
  cells :=
    (show x.All (fun q => D.Integral A.base.expr A.base.expr q.proj) from h.cells).map hf

lemma Reads.map [Nonempty α] [Nonempty β] {L g} (h : Reads D A x L g)
    (hx : F.Act x) (hr : F.HomRank)
    {f : α → β} (hf : Measurable f) {g' : β → ℝ} (hg : Measurable g')
    (he : g' ∘ f =ᵐ[x.mass] g) :
    Reads D A (x.map f) L g' := by
  unfold Reads at *
  rw [hx.label_map hr hf]
  exact (h.congr ((hx.label_mass_ac hr _).ae_le he.symm)).map hf hg

end

/-- Amplification properties needed to restrict to events. -/
structure CanCrop (F : LexMod S C) : Prop where
  rank : F.HomRank
  integral {X : C.Obj} {D : ColumnChart X}
    {R : (sheets X).Domain} (h : D.chart.domain = R)
    {A : F.Rep R} (hA : A.Valid (D.chart.windows h.ge))
    (e : F.Hom F) (h₀ : (D.chart.windows h.ge).Integral A.base.expr A.base.expr e.base) (U) :
    (D.chart.windows h.ge).Integral (A.obj U).expr (A.obj U).expr (e.app U)

variable {D : ColumnChart X} (hr : D.chart.domain = R)

lemma Proper.integral_projector (h : Proper (D.chart.windows hr.ge) A i p x)
    (c : CanCrop F) (hx : F.Act x) (s : Set α) (U) :
    (D.chart.windows hr.ge).Integral (A.obj U).expr (A.obj U).expr
      ((F.projector x s).app U) :=
  c.integral hr h.valid _ (by rw [hx.projector_base]; exact h.cells s) U

lemma Proper.reg_fixed (h : Proper (D.chart.windows hr.ge) A i p x)
    (c : CanCrop F) (hx : F.Act x) (s : Set α) :
    A.Reg (F.projector x s).fixed :=
  Rep.reg_fixed (hx.idem c.rank s) (h.integral_projector hr c hx s) hr.le

lemma Proper.slice (h : Proper (D.chart.windows hr.ge) A i p x)
    (c : CanCrop F) (hx : F.Act x) {s : Set α} (hs : A.Reg (F.projector x s).fixed) :
    Proper (D.chart.windows hr.ge) (A.slice _ hs)
      (i ∘ₒ (F.projector x s).sliceIncl.base)
      ((hx.idem c.rank s).sliceProj.base ∘ₒ p)
      (F.sublabel x s) where
  valid := h.valid.slice (hx.idem c.rank s) (h.integral_projector hr c hx s) hs
  incl := h.incl.comp (Rep.satMono_sliceIncl hr.ge hs _).integral
  proj := (Rep.strictEpi_sliceProj (hx.idem c.rank s) hs
    (h.integral_projector hr c hx s _)).integral.comp h.proj
  cells t := by
    have hi : (D.chart.windows hr.ge).SatMono (A.slice _ hs).base.expr A.base.expr
        (F.projector x s).sliceIncl.base := Rep.satMono_sliceIncl hr.ge hs _
    apply hi.integral_comp.mp
    rw [(hx.intertwines_sliceIncl c.rank s).square t]
    exact (h.cells t).comp hi.integral

lemma Reads.slice [Nonempty α] {L g} (h : Reads (D.chart.windows hr.ge) A x L g)
    (hx : F.Act x) (hf : F.HomRank) {s : Set α} (hs : A.Reg (F.projector x s).fixed) :
    Reads (D.chart.windows hr.ge) (A.slice _ hs) (F.sublabel x s) L g :=
  (Rep.satMono_sliceIncl hr.ge hs _).resolved (hx.intertwines_sliceIncl_app hf s _)
    (hx.range_sliceIncl hf s _) h

section

variable {ι : Type} [Fintype ι] {Q : QColumn ι X} {z : QCol ι}
variable {A : F.Rep Q.domain}

lemma Proper.reg_probe (h : Proper (Q.win.probe z) A i p x)
    (c : CanCrop F) (hx : F.Act x) (s : Set α) :
    A.Reg (F.projector x s).fixed := by
  rw [Q.probe_win] at h
  exact h.reg_fixed (Q.domain_probe z) c hx s

lemma Proper.crop (h : Proper (Q.win.probe z) A i p x)
    (c : CanCrop F) (hx : F.Act x) {s : Set α} (hs : A.Reg (F.projector x s).fixed)
    {f : α → β} (hf : Measurable f) :
    Proper (Q.win.probe z) (A.slice _ hs)
      (i ∘ₒ (F.projector x s).sliceIncl.base)
      ((hx.idem c.rank s).sliceProj.base ∘ₒ p)
      ((F.sublabel x s).map f) := by
  rw [Q.probe_win] at h ⊢
  exact (h.slice (Q.domain_probe z) c hx hs).map hf

lemma Reads.crop [Nonempty α] [Nonempty β] {L g} (h : Reads (Q.win.probe z) A x L g)
    (c : CanCrop F) (hx : F.Act x)
    {s : Set α} (hs : A.Reg (F.projector x s).fixed) (hm : MeasurableSet s)
    {f : α → β} (hf : Measurable f) {g' : β → ℝ} (hg : Measurable g')
    (he : ∀ᵐ w ∂x.mass, w ∈ s → g' (f w) = g w) :
    Reads (Q.win.probe z) (A.slice _ hs) ((F.sublabel x s).map f) L g' := by
  rw [Q.probe_win] at h ⊢
  refine (h.slice (Q.domain_probe z) hx c.rank hs).map (hx.slice c.rank s)
    (hx.slice_homRank c.rank s) hf hg ?_
  rw [hx.mass_sublabel c.rank]
  exact (ae_restrict_iff' hm).mpr he

end

end OAI.NumberTheory.BSD.C11.Focus

/-! ## Cropping external product scenes -/

namespace OAI.NumberTheory.BSD.C11.Focus.Camera

open ShaFiniteness Stage Obj
open scoped Quaternion TapeFast

variable {C : Stage}

section

variable [C.Tensor] {X A B A' B' : C.Obj}

private lemma tens_comm (e : A ≅ₒ X) (d : B ≅ₒ A ⊗ₒ A)
    {p : A ⟶ₒ A} {q : B ⟶ₒ B} {r : X ⟶ₒ X}
    (hp : e.hom ∘ₒ p = r ∘ₒ e.hom)
    (hq : (d.trans (e.tens e)).hom ∘ₒ q = (r ⊗ₕ r) ∘ₒ (d.trans (e.tens e)).hom) :
    d.hom ∘ₒ q = (p ⊗ₕ p) ∘ₒ d.hom := by
  apply (Hom.cancel_left (e.tens e).injective).mp
  rw [← Hom.assoc, ← Iso.trans_hom, hq, Iso.trans_hom, ← Hom.assoc,
    ← Hom.assoc (e.tens e).hom, Iso.tens_hom,
    Hom.tens_comp_tens, Hom.tens_comp_tens, hp]

private lemma tens_up (e : A ≅ₒ X) (d : B ≅ₒ A ⊗ₒ A) (d' : B' ≅ₒ A' ⊗ₒ A')
    {p : A' ⟶ₒ A} {q : B' ⟶ₒ B} (h : d.hom ∘ₒ q = (p ⊗ₕ p) ∘ₒ d'.hom) :
    ((e.hom ∘ₒ p) ⊗ₕ (e.hom ∘ₒ p)) ∘ₒ d'.hom = (d.trans (e.tens e)).hom ∘ₒ q := by
  rw [← Hom.tens_comp_tens, Hom.assoc, ← h, Iso.trans_hom, Iso.tens_hom,
    Hom.assoc]

private lemma tens_down (e : A ≅ₒ X) (d : B ≅ₒ A ⊗ₒ A) (d' : B' ≅ₒ A' ⊗ₒ A')
    {p : A ⟶ₒ A'} {q : B ⟶ₒ B'} (h : d'.hom ∘ₒ q = (p ⊗ₕ p) ∘ₒ d.hom) :
    d'.symm.hom ∘ₒ ((p ∘ₒ e.symm.hom) ⊗ₕ (p ∘ₒ e.symm.hom)) =
      q ∘ₒ (d.trans (e.tens e)).symm.hom := by
  apply (Hom.cancel_left d'.injective).mp
  rw [← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp, ← Hom.assoc, h,
    Iso.symm_trans, Iso.trans_hom, Hom.assoc, ← Hom.assoc d.hom, Iso.hom_symm_comp,
    Hom.id_comp, Iso.tens_symm, Iso.tens_hom, Hom.tens_comp_tens]

end

variable [C.Full]

private lemma via_lemma {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty α] [Nonempty β] {X Y Z : C.Obj}
    (x : Label X.Cut α) (z : Label Z.Cut α)
    (e : X ≅ₒ Y) (f : Y ⟶ₒ Z) (hf : Function.Injective f)
    (h : x.Intertwines (f ∘ₒ e.hom) z) {g : α → β} (hg : Measurable g) :
    ((z.viaMono f hf).map g).iso e.symm = x.map g := by
  have h₀ : (x.iso e).Intertwines e.symm.hom x := by
    rw [← Label.iso_eq_iff_intertwines, Label.iso_iso_symm]
  have h₁ : (x.iso e).Intertwines f z := by
    simpa [Hom.assoc] using h.comp h₀
  rw [← h₁.eq_viaMono hf, Label.iso_eq_iff_intertwines]
  exact h₀.map hg

variable [C.Tensor] {X : C.Obj}
variable {a : ℕ} {s : StageSet a} {c : Camera s X} (w : c.Cal)

private lemma cal_sq :
    (c.y.iso c.e₂).proj w.V = (c.x.iso c.e).proj w.U ⊗ₕ (c.x.iso c.e).proj w.U := by
  unfold Label.proj
  rw [w.square, (Cell.comm_left_right ..).proj_meet, Cell.proj_left, Cell.proj_right]
  change (_ ⊗ₕ _) ∘ₒ (_ ⊗ₕ _) = _
  rw [Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id]

/-- Unary event projector. -/
abbrev u := c.F.projector c.x w.U

/-- Pair event projector. -/
abbrev v := c.H.projector c.y w.V

private lemma cal_comm (hx : c.F.Act c.x) (hy : c.H.Act c.y) :
    c.xp.base.hom ∘ₒ (v w).base = ((u w).base ⊗ₕ (u w).base) ∘ₒ c.xp.base.hom := by
  unfold u v
  rw [hx.projector_base, hy.projector_base]
  apply tens_comm c.e c.xp.base ((c.x.intertwines_iso c.e).square w.U)
  rw [← cal_sq w]
  exact (c.y.intertwines_iso c.e₂).square w.V

private abbrev emb := c.e.hom ∘ₒ (u w).sliceIncl.base

section

variable (hx : c.F.Act c.x) (hy : c.H.Act c.y)
variable (hr : c.F.HomRank) (hr₂ : c.H.HomRank)

include hx hr in
private lemma positive : 0 < (u w).slice.base.vol := by
  have := w.pos
  rw [Label.len_ev, Label.mass_iso] at this
  exact hx.slice_vol_base hr _ ▸ this

include hx hy hr hr₂ in
private lemma exists_frame [C.TensorFlat]
    {xp : LexMod.XP₂ s.p s.q (u w).slice (u w).slice (v w).slice}
    (he : (emb w ⊗ₕ emb w) ∘ₒ xp.base.hom = c.e₂.hom ∘ₒ (v w).sliceIncl.base) :
    ∃ f : RotFrame a (u w).slice.base,
      f.R.IsCocycle ∧
      f.Y = (c.F.sublabel c.x w.U).map w.y ∧
      f.obs.iso xp.base.symm = (c.H.sublabel c.y w.V).map w.o := by
  have hi : Function.Injective (emb w) :=
    c.e.injective.comp ((u w).fixed.base).incl_injective
  have hj := Hom.tens_injective hi hi
  have hk : (emb w).range = (c.x.iso c.e).ev w.U := by
    rw [emb, Hom.range_comp, Label.ev_iso, ← hx.fixed_base hr]
    exact congrArg _ (Cut.range_incl _)
  obtain ⟨f, hc, hY, ho⟩ := w.fr _ hi hj hk
  refine ⟨f, hc, ?_, ?_⟩
  · have it : (c.F.sublabel c.x w.U).Intertwines (emb w) (c.x.iso c.e) :=
      (c.x.intertwines_iso c.e).comp (hx.intertwines_sliceIncl hr w.U)
    exact hY.trans (congrArg (fun z => z.map w.y) (it.eq_viaMono hi).symm)
  · rw [ho]
    refine via_lemma _ _ _ _ hj ?_ w.meas_o
    rw [he]
    exact (c.y.intertwines_iso c.e₂).comp (hy.intertwines_sliceIncl hr₂ w.V)

end

private abbrev square (w : c.Cal) (uval : (u w).Idem)
    (xp : LexMod.XP₂ s.p s.q (u w).slice (u w).slice (v w).slice)
    (f : RotFrame a (u w).slice.base) :
    Scene s X where
  F := (u w).slice
  H := (v w).slice
  xp := xp
  fr := f
  incl := emb w
  proj := uval.sliceProj.base ∘ₒ c.e.symm.hom

open MeasureTheory

namespace Ready

variable {ι : Type} [Fintype ι]
variable {k : C.Scalars Kalg} {D : QColumn ι X} {E : QColumn (ι ⊕ ι) (X ⊗ₒ X)}
variable {p : ℍ → QCol ι}
variable (h : c.Ready k D E p)
variable (hu : (u w).Idem) (hv : (v w).Idem)
variable (xp : LexMod.XP₂ s.p s.q (u w).slice (u w).slice (v w).slice)
variable (f : RotFrame a (u w).slice.base)

include h

private lemma good_focus (hr : c.F.HomRank) (hr₂ : c.H.HomRank)
    (hc : f.R.IsCocycle)
    (hY : f.Y = (c.F.sublabel c.x w.U).map w.y)
    (ho : f.obs.iso xp.base.symm = (c.H.sublabel c.y w.V).map w.o) :
    (square w hu xp f).Good k where
  exact := hu.slice_exact h.exact
  linear := (u w).fixed.isLinear h.linear
  pos := positive w h.act hr
  act := by
    change (u w).slice.Act f.Y
    rw [hY]
    exact (h.act.slice hr _).map w.meas_y
  cocycle := hc
  split := by
    change (_ ∘ₒ c.e.symm.hom) ∘ₒ c.e.hom ∘ₒ _ = _
    rw [Hom.assoc, ← Hom.assoc c.e.symm.hom, Iso.symm_hom_comp, Hom.id_comp]
    exact hu.sliceProj_sliceIncl_app _
  exact₂ := (h.act₂.idem hr₂ w.V).slice_exact h.exact₂
  linear₂ := (v w).fixed.isLinear h.linear₂
  act₂ := by
    change (v w).slice.Act (f.obs.iso xp.base.symm)
    rw [ho]
    exact (h.act₂.slice hr₂ _).map w.meas_o

private lemma unary_focus (cf : CanCrop c.F)
    (hY : f.Y = (c.F.sublabel c.x w.U).map w.y) :
    ∃ A, ∀ z, (square w hu xp f).Front (D.win.probe (p z)) A z := by
  obtain ⟨A, hA⟩ := h.unary
  have hr := (hA 0).1.reg_probe cf h.act w.U
  refine ⟨A.slice (u w) hr, fun z => ⟨?_, fun t => ?_⟩⟩
  · change Proper _ _ _ _ f.Y
    rw [hY]
    exact (hA z).1.crop cf h.act hr w.meas_y
  · change Reads _ _ f.Y _ _
    rw [hY]
    refine ((hA z).2 t).crop cf h.act hr w.meas_U w.meas_y ?_ ?_
    · exact ((C12.Recover.continuous_roster ..).norm.pow 2).measurable
    · have hh := w.unary
      rw [Label.mass_iso] at hh
      exact hh.mono fun _ eq hm => eq hm z t

private lemma pair_focus (cf : CanCrop c.H)
    (hi : (square w hu xp f).incl₂ = c.e₂.hom ∘ₒ (v w).sliceIncl.base)
    (hp : (square w hu xp f).proj₂ = hv.sliceProj.base ∘ₒ c.e₂.symm.hom)
    (ho : (square w hu xp f).obs = (c.H.sublabel c.y w.V).map w.o) :
    ∃ B, ∀ z z', (square w hu xp f).Pair (E.win.probe (bar p z z')) B z z' := by
  obtain ⟨B, hB⟩ := h.pair
  have hr := (hB 0 0).1.reg_probe cf h.act₂ w.V
  refine ⟨B.slice (v w) hr, fun z z' => ⟨?_, fun t t' => ?_⟩⟩
  · rw [hi, hp, ho]
    exact (hB z z').1.crop cf h.act₂ hr w.meas_o
  · rw [ho]
    refine ((hB z z').2 t t').crop cf h.act₂ hr w.meas_V w.meas_o ?_ ?_
    · exact ((C12.Recover.continuous_photo_eval ..).norm.pow 2).measurable
    · have hh := w.binary
      rw [Label.mass_iso] at hh
      exact hh.mono fun _ eq hm => eq hm z z' t t'

/-- Condition on the calibration event and its square to focus a scene.
Here we use the following two amplification properties:

* Conditioning the represented realization on the label event
  requires propagation of base integrality across the family (`CanCrop`).
* Compatibility of endomorphisms on an external product is detected
  on base (`reflectMap`).

Both properties come from ordinary geometry of the power spaces. -/
theorem focus [C.TensorFlat] (cf : CanCrop c.F) (ch : CanCrop c.H)
    (reflectMap : ∀ u : c.F.Hom c.F, ∀ v : c.H.Hom c.H,
      c.xp.base.hom ∘ₒ v.base = (u.base ⊗ₕ u.base) ∘ₒ c.xp.base.hom →
      c.xp.IsMap c.xp u u v) :
    ∃ g : Scene s X, g.Focused k D E p := by
  obtain ⟨w⟩ := h.cal
  have hu := h.act.idem cf.rank w.U
  have hv := h.act₂.idem ch.rank w.V
  have hm := reflectMap (u w) (v w) (cal_comm w h.act h.act₂)
  obtain ⟨xp, hi, hp⟩ := c.xp.exists_slice hu hu hv hm
  have he := tens_up c.e _ _ hi.base
  have he' := tens_down c.e _ _ hp.base
  obtain ⟨f, hc, hY, ho⟩ := exists_frame w h.act h.act₂ cf.rank ch.rank (xp := xp) he
  exact ⟨square w hu xp f,
    h.zero, h.rotate,
    h.good_focus w hu xp f cf.rank ch.rank hc hY ho,
    h.unary_focus w hu xp f cf hY,
    h.pair_focus w hu hv xp f ch he he' ho⟩

end Ready
end OAI.NumberTheory.BSD.C11.Focus.Camera
