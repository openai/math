module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Iris
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.CamBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-! Camera changes; exposure and uniqueness in a Concert. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

section
variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}


open Track

namespace Track

variable {B B' : Clear U R} {Q Q' : T.B} (x : r.Spot Q B) (x' : r.Spot Q' B')

theorem sends_iff {f : Mor Q Q'} {g} :
    (cam x).send (cam x') f = g ↔
    (fiber r.g).map f ≫ₐ x'.hom = x.hom ≫ₐ g := by
  rw [← x.hom_epic.cancel]
  change (x.hom ≫ₐ x.inv ≫ₐ (fiber r.g).map f ≫ₐ x'.hom) = _ ↔ _
  simp

theorem traces_iff (x' : r.Spot Q' B) (e : IsoA Q Q') :
    (cam x).send (cam x') e.hom = aid _ ↔ x = r.trace.pre x' e := by
  rw [sends_iff, Mor.seq_aid, eq_comm]
  exact ⟨fun h => IsoA.ext h,fun h => congrArg IsoA.hom h⟩

theorem pre_traces (e : IsoA Q Q') :
    (cam (r.trace.pre x' e)).send (cam x') e.hom = aid _ :=
  (traces_iff ..).mpr rfl

theorem back_traces (e : IsoA Q Q') :
    (cam x').send (cam (r.trace.pre x' e)) e.inv = aid _ := by
  have h := Cam.send_seq (cam x') (cam (r.trace.pre x' e)) (cam x') e.inv e.hom
  rwa [pre_traces,Mor.seq_aid,e.inv_hom,Cam.send_aid,eq_comm] at h

variable {G : Ac.{0}} {g : AF G (Clear U R)} {Y : G}
    (y : r.Spot Q (g Y)) (w : Lens g Y B)

abbrev focus : r.Spot Q B := y.trans ((amber U R).iso w.i)

theorem send_focus :
    (cam y).send (cam (focus y w)) (aid _) = (amber U R).map w.i.hom := by
  rw [sends_iff, AF.map_aid,Mor.aid_seq]
  rfl

theorem cut_focus (K) :
    (cam (focus y w)).lens.cut K =
      ((amber U R).map w.i.hom).push ((cam y).lens.cut K) :=
  Mor.seq_push ..

end Track
end
variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
variable {N J : Type} [Fintype N] [Nonempty N] [Fintype J]
    {i : Atlas.Index N}
    {t : Preset D X M i.w}
    {B : Spindle.Clear U R} {j : Mor B (i.w.eval X)}
    {e : Set (Ward M Λ N)} {μ : J ↪ N}

variable {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M i.w)}
    {g : AF G (Clear U R)} {X₀ : G} {x₀ : S.M X₀} {o : Lens g X₀ (i.w.eval X)}
    {ink : Pigment G} {ink' : Pigment (Raw U R)}
    {d : Display r S D X g}

variable {oc : On j (a.atIndex i) e} {z : Iris i S g B Λ J}
    {A : Diagram J T.B} {u : z.Spots r A}


open Track

omit [Serre.Available] [Division] [TorsionData] [Code.Phases] in
@[simp]
theorem plain_send {G C : Ac} (g : AF G C) {X Y} (f : Mor X Y) :
    (plainLens g X).send (plainLens g Y) f = g.map f := by simp [plainLens,Lens.send]

omit [Division] [TorsionData] [Code.Phases] [Nonempty N] [TopologicalSpace H] [T.Full]
  [Fintype N] [Measured G] in
theorem Display.Plays.focus_reads (hp : d.Plays p x₀ o t)
    {Q} {Y} {y : S.M Y} {x : r.Spot Q (g Y)}
    (hx : d.reads t y (plainLens g _) (cam x)) (w : Lens g Y B) :
    d.reads t y w (cam (focus x w)) := by
  apply hp.iso (c := cam x) (c' := cam (focus x w)) (.refl _) hx
  rw [IsoA.refl_hom,send_focus]
  simp [plainLens,Lens.send]

omit [Serre.Available] [T.Full] [Division] [TorsionData] [Code.Phases] in
private theorem neutral_retract {Q Q' : T.B} (h : Bundle.Neutral Q')
    {f : Mor Q Q'} {g : Mor Q' Q} (e : f ≫ₐ g = aid _) :
    Bundle.Neutral Q := by
  have w : (T.obj.map f ≫ₐ T.obj.map g).IsIso := by
    rw [← AF.map_seq,e,AF.map_aid]
    exact .aid _
  have z := (h.obj.range h.obj (T.obj.map g ≫ₐ T.obj.map f)).deg
  rw [w.epic.of_seq.range_seq,T.deg_range_of_monic w.monic.of_seq] at z
  exact Bundle.neutral_iff.mpr (h.obj.of_monic w.monic.of_seq z)

namespace Concert

variable (h : Concert p s c k ρ oc μ d x₀ o ink ink' z)


variable (ht : t.Offer k ρ) {Q Q' : T.B} {x : r.Spot Q B} {x' : r.Spot Q' B}
include h ht

theorem neutral (hx : r.Exposed p t.root j x) : Bundle.Neutral Q := by
  obtain ⟨y,hy,_,_,-,e⟩ := hx
  exact neutral_retract ((h.plays ht).root y hy).2 e

private theorem root_map {y y'} (hy : r.Fit p t.root y) (hy' : r.Fit p t.root y') :
    ∃ f, y.send y' f = aid _ := by
  let hp := h.plays ht
  obtain ⟨f,e⟩ := hp.lift (hp.root y hy).1 (hp.root y' hy').1 (aid _) (by
    rw [Atelier.good_iff]; exact S.d_diag ..)
  exact ⟨f,by rw [e,Lens.send_aid,AF.map_aid]⟩

private theorem between (hx : r.Exposed p t.root j x) (hx' : r.Exposed p t.root j x') :
    ∃ f, (cam x).send (cam x') f = aid _ := by
  obtain ⟨y,hy,f,_,hf,-⟩ := hx
  obtain ⟨y',hy',f',g',hf',e⟩ := hx'
  obtain ⟨a,ha⟩ := h.root_map ht hy hy'
  refine ⟨f ≫ₐ a ≫ₐ g', ?_⟩
  rw [Cam.send_seq _ y,Cam.send_seq _ y',hf,ha,Mor.aid_seq,
    ← hf',← Cam.send_seq,e,Cam.send_aid]

theorem unique (hx : r.Exposed p t.root j x) (hx' : r.Exposed p t.root j x') :
    ∃ e : IsoA Q Q', x = r.trace.pre x' e := by
  obtain ⟨f,hf⟩ := h.between ht hx hx'
  obtain ⟨g,hg⟩ := h.between ht hx' hx
  refine ⟨⟨f,g,?_,?_⟩,(traces_iff ..).mp hf⟩
  · apply (cam x).send_injective (cam x) r.tight
    rw [Cam.send_seq _ (cam x'),hf,hg,Mor.aid_seq,Cam.send_aid]
  · apply (cam x').send_injective (cam x') r.tight
    rw [Cam.send_seq _ (cam x),hf,hg,Mor.aid_seq,Cam.send_aid]

theorem exposed (hx : d.reads t (z.table.m 0) z.center (cam x)) :
    r.Exposed p t.root j x := by
  obtain ⟨f,b,eq,hf,hb,jf⟩ := h.solo
  let hp := h.plays ht
  obtain ⟨y,hy⟩ := h.venue.has _ hp.valid
  have ry := (hp.root y hy).1
  obtain ⟨i,hi⟩ := hp.lift hx ry f (hf.all _)
  obtain ⟨q,hq⟩ := hp.lift ry hx b (hb.all _)
  refine ⟨y,hy,i,q,by rw [hi,jf],?_⟩
  apply (cam x).send_injective (cam x) r.tight
  rw [Cam.send_seq _ y,hi,hq,← AF.map_seq,← Lens.send_seq,eq,Lens.send_aid,
    AF.map_aid,Cam.send_aid]

theorem exposed_reads (hx : r.Exposed p t.root j x) :
    d.reads t (z.table.m 0) z.center (cam x) := by
  obtain ⟨y,hy⟩ := (h.plays ht).read (z.table.m 0) z.center
  have ex : r.Exposed p t.root j y.lens.i := h.exposed ht hy
  obtain ⟨e,he⟩ := h.unique ht ex hx
  apply (h.plays ht).iso (c := y) e hy
  rw [Lens.send_aid,AF.map_aid]
  exact (traces_iff ..).mpr he

theorem idle {y} (idle : t.Idle) (hy : r.Fit p (.idle D B) y) :
    r.Exposed p t.root j y.lens.i :=
  h.exposed ht ((h.plays ht).idle idle _ _ _ hy)

theorem view (hr : z.Render d t u) (hA : s.Horizontal A) :
    View r p s c i t j μ A (z.base u) :=
  ⟨hA, h.exposed ht ((h.plays ht).focus_reads (hr.reads 0) z.center),
    h.signal hA hr.arr⟩

end Concert
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
