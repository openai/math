module

public import OAI.NumberTheory.BSD.C11.C.Lift.WinShift
import OAI.NumberTheory.BSD.C09.Chart.Split
import OAI.NumberTheory.BSD.Prob.Label.Stage
public import OAI.NumberTheory.BSD.C11.G.Bridge.Splice
public import OAI.NumberTheory.BSD.C11.G.Frames
public import OAI.NumberTheory.BSD.C11.C.Lift.Trivial
import OAI.NumberTheory.BSD.Cat.Form.ChartOps
import OAI.NumberTheory.BSD.C11.C.Inputs.Mem
public import OAI.NumberTheory.BSD.C11.G.Cross.API
public import OAI.NumberTheory.BSD.C09.Chart.PiWindow
public import OAI.NumberTheory.BSD.C11.C.Inputs.Defs
import OAI.NumberTheory.BSD.C11.C.GrLim.API
public import OAI.NumberTheory.BSD.C11.C.Lift.Taut

/-!
# Gauge evaluation of a crossing certificate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G.Cross.Paths
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj AuxGeom AG

variable {ι ℓ : Type} [Fintype ι]
  {C : Stage} {C₀ : ℕ → Stage} {W : C.Obj} {W₀ : ∀ n, (C₀ n).Obj}
  {G : Gauge W ι} {k : C.Scalars Kalg} {k₀ : ∀ n, (C₀ n).Scalars Kalg}
  {u : Ultrafilter ℕ} {g : GrLim W₀ W} {G₀ : ∀ n, Gauge (W₀ n) ι}
  {O : Offset ι ℓ} {e : ℓ → W.End}
  {w : ι → ℤ} (P : Paths w)

/-- Code endpoint; either positive image or negative kernel in the frames. -/
def edge (G : Gauge W ι) (H : P.Twist) : (C.copies P.Samples W).Cut :=
  (piSigma (fun _ => W)).hom.comap (.pi (fun i => G.code (P.t i) w (H i) (P.samples i)))

variable {H : P.Twist}

lemma mem_edge (v) : v ∈ P.edge G H ↔
    ∀ i, (fun j => v ⟨i,j⟩) ∈ G.code (P.t i) w (H i) (P.samples i) := Iff.rfl

lemma mem_grade (h : g.Good u k₀ k) (v) :
    v ∈ g.cut (fun n => P.edge (G₀ n) H) ↔
    ∀ i, (fun j => v ⟨i,j⟩) ∈ g.code G₀ (P.t i) w (H i) (P.samples i) :=
  h.mem_sigma _ (.refl _) (fun _ => P.mem_edge) v

lemma d_grade [C.Full] (D : ColumnChart W) (h : g.Good u k₀ k)
    (hd : ∀ i, (D.copies (P.samples i)).d (g.code G₀ (P.t i) w (H i) (P.samples i)) = 0) :
    (D.copies P.Samples).d (g.cut (fun n => P.edge (G₀ n) H)) = 0 :=
  D.d_sigma_zero _ _ (P.mem_grade h) hd

lemma match_grade [Finite ℓ] (h : G.Matched k k₀ u g G₀ O e)
    (ha : ∀ i, G.Agree g G₀ O e (P.t i) w (H i) (P.samples i))
    (v : C.copies P.Samples W) :
    v ∈ g.cut (fun n => P.edge (G₀ n) H) ↔
    ∀ l, (fun s => e l (v s)) ∈ P.edge G (P.adjust H (O.theta l)) := by
  simp_rw [P.mem_grade h.grGood, P.mem_edge, fun i => h.mem_agree (ha i)]
  exact forall_comm

end OAI.NumberTheory.BSD.C11.G.Cross.Paths

namespace OAI.NumberTheory.BSD.C11.G.Cross
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj AG AuxGeom Palette
open scoped Classical

variable {C : Stage} {W : C.Obj} {ι : Type} [Fintype ι] {u w : ι → ℤ}

namespace Paths

variable (P : Paths w) (G : Gauge W ι) (H : P.Twist)

/-- Ambient samples identified with gauged copies. -/
def view : G.F.on P.Base ≅ₒ C.copies P.Samples W :=
  G.gaugePi P.z

lemma view_apply (x s) :
    P.view G x s = G.gauge (P.z s) (G.F.hom (VB.proj P.slot s) x) := rfl

/-- The evaluation arrow. -/
def record : G.F.on (P.Sec H) ⟶ₒ C.copies P.Samples W :=
  (P.view G).hom.comp (G.F.hom (P.read H))

lemma record_apply (x i r) :
    P.record G H x ⟨i,r⟩ = G.read (P.t i) w (H i) r (G.F.piIso (P.test H) x i) := by
  rw [record, Obj.Hom.comp_apply, Obj.Iso.hom_apply, view_apply, ← LexMod.hom_comp_apply,
      proj_read]
  exact congrArg (G.gauge _) (G.F.hom_comp_apply (readVB _ w _ r) (VB.proj (P.test H) i) x)

lemma range_record : (P.record G H).range = P.edge G H := by
  ext v
  rw [Obj.Hom.mem_range, mem_edge]
  constructor
  · rintro ⟨x,rfl⟩ i
    exact Gauge.mem_code.mpr ⟨_, fun r => (P.record_apply G H x i r).symm⟩
  · intro h
    choose y hy using fun i => Gauge.mem_code.mp (h i)
    refine ⟨(G.F.piIso _).symm y, ?_⟩
    funext ⟨i,r⟩
    rw [record_apply, Obj.Iso.apply_symm_apply]
    exact hy i r

end Paths

lemma Hit.view_wire {P : Paths u} {N : Paths w} (j : Hit P N) (G : Gauge W ι) (x t) :
    N.view G (G.F.hom j.wire x) t = (j.cell t).elim 0 (P.view G x) := by
  rw [Paths.view_apply, ← LexMod.hom_comp_apply, j.proj_wire]
  cases h : j.cell t with
  | none => rw [Option.elim_none, LexMod.hom_zero, Obj.Hom.zero_apply, map_zero]; rfl
  | some s =>
    rw [Option.elim_some, Option.elim_some, Paths.view_apply]
    refine (congrArg (G.gauge _) (G.F.hom_comp_apply (lineCast _ _) (VB.proj P.slot s) x)).trans ?_
    exact G.gauge_lineCast (j.spec h) _

@[implicit_reducible] def Plan.wiring {v : Bool → Bool → ι → ℤ} (R : Plan v) : Wiring where
  I pos a := (R.path pos a).Samples
  cell a b := (R.hit a b).cell

namespace Plan.Cert

variable {v : Bool → Bool → ι → ℤ} {R : Plan v} {H : R.Twist} {V : VB (pow ι).sp}
  (J : R.Cert H V) (G : Gauge W ι)

/-- The negative projection, after the view identification. -/
def push (b : Bool) : C.copies (R.path false b).Samples W ⟶ₒ G.F.on (J.K b) :=
  (G.F.hom (J.proj b)).comp ((R.path false b).view G).symm.hom

lemma push_view (b x) :
    J.push G b ((R.path false b).view G x) = G.F.hom (J.proj b) x := by
  simp [push, Obj.Iso.hom_apply]

lemma ker_push (b) :
    (J.push G b).ker = (R.path false b).edge G (H false b) := by
  rw [← Paths.range_record]
  ext v
  obtain ⟨x,rfl⟩ := ((R.path false b).view G).surjective v
  rw [Obj.Hom.mem_ker, push_view, ← Obj.Hom.mem_ker,
      ← (G.F.hom_ses (J.ses b)).2, Obj.Hom.mem_range, Obj.Hom.mem_range]
  exact exists_congr fun y => ((R.path false b).view G).injective.eq_iff.symm

lemma push_hit (a b x) :
    J.push G b (fun t => ((R.hit a b).cell t).elim 0
      ((R.path true a).record G (H true a) x)) =
      G.F.hom (J.into b) (G.F.hom (J.onto a) x) := by
  simp_rw [Paths.record, Obj.Hom.comp_apply, Obj.Iso.hom_apply, ← Hit.view_wire]
  rw [push_view, ← G.F.hom_comp_apply (R.hit a b).wire,
      ← LexMod.hom_comp_apply, J.square, LexMod.hom_comp_apply]

variable [C.Full] {R' : (sheets W).Domain} {A : G.F.Rep R'} {D : ColumnChart W}
  {h : R' ≤ D.chart.domain}

lemma view_isom
    (hf : G.Framed A (Window.full R' (.one W)) (D.chart.windows h)) (pos a) :
    (D.chart.windows h).Isom (A.on (R.path pos a).Base).expr
      (Window.full R' (.copies W _)).expr ((R.path pos a).view G) :=
  hf.gaugePi _ ((D.isPi_copies _).full h)

include J in
lemma record_satMono
    (hf : G.Framed A (Window.full R' (.one W)) (D.chart.windows h)) (pos a) :
    (D.chart.windows h).SatMono (A.on ((R.path pos a).Sec (H pos a))).expr
      (Window.full R' (.copies W _)).expr ((R.path pos a).record G (H pos a)) :=
  (view_isom G hf pos a).satMono.comp (hf.valid.satMono_hom (J.read_inj pos a))

lemma push_strictEpi
    (hf : G.Framed A (Window.full R' (.one W)) (D.chart.windows h)) (b) :
    (D.chart.windows h).StrictEpi (Window.full R' (.copies W _)).expr
      (A.on (J.K b)).expr (J.push G b) :=
  (hf.valid.strictEpi_hom (J.ses b).surj).comp (view_isom G hf false b).symm.strictEpi

variable {Y : C.Obj}

/-- Evaluate the frames, allowing an isomorphism in the middle. -/
@[no_expose] def frames (A : G.F.Rep R') (e : G.F.on V ≅ₒ Y) :
    Frames R.wiring R' Y where
  P a := G.F.on ((R.path true a).Sec (H true a))
  Pw a := A.on _
  incl a := (R.path true a).record G _
  onto a := e.hom.comp (G.F.hom (J.onto a))
  K b := G.F.on (J.K b)
  Kw b := A.on _
  proj b := J.push G b
  into b := (G.F.hom (J.into b)).comp e.symm.hom
  square a b x := by
    rw [Obj.Hom.comp_apply, Obj.Hom.comp_apply, Obj.Iso.hom_apply, Obj.Iso.hom_apply,
        e.symm_apply_apply, ← J.push_hit]
    exact congrArg (J.push G b) (funext (R.wiring.wire_apply W a b _))

omit [C.Full] in
lemma mark_frames (A : G.F.Rep R') (e : G.F.on V ≅ₒ Y) (pos a) :
    (J.frames G A e).mark pos a = (R.path pos a).edge G (H pos a) := by
  cases pos
  · exact J.ker_push G a
  · exact Paths.range_record ..

lemma frames_valid
    (hf : G.Framed A (Window.full R' (.one W)) (D.chart.windows h))
    {y : R'.Win Y} {e : G.F.on V ≅ₒ Y}
    (he : (D.chart.windows h).Isom (A.on V).expr y.expr e) :
    (J.frames G A e).Valid y (D.chart.windows h) where
  incl a := J.record_satMono G hf true a
  onto a := he.strictEpi.comp (hf.valid.strictEpi_hom (J.surj a))
  proj b := J.push_strictEpi G hf b
  into b := (hf.valid.satMono_hom (J.inj b)).comp he.symm.satMono

lemma frames_self
    (hf : G.Framed A (Window.full R' (.one W)) (D.chart.windows h)) :
    (J.frames G A (.refl _)).Valid (A.on V) (D.chart.windows h) :=
  J.frames_valid G hf (Chart.isom_refl ..)

end Plan.Cert

namespace Plan.Cert
variable {v : Bool → Bool → ι → ℤ} {R : Plan v} {H : R.Twist} {V : VB (pow ι).sp}
  (J : R.Cert H V) [C.Full] {G : Gauge W ι}
  {κ : Type} [Fintype κ] {D : QColumn κ W}
include J

lemma d_edge {A} (hg : G.QTrivial D A) (hd : D.base.d ⊤ = 0) (z pos a) :
    ((D.probe z).copies _).d ((R.path pos a).edge G (H pos a)) = 0 := by
  have h := (J.record_satMono G (hg.probe z) pos a).d_eq
  rw [Paths.range_record, Chart.windows_d, Chart.windows_d, Chart.window_full,
      ← D.probe_wd, QDegree.d_probe, hg.deg_zero hd] at h
  exact h.symm.trans (by simp)

lemma initial (hg : G.Badged D.Integral) (hd : D.base.d ⊤ = 0)
    (n : ℕ) (hr : V.rank = n) :
    ∃ f : Frames R.wiring D.domain (C.copies (Fin n) W),
      (∀ z, f.Valid (Window.full D.domain (.copies W (Fin n))) (D.win.probe z)) ∧
      (∀ pos a, f.mark pos a = (R.path pos a).edge G (H pos a)) ∧
      ∀ z pos a, ((D.probe z).copies _).d (f.mark pos a) = 0 := by
  obtain ⟨A,hg⟩ := hg.qTrivial
  obtain ⟨e,he⟩ := hg.tr_n V n hr
  refine ⟨J.frames G A e, ?_, J.mark_frames G A e, ?_⟩
  · intro z
    rw [D.probe_win]
    exact J.frames_valid G (hg.probe z) (he z)
  · simp_rw [mark_frames]
    exact J.d_edge hg hd

end Plan.Cert
end OAI.NumberTheory.BSD.C11.G.Cross

/-!
# Combining frames by color
-/

namespace OAI.NumberTheory.BSD.C11.G.Bridge
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Palette

variable {C : Stage} {W : C.Obj} {R : (sheets W).Domain} {ℓ : Type}

/-- Restriction to color `l` on each window. -/
structure Colors (R : (sheets W).Domain) (ℓ : Type) where
  proj (l : ℓ) (a : R.palette.Expr) : (R.palette.obj a).End
  idem (l a) : proj l a * proj l a = proj l a
  reg (l) (a : R.palette.Expr) : a.2.Reg (proj l a).range
  diag : Diag fun l => proj l (Window.full R (.one W)).expr

namespace Colors

variable (c : Colors R ℓ)

/-- Color projector on the carrier. -/
def root (l : ℓ) : W.End := c.proj l (Window.full R (.one W)).expr

/-- Parts to take in windows. -/
@[implicit_reducible] def parts {Y : ℓ → C.Obj} (y : (l : ℓ) → R.Win (Y l)) : Splice.Parts R ℓ :=
  ⟨Y, y, fun l => c.proj l (y l).expr, fun l => c.idem l _, fun l => c.reg l (y l).expr⟩

variable [C.Full]

structure Valid (D : ColumnChart W) (h : R ≤ D.chart.domain) : Prop where
  integral (l a) : (D.chart.windows h).Integral a a (c.proj l a)
  commute {a b f} : (D.chart.windows h).Integral a b f →
    ∀ l, f.comp (c.proj l a) = (c.proj l b).comp f

namespace Valid
variable {c} {D : ColumnChart W} {h : R ≤ D.chart.domain}

lemma parts (hc : c.Valid D h) [Fintype ℓ]
    {Y : ℓ → C.Obj} (y : (l : ℓ) → R.Win (Y l)) :
    (c.parts y).splice.Valid (D.chart.windows h) :=
  (c.parts y).valid fun l => hc.integral l _

lemma proj_cols (hc : c.Valid D h) (I : Type) [Finite I] (l) :
    c.proj l (Window.full R (.copies W I)).expr = Hom.piMap (fun _ => c.root l) := by
  ext v
  funext i
  exact DFunLike.congr_fun (hc.commute (((D.isPi_copies I).full h).eval i) l) v

lemma diag_cols (hc : c.Valid D h) [Finite ℓ] (I : Type) [Finite I] :
    Diag fun l => c.proj l (Window.full R (.copies W I)).expr := by
  simp_rw [hc.proj_cols]
  let f : W.End →+* (C.copies I W).End :=
    ⟨⟨⟨fun a => Hom.piMap (fun _ => a), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  exact c.diag.map f

end Valid

lemma Valid.wire {c : Colors R ℓ} {D : ColumnChart W} {h : R ≤ D.chart.domain}
    (hc : c.Valid D h) (b : Wiring) (p m l) :
    (b.wire W p m).comp (c.proj l (Window.full R (.copies W _)).expr) =
      (c.proj l (Window.full R (.copies W _)).expr).comp (b.wire W p m) := by
  rw [hc.proj_cols, hc.proj_cols]
  ext v
  funext i
  rw [Hom.comp_apply, Wiring.wire_apply]
  change _ = c.root l (b.wire W p m v i)
  rw [Wiring.wire_apply]
  cases b.cell p m i
  · exact (map_zero (c.root l)).symm
  · rfl

variable [Fintype ℓ] {b : Wiring} {Y : ℓ → C.Obj}

/-- Restrict each frame to its color and combine. We use validity in
one chart to establish commutativity; final validity works in any
chart with appropriate input validity. -/
lemma exists_frames {c : Colors R ℓ} (y : (l : ℓ) → R.Win (Y l))
    (f : (l : ℓ) → Frames b R (Y l))
    {D₀ : ColumnChart W} {h₀ : R ≤ D₀.chart.domain}
    (hc : c.Valid D₀ h₀) (hf : ∀ l, (f l).Valid (y l) (D₀.chart.windows h₀)) :
    ∃ g : Frames b R (c.parts y).obj,
      (∀ pos a v, v ∈ g.mark pos a ↔
        ∀ l, (fun i => c.root l (v i)) ∈ (f l).mark pos a) ∧
      ∀ (D : ColumnChart W) (h : R ≤ D.chart.domain),
        c.Valid D h → (∀ l, (f l).Valid (y l) (D.chart.windows h)) →
        g.Valid (c.parts y).win (D.chart.windows h) := by
  -- Splice presentations: ambient via the complete projector system,
  -- others as direct sums of subwindows.
  let col pos a := (Window.full R (.copies W (b.I pos a))).expr
  let amb pos a := Splice.diag (col pos a) (hc.diag_cols _)
  let P p := c.parts (fun l => (f l).Pw p)
  let K m := c.parts (fun l => (f l).Kw m)
  let sp p := (P p).splice
  let sk m := (K m).splice
  let sy := (c.parts y).splice
  -- Each arrow glues. Hence so does the square.
  let inc p := (sp p).map (amb true p) fun l => (f l).incl p
  let onto p := (sp p).map sy fun l => (f l).onto p
  let proj m := (amb false m).map (sk m) fun l => (f l).proj m
  let into m := sy.map (sk m) fun l => (f l).into m
  have hi p : (sp p).Glued (amb true p) (fun l => (f l).incl p) (inc p) :=
    Splice.map_glued _ _ fun l => hc.commute ((hf l).incl p).integral l
  have ho p : (sp p).Glued sy (fun l => (f l).onto p) (onto p) :=
    Splice.map_glued _ _ fun l => hc.commute ((hf l).onto p).integral l
  have hp m : (amb false m).Glued (sk m) (fun l => (f l).proj m) (proj m) :=
    Splice.map_glued _ _ fun l => hc.commute ((hf l).proj m).integral l
  have hk m : sy.Glued (sk m) (fun l => (f l).into m) (into m) :=
    Splice.map_glued _ _ fun l => hc.commute ((hf l).into m).integral l
  have hw p m : (amb true p).Glued (amb false m) (fun _ => b.wire W p m) (b.wire W p m) :=
    Splice.glued_diag _ _ (hc.wire b p m)
  let g : Frames b R (c.parts y).obj :=
    ⟨fun p => (P p).obj, fun p => (P p).win, inc, onto,
     fun m => (K m).obj, fun m => (K m).win, proj, into,
     fun p m => DFunLike.congr_fun
       (((hp m).comp ((hw p m).comp (hi p))).unique ((hk m).comp (ho p))
         (fun l => Hom.ext ((f l).square p m)))⟩
  refine ⟨g, ?_, ?_⟩
  · intro pos a v
    have hr l : (amb pos a).read l v = fun i => c.root l (v i) :=
      DFunLike.congr_fun (hc.proj_cols _ l) v
    simp_rw [← hr]
    cases pos
    · exact (hp a).mem_ker v
    · exact (hi a).mem_range v
  · intro D h hc' hf'
    have ha pos a : (amb pos a).Valid (D.chart.windows h) :=
      Splice.valid_diag _ fun l => hc'.integral l _
    have hP p : (sp p).Valid (D.chart.windows h) := hc'.parts _
    have hK m : (sk m).Valid (D.chart.windows h) := hc'.parts _
    have hY := hc'.parts y
    constructor
    · exact fun p => (hi p).satMono (hP p) (ha _ _) fun l => (hf' l).incl p
    · exact fun p => (ho p).strictEpi (hP p) hY fun l => (hf' l).onto p
    · exact fun m => (hp m).strictEpi (ha _ _) (hK m) fun l => (hf' l).proj m
    · exact fun m => (hk m).satMono hY (hK m) fun l => (hf' l).into m

end Colors
end OAI.NumberTheory.BSD.C11.G.Bridge


namespace OAI.NumberTheory.BSD.QColumn.Uncenters
open C11.G.Bridge ShaFiniteness ShaFiniteness.Stage Palette

variable {C : Stage} [C.Full] {W : C.Obj} {ι ℓ α : Type} [Fintype ι]
  [MeasurableSpace α] {D E : QColumn ι W} {x : Label W.Cut α} {g : α → QHerm ι}
  {s : ℓ → Set α} (h : D.Uncenters E x g) (hs : Diag fun l => x.proj (s l))
include h hs

/-- Colors from central labels. -/
def colors : Colors D.domain ℓ where
  proj l a := (x.sheetWindow a.2).proj (s l)
  idem _ _ := Cell.proj_sq _
  reg l a := by
    rw [Label.range_proj]
    exact ((h.win.val a).splits (s l)).yes
  diag := by change Diag fun l => (x.sheetWindow D.port).proj (s l); rwa [sheetWindow_port]

lemma root (l) : (h.colors hs).root l = x.proj (s l) := by
  change (x.sheetWindow D.port).proj _ = _
  rw [sheetWindow_port]

lemma colors_valid (z) : (h.colors hs).Valid (E.probe z) h.domain.ge := by
  have hw := (h.probe z).windows (D.domain_probe z).ge h.domain.ge
  constructor
  · intro l a
    exact (Chart.splits_iff ..).mp ((hw.symm.val a).splits (s l))
  · intro a b f hf l
    exact (hw.symm.intertwines hf.rational).square (s l)

end OAI.NumberTheory.BSD.QColumn.Uncenters

/-!
# Matched frames

For crossings matched at every path. Degree vanishing on the marked cuts
will use `Paths.d_grade`.
-/

namespace OAI.NumberTheory.BSD.C11.G.Bridge
open ShaFiniteness ShaFiniteness.Stage Palette Cross AuxGeom AG

variable {ι ℓ α : Type} [Fintype ι] [Fintype ℓ] [MeasurableSpace α]
  {C : Stage} [C.Full] {W : C.Obj} {C₀ : ℕ → Stage} {W₀ : ∀ n, (C₀ n).Obj}
  {G : Gauge W ι} {k : C.Scalars Kalg} {k₀ : ∀ n, (C₀ n).Scalars Kalg}
  {u : Ultrafilter ℕ} {g : GrLim W₀ W} {G₀ : ∀ n, Gauge (W₀ n) ι}
  {O : Offset ι ℓ} {e : ℓ → W.End}
  {D E : QColumn ι W} {x : Label W.Cut α} {t : α → QHerm ι}
  {s : ℓ → Set α} {A : G.F.Rep D.domain}
  {v : Bool → Bool → ι → ℤ} {R : Plan v} {H : R.Twist}
  {V : ℓ → VB (pow ι).sp}

lemma matched_frames (hm : G.Matched k k₀ u g G₀ O e)
    (ha : ∀ pos a i, G.Agree g G₀ O e ((R.path pos a).t i)
      (v pos a) (H pos a i) ((R.path pos a).samples i))
    (hc : ∀ l, Nonempty (R.Cert (R.adjust H (O.theta l)) (V l)))
    (hf : G.QFramed A D.port D.win)
    (h : D.Uncenters E x t) (hs : Diag fun l => x.proj (s l)) (he : ∀ l, x.proj (s l) = e l) :
    let P := (h.colors hs).parts (fun l => A.on (V l))
    ∃ f : Frames R.wiring D.domain P.obj,
      (∀ z, f.Valid P.win ((E.chart.windows h.domain.ge).probe z)) ∧
      ∀ pos a, g.cut (fun n => (R.path pos a).edge (G₀ n) (H pos a)) = f.mark pos a := by
  intro P
  let J l := Classical.choice (hc l)
  let y l := A.on (V l)
  let a l := (J l).frames G A (.refl _)
  have hv z l :
      (a l).Valid (y l) ((E.probe z).chart.windows (R := D.domain) h.domain.ge) := by
    have hi := h.win.framed hf z
    rw [QChart.probe_windows] at hi
    exact (J l).frames_self G hi
  obtain ⟨f,mem,valid⟩ := Colors.exists_frames y a (h.colors_valid hs 0) (hv 0)
  refine ⟨f, fun z => ?_, fun pos pm => ?_⟩
  · rw [QChart.probe_windows]
    exact valid _ _ (h.colors_valid hs z) (hv z)
  · ext v
    rw [mem, Paths.match_grade _ hm (ha pos pm)]
    refine forall_congr' fun l => ?_
    rw [h.root hs, he]
    unfold a
    rw [Plan.Cert.mark_frames]
    rfl

end OAI.NumberTheory.BSD.C11.G.Bridge
