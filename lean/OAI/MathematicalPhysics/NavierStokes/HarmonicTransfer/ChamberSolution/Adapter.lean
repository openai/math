module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Retention
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Splice
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Place
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint

/-!
# Reading a terminal solver

Paper II A14–17. From `Scroll`, recording virtual solutions, to a
`Reel` reading the actual cell and vacuum values for one stage. Ingredients:
equations and estimates for a stamp, seam comparisons, vacuum decomposition
and joint regularity of the jump solution. Assembled at end as
`Adapter.Tracks` (on the full stage; gives stamps) and
`Adapter.Tracks.season` (on a clipped interval; also good vacuum).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Set FiberEquations ThroughLayer
open scoped FastCol FastPack FastScroll

variable [Scale]

/-! ## Componentwise properties -/

namespace Patch

variable {A B : Type} (p : Patch A)

def assemble (f : Var → A) : Patch A :=
  ofStory (.ofParts (fun _ => ()) (fun j => f (.cell j))) (.mk (f .r) (f .z) (f .ang))

omit [Scale] in
theorem part_via (f : A → B) (j) : (p.via f).part j = f (p.part j) := by
  cases j with | cell j => cases j <;> rfl | _ => rfl

omit [Scale] in
theorem of_part {p p' : Patch A} (h : ∀ j, p.part j = p'.part j) : p = p' :=
  congrArg assemble (funext h)

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

theorem disc_iff {f : 𝓡 → Patch Y} :
    Disc f ↔ ∀ j, Disc fun x => (f x).part j := by
  rw [Var.all, Story.CellVar.all]
  simp only [disc_prod_iff]
  rfl

variable [Model X X₀] [Model Y Y₀] [Model Z Z₀] {P : Set X} {x : X} {M : ℝ}

theorem reg_pair {f : X → Y × Z} :
    RegularOn f P ↔ RegularOn (fun y => (f y).1) P ∧ RegularOn (fun y => (f y).2) P :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prod h.2⟩

theorem reg_iff {f : X → Patch Y} :
    RegularOn f P ↔ ∀ j, RegularOn (fun y => (f y).part j) P := by
  rw [Var.all, Story.CellVar.all]
  simp only [reg_pair]
  rfl

theorem jet_pair {f : X → Y × Z} :
    JetBound P f x M ↔ JetBound P (fun y => (f y).1) x M ∧ JetBound P (fun y => (f y).2) x M :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prod_same h.2⟩

theorem jet_iff {f : X → Patch Y} :
    JetBound P f x M ↔ ∀ j, JetBound P (fun y => (f y).part j) x M := by
  rw [Var.all, Story.CellVar.all]
  simp only [jet_pair]
  rfl

theorem part_light (v : Patch 𝓡) {j : Var} (hj : j ≠ .cell .p) :
    v.light.part j = v.part j := by
  cases j with
  | cell j => cases j <;> first | rfl | exact (hj rfl).elim
  | _ => rfl

end Patch

namespace Scroll

variable [EmissionCurve] {b : Tile Face} [CellCap b]

theorem part_cell (p : Scroll b) (u i s j) :
    (p.cell u i s).part j = cre (p.panel.part j u i s) :=
  p.panel.part_via (fun f => cre (f u i s)) j

section
variable {I : Type}
variable [Params] [EmissionCurve.Props] [EmissionCurve.Fits b]

/-- Velocity is not in a story, but obtained by differential algebra. -/
theorem closed (p : I → Scroll b) (P : (I → b.FVol) → Prop)
    (add : ∀ {f g}, P f → P g → P fun i => f i + g i)
    (mul : ∀ {f g}, P f → P g → P fun i => f i * g i)
    (pd : ∀ (v : Site) {f}, P f → P fun i => stripMap (TrigonometricField.pd v) (f i))
    (lift : ∀ {F f A}, EmissionCurve.Stamp F f A → P fun _ => (page b).lift F)
    (hp : ∀ j, P fun i => (p i).story.cell j) :
    ∀ j, P fun i => (p i).panel.part j := by
  have d {f} (hf : P f) : P (fun i => (page b).D (p i).story.film (f i)) :=
    add (add (add (pd (.axis .time) hf) (mul (hp .u) (pd (.axis .space) hf)))
      (mul (hp .v) (pd (.axis .angle) hf))) (mul (hp .w) (pd .vertical hf))
  have r := add (lift (EmissionCurve.stamp_R b)) (mul (hp .h) (lift (EmissionCurve.stamp_nr b)))
  have z := add (lift (EmissionCurve.stamp_Z b)) (mul (hp .h) (lift (EmissionCurve.stamp_nz b)))
  refine Patch.Var.all.mpr ⟨fun j => ?_, d r, d z, mul r (hp .v)⟩
  simpa only [panel, Patch.cell_ofStory] using hp j

theorem disc_cell {p : 𝓡 → Scroll b} (hp : Disc fun z => (p z).story) (u i s) :
    Disc fun z => (p z).cell u i s := by
  apply Patch.disc_iff.mpr
  intro j
  simp only [part_cell]
  have h := closed p Disc Disc.add Disc.mul
    (fun v _ hf => hf.map ((stripMap (TrigonometricField.pd v)).restrictScalars 𝓡))
    (fun _ => .const _) (Story.disc_iff.mp hp).1 j
  exact (((h.apply u).apply i).map ((TrigonometricField.evL s).restrictScalars 𝓡)).map cre

end

namespace Poised
variable {f g : TrigonometricField b.qSlab}

theorem add (hf : Poised f) (hg : Poised g) : Poised (f + g) :=
  ⟨by rw [star_add, hf.real, hg.real], hf.periodic.add hg.periodic, hf.angular.add hg.angular⟩

theorem mul (hf : Poised f) (hg : Poised g) : Poised (f * g) :=
  ⟨by rw [star_mul', hf.real, hg.real], hf.periodic.mul hg.periodic, hf.angular.mul hg.angular⟩

theorem pd (hf : Poised f) (v) : Poised (TrigonometricField.pd v f) :=
  ⟨by rw [← TrigonometricField.pd_star, hf.real], hf.periodic.pd _, hf.angular.pd _⟩

end Poised

omit [EmissionCurve] in
theorem lev_read (f : b.FVol) (n u i y q) :
    (page b).lev n u i y q f = f u i ((n, y), q) := by
  rw [page, fld_lev, TrigonometricField.ev_apply]

variable [PagesTheory] [Params]

theorem lift_poised {F : TrigonometricField b} {f A} (h : EmissionCurve.Stamp F f A) (u i) :
    Poised ((page b).lift F u i) := by
  have g : EmissionCurve.Stamp ((page b).lift F u i) f A := by
    refine ⟨h.symbol, ?_⟩
    rintro ⟨⟨n, y⟩, q⟩ ⟨⟨hn, hy⟩, hq⟩
    rw [← lev_read, (page b).lev_lift _ _ _ hn hy hq, page,
      fld_ev, TrigonometricField.ev_apply, h.apply hn]
    rfl
  refine ⟨g.star, g.periodic, fun x hx hx' => ?_⟩
  rw [g.apply hx', g.apply hx, map_add]
  exact congrArg (fun s => (f s : 𝓒)) (add_zero _)

variable [EmissionCurve.Props] [EmissionCurve.Fits b]

theorem Sound.poised_part [Skyline] {p : Scroll b} {σ} (h : p.Sound σ) (j u i) :
    Poised (p.panel.part j u i) :=
  closed (fun _ => p) (fun f : Unit → b.FVol => Poised (f () u i))
    (fun hf hg => hf.add hg) (fun hf hg => hf.mul hg)
    (fun v _ hf => by dsimp; rw [stripMap_apply]; exact hf.pd v)
    (fun hw => lift_poised hw u i)
    (fun j' => h.poised.cell j' u i) j

end Scroll

/-! ## Witnessing the equations

We build the layer `Reader` by ordinary evaluations. Thus the key
issue is verifying vacuum traces (rim evaluation and correctness
of the branch interpretation). -/

namespace Scroll

variable {b : Tile Face} [CellCap b] {I : Set 𝓡}

theorem mem_sites (hi : nodes I ⊆ b.dom) : sites I ⊆ b.qSlab.dom :=
  fun _ hs => ⟨⟨hi hs.1, hs.2.1⟩, hs.2.2⟩

def reader (b : Tile Face) [CellCap b] : Reader (page b) := ⟨id, fun _ => .id _ _⟩

theorem base (n f) : (reader b).base n f = f n := by
  change TrigonometricField.ev _ f = f n
  exact TrigonometricField.ev_apply ..

theorem layer (u i s f) : (reader b).layer u i s f = f u i s :=
  lev_read f s.node u i s.y s.q

theorem at_pd {X} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] {c : Tile X} (f : TrigonometricField c) {x} (hx : x ∈ c.dom) (v) :
    HasRegularDerivAlongAt x v f (TrigonometricField.pd v f x) :=
  ⟨(f.jet hx).reg, (TrigonometricField.pd_apply _ _ hx).symm⟩

theorem valid (hi : nodes I ⊆ b.dom) : (reader b).Valid I where
  mem := hi
  dh k f _ hn := by
    simp only [base]
    cases k <;> exact at_pd _ (hi hn) _
  dhL u i k f _ hs := by
    simp only [layer]
    cases k <;> simp only [page, Page.dhL, fld_dtL, fld_dxL, fld_daL] <;>
      exact at_pd _ (mem_sites hi hs) _
  dq u i f _ hs := by
    simp only [layer, fld_dq]
    exact at_pd _ (mem_sites hi hs) _

/-- Conversion to Cartesian coordinates after complex-field evaluation. -/
public def earth (a : 𝓡) : Air 𝓒 →L[𝓡] 𝓡 × AsymptoticVector3 :=
  let L : Trip 𝓡 →L[𝓡] AsymptoticVector3 :=
    LinearMap.toContinuousLinearMap ⟨⟨Trip.cart a, Trip.cart_add a⟩, Trip.cart_smul a⟩
  cre.prodMap (L.comp (cre.prodMap (cre.prodMap cre)))

theorem earth_apply (a v) :
    earth a v = (cre v.φ, Trip.cart a (v.v.via cre)) := rfl

variable [EmissionCurve] {p : Scroll b} {P : Pic}

/-- The branches archived by this picture give exactly the total Air
reading of the scroll after adding incident. -/
@[expose] public def Accounts (p : Scroll b) (P : Pic) (I : Set 𝓡) : Prop :=
  ∀ i, ∀ n ∈ nodes I, ∀ h, ‖h‖ < Column.reach →
    earth n.a (p.readAir i n h) =
      P.branch i n.t (n.atHeight h) + P.inc n.t (rail.place n h)

namespace Sound
variable [Params] [Skyline] {σ}
variable (h : p.Sound σ)
include h

theorem rim_read (hc : P.cell = p.cell) (i) {n} (hn : n ∈ b.dom) :
    (p.story.rim i).h n = ↑(P.rim i n).h := by
  have hall (u j q) := (TrigonometricField.ofReal_cre_apply (h.poised.h u j).real ((n, 0), q)).symm
  have hk := h.laws.mech.height n hn
  simp only [lev_read] at hk
  simp only [page, fld_ev, TrigonometricField.ev_apply] at hk
  cases i
  · rw [Pic.rim, hc]; exact hk.inner.symm.trans (hall ..)
  · rw [Pic.rim, hc]; exact hk.outer.symm.trans (hall ..)

public theorem rim_lt (hc : P.cell = p.cell) (i) {n} (hn : n ∈ b.dom) :
    ‖(P.rim i n).h‖ < Column.reach := by
  simpa [h.rim_read hc i hn] using
    ((p.story.rim i).h.norm_apply_le n).trans_lt (h.rim i)

theorem auth [PagesTheory] [EmissionCurve.Props] [EmissionCurve.Fits b] (hi : nodes I ⊆ b.dom)
    (hc : P.cell = p.cell) (ha : p.Accounts P I) :
    P.Auth rail I (weight (terminalCoeff σ)) := by
  have total i {n} (hn : n ∈ nodes I) :
      P.total rail i n = earth n.a (p.readAir i n (P.rim i n).h) :=
    (ha i n hn _ (h.rim_lt hc i (hi hn))).symm
  let E i := (column b).eval (p.story.rim i).h
  have eval (i) {n} (hn : n ∈ nodes I) {F} (hF : star F = F) :
      (reader b).base n (E i F) = ↑(cre (F (n, (P.rim i n).h))) := by
    rw [base]
    exact (Column.fld_eval_apply _ _ _ (h.rim i) (hi hn) (h.rim_read hc i (hi hn)) F).trans
      (TrigonometricField.ofReal_cre_apply hF _).symm
  exact .of_tells (r := reader b) (φ := fun i => E i (p.air i).φ)
    (V := fun i => (p.air i).v.via (E i)) {
    valid := valid hi
    maps := hi
    laws := h.laws
    meets := h.traces
    wall := fun {n} hn => by
      unfold Wall.via
      simp only [base]
      exact Prod.ext (Prod.ext ((EmissionCurve.stamp_R b).apply (hi hn))
        ((EmissionCurve.stamp_Z b).apply (hi hn)))
        (Prod.ext ((EmissionCurve.stamp_nr b).apply (hi hn))
          ((EmissionCurve.stamp_nz b).apply (hi hn)))
    weight := fun u i _ hs => by rw [layer]; exact h.coefficient u i (mem_sites hi hs)
    cell := fun u i {s} _ => by
      refine Patch.of_part fun j => ?_
      change (p.panel.via _).part j = _
      rw [hc, Patch.part_via, Patch.part_via, part_cell, layer]
      exact (TrigonometricField.ofReal_cre_apply (h.poised_part j u i).real s).symm
    traceφ := fun i _ hn => by
      rw [total i hn]
      exact eval i hn (h.realAir i).φ
    traceV := fun i _ hn => by
      rw [total i hn]
      simp only [earth_apply, Trip.cyl_cart]
      exact Prod.ext (eval i hn (h.realAir i).r)
        (Prod.ext (eval i hn (h.realAir i).z) (eval i hn (h.realAir i).ang))
  }

end Sound
end Scroll

/-! ## Stamping -/

section

theorem crisp_floor {T} (ht : 0 ≤ T) : crispCap ⊆ floorCap T :=
  fun _ hs => ⟨hs.1.trans (by tfast), by rw [hs.2.1, norm_zero]; exact ht⟩

variable [z : Params]

namespace Scroll

variable [EmissionCurve] {b : Tile Face} [CellCap b] {p : Scroll b}

omit [Params] [EmissionCurve] in
theorem at_jet {f : b.FVol} {M} (hf : ‖f‖ ≤ M) {P} (hcap : P ⊆ b.qSlab.cap) (u i)
    {s} (hs : s ∈ b.qSlab.dom) :
    JetBound P (f u i) s M :=
  (((f u i).jet hs).mono_set hcap).mono ((strip_norm_le ..).trans hf)

variable [Skyline] {σ : 𝓡}

public theorem Sound.of_slim [FarApart] (h : p.Sound σ) (hp : p.Slim)
    (hv : {s | ‖s‖ ≤ scalePowerNorm (-1000)} ⊆ b.qSlab.cap) : p.Calibre := by
  have frame : ∀ j, ‖p.panel.part j‖ ≤ fare := by
    have v := h.speed.trans (show _ ≤ fare by tfast)
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at v
    refine Patch.Var.all.mpr ⟨fun j => ?_, v⟩
    rw [panel, Patch.cell_ofStory]
    exact (p.story.norm_cell j).trans (hp.trans (by tfast))
  exact ⟨fun _ hs => hv hs.1, fun j => (frame j).trans (by tfast),
    fun j _ u i _ hs => at_jet (frame j) (fun _ he => hv (he.1.trans (by tfast))) u i hs⟩

variable {I : Set 𝓡}

namespace Sound

variable (h : p.Sound σ)
include h

theorem height_lt (u i s) : ‖(p.cell u i s).h‖ < ‖EmissionCurve.width‖ :=
  (norm_cre_le _).trans_lt <| ((p.story.film.h u i).norm_apply_le s).trans_lt <|
    (strip_norm_le ..).trans_lt h.height

variable (hc : p.Calibre)
include hc

theorem crisp (u i) {s} (hs : s ∈ b.qSlab.dom) :
    JetBound crispCap (Patch.head ∘ p.cell u i) s (scalePowerNorm 10000) := by
  have w : ‖EmissionCurve.width‖ ≤ scalePowerNorm 10000 := by tfast
  have hv := h.speed
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hv
  have one {f} (hf : ‖f‖ ≤ scalePowerNorm 10000) :=
    (at_jet (b := b) hf ((crisp_floor (Real.exp_pos _).le).trans hc.floor) u i hs).cre
  simp only [Patch.jet_pair]
  exact ⟨⟨one hv.1, one hv.2.1, one hv.2.2⟩, one (h.height.le.trans w), one h.density⟩

theorem stamp [FarApart] [EmissionCurve.Props] [EmissionCurve.Fits b] [PagesTheory] {P : Pic}
    (hi : nodes I ⊆ b.dom) (op : IsOpen I) (hf : p.Ferries I) (e : P.cell = p.cell)
    (ha : p.Accounts P I) :
    P.Stamp rail terminalRate I (terminalCoeff σ) fare where
  auth _ ht := ⟨I, op, ht, h.auth hi e ha⟩
  reg u i := by
    rw [e, Patch.reg_iff]
    simp only [part_cell]
    exact fun j => ((p.panel.part j u i).reg.mono (mem_sites hi)).cre
  heavy u i _ hs := by
    rw [e, Patch.jet_iff]
    simp only [part_cell]
    exact fun j =>
      (at_jet (hc.price j) ((norm_floor (by tfast)).trans hc.floor) u i (mem_sites hi hs)).cre
  light u i _ hs := by
    rw [e, Patch.jet_iff]
    intro j
    by_cases hj : j = .cell .p
    · subst j
      exact (JetBound.const (0 : 𝓡)).mono (by rw [norm_zero]; exact (Real.exp_pos _).le)
    · simp only [Function.comp_apply, Patch.part_light _ hj, part_cell]
      exact (hc.light j hj u i _ (mem_sites hi hs)).cre
  meridian u i _ hs := by
    have v : ((((0, rail.per), 0), 0), 0) = EmissionCurve.per •
      (HarmonicTransfer.Frame.ez : Site) := by
      change _ = EmissionCurve.per • ((((0, 1), 0), 0), 0)
      simp [Prod.smul_mk, rail]
    rw [e]
    apply Patch.of_part
    simp only [part_cell]
    intro j
    have hx := mem_sites hi (sites_dx hs rail.per)
    rw [v] at hx ⊢
    rw [(h.poised_part j u i).periodic (mem_sites hi hs) hx]
  angle u i _ hs := by
    rw [e]
    apply Patch.of_part
    simp only [part_cell]
    exact fun j => congrArg cre ((h.poised_part j u i).angular (mem_sites hi hs)
      (mem_sites hi (sites_da hs _)))
  quiet u i s hs hr := by
    rw [e]
    change cre (p.story.film.w u i s) = 0
    rw [h.quiet u i (mem_sites hi hs) hr, map_zero]
  marker u i s hs hn hg := by
    rw [e]
    change cre (p.story.film.w u i s) = 0
    rw [h.marker u i (mem_sites hi hs) hn hg, map_zero]
  ferries u i y hy := by
    unfold Pic.drift
    rw [e]
    exact hf u i y hy

end Sound
end Scroll

end

/-! ## Exact agreements -/

namespace Scroll

variable [EmissionCurve] [Params] [EmissionCurve.Props]
  {a b : Tile Face} [EmissionCurve.Fits a] [EmissionCurve.Fits b]

variable [CellCap a] [CellCap b] [PagesTheory]
  {p : Scroll a} {q : Scroll b}

theorem panel_agree {S} (h : SameArea S a b)
    (he : SameStory S p.story q.story) :
    ∀ j, SameLayer S (p.panel.part j) (q.panel.part j) := by
  have v := h.velocity Face.et Face.ex Face.ea (EmissionCurve.same_surface h.left h.right) he.film
  refine Patch.Var.all.mpr ⟨fun j => ?_, v.r, v.z, v.a⟩
  simpa only [panel, Patch.cell_ofStory] using he.cell j

/-- Agreement passes to velocity by change-of-tile on the
interior and continuity at the endpoints. -/
public theorem cell_agree {I} (hc : I ⊆ closure (interior I)) (ha : nodes I ⊆ a.dom)
    (hb : nodes I ⊆ b.dom) (he : SameStory (nodes I) p.story q.story)
    (u i) :
    EqOn (p.cell u i) (q.cell u i) (sites I) := by
  have hh : nodes (interior I) ⊆ nodes I := nodes_mono interior_subset
  have h : SameArea (nodes (interior I)) a b :=
    ⟨nodes_open isOpen_interior, hh.trans ha, hh.trans hb⟩
  intro s hs
  refine Patch.of_part fun j => ?_
  rw [part_cell, part_cell]
  apply congrArg cre
  let here (t : 𝓡) : Site := ((((t, s.x), s.a), s.y), s.q)
  have co : ContinuousOn here I := by unfold here; fun_prop
  have me : MapsTo here I (sites I) := fun _ ht => ⟨ht, hs.2⟩
  have e : EqOn (fun t => p.panel.part j u i (here t))
      (fun t => q.panel.part j u i (here t)) (interior I) :=
    fun t ht => panel_agree (p := p) (q := q) h (he.mono hh) j
      (here t).node ht u i s.y hs.2.1 s.q hs.2.2
  exact e.of_subset_closure
    ((p.panel.part j u i).reg.continuousOn.comp co fun _ ht => mem_sites ha (me ht))
    ((q.panel.part j u i).reg.continuousOn.comp co fun _ ht => mem_sites hb (me ht))
    interior_subset hc hs.1

end Scroll

/-! ## Vacuum readings and blank jump values -/

namespace Scroll

open EmissionCurve.Shoal (sheet)

public theorem earth_cyl (a φ v) :
    earth a ((Air.cyl a φ v).via (algebraMap 𝓡 𝓒)) = (φ, v) :=
  Prod.ext (cre_ofReal _) (by
    refine Eq.trans ?_ (Trip.cart_cyl a v)
    exact congrArg (Trip.cart a) (Prod.ext (cre_ofReal _) (Prod.ext (cre_ofReal _) (cre_ofReal _))))

variable [EmissionCurve] {τ ξ α : Tile 𝓡}

theorem earth_sample (φ : 𝓡 → AsymptoticVector3 → 𝓡) (n : Node) (h) :
    earth n.a (Incident.sample φ n.t n.x n.a h) =
      spate φ n.t (rail.place n h) :=
  earth_cyl n.a _ _

public theorem Play.earth {b b' : Tile Face} [CellCap b] [CellCap b']
    {p : Scroll b} {d : Addendum (sheet τ ξ α)} {older : Scroll b'} {retime fac φ}
    (hp : p.Play d older retime fac φ) (i) {n} (hn : n.t ∈ τ.dom) {h} (hh : ‖h‖ < Column.reach) :
    earth n.a (p.readAir i n h) =
      fac n.t • earth n.a (older.readAir i ((retime n.t, n.x), n.a) h) +
        spate φ n.t (rail.place n h) + EmissionCurve.Shoal.shore cre i d (n.t, n.atHeight h) := by
  have e := hp i _ hn n.x n.a h hh
  rw [show p.readAir i n h = _ from e, map_add, map_add, map_smul, earth_sample _ n]
  rfl

end Scroll

open EmissionCurve EmissionCurve.Shoal

namespace Addendum.Blank

variable [EmissionCurve] {τ ξ α : Tile 𝓡}
variable [Params] [EmissionCurve.Props] [Admits ξ] [Admits α]
  {d : Addendum (sheet τ ξ α)} {t} (h : d.Blank t)
include h

public theorem current (ht : t ∈ τ.dom) {x} (hx : x ∈ outside) :
    d.current t x = 0 := by
  have e : sea t x d = sea t x (0 : Addendum (sheet τ ξ α)) :=
    sea_congr ht ht (fun a b => (h a b).1.trans (TrigonometricField.zero_apply _).symm)
      (fun a b => (h a b).2.trans (TrigonometricField.zero_apply _).symm)
        (by rintro ⟨z, e⟩; exact hx z e)
  rw [Addendum.current, water, e, map_zero]
  exact Prod.ext (map_zero _) (funext fun _ => map_zero _)

public theorem shore (ht : t ∈ τ.dom) (s) {y : AsymptoticVector3} (hy : ‖y 2‖ < Column.reach) :
    Shoal.shore cre s d (t, y) = 0 := by
  let n : Node := ((t, y 0), y 1)
  let rd := TrigonometricField.ev (b := (sheet τ ξ α).sky) (n, y 2)
  have e : (solve s d).via rd = (solve s (0 : Addendum (sheet τ ξ α))).via rd :=
    solve_congr s ht ht (fun a b => (h a b).1.trans (TrigonometricField.zero_apply _).symm)
      (fun a b => (h a b).2.trans (TrigonometricField.zero_apply _).symm) (y 0) (y 1) hy
  rw [map_zero] at e
  have v : (solve s d).via rd = 0 :=
    e.trans (Prod.ext (map_zero rd) (Prod.ext (map_zero rd)
      (Prod.ext (map_zero rd) (map_zero rd))))
  change Scroll.earth n.a ((solve s d).via rd) = 0
  rw [v, map_zero]

end Addendum.Blank

/-! ## Joint regularity -/

section

open Filter
open scoped Topology

variable [Params]

/-- Joint regularity along the diagonal. -/
theorem diag_water [FarApart] {f : 𝓡 → Gap.Water}
    {S} (op : OpenRep S) (hs : ∀ s ∈ S, s.1.2 ∈ disk)
    (hr : ∀ σ, RegularOn (f σ) S)
    (hd : ∀ s, RigOn (fun σ => f σ s) loose) :
    RegularOn (fun s => f s.1.2 s) S := by
  have reg := Disc.joint op (f := fun z => f (stressUnit * z))
    (fun _ _ => hr _) (fun s _ => disc_loose (hd s))
  exact (reg.comp (((RegularOn.const stressUnit⁻¹).mul RegularOn.id.fst.snd).prod RegularOn.id)
    (fun _ h => ⟨stress_pull (hs _ h), h⟩)).congr
      (fun _ _ => by simp only [mul_inv_cancel_left₀ stressUnit_ne])

variable [EmissionCurve]

namespace Addendum

variable {τ ξ α : Tile 𝓡}

omit [Params] in
theorem disc_shore {d : 𝓡 → Addendum (sheet τ ξ α)} (hd : Disc d) (i t) (y : AsymptoticVector3) :
    Disc fun z => Shoal.shore cre i (d z) (t, y) := by
  let ev := (TrigonometricField.evL (b := (sheet τ ξ α).sky) (((t, y 0), y 1), y 2)).restrictScalars 𝓡
  have h := hd.map ((solve i).restrictScalars 𝓡)
  exact (Air.disc_via ev h).map (Scroll.earth (y 1))

variable [EmissionCurve.Props] [Admits ξ] [Admits α]

/-- The jump-solution family. -/
def family (d : 𝓡 → Addendum (sheet τ ξ α)) : Gap.Vacuum :=
  (fun s => (pool cre (d s.1.2)).1 s, fun i s => (pool cre (d s.1.2)).2 i s)

theorem family_good [FarApart]
    {d : 𝓡 → Addendum (sheet τ ξ α)} (hd : RigOn d loose)
    {I} (op : OpenRep I) (hi : I ⊆ τ.dom) :
    (collar (base I)).Good (family d) := by
  have slices σ : (collar (base I)).Good (pool cre (d σ)) :=
    Gap.Collar.Good.restrict
      (JumpSolver.pool_good _ (Or.inl rfl)) (fun _ hs => ⟨hi hs.1, trivial⟩)
  have valid := Track.valid (open_base op)
  exact {
    physical := {
      reg := diag_water (Gap.Collar.Valid.open_outside valid valid.center)
        (fun _ h => h.1.2) (fun σ => (slices σ).physical.reg)
        (fun _ _ h e => disc_current (hd h e) _ _)
      harm := fun {p} => (slices p.2).physical.harm
    }
    branch i := {
      reg := diag_water (Gap.Collar.Valid.open_tube valid)
        (fun _ h => h.1.2) (fun σ => ((slices σ).branch i).reg)
        (fun _ _ h e => disc_shore (hd h e) i _ _)
      harm := fun {p} => ((slices p.2).branch i).harm
    }
    per := fun i {p} => (slices p.2).per i
    agree := fun {i s} => (slices s.1.2).agree (i := i)
  }

theorem decay (d : Addendum (sheet τ ξ α)) {t} (ht : t ∈ τ.dom) :
    Tendsto (fun x => (d.current t x).2) (Bornology.cobounded _) (𝓝 0) := by
  have h : Tendsto (fun x : AsymptoticVector3 => ‖x‖ ^ 2) (Bornology.cobounded _) atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_norm_cobounded_atTop
  refine squeeze_zero_norm' ?_ (h.const_div_atTop (‖d‖ * EmissionCurve.span))
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop EmissionCurve.span)] with x hx
  apply le_trans _ (JumpSolver.sea_basic d ht (SolveTheory.clear_far x hx)).decay_v.norm
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (norm_cre_le _).trans (norm_le_pi_norm _ _)

end Addendum

end

/-! ## From scroll to phase -/

public section

namespace Adapter

variable [Capacity] [Params]

abbrev probes := promptSet ×ˢ loose

private theorem at_prompt {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : Prompt × 𝓡 → E} (hf : RigOn f probes) {q : Prompt} (hq : q.OK) :
    RigOn (fun σ => f (q, σ)) loose :=
  fun _ h he => hf ((Disc.const q).prodMk h) (fun _ hz => ⟨hq, he _ hz⟩)

variable [EmissionCurve] [Skyline]

/-- Phases (including joint vacuum regularity), with analytic
exterior values as prompts vary. -/
structure Season (f : Prompt → Reel) (I : Set 𝓡) (C : ℝ) : Prop where
  phase {q : Prompt} : q.OK → (f q).Phase I C
  rig {t} : t ∈ I → ∀ x ∈ outside, RigOn (fun z => (f z.1 z.2).vac t x) probes

variable {b : Tile Face} [CellCap b] {τ ξ α : Tile 𝓡}

/-- Stage data in agreement. On the full tile times.
No joint vacuum regularity required. -/
structure Tracks (p : Prompt → 𝓡 → Scroll b)
    (φ : Prompt → 𝓡 → AsymptoticVector3 → 𝓡) (W : Prompt → Gap.Vacuum)
    (d : Prompt → 𝓡 → Addendum (sheet τ ξ α)) : Prop where
  mem : nodes τ.dom ⊆ b.dom
  post {q : Prompt} : q.OK → ∀ σ ∈ loose, (p q σ).Sound σ ∧ (p q σ).Calibre ∧ (p q σ).Ferries τ.dom
  accounts {q : Prompt} : q.OK → ∀ σ ∈ loose,
    (p q σ).Accounts (Reel.stage (p q) (φ q) (W q) (d q) σ) τ.dom
  story : RigOn (fun z => (p z.1 z.2).story) probes
  jump : RigOn (fun z => d z.1 z.2) probes

namespace Tracks

variable [FarApart] [EmissionCurve.Props] [PagesTheory] [EmissionCurve.Fits b]
  {p : Prompt → 𝓡 → Scroll b} {φ : Prompt → 𝓡 → AsymptoticVector3 → 𝓡} {W : Prompt → Gap.Vacuum}
  {d : Prompt → 𝓡 → Addendum (sheet τ ξ α)}
  (h : Tracks p φ W d)
include h

theorem stamp {q : Prompt} (hq : q.OK) {σ} (hσ : σ ∈ loose) :
    (Reel.stage (p q) (φ q) (W q) (d q) σ).Stamp rail terminalRate τ.dom (terminalCoeff σ) fare :=
  let g := h.post hq σ hσ
  g.1.stamp g.2.1 h.mem τ.isOpen g.2.2 rfl (h.accounts hq σ hσ)

/-- Clip to an `OpenRep` window and certify the vacuum as well:
just the properties we inherit, and incident stream, to check. -/
theorem season [Admits ξ] [Admits α] {I} (op : OpenRep I) (hi : I ⊆ τ.dom)
    (stream : ∀ {q : Prompt}, q.OK → Stream I (φ q))
    (water : ∀ {q : Prompt}, q.OK →
      (collar (base I)).Good (W q) ∧ Gap.Decays (base I) (W q).1)
    (rig : ∀ t ∈ I, ∀ x ∈ outside, RigOn (fun z => (W z.1).1 ((t, z.2), x)) probes) :
    Season (fun q => Reel.stage (p q) (φ q) (W q) (d q)) I fare where
  rig ht x hx _ hd he := (rig _ ht x hx hd he).add (Addendum.disc_current (h.jump hd he) _ _)
  phase {q} hq := {
    stamp _ hσ := (h.stamp hq hσ).mono hi le_rfl
    rig u i s _ _ hd he := Scroll.disc_cell (at_prompt h.story hq hd he) u i s
    crisp σ hσ u i _ hs :=
      let g := h.post hq σ hσ
      g.1.crisp g.2.1 _ _ (Scroll.mem_sites h.mem (sites_mono hi hs))
    narrow σ hσ u i _ _ := (h.post hq σ hσ).1.height_lt ..
    clear := {
      reg := (stream hq).reg
      harmonic := (stream hq).fluid
      good := Gap.Collar.Good.add (Track.valid (open_base op)) (water hq).1
        (Addendum.family_good (at_prompt h.jump hq) op hi)
      decay s hs := by
        simpa only [add_zero] using!
          ((water hq).2 _ hs).add ((d q s.2).decay (hi hs.1))
    }
  }

end Tracks
end Adapter
end

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
