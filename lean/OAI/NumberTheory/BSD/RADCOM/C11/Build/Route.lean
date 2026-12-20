module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Modes
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.VerticalLimit
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Context for horizontal realization at the limit

* `Route`: vertical column limits and horizontal stage information.
* `Pair`: particular word and column link. Gives rise to local
  visibility at the limit. Given modes at limit, we have vertical EI
  data, correction, and horizontal stage data.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Build
open Sheet Diag Filter Topology

variable [UPTheory]
  {W T D D' : Coh} [W.Here] [T.Here] [D.Here]
  [D.G.Linear KB] [D'.G.Linear KB] [D'.G.Linear ℂ]
  {ι : Type 1} {U : Ultrafilter ι} {u : Ultrafilter ℕ}

structure Route [D'.Here] (β : Beta) (G : QGroup) (F : W.Strong T)
    (L : Joint U T D) (M : Joint u D D') where
  atTop : (u : Filter ℕ) ≤ Filter.atTop
  X : ℕ → D.G.Ob
  w : ∀ i, Plane β (X i)
  e : ℕ → β.Euler (Fin 2)
  E : β.Euler (Fin 2)
  net : Plane.Net u w e E
  l : M.g.UPLink
  v : Plane β l.tgt
  ver : Plane.Vertical l w v
  r : ℕ → Realize G F L PProbe
  vis : ∀ i, Vis (X i)
  sim (i) : (r i).Sim (w i).words PProbe.translate β (e i).correction (vis i)

variable [D'.Here] {β : Beta} {G : QGroup} {F : W.Strong T}
  {L : Joint U T D} {M : Joint u D D'}
  (b : Route β G F L M)

abbrev jointU (u : Ultrafilter ℕ) (U : Ultrafilter ι) :=
  fubiniOn u (fun _ => U) Prod.mk

def row {I P : Type} (m : I → WaveMode G (ℕ × ι) P) (i : ℕ) :
    I → WaveMode G ι P :=
  fun j => (m j).comp (Prod.mk i)

namespace Route

structure Pair (I : Type) [Fintype I] where
  a (i) : ((b.X i).word I).Col
  A : (b.l.tgt.word I).Col
  k : M.g.UPLink
  link : (b.l.word I).Col k a A

theorem exists_pair {I : Type} [Fintype I] (A : (b.l.tgt.word I).Col) :
    ∃ c : b.Pair I, c.A = A := by
  obtain ⟨k,a,h⟩ := b.ver.exists_col A
  exact ⟨⟨a,A,k,h⟩, rfl⟩

def unitPair : b.Pair Unit where
  a i := ((b.X i).word Unit).oneCol
  A := (b.l.tgt.word Unit).oneCol
  k := b.l.word Unit
  link := (b.ver.word_endpoints Unit).col_one

namespace Pair

variable {b} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (c : b.Pair I)

def visible (y : D'.G.Cut) : Prop :=
  ∃ x, c.k.Cut x y ∧ ∀ᶠ i in u, (b.vis i).mem (c.a i) (x i)

def S : Set c.A.total.Lat := {y | c.visible y.val}

abbrev cone := c.link.ends.rankCone

variable (m : I → WaveMode G (ℕ × ι) PProbe)

abbrev matrix (i) : Deg (c.a i).total.Lat (β.Form (I × Fin 2)) :=
  ((b.w i).phase (WaveCfg.phase U (row m i))).lat (c.a i)

abbrev mat : Deg c.A.total.Lat (β.Form (I × Fin 2)) :=
  (b.v.phase (WaveCfg.phase (jointU u U) m)).lat c.A

abbrev eul (i) := (b.e i).amp I (c.a i)
abbrev ew := b.E.amp I c.A

abbrev d (i) : Deg (c.a i).total.Lat ℝ :=
  ((b.w i).words.chart (WaveCfg.probes U PProbe.translate (row m i))).lat (c.a i)

abbrev dlim : Deg c.A.total.Lat ℝ :=
  (b.v.words.chart (WaveCfg.probes (jointU u U) PProbe.translate m)).lat c.A

abbrev corr (i) :=
  (b.e i).correction.on (WaveCfg.probes U PProbe.translate (row m i)) (c.a i)

abbrev corrLim :=
  b.E.correction.on (WaveCfg.probes (jointU u U) PProbe.translate m) c.A

abbrev obj (i) := (b.r i).ampObj (c.a i) (row m i)
abbrev hor (i) := (b.r i).horizontalLat (c.a i) (row m i)
abbrev vis (i) := (b.vis i).lat (c.a i)


abbrev test (_c : b.Pair I) (m : I → WaveMode G (ℕ × ι) PProbe) (i) :=
  WaveCfg.test β U (row m i)
abbrev testLim (_c : b.Pair I) (m : I → WaveMode G (ℕ × ι) PProbe) :=
  WaveCfg.test β (jointU u U) m

theorem matrix_test (i) : (c.matrix m i).test (c.test m i) = c.d m i :=
  Plane.test_mode ..

theorem mat_test : (c.mat m).test (c.testLim m) = c.dlim m :=
  Plane.test_mode ..

omit [Nonempty I] in
theorem tendsto_test : Tendsto (c.test m) u (𝓝 (c.testLim m)) :=
  WaveCfg.tendsto_test ..

omit [Nonempty I] in
theorem test_nonneg : ∀ᶠ i in u, 0 ≤ c.test m i :=
  .of_forall fun _ => WaveCfg.test_nonneg _ _ _

theorem limit : Deg.EILimit c.cone (c.matrix m) (c.mat m) c.eul c.ew :=
  b.ver.eiLimit b.net c.link (WaveCfg.tendsto_phase ..)

theorem tight : Deg.EITight u (c.matrix m) :=
  b.net.tight _ c.link.card

theorem tendsto_corr : Tendsto (c.corr m) u (𝓝 (c.corrLim m)) := by
  change Tendsto (fun i => c.eul i (c.test m i) (c.test m i)) u
    (𝓝 (c.ew (c.testLim m) (c.testLim m)))
  exact Energy.Euler.tendsto_apply (c.limit m).tendsto (c.tendsto_test m) (c.tendsto_test m)

theorem vis_stage (i) : IsSublattice (c.vis i) ∧ ⊥ ∈ c.vis i ∧ ⊤ ∈ c.vis i := by
  have hv := (b.sim i).vis
  have hl := (b.net.stage i).law.law (0 : I → PProbe)
  exact ⟨⟨fun _ h _ k => hv.sup h k, fun _ h _ k => hv.inf h k⟩,
    hv.reg ((hl.law (A := c.a i) trivial).bot),
    hv.reg (hl.full (A := c.a i) trivial)⟩

theorem vis_lift (y) (hy : y ∈ c.S) :
    ∃ x, c.cone.Rep x y ∧ ∀ᶠ i in u, x i ∈ c.vis i := by
  obtain ⟨_, cut, ev⟩ := hy
  obtain ⟨x, e, hx⟩ := c.link.ends.lift_rep cut
  exact ⟨x, hx, (e.and ev).mono fun i hi => show (b.vis i).mem _ (x i).val from hi.1 ▸ hi.2⟩

theorem vis_lat : IsSublattice c.S := by
  constructor
  · rintro x ⟨_, h, e⟩ y ⟨_, k, f⟩
    exact ⟨_, h.sup k, (e.and f).mono fun i hi => (b.sim i).vis.sup hi.1 hi.2⟩
  · rintro x ⟨_, h, e⟩ y ⟨_, k, f⟩
    exact ⟨_, h.inf k, (e.and f).mono fun i hi => (b.sim i).vis.inf hi.1 hi.2⟩

theorem vis_reg {y} (hy : (c.mat m).Reg y) : y ∈ c.S := by
  obtain ⟨x, hx⟩ := (c.limit m).relax.upper hy
  exact ⟨_, c.link.ends.rep_iff.mp hx.rep, hx.ev.mono fun i hi =>
    (b.sim i).vis.reg (p := 0) hi⟩

theorem cmp_stage (i) : (c.d m i).Compare (c.hor m i) (c.vis i) β (c.corr m i) :=
  (b.sim i).compared.cmp _ _

theorem agree_stage (i) {x} (hx : (c.d m i).Reg x) :
    (c.hor m i).Reg x ∧ (c.d m i).deg x = (c.hor m i).deg x :=
  ⟨(b.sim i).agrees.reg (c.a i) (row m i) hx, (b.sim i).agrees.eq _ _ hx⟩

end Pair
end Route
end OAI.NumberTheory.BSD.RADCOM.C11.Build
