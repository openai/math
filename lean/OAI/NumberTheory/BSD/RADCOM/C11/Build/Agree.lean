module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Admissible
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.LimitSig
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Recovery
public import OAI.NumberTheory.BSD.RADCOM.C11.World.FlatAmp
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ScalarLimit
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.UltraPD

/-!
# Agreement at horizontal limit

Column by column, apply comparison-limit at the moving effective test.
This gives horizontal recovery at all vertically recovering regular
cuts. At H/blank configurations these are therefore pack-witnessed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Build.Route
open Sheet Diag Filter Topology

variable [UPTheory]
  {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
  [D.G.Linear KB] [D'.G.Linear KB] [D'.G.Linear ℂ]
  {ι : Type 1} {U : Ultrafilter ι} {u : Ultrafilter ℕ}
variable {β : Beta} {G : QGroup} {F : W.Strong T}
  {L : Joint U T D} {M : Joint u D D'}
  {b : Route β G F L M}
variable {N : Joint (jointU u U) T D'}
  {ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N}

omit [UPTheory] in
open OAI.NumberTheory.HeckeWeil.AR in
private theorem comap_agree {L X : Type*} [RankLat L]
    (d h : Deg X ℝ) {f : L → X} {S}
    (q : (d.comap f).CallsAgree (h.comap f) S)
    (y : L) (hy : d.Reg (f y)) : h.Reg (f y) ∧ d.deg (f y) = h.deg (f y) :=
  ⟨q.reg hy, q.deg hy⟩

namespace Pair
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (c : b.Pair I) (s : b.Landing ν)
variable (m : I → WaveMode G (ℕ × ι) PProbe)

abbrev dv (i : ℕ) : Deg D.G.Cut ℝ :=
  ((b.w i).words.chart (WaveCfg.probes U PProbe.translate (row m i))).D (c.a i)

abbrev DV : Deg D'.G.Cut ℝ :=
  (b.v.words.chart (WaveCfg.probes (jointU u U) PProbe.translate m)).D c.A

theorem DV_le {x} (hx : (c.DV m).Reg x) : x ≤ c.A.total.full :=
  (b.ver.law _).le hx

abbrev VR := Deg.Recover u c.k.Cut (c.dv m) (c.DV m)

theorem VR_of_matrix {xs x}
    (hx : Deg.VRecover u c.cone.Rep (c.matrix m) (c.mat m) xs x) :
    c.VR m (fun i => (xs i).val) x.val := by
  have h : Deg.Recover u c.cone.Rep (c.d m) (c.dlim m) xs x := by
    rw [← funext (c.matrix_test m), ← c.mat_test]
    exact hx.test (c.tendsto_test m)
  exact ⟨c.link.ends.rep_iff.mp h.rep, h.reg, h.ev, h.lim⟩

theorem recover_pair {x y} (hx : (c.DV m).Reg x) (hy : (c.DV m).Reg y) (le : x ≤ y) :
    ∃ xs ys, xs ≤ ys ∧ c.VR m xs x ∧ c.VR m ys y := by
  obtain ⟨_, _, h, h₁, h₂⟩ := (c.limit m).recover_pair
    (x := ⟨x, c.DV_le m hx⟩) (y := ⟨y, c.DV_le m hy⟩) hx hy le
  exact ⟨_, _, fun i => h i, c.VR_of_matrix m h₁, c.VR_of_matrix m h₂⟩

theorem recover {x} (hx : (c.DV m).Reg x) : ∃ xs, c.VR m xs x := by
  obtain ⟨_, _, _, h, _⟩ := c.recover_pair m hx hx le_rfl
  exact ⟨_, h⟩

abbrev horLim := s.r.horizontalLat c.A m

def bundle : M.BLink where
  src := c.obj m
  tgt := s.r.ampObj c.A m
  g := c.k
  pass := Coh.Ultra.Pass.amp (s.flat.wordObj m) c.link

theorem relax :
    Deg.Relax u c.cone.Rep (c.hor m) (c.horLim s m) :=
  Deg.relax_iff_vRelax.mpr
    ⟨(c.hor_net m).relaxBdd c.cone, c.link.ends.vRelax_rankCone
      (Deg.relax_iff_vRelax.mp (c.bundle s m).relax).2⟩

variable [Deg.CompareLimit] [FreeUl u]

theorem comparison :
    (c.dlim m).Compare (c.horLim s m) c.S β (c.corrLim m) ∧
    (c.dlim m).CallsAgree (c.horLim s m) c.S := by
  rw [← c.mat_test]
  refine (Deg.CompareLimit.theorem_all
    (c.limit m) (c.tight m) (c.tendsto_test m) (c.test_nonneg m)
    (c.relax s m) (c.base_stage m)
    (.of_forall c.vis_stage) c.vis_lift c.vis_lat (fun _ => c.vis_reg m)
    β.pos (c.tendsto_corr m) (.of_forall fun i => ?_) (.of_forall fun i x hx => ?_)).2
  · rw [c.matrix_test]
    exact c.cmp_stage m i
  · rw [c.matrix_test]
    exact c.agree_stage m i hx

theorem agree {x} (hx : (c.DV m).Reg x) :
    (s.r.horizontal c.A m).Reg x ∧ (c.DV m).deg x = (s.r.horizontal c.A m).deg x := by
  exact comap_agree (c.DV m) (s.r.horizontal c.A m)
    (f := (Subtype.val : c.A.total.Lat → _)) (c.comparison s m).2 ⟨x, c.DV_le m hx⟩ hx

theorem recovering {xs x} (h : c.VR m xs x) :
    (c.bundle s m).Recover xs x := by
  obtain ⟨hx,eq⟩ := c.agree s m h.reg
  refine ⟨h.rep, hx,
    h.ev.mono fun i hi => (b.sim i).agrees.reg (c.a i) (row m i) hi, ?_⟩
  change Tendsto _ _ (𝓝 ((s.r.horizontal c.A m).deg x))
  rw [← eq]
  exact h.lim.congr' (h.ev.mono fun i hi => (b.sim i).agrees.eq _ _ hi)

variable [Pack.Theory.{1}] [FlatTheory.{0,1,1}] [FreeUl U] [FreeUl (jointU u U)]

omit [DecidableEq I] [Nonempty I] [Deg.CompareLimit] in
theorem pack : Pack.Flat ν (fun i => (b.r i).ampPack (c.a i) (row m i)) c.k
    (s.r.ampPack c.A m) :=
  (s.flat.wordPack m).amp c.link

theorem wit {x} (hm : ∀ j, (m j).IsH) (hx : (c.DV m).Reg x) :
    (s.r.ampPack c.A m).Wit x := by
  have hs i j : (row m i j).IsH := (WaveCfg.isH_comp ..).mpr (hm j)
  have eq : (c.pack s m).link = c.bundle s m := Coh.Ultra.BLink.ext
    (funext fun i => (b.sim i).valid.ampPack_tgt (c.a i) (hs i))
    (s.valid.ampPack_tgt c.A hm) rfl
  obtain ⟨xs, h⟩ := c.recover m hx
  apply (c.pack s m).wit
    (show (c.pack s m).link.Recover xs x from eq.symm ▸ c.recovering s m h)
  exact h.ev.mono fun i hi => (b.sim i).agrees.wit _ _ (hs i) hi

end Pair

theorem Landing.agrees [Deg.CompareLimit] [FreeUl u]
    [Pack.Theory.{1}] [FlatTheory.{0,1,1}] [FreeUl U] [FreeUl (jointU u U)]
    (s : b.Landing ν) : s.r.Agrees b.v.words PProbe.translate where
  reg A m _ hx := by
    obtain ⟨c, rfl⟩ := b.exists_pair A
    exact (c.agree s m hx).1
  eq A m _ hx := by
    obtain ⟨c, rfl⟩ := b.exists_pair A
    exact (c.agree s m hx).2
  wit A m _ hm hx := by
    obtain ⟨c, rfl⟩ := b.exists_pair A
    exact c.wit s m hm hx

end OAI.NumberTheory.BSD.RADCOM.C11.Build.Route
