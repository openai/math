module
public import OAI.NumberTheory.BSD.C10.Query.Waves
public import OAI.NumberTheory.BSD.C10.Query.W
public import OAI.NumberTheory.BSD.C10.Sec.ActualAPI
public import OAI.NumberTheory.BSD.C10.Scan.Tens

set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Filter Topology
open scoped NNReal OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

/-- Each anchor wave has mass tending to zero. -/
def massFilter (ι : Type) : Filter (ι → WaveSum) :=
  comap (fun u j => (u j).mass) (𝓝 0)

theorem tendsto_massFilter_iff {ι : Type} {α : Type*} {l : Filter α} {u : α → ι → WaveSum} :
    Tendsto u l (massFilter ι) ↔ ∀ j, Tendsto (fun x => (u x j).mass) l (𝓝 0) :=
  tendsto_comap_iff.trans tendsto_pi_nhds

theorem tendsto_mass_massFilter {ι : Type} (j : ι) :
    Tendsto (fun u => (u j).mass) (massFilter ι) (𝓝 0) :=
  tendsto_massFilter_iff.mp tendsto_id j

theorem tendsto_massFilter_comp {ι κ : Type} (f : ι → κ) :
    Tendsto (fun u => u ∘ f) (massFilter κ) (massFilter ι) :=
  tendsto_massFilter_iff.mpr fun j => tendsto_mass_massFilter (f j)

namespace Actual

variable {G : PhaseGroup} {D : Deck G} (A : Actual D) (c : Cfg) (i : Ind)

abbrev secFin : D.A.N.Obj := (A.engine.sec c).fin i

/-- Single node kernel, pulled back to section. -/
def knot (z : c.NodeAll (spanN i)) (w : WaveSum) :
    (D.A.nG.obj (A.secFin c i)).Cut :=
  (D.A.nG.map (A.embed c i)).comap ((A.player.secArena c i).K z (w.profile G))

/-- Imposition at one anchor. -/
def qpart (j : c.A) (w : WaveSum) : (D.A.nG.obj (A.secFin c i)).Cut :=
  ⨅ k, A.knot c i (c.viaAnc (j,k)) w

variable (u : c.A → WaveSum)

/-- Imposition at all anchors. -/
def impose : (D.A.nG.obj (A.secFin c i)).Cut :=
  ⨅ j, A.qpart c i j (u j)

/-- Imposition with shift: total comass plus M. -/
def mold (M : ℝ) : Mold D (A.secFin c i) :=
  ⟨A.impose c i u, waveCost i u + M⟩

@[simp]
theorem mold_cut (M : ℝ) : (A.mold c i u M).cut = A.impose c i u := rfl

@[simp]
theorem mold_shift (M : ℝ) : (A.mold c i u M).shift = waveCost i u + M := rfl

end Actual

namespace Actual

variable {G : PhaseGroup} {D : Deck G} (A : Actual D)

/-- Lift family. Each cut is imposed and contained in its target; at fixed i,
it must tend in rank metric to the target as wave masses tend to zero.
(`Realizer.Good` will add conditions at the n,w filter.) -/
structure Realizer (c : Cfg) {E : A.P.External} (U : (A.engine.sec c ⊗ₓ E).Cut) where
  cut (i : Ind) (u : c.A → WaveSum) : (D.A.nG.obj (A.secFin c i ⊗ₒ E.fin i)).Cut
  code (i u) : D.Code (D.A.nb (A.secFin c i ⊗ₒ E.fin i)) (cut i u)
  le_impose (i u) : cut i u ≤ A.impose c i u ⊗ₛ ⊤
  le_target (i u) : cut i u ≤ D.A.nG.cut (U.fin i)
  tendsto (i) : Tendsto (cut i) (massFilter c.A) (𝓝 (D.A.nG.cut (U.fin i)))

namespace Realizer

variable {A} {E : A.P.External}

def Close {c : Cfg} {U : (A.engine.sec c ⊗ₓ E).Cut} (R : A.Realizer c U) (q : Shot.At c.A) :=
  Tendsto (fun i => dist (R.cut i (q.waves i)) (D.A.nG.cut (U.fin i))) indFilter (𝓝 0)

/-- Along the n,w filter, close to target in rank;
normalized shifted degree at least d in lower limit. -/
structure Good (m : PConfig) {U : (A.engine.sec m.cfg ⊗ₓ E).Cut}
    (R : A.Realizer m.cfg U) (q : Shot.At m.A) (d : ℝ) : Prop where
  close : R.Close q
  lower {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * m.floor.eval q.col)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in indFilter,
      d * (A.engine.sec m.cfg).lim.vol - ε ≤
        ((A.mold m.cfg i (q.waves i) (M i)).cyl (E.fin i)).d (R.cut i (q.waves i))

end Realizer
end Actual

class FiniteQuery : Prop where
  queryable {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full] :
    A.engine.Queryable
  qpart_split {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    {c d z : Cfg} (b : Block c d z) (i : Ind) (j : c.A) (w : WaveSum) :
    (D.A.nG.map ((A.engine.split b).hom.fin i)).map (A.qpart d i (b.anc j) w) =
      A.qpart c i j w ⊗ₛ ⊤
  mold_good {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    (c : Cfg) (i : Ind) (u : c.A → WaveSum) (M : ℝ) :
    (A.mold c i u M).Good
  mold_zero {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    (c : Cfg) (i : Ind) :
    A.mold c i 0 0 = .blank D _
  mold_tr {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    (c : Cfg) (i : Ind) (u : c.A → WaveSum) (M : ℝ) (z : Z G) :
    (A.mold c i u M).tr z = A.mold c i (fun j => (u j).tr z) (z.freq * M)

  tendsto_impose {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    (c : Cfg) (i : Ind) :
    Tendsto (A.impose c i) (massFilter c.A) (𝓝 ⊤)

  tendsto_len_impose {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    (p : PConfig) (q : Shot.At p.A) :
    Tendsto (fun i => len (A.impose p.cfg i (q.waves i))) indFilter
      (𝓝 (A.engine.sec p.cfg).lim.vol)

  tendsto_mom {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    (p : PConfig) (q : Shot.At p.A)
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * p.floor.eval q.col))) :
    Tendsto (fun i => (A.mold p.cfg i (q.waves i) (M i)).mom) indFilter (𝓝 0)

  projectFin_inf {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    (c : Cfg) (q : Shot.At c.A) {d : ℝ} (hd : 0 < d)
    (i : Ind) {E : D.A.N.Obj} (P : Penalty (A.secFin c i ⊗ₒ E).Cut)
    (l : ℝ≥0) (M : ℝ) (U : (A.secFin c i ⊗ₒ E).Cut) :
    let w := ((A.mold c i (q.waves i) M).cyl E).W (A.engine.a * d - M)
    len (A.engine.projectFin c q d i P l ⊓ U.incR _) =
      w (Penalty.one l U + P) - w (Penalty.one l ⊥ + P)

  tendsto_W {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    (p : PConfig) (q : Shot.At p.A)
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * p.floor.eval q.col)))
    (t : ℝ) {E : A.P.External} (P : Penalty (A.engine.sec p.cfg ⊗ₓ E).Cut) :
    Tendsto (fun i =>
        ((A.mold p.cfg i (q.waves i) (M i)).cyl (E.fin i)).W t (P.push (·.fin i)))
      indFilter (𝓝 (A.engine.rawW p q t (P.push (·.lim))))

  tendsto_W_realize {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    {p p' m : PConfig} (f : p.Emb p') (q : Shot.At p'.A) (fresh : f.Fresh q.emb)
    (v : p'.View m) {Y : QHerm p'.A} (hY : p'.OK Y) (hv : v.cov = Y)
    {M} (hM : Tendsto M indFilter (𝓝 (A.engine.a * Y.eval q.col)))
    (t : ℝ) {E : A.P.External} (P : Penalty (Formula A.engine p.cfg E)) :
    Tendsto (fun i =>
        ((A.mold m.cfg i ((q.push v.anc).waves i) (M i)).cyl (E.fin i)).W t
          (P.push fun U => (U.eval (f.hom.trans v.hom)).fin i))
      indFilter (𝓝 (p.W (Y.submatrix f.anc) ((Y.m * q.col).submatrix f.anc id) t P *
        (A.engine.sec m.cfg).lim.vol))

  exists_realizer {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full]
    {p p' m : PConfig} (f : p.Emb p') (v : p'.View m)
    {Y : QHerm p'.A} (hY : p'.OK Y) (hv : v.cov = Y) {b : QCol p.A}
    {E : A.P.External} {U : Formula A.engine p.cfg E} {d : ℝ}
    (h : p.HasLift (Y.submatrix f.anc) b U d) :
    ∃ R : A.Realizer m.cfg (U.eval (f.hom.trans v.hom)),
      ∀ q : Shot.At p'.A, f.Fresh q.emb →
        (Y.m * q.col).submatrix f.anc id = b → R.Good m (q.push v.anc) d

namespace Actual
export FiniteQuery (queryable qpart_split mold_good mold_zero mold_tr tendsto_impose
  tendsto_len_impose tendsto_mom projectFin_inf tendsto_W tendsto_W_realize exists_realizer)
end Actual

end OAI.NumberTheory.BSD.C10
