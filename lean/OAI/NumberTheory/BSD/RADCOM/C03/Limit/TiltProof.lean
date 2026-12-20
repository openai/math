module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltCompat
import OAI.NumberTheory.BSD.RADCOM.C04.Join.FlagConeMetric
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LinkCone
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawWasserstein
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic

/-!
# Tilt compatibility of ultralimits

Use the `RankCone` limit of uniformly capped flags. Flag pairings
pass, as do tensor products, hence slope laws after any such tilts.
This suffices by density.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology OAI.NumberTheory.ShaFiniteness

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Metric] {V : Coh} [V.Metric]
variable {L : Ultra U W V} (l m : L.g.UPLink)

structure FlagPass (xs : ∀ i, (l.src i).Flag) (x : l.tgt.Flag) : Prop where
  unif : RankCone.Uniform U xs
  eq : l.rankCone.limF xs = x

namespace FlagPass

variable {l m}
variable {xs : ∀ i, (l.src i).Flag} {x : l.tgt.Flag}
variable {ys : ∀ i, (m.src i).Flag} {y : m.tgt.Flag}
open OAI.NumberTheory.HeckeWeil.AR

theorem exists_pass (l : L.g.UPLink) {x : l.tgt.Flag} (hx : Capped x) :
    ∃ xs, FlagPass l xs x := by
  obtain ⟨a, b, u, v⟩ := hx
  obtain ⟨xs, h, e⟩ := l.rankCone.exists_limF l.rankCone_surjective
    (le_max_left a b) (z := x) ⟨u, v.trans (anchor_mono (le_max_right ..))⟩
  exact ⟨xs, ⟨_, _, .of_forall h⟩, e⟩

/-- Transport capped flags by rank-Lipschitz cut maps. -/
theorem via
    {fs : ∀ i, (W i).G.Cut → (W i).G.Cut} {f : V.G.Cut → V.G.Cut}
    {Fs : ∀ i, (l.src i).Flag → (m.src i).Flag} {F : l.tgt.Flag → m.tgt.Flag}
    {rs : ι → ℝ} {r : ℝ}
    (h : FlagPass l xs x)
    (vs : ∀ i, Via (rs i) (fs i) (Fs i)) (v : Via r f F)
    (hf : ∀ {xs x}, l.Cut xs x → m.Cut (fun i => fs i (xs i)) (f x)) :
    FlagPass m (fun i => Fs i (xs i)) (F x) := by
  let ll (t) := l.rankCone.lim (fun i => cut (xs i) t)
  let ml (t) := m.rankCone.lim (fun i => cut (Fs i (xs i)) t)
  have eq (t) : (ml t).val = f (ll t).val :=
    (m.cut_rankCone _).unique ((hf (l.cut_rankCone _)).congr
      (.of_forall fun i => ((vs i).cut (xs i) t).symm))
  obtain ⟨a, b, u⟩ := h.unif
  have unif : RankCone.Uniform U (fun i => Fs i (xs i)) :=
    ⟨a, b, u.mono fun i => (vs i).inCap⟩
  refine ⟨unif, m.rankCone.limF_eq unif (fun t => ?_) (fun s t st => ?_)⟩
  · change (ml t).val ≤ (F x).atCut t
    rw [eq, v.cut, ← h.eq]
    exact v.mono_f (l.rankCone.le_cut_limF h.unif t) (cut (l.rankCone.limF xs) t).2
  · change (F x).atCut t ≤ (ml s).val
    rw [eq, v.cut, ← h.eq]
    exact v.mono_f (l.rankCone.cut_limF_le h.unif st) (ll s).2

theorem cadd {ys : ∀ i, (l.src i).Flag} {y : l.tgt.Flag}
    (h : FlagPass l xs x) (k : FlagPass l ys y) :
    FlagPass l (fun i => cadd (xs i) (ys i)) (cadd x y) :=
  ⟨h.unif.cadd k.unif, (l.rankCone.limF_cadd h.unif k.unif).trans (by rw [h.eq, k.eq])⟩

theorem tensor (h : FlagPass l xs x) (k : FlagPass m ys y) :
    FlagPass (l*m) (fun i => (l.src i).tensorFlag (m.src i) (xs i) (ys i))
      (l.tgt.tensorFlag m.tgt x y) :=
  cadd (h.via (fun _ => (Ob.via_lFlag ..).toVia) (Ob.via_lFlag ..).toVia
    (fun t => t.mul (.full m)))
    (k.via (fun _ => (Ob.via_rFlag ..).toVia) (Ob.via_rFlag ..).toVia
      (fun t => (Map.UPLink.Cut.full l).mul t))

theorem size_lim (h : FlagPass l xs x) :
    Tendsto (fun i => size (xs i)) U (𝓝 (size x)) := by
  rw [← h.eq]
  exact l.rankCone.tendsto_size_limF' h.unif

theorem tendstoPair {ys : ∀ i, (l.src i).Flag} {y : l.tgt.Flag}
    (h : FlagPass l xs x) (k : FlagPass l ys y) :
    Tendsto (fun i => pair (xs i) (ys i)) U (𝓝 (pair x y)) := by
  rw [← h.eq, ← k.eq]
  exact l.rankCone.tendsto_pair_limF' h.unif k.unif

theorem indic {cs c} (h : l.Cut cs c) :
    FlagPass l (fun i => indic ((l.src i).full.bound (cs i))) (indic (l.tgt.full.bound c)) := by
  refine ⟨RankCone.uniform_indic _, (l.rankCone.limF_indic _).trans ?_⟩
  exact congrArg _ (Subtype.ext ((l.cut_rankCone _).unique (h.inf (.full l))))

end FlagPass

namespace BLink
open OAI.NumberTheory.HeckeWeil.AR

theorem tendsto_tilt (a : L.BLink) {κ : Type*} [Fintype κ]
    {xs : ∀ i, κ → (a.g.src i).Flag} {x : κ → a.g.tgt.Flag}
    (h : ∀ j, FlagPass a.g (fun i => xs i j) (x j)) :
    Tendsto (fun i => (((W i).D (a.src i)).tilt (xs i)).slope) U
      (𝓝 (((V.D a.tgt).tilt x).slope)) := by
  refine (a.fullRelax.plus_full
    (f := fun i X => ∑ j, pair (xs i j) (indic ((a.g.src i).full.bound X)))
    (F := fun X => ∑ j, pair (x j) (indic (a.g.tgt.full.bound X)))
    ?_ ?_ ?_ ?_).tendsto_slope
  · have p : Tendsto (fun i => ∑ j, size (xs i j) * √(a.g.src i).rk) U
        (𝓝 (∑ j, size (x j) * √a.g.tgt.rk)) :=
      tendsto_finsetSum _ fun j _ => (h j).size_lim.mul a.g.rk.sqrt
    refine ⟨_, (p.eventually (gt_mem_nhds (lt_add_one _))).mono fun i hi _ _ =>
      le_trans (Finset.sum_le_sum fun j _ => ?_) hi.le⟩
    exact (pair_le ..).trans
      (mul_le_mul_of_nonneg_left (size_indic_le _) (size_nonneg _))
  · exact fun e => tendsto_finsetSum _ fun j _ => (h j).tendstoPair (.indic e)
  · filter_upwards [a.bundle_src, a.eta_src] with i b e
    rw [e]
    exact (b.fullOn' e).tilt (xs i)
  · rw [a.eta_tgt]
    exact (a.bundle_tgt.fullOn' a.eta_tgt).tilt x

end BLink

public theorem tiltCompat [∀ i, (W i).TiltCompat] [V.Strict] (L : Ultra U W V) :
    V.TiltCompat := by
  apply TiltCompat.of_simple
  intro A B hA hB n
  obtain ⟨a, rfl⟩ := L.surj_tgt hA
  obtain ⟨b, rfl⟩ := L.surj_tgt hB
  rw [a.eta_tgt, b.eta_tgt]
  intro x y hx hy
  choose xs px using fun j => FlagPass.exists_pass a.g (hx j).capped
  choose ys py using fun j => FlagPass.exists_pass b.g (hy j).capped
  refine tendsto_nhds_unique
    (((a*b).tendsto_tilt (fun j => (px j).tensor (py j))).congr' ?_)
    ((a.tendsto_tilt px).mul (b.tendsto_tilt py))
  filter_upwards [a.bundle_src, b.bundle_src, a.eta_src, b.eta_src] with i u v e f
  exact TiltCompat.mul' u v e f _ _

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
