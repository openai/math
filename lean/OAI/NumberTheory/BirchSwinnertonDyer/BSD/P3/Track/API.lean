module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stage.Step
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stitch

/-!
# Mesh convergence by single-level comparison

Compare any pair of approximants by applying a single-level estimate at
a common subdivision (and using additivity across the partition).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Track

open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Selvage
open scoped Cut RootOrder ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Loom
open Filter
open scoped Topology
variable {I : Type} [Fintype I] {p : Nat.Primes} {b : ℝ}

variable {C : Type*} [Category* C] [Abelian C] [Length C]

/-- Interleaving estimate on a single mesh level. -/
def Woven (F : Screen p I C) (D : Root I) (q : Cut (Fine p I)) (c : ℝ) : Prop :=
  ∀ {ε}, 0 < ε → ε ≤ 1 → ∀ {n} (x y : PhaseBlock p n → I → Stamp),
    (∀ B i, Good p (mass (frond i q).val) (x B i)) →
    (∀ B i, Good p (mass (frond i q).val) (y B i)) →
    (∀ B i, CommonLower F.b B (mass (frond i q).val + 6*ε) i (x B i) (y B i)) →
    dist (F.mix D (fun B => aim q (x B))) (F.mix D (fun B => aim q (y B))) ≤ ε * c

variable {D : Root I} {q : Cut (Fine p I)} {c ε : ℝ}
variable {F : Screen p I C} [F.Shuttle]

private def cloth (F : Screen p I C) (D : Root I) (q : Cut (Fine p I))
    (ε : ℝ) : Set (Subobject (F.V.obj D)) :=
  {z | ∃ n, ∃ x : PhaseBlock p n → I → Stamp,
    (∀ B i, Close F.b B (frond i q).val (x B i) ε) ∧
    z = F.mix D (fun B => aim q (x B))}

private theorem pair_cost (h : Woven F D q c) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {u v} (hu : u ∈ cloth F D q ε) (hv : v ∈ cloth F D q ε) :
    dist u v ≤ ε * c := by
  obtain ⟨n,x,hx,rfl⟩ := hu
  obtain ⟨m,y,hy,rfl⟩ := hv
  have hb : 0 < F.b := Screen.pos
  have both : ∀ᶠ k in atTop, ∀ B : PhaseBlock p (max n m), ∀ i,
      ∀ B' : PhaseBlock p k, B'.phases ⊆ B.phases →
      CommonLower F.b B' (mass (frond i q).val + 6*ε) i
        (x (B.lower (le_max_left ..)) i) (y (B.lower (le_max_right ..)) i) :=
    eventually_all.mpr fun B => eventually_all.mpr fun i => eventually_lower hb.le hε
      (hx _ i |>.raise) (hy _ i |>.raise) i
  obtain ⟨k,hk,h₀⟩ := (both.and (eventually_ge_atTop (max n m))).exists
  have e := h hε hε1
    (fun B => x (B.lower ((le_max_left ..).trans h₀)))
    (fun B => y (B.lower ((le_max_right ..).trans h₀)))
    (fun B i => good (hx _ i)) (fun B i => good (hy _ i))
    (fun B i => by simpa using hk _ i B (B.phases_lower h₀))
  rw [← F.mix_raise ((le_max_left ..).trans h₀),
    ← F.mix_raise ((le_max_right ..).trans h₀) D (fun B => aim q (y B))]
  exact e

theorem Woven.near [Length.Complete C] (h : Woven F D q c) : F.Near D q c := by
  intro ε hε hε1 n z hz
  let f k := F.mix D ((exists_lifts F.b q).choose k)
  have mem (r : ℝ) (hr : 0 < r) : cloth F D q r ∈ mesh.map f := by
    obtain ⟨x,hx,he⟩ := (exists_lifts F.b q).choose_spec
    change ∀ᶠ k in mesh, f k ∈ cloth F D q r
    filter_upwards [eventually_all.mpr fun i => hx i r hr] with k hk
    exact ⟨k.2, (fun B i => x i k B), fun B i => hk i B,
      congrArg (F.mix D) (funext fun B => he k B)⟩
  have cau : Cauchy (mesh.map f) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun δ hδ => ?_⟩
    have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * c < δ :=
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const c).eventually
        (gt_mem_nhds (by simpa using hδ : 0 * c < δ))
    obtain ⟨r,hr,rpos,r1⟩ := (ev.and (Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one))).exists
    exact ⟨_, mem r rpos, fun _ ha _ hb => (pair_cost h rpos r1 ha hb).trans_lt hr⟩
  have lim : Tendsto f mesh (𝓝 (mesh.limUnder f)) :=
    tendsto_nhds_limUnder (CompleteSpace.complete cau)
  apply le_of_tendsto (lim.dist tendsto_const_nhds)
  have ev : ∀ᶠ k in mesh, f k ∈ cloth F D q ε := mem ε hε
  filter_upwards [ev] with k hk
  exact pair_cost h hε hε1 hk ⟨n, (fun B i => z i B), fun B i => hz i B, rfl⟩

end Loom

/-! ## Displaying the fibers -/

namespace Loom

variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]

/-- Display this piece as precisely the corresponding event component. -/
def Display (F : Screen p I (LengthInf.Fin A)) (D : Root I)
    {n} (B : PhaseBlock p n) (E : Sh (Option I) (Root I) A) : Prop :=
  ∃ f : (Γ E).obj D ⟶ (F.V.obj D).obj, Mono f ∧ ∀ x,
    imageSubobject (QSlot.inc (Γ E) x D ≫ f) = (F.slice D B x).ambient

variable {s : Shape I} {D : Root I} {ε M c : ℝ} {n : ℕ}
variable {F : Screen p I (LengthInf.Fin A)}

section
variable {B : PhaseBlock p n} {E : Sh (Option I) (Root I) A}
variable {x y : Cut (Root I)} {d T : Root I}

theorem Display.slice (g : Display F D B E)
    (w : Wallet (workset I) E) (hx : Shot D s x) :
    size (F.slice D B x) = bulk E (D - x.val) := by
  obtain ⟨f,hf,h⟩ := g
  have := shot_mono w hx
  rw [LengthInf.size_fin, ← h, esize_imageSubobject, erk_of_mono]
  rfl

theorem Display.meet (g : Display F D B E)
    (w : Wallet (workset I) E)
    (hx : Stitch E D s ε d T x) (hy : Stitch E D s ε d T y) :
    bulk E d ≤ size (F.slice D B x ⊓ F.slice D B y) := by
  obtain ⟨f,hf,h⟩ := g
  obtain ⟨z,hz,l,r⟩ := Stitch.both w hx hy
  rw [← ENNReal.ofReal_le_ofReal_iff (size_nonneg _),
    bulk, ENNReal.ofReal_toReal (w.finite _), LengthInf.ofReal_size,
    ← erk_of_mono (z ≫ f), ← esize_imageSubobject,
    Subobject.ambient_inf, ← h, ← h]
  refine esize_mono (le_inf ?_ ?_)
  · obtain ⟨u,e⟩ := l
    rw [← e, Category.assoc]
    exact imageSubobject_comp_le _ _
  · obtain ⟨u,e⟩ := r
    rw [← e, Category.assoc]
    exact imageSubobject_comp_le _ _

end

variable {E : PhaseBlock p n → Sh (Option I) (Root I) A}
variable {x y : PhaseBlock p n → Cut (Root I)}
variable (w : Ledger (workset I) E (fun _ => D) c)
include w

theorem mass_mix (g : ∀ B, Display F D B (E B))
    (hx : ∀ B, Shot D s (x B)) :
    size (F.mix D x) = ∑ B, bulk (E B) (D - (x B).val) := by
  rw [Screen.mix, Partition.size_blend]
  exact Finset.sum_congr rfl fun B _ => (g B).slice (w.wallet B) (hx B)

theorem dist_mix (g : ∀ B, Display F D B (E B))
    (hM : Reserve s M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {d T : PhaseBlock p n → Root I}
    (hx : ∀ B, Stitch (E B) D s ε (d B) (T B) (x B))
    (hy : ∀ B, Stitch (E B) D s ε (d B) (T B) (y B)) :
    dist (F.mix D x) (F.mix D y) ≤ ε * (2 * toll I c M) := by
  have low : ∑ B, bulk (E B) (d B) ≤ size (F.mix D x ⊓ F.mix D y) := by
    rw [Screen.mix, Screen.mix, Partition.size_inf_blend]
    exact Finset.sum_le_sum fun B _ => (g B).meet (w.wallet B) (hx B) (hy B)
  have e := size_inf_add_size_sup (F.mix D x) (F.mix D y)
  rw [mass_mix w g (fun B => (hx B).toShot), mass_mix w g (fun B => (hy B).toShot)] at e
  rw [LengthLattice.dist_eq]
  linarith only [low, e, sum_cost w hM hε hε1 hx, sum_cost w hM hε hε1 hy]

end Loom

namespace Stage
open Loom Filter
open scoped Topology

variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes} {b : ℝ}
variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {C : Type*} [Category* C] [Preadditive C]
variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
variable {a : RayData (Option I) ℝ (Root I)}
variable (h : Stage b X r c P a)
include h
variable (F : Reel p b X)

theorem setup (n : ℕ) (D : Root I) :
    ∃ E : PhaseBlock p n → Sh (Option I) (Root I) A,
      Ledger (workset I) E (fun _ => D) (c*b) ∧
      (∀ B, Display (h.tray F).E D B (E B)) ∧
      (∀ B, Nonempty (Retract (E B) (yard b p X P))) ∧
      ∀ B, QSlot.Killed (E B) (wedge b B) := by
  obtain ⟨E,⟨e⟩,k,⟨g⟩⟩ := h.events F n
  refine ⟨E, (h.fund p).parts e D, fun B => ?_, fun B => ⟨⟨_,_,e.ι_π B⟩⟩, k⟩
  exact ⟨_, mono_of_mono_fac ((g.atDegree D).ι_π B), g.image D B⟩

theorem woven (D : Root I) (q : Cut (Fine p I)) {M : ℝ}
    (hM : Reserve (shapeZ D - shape q.val) M) :
    Woven (h.tray F).E D q (2 * toll I (c*b) M) := by
  intro ε hε hε1 n x y hx hy both
  obtain ⟨E,w,g,v,kw⟩ := h.setup F n D
  choose d T hd using fun B =>
    h.stitch (v B).some (kw B) D (hx B) (hy B) (both B)
  exact dist_mix w g hM hε.le hε1 (fun B => (hd B).1) (fun B => (hd B).2)

variable [Length.Complete (LengthInf.Fin A)]

/-- Mesh convergence uniformly over readouts. -/
public theorem near (p : Nat.Primes) (D : Root I) (q : Cut (Fine p I)) :
    ∃ k, ∀ F : Reel p b X, (h.tray F).E.Near D q k := by
  obtain ⟨M,hM⟩ := reserve (shapeZ D - shape q.val)
  refine ⟨2 * toll I (c*b) M, fun F => ?_⟩
  have := h.shuttle F
  intro ε hε
  exact Woven.near (h.woven F D q hM) hε

public theorem laced : (h.tray F).E.Laced where
  toShuttle := h.shuttle F
  near D q := (h.near p D q).imp fun _ f => f F

/-- Rectangle price at any residual twist. -/
public theorem K_rect {D : Root I} {q : Cut (Fine p I)}
    (hs : Fits (shapeZ D - shape q.val)) :
    size ((h.tray F).E.K D q) = vol (c*b) (shapeZ D - shape q.val) := by
  have := h.laced F
  obtain ⟨z,hz⟩ := exists_lifts (h.tray F).E.b q
  have t := (continuous_size.tendsto _).comp ((h.tray F).E.tendsto_K (D := D) hz)
  apply tendsto_nhds_unique t
  apply tendsto_const_nhds.congr'
  obtain ⟨x,hx,e⟩ := hz
  filter_upwards [eventually_all.mpr fun i => (hx i).good] with k hk
  have shots (B) : Shot D (shapeZ D - shape q.val) (z k B) := by
    rw [e]
    exact shot D (fun i => hk i B)
  obtain ⟨_,w,g,-⟩ := h.setup F k.2 D
  exact ((mass_mix w g shots).trans (sum_bulk_eq w hs shots)).symm

end Stage
end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
