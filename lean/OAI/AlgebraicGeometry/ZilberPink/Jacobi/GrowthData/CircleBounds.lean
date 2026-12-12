module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Variation

/-!
# TangentPlots on a circle

Use the StateSpace and Seal results to continue the tangential
period holomorphically across a disk of controlled size.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology

open Groups Pink PurePeriod Matrix
open scoped Plot PointedDomain Matrix.Norms.Operator Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable (r : Scene E sng k)

def dial (p) := reach r p / 4
lemma dial_pos (p) : 0 < dial r p := by
  have := reach_pos r p
  unfold dial; positivity

variable {p : r.X.Pt}
lemma loft_small {z} (m : ‖e z‖ ≤ 2 * dial r p) :
    (p ∘ r.w,z) ∈ loft r p := by
  have := reach_pos r p
  exact (room_pair r p _ _).mpr ⟨by rwa [dist_self],m.trans_lt (by unfold dial; linarith)⟩

variable {x : J.dom} (h : sng.π x = r.j p)


lemma turn {y} (m : y ∈ loft r p) :
    glide r h (y.1,y.2+1) = B.act (sng.I (sng.n 1)) (glide r h y) := by
  let u (y : k.Sheets) := (y.1,y.2+1)
  have d y : skyDown (u y) = skyDown y := by simp [u,skyDown,e_step]
  have t {w} (n : w ∈ loft r p) : u w ∈ loft r p :=
    show skyDown (u w) ∈ room _ _ from (d w).symm ▸ n
  have a : LocalLiftBound r p (glide r h ∘ u) :=
    ⟨fun n => ((float r h).hol (t n)).comp
          (regAt_fst.prodMk (regAt_snd.add regAt_const)),
      fun {w} n => ((float r h).down (t n)).trans (congrArg _ (d w))⟩
  have b : LocalLiftBound r p (B.act (sng.I (sng.n 1)) ∘ glide r h) :=
    ⟨fun n => (DomainLaws.hol_act B.toPointedDomain _ _).comp ((float r h).hol n),
      fun n => (GeometricPeriods.down sng.insert _).trans ((float r h).down n)⟩
  obtain ⟨w,e,n⟩ := ((cap r h).turn.and (eventually_mem_set.mpr (loft_sky r p))).exists
  exact a.eq b ⟨n,n⟩ e ⟨m,m⟩

structure Plays (F : ℂ → B.P.Mat) : Prop where
  note : F 0 = (r.spot h).note
  hol {q} : ‖q‖ ≤ dial r p → AnalyticAt ℂ F q
  unit (q) : IsUnit (F q)
  listen {z} : ‖e z‖ = dial r p →
    k.P.e (glide r h (p ∘ r.w,z)) = (sng.E.f z).val * F (e z)

def circleNorm (z : ℂ) := k.P.e (glide r h (p ∘ r.w,z))

private lemma attests {d : Spot sng k} {c f} (t : d.Cap c f) :
    ∃ G, sng.E.Seal (fun z => k.P.e (f (d.w,z))) G ∧ G 0 = d.note := by
  obtain ⟨G,a,-⟩ := t.leaves.self_of_nhds
  exact ⟨G,a,tendsto_nhds_unique (t.limit.comp sky_const) a.lim |>.symm⟩

private lemma turns (z) (mz : ‖e z‖ ≤ 2*dial r p) :
    AnalyticAt ℂ (circleNorm r h) z ∧ IsUnit (circleNorm r h z) ∧
      circleNorm r h (z+1) = (sng.E.f 1).val * circleNorm r h z := by
  have m := loft_small r mz
  have u := (float r h).mem m
  exact ⟨holAt_iff.mp
      (((k.hol u).comp ((float r h).hol m)).comp
        (regAt_const.prodMk regAt_id)),k.P.unit u,
    (congrArg k.P.e (turn r h m)).trans (k.eqvt u sng.insert)⟩

lemma plays : ∃ F, Plays r h F := by
  obtain ⟨G,a,e⟩ := attests (cap r h)
  change sng.E.Seal (circleNorm r h) G at a
  obtain ⟨F,f,l,b⟩ := a.fill (turns r h)
  have d : dial r p < 2*dial r p := by linarith [dial_pos r p]
  exact ⟨fun q => (F q).val,f.trans e,fun m => b _ (m.trans_lt d),
    fun q => (F q).isUnit, fun m => l _ (m.le.trans d.le)⟩

def song := (plays r h).choose
lemma music : Plays r h (song r h) := (plays r h).choose_spec
