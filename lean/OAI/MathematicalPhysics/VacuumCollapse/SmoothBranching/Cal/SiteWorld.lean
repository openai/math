module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Access

/-!
# Sites: global requirements on a header, and strong transfer

These include strict damping tests (both chambers), Killing witnesses,
the rim signal tests and the E crossing conditions.

`StrongShell` specifies a converging family of data (at the baseline
regularity), **not** requiring e.g. pin rank, vacuum, damping or that
the period has been chosen by an arithmetic progression argument.

`HeaderWorld` and `HeaderStrong`: transfer and estimates. In particular, given a header,
a strong move yields headers unrestrictedly; a period repetition yields
one if we start with a tangency or in the unpinned regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Geometry Bichar Cyl World
open scoped Topology ContDiff Matrix.Norms.Elementwise

lemma EGood_empty {g : Met} {P c d : ℝ} {J : ℕ} {b : Bool} {L : Set (V 3)} :
    EGood g P c d b J ∅ L :=
  ⟨healthy_empty, fun _ he => (clear_empty ⟨_, he⟩).elim,
    fun _ he => (clear_empty ⟨_, he⟩).elim⟩

/-- Unpinned zones: strict geometry through headers (no pin required),
with an optional additional objective. -/
structure Zone.Automatic (z : Zone) (g : Met) (P : ℝ) : Prop where
  strict : StrictEdge g rim stop z.θ.G
  bounds : ∀ t x, (edge g rim stop).r t x ∈ Ioo 0.14 0.18
  objective : z.objective g P

open Ultra in
structure Zone.Stable (z : Zone) : Prop where
  «repeat» {g : Met} {P : ℝ} : EdgeSetup g P rim stop z.θ.G →
    StrictEdge g rim stop z.θ.G →
    z.objective g P → ∀ n : ℕ, 0 < n → z.objective g (n * P)
  transfer {g : Hy Met} {P : ℝ} {c : Hy Corr} {g₀ : Met} :
    EdgeRepeat g P c g₀ P rim stop z.θ.G → EdgeTracking g c g₀ P rim stop →
    StrictEdge g₀ rim stop z.θ.G → Ev (StrictEdge g rim stop z.θ.G) →
    z.objective g₀ P → Ev (z.objective g P)

structure GlobalFront (φ : Farm) (r : ℝ) (s : Shell) : Prop where
  ma : Damping.Ma (1.01 / φ.θ.S) s.g
  freq_e : Damping.Freq (0.001 / φ.θ.S) s.e {x | rad x ∈ Icc 0.115 r}
  wards : Wards s.g
  flash : Signal.HasFlash s.e 0.137 0.183
  room : Signal.HasRoom s.e
  release : Signal.HasRelease s.i
  egood : EGood s.e s.P rim stop φ.crease φ.θ.G φ.K φ.locus
  unpinned : φ.pinned = false → φ.zone.Automatic s.e s.P
  stable : φ.pinned = false → φ.zone.Stable

/-- Regularity and support requirements for data, independent of
requested through-level. -/
structure Coated (φ : Farm) (s : Shell) : Prop where
  echo : Echo s.p s.g
  echo_f : Echo s.p s.f
  isCd : IsCd φ.j s.g
  isCd_f : IsCd φ.j s.f
  clean : s.dirty ⊆ {z | rad (sp z) < φ.rho}

/-- Strong convergence for shell data: same period, coated, metric convergence.
No hypotheses required on the reference itself (typically applied at a header). -/
structure StrongShell (φ : Farm) {ι : Type*} (l : Filter ι) (s : ι → Shell) (s₀ : Shell) :
    Prop where
  same : ∀ᶠ i in l, (s i).p = s₀.p
  coated : ∀ᶠ i in l, Coated φ (s i)
  tends : TendsCOn φ.j l (fun i => (s i).g) s₀.g X
  tends_f : TendsCOn φ.j l (fun i => (s i).f) s₀.f X

/-- Convergence of the I markings in strong transfers. -/
structure FaceConvergence (φ : Farm) {ι : Type*} (l : Filter ι) (s : ι → Shell) (s₀ : Shell) :
    Prop where
  sheet : TendsCOn φ.θ.G l (fun i => (s i).sheet.state) s₀.sheet.state {v | rad v.2 = 1}
  src : TendsCOn φ.θ.G l (fun i => (s i).src) s₀.src univ
  sink : TendsCOn φ.θ.G l (fun i => (s i).sink) s₀.sink univ
  red : TendsCOn φ.θ.G l (fun i => (s i).red) s₀.red univ
  rates : Tendsto (fun i => (s i).rates φ.θ.a) l (𝓝 (s₀.rates φ.θ.a))
  κ : Tendsto (fun i => (s i).κ) l (𝓝 s₀.κ)
  k : Tendsto (fun i => (s i).k) l (𝓝 s₀.k)

section
open SmoothBranching.Extensions

variable {φ : Farm} {ι : Type*} {l : Filter ι} {s : ι → Shell} {s₀ : Shell}

lemma Coated.move (hs : Coated φ s₀)
    {g : Fabric} (he : Echo s₀.p g) (hc : IsCd φ.j g) :
    Coated φ (s₀.move g) where
  echo := he
  echo_f := by
    simp only [Shell.move_p, Shell.move_f]
    intro x
    simp only [Pi.add_apply, Pi.sub_apply, hs.echo_f x, he x, hs.echo x]
  isCd := hc
  isCd_f := by
    simp only [Shell.move_f]
    exact ⟨by simp [hs.isCd.at_zero, hs.isCd_f.at_zero, hc.at_zero],
      fun hx => (hs.isCd_f.contDiffAt hx).add
        ((hc.contDiffAt hx).sub (hs.isCd.contDiffAt hx))⟩
  clean := by rw [Shell.move_dirty]; exact hs.clean

lemma Coated.strong_move (hs : Coated φ s₀)
    {g : ι → Fabric} (he : ∀ᶠ i in l, Echo s₀.p (g i))
    (hc : ∀ᶠ i in l, IsCd φ.j (g i)) (ht : TendsCOn φ.j l g s₀.g X) :
    StrongShell φ l (fun i => s₀.move (g i)) s₀ where
  same := Eventually.of_forall fun _ => rfl
  coated := (he.and hc).mono fun _ h => hs.move h.1 h.2
  tends := ht
  tends_f x hx := by
    simpa only [Shell.move_f, sub_self, add_zero] using!
      ((hs.isCd_f.contDiffAt hx).tendsCAt.add
        ((ht x hx).sub (hs.isCd.contDiffAt hx).tendsCAt))

lemma Coated.strong_const (hs : Coated φ s₀) :
    StrongShell φ l (fun _ => s₀) s₀ where
  same := Eventually.of_forall fun _ => rfl
  coated := Eventually.of_forall fun _ => hs
  tends _ hx := (hs.isCd.contDiffAt hx).tendsCAt
  tends_f _ hx := (hs.isCd_f.contDiffAt hx).tendsCAt

namespace StrongShell

variable (h : StrongShell φ l s s₀)
include h

lemma reindex {ι' : Type*} {L : Filter ι'} {e : ι' → ι} (he : Tendsto e L l) :
    StrongShell φ L (fun i => s (e i)) s₀ where
  same := he.eventually h.same
  coated := he.eventually h.coated
  tends x hx := (h.tends x hx).reindex he
  tends_f x hx := (h.tends_f x hx).reindex he

lemma same_P : ∀ᶠ i in l, (s i).P = s₀.P :=
  h.same.mono fun _ e => by rw [Shell.P, e]

lemma chamber_i : TendsCOn φ.j l (fun i => (s i).i) s₀.i univ :=
  tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.tends .i

lemma chamber_fi : TendsCOn φ.j l (fun i => (s i).fi) s₀.fi univ :=
  tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.tends_f .i

lemma chamber_e : TendsCOn φ.j l (fun i => (s i).e) s₀.e univ :=
  tendsCOn_back (WithTop.coe_le_coe.mpr le_top) h.tends .e

end StrongShell
end

variable [SiteCore]

namespace Header

variable {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s)
include hs

lemma coated : Coated φ s :=
  ⟨hs.echo, hs.echo_f, hs.isCd, hs.isCd_f, hs.clean⟩

lemma cd_met {x : V 4} (hx : x ∈ X) : ContDiffAt ℝ φ.j (met s.g) x :=
  contDiffAt_met (hs.isCd.contDiffAt hx)

lemma cd_met_f {x : V 4} (hx : x ∈ X) : ContDiffAt ℝ φ.j (met s.f) x :=
  contDiffAt_met (hs.isCd_f.contDiffAt hx)

lemma cd_back (c : Ch) : ContDiff ℝ φ.j (back c s.g) :=
  contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (hs.isCd.contDiffAt hx).contDiffWithinAt) c

lemma cd_back_f (c : Ch) : ContDiff ℝ φ.j (back c s.f) :=
  contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (hs.isCd_f.contDiffAt hx).contDiffWithinAt) c

lemma cd_i : ContDiff ℝ φ.j s.i := hs.cd_back .i
lemma cd_fi : ContDiff ℝ φ.j s.fi := hs.cd_back_f .i
lemma cd_e : ContDiff ℝ φ.j s.e := hs.cd_back .e

end Header

class HeaderWorld : Prop where
  world {φ : Farm} {r : ℝ} {s : Shell} :
    Header φ r s → GlobalFront φ r s
  damped {φ : Farm} {r : ℝ} {s : Shell} :
    Header φ r s → Damping.Damped φ.j s.g
  live {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s → Live s.g
  live_f {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s → Live s.f
  pinZone {φ : Farm} : φ.Valid → PinZone rim stop φ.K
  unpinned {φ : Farm} : φ.Valid → φ.pinned = false → φ.K = ∅ ∧ φ.crease = false
  edgeSetup {φ : Farm} {r : ℝ} {s : Shell} :
    Header φ r s → EdgeSetup s.e s.P rim stop φ.θ.G
  mono {φ : Farm} {r r' : ℝ} {s : Shell} :
    Header φ r s → 0.193 ≤ r' → r' ≤ r → Header φ r' s
  rep {φ : Farm} {r : ℝ} {s : Shell} {e : Phase} {n : ℕ} :
    Header φ r s → (φ.pinned = true → Pin.Tangency s.e s.P φ.K e) →
    0 < n → Header φ r (s.rep n)

class HeaderStrong : Prop where
  strong {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell} :
    Header φ r s₀ → StrongShell φ l s s₀ → ∀ᶠ i in l, Header φ r (s i)
  faceConvergence {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell} :
    Header φ r s₀ → StrongShell φ l s s₀ → FaceConvergence φ l s s₀
  edgeLimit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell} :
    Header φ r s₀ → StrongShell φ l s s₀ →
      EdgeLimit l (fun i => (s i).e) s₀.e s₀.P rim stop φ.θ.G

namespace Farm.Valid
export HeaderWorld (pinZone unpinned)
end Farm.Valid

namespace Header
export HeaderWorld (world damped live live_f edgeSetup mono rep)
export HeaderStrong (strong faceConvergence edgeLimit)

variable [HeaderWorld] {φ : Farm} {r : ℝ} {s : Shell} (hs : Header φ r s)
include hs

lemma ma : Damping.Ma (1.01 / φ.θ.S) s.g := hs.world.ma

lemma freq_e : Damping.Freq (0.001 / φ.θ.S) s.e {x | rad x ∈ Icc 0.115 r} :=
  hs.world.freq_e

lemma wards : Wards s.g := hs.world.wards

lemma flash : Signal.HasFlash s.e 0.137 0.183 := hs.world.flash
lemma room : Signal.HasRoom s.e := hs.world.room

lemma release : Signal.HasRelease s.i := hs.world.release

lemma egood : EGood s.e s.P rim stop φ.crease φ.θ.G φ.K φ.locus :=
  hs.world.egood

lemma healthy : Healthy s.e s.P rim stop φ.crease φ.θ.G φ.K :=
  hs.egood.toHealthy

lemma pinSetup : Pin.Setup s.e s.P φ.K := hs.edgeSetup.pin hs.farm.pinZone

end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
