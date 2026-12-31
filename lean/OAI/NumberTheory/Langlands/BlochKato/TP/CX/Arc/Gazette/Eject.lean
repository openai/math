module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Bus
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.OpenSource
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Drape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpPow

/-!
# Pack valid Gazette issues when all scalar wires are subdued

Subdued means that faint signals, when placed in any single
column of the bus, project to zero. No uniformity in hall
required.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  (g : Gazette K E p) (T : Zoom E)
  {I : Type} [Fintype I]
  {J : Finset ℕ} {z x y : ℕ}

abbrev box (I : Type) := g.W.pow I

abbrev gate (I : Type) (x) (k) := Mouth p (g.box I) g.S x k

abbrev trunk (I : Type) (x y) (a) :=
  busX g.F I {seam x y a} (g.vault x y)

def issue (x) : g.Issue T I →ₗ[T.target.R] Wire T (g.gate I x ∅) :=
  (pack T g.F I ∅ (g.base x)).comp (LinearMap.proj x)

omit [Fact p.Prime] in
theorem intake_pack (d e : ℝ) (σ : g.Issue T I) :
    send T (caulk p _ g.S x ∅ d e) (g.issue T x σ) =
    pack T g.F I ∅ (fun _ => g.line x d e) (g.intake T x d e σ) := by
  apply read_ext T g.F I
  intro i
  unfold issue caulk
  rw [read_pack,LinearMap.comp_apply,
    read_lift T g.F I ∅ (g.base x) _ (slip_eventually ..),read_pack]
  rfl


def Subdued (t : g.Medium MonoT) (z : ℕ) (h : Hall p (g.box I) x) (k : Set (Paint K)) : Prop :=
  ∀ w, g.Faint T t x z k w → ∀ i d e,
    send T (h.drape g.S k d e) (send T (emit g.F I k (g.base x) i) w) = 0

def street (I : Type) (x) (k) : Cable (g.gate I x ∅) (g.gate I x k) :=
  fun _ => res _ (empty_subset _) _

def Pass (t : g.Medium MonoT) (z : ℕ) (σ : g.Issue T I) {k} (w : Wire T (g.gate I x k)) : Prop :=
  ∀ h, g.Subdued T t z h k → ∀ d e,
    send T (h.drape g.S k d e) (send T (g.street I x k) (g.issue T x σ) - w) = 0

theorem pass_of {t} {σ : g.Issue T I} {k} {w : Wire T (g.gate I x k)}
    (u : ∀ i, g.Faint T t x z k (send T (g.edge x k) (σ x i) -
      send T (readBus g.F I k (g.base x) i) w)) :
    g.Pass T t z σ w := by
  intro h sub d e
  have eq : send T (g.street I x k) (g.issue T x σ) - w =
      pack T g.F I k (g.base x) (fun i => send T (g.edge x k) (σ x i) -
        send T (readBus g.F I k (g.base x) i) w) := by
    apply read_ext T g.F I
    intro i
    unfold street issue
    rw [map_sub, read_pack, read_res,LinearMap.comp_apply,read_pack]
    rfl
  rw [eq,pack_eq,map_sum]
  exact Finset.sum_eq_zero fun i _ => sub _ (u i) i d e


abbrev hatch (v : g.Medium I) (x y a) := car g.F I {seam x y a} (v x y a)

def eject (v : g.Medium I) (x y a) : Cable (g.trunk I x y a) (g.gate I x {seam x y a}) :=
  drive g.F I _ _ _ (v x y a)

def exitLeaf (I : Type) (x y a) : Cable (g.trunk I x y a) (g.gate I y {seam x y a}) :=
  fun _ => sendUp ..

variable {g T}

theorem Matched.pair {v : g.Medium I} {t σ a} (e : g.Matched T z v t σ x y a) :
    ∃ w, g.Pass T t z σ (send T (g.eject v x y a) w) ∧
      g.Pass T t z σ (send T (g.exitLeaf I x y a) w) := by
  obtain ⟨u,b⟩ := e
  refine ⟨pack T g.F I _ _ u, pass_of g T (fun i => ?_), pass_of g T (fun i => ?_)⟩
  · unfold eject
    rw [read_drive T _ _ _ _ _ _ (hold_toll_eventually g.S x y)]
    exact (b i).1
  · unfold exitLeaf
    rw [read_lift T _ _ _ _ _ (hold_eventually g.S x y),read_pack]
    exact (b i).2

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
