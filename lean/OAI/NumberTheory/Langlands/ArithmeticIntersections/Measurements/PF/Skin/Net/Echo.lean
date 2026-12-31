module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Market
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Extension
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Linked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Matching
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Listen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.ToModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Paired sensors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

namespace Net

open Filter
open scoped Topology

variable {N L K : Type} [Finite L] [Finite K]
variable {B : Samples N} (G : Net B)

variable [Nontrivial N] [VerticalSystem]

structure Echo : Prop where
  score {L K : Type} [Finite L] [Finite K] (b : Book N) (f : L → K) (v : K → ℝ) :
    G.Linked (G.samples.score b f v) (B.score b f v)
  test {L : Type} [Finite L] (p : Nat.Primes) (i) (a : Apt N) (t : ℝ)
      {r : Reading p L} {f : Plane → ℝ} (_ : r.Valid) (_ : IsDepth f) :
    (G.web p i).Match
      ((G.samples.loc p i).test a t r f).val ((B.loc p i).test a t r f).val

namespace Echo

variable {G} (h : G.Echo)
include h

theorem tracks_score (a : Apt N) (u : Plane) (f : L → K) (s : K → ℝ) :
    G.Tracks
      (fun t => G.samples.score (a.site (t • u)) f (fun k => t * s k))
      (fun t => B.score (a.site (t • u)) f (fun k => t * s k)) :=
  ⟨fun w t _ => G.samples.blend_score _ a _
    (w.bary_map t (LinearMap.lsmul ℝ Plane |>.flip u)) (by
      funext k
      rw [Weight.bary_apply,bary_mul]),
    fun _ _ => h.score _ _ _⟩

variable {I J W : Type} [Finite J] [Nonempty J] [Finite W] [Nonempty W]
variable (a : Apt N) (y : I → L → AlgClosure ℚ)
open Wide

theorem listens [TestAPI] (m : Model I J W) (t : ℝ) (v : I → ℝ) :
    G.Linked (listen G.samples a y m t v) (listen B a y m t v) := by
  intro p i
  unfold listen sense
  rw [State.val_sup,State.val_sup]
  refine Web.Match.mul (Web.Match.states fun j => ?_) (Web.Match.states fun j => ?_)
  · exact h.score _ id 0 p i
  · exact h.test _ _ _ _ (Reading.valid_physical _) (m.isDepth t _ j)

theorem tracks_listen [TestAPI] (m : Model I J W) :
    G.Tracks (fun t => listen G.samples a y m t 0)
      (fun t => listen B a y m t 0) := by
  refine ⟨fun w s _ => ?_,fun _ _ => h.listens _ _ _ _ _⟩
  change G.samples.Blend w (canvas _ _ _ _ _) (fun _ => canvas _ _ _ _ _)
  refine G.samples.blend_canvas w _ _ ?_ (fun _ _ => m.isDepth _ _ _) (fun _ => m.isDepth _ _ _) ?_
  · intro j
    exact w.bary_map s (LinearMap.lsmul ℝ Plane |>.flip _)
  · intro i q
    simp [bary_mul]

omit h [Finite J] [Nonempty J] in
private theorem eq (Z : Samples N) (r : Receiver I J) [Nonempty (r.w : Type)] (t : ℝ) (v) :
    Z.sensor a y r t v = listen Z a y r.model t v := by
  unfold listen
  rw [r.model_f]
  rfl

theorem sensor [TestAPI] {r : Receiver I J} (hr : r.Valid) (t : ℝ) (v) :
    G.Linked (G.samples.sensor a y r t v) (B.sensor a y r t v) := by
  have := hr.nonempty
  rw [eq,eq]
  exact h.listens _ _ _ _ _

theorem tracks_sensor [TestAPI] {r : Receiver I J} (hr : r.Valid) :
    G.Tracks (fun t => G.samples.sensor a y r t 0) (fun t => B.sensor a y r t 0) := by
  have := hr.nonempty
  simp_rw [eq]
  exact h.tracks_listen ..

variable (r : Cluster N L)

theorem readAt [TestAPI] (t c s v) :
    G.Linked (r.readAt G.samples t c s v) (r.readAt B t c s v) :=
  (((h.listens r.apt _ _ _ _).mul (h.score _ _ _)).vert _).pull _

theorem tracks_grow [TestAPI] : G.Tracks (r.grow G.samples) (r.grow B) := by
  have a := h.tracks_score r.apt 0 id r.s
  simp only [smul_zero,Apt.site_zero] at a
  exact (((h.tracks_listen r.apt _ _).mul a).vert _).pull _

theorem widen [TestAPI] {M : Market B} (g : M.Widen) :
    (G.market M).Widen where
  dil hr := (h.tracks_grow _).dil (g.dil hr)
  compare hr ht hv hw hp ε he := by
    obtain ⟨z,k⟩ := g.compare hr ht hv hw hp ε he
    exact ⟨z,_,_,Eventually.of_forall (fun _ => h.readAt _ _ _ _ _),
      fun p _ i => ⟨_,le_rfl,h.readAt _ _ _ _ _ p i⟩, k⟩

end Echo
end Net
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin
