import OAI.Geometry.Skein.PhasedTangle.UnaryAndBinary
import OAI.Geometry.Skein.SewingOperations

/-!
A compactly supported cohomology class measures the change of phase between two lifts of the same
tangle.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace VertexCharge
open Skein.EnhancedSewing Skein.FramedFamily OAI.Topology.HermitianLine
  OAI.Topology.HermitianLine.Hc
open Set Function Filter _root_.Topology

lemma drifts_iff {X : Type} [TopologicalSpace X] [T2Space X]
    {u v : X → Circle} {g : Hc X 1} (h : IsPhase (v/u) g) :
    PhaseEquivalentOn univ u v ↔ g = 0 := by
  rw [h.eq_zero]
  unfold PhaseEquivalentOn
  refine exists_congr fun a => ?_
  rw [continuousOn_univ]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · change _ ↔ {x | a x = 0} ∈ cocompact X
    rw [mem_cocompact]
    exact exists_congr fun K => and_congr_right fun _ =>
      ⟨fun h _ hx => Classical.byContradiction fun e => hx (h e),
        fun h _ e => Classical.byContradiction fun hx => e (h hx)⟩
  · rw [funext_iff]
    simp only [mem_univ, true_implies, comp_apply, Pi.div_apply, eq_div_iff_mul_eq']

variable {s t r : PhasedSite .lifted}

structure PhaseShift (x y : PhasedTangle s) (g : Hc s.piece.inside.X 1) : Prop where
  same : x.tangle = y.tangle
  value : IsPhase (y.phase / x.phase) g

namespace PhaseShift
variable {x y z : PhasedTangle s} {g h : Hc s.piece.inside.X 1}

lemma drifts (p : PhaseShift x y g) : PhaseEquivalentOn univ x.phase y.phase ↔ g = 0 :=
  drifts_iff p.value

lemma refl (x : PhasedTangle s) : PhaseShift x x 0 :=
  ⟨rfl, by rw [div_self' x.phase]; exact IsPhase.one⟩

lemma symm (p : PhaseShift x y g) : PhaseShift y x (-g) :=
  ⟨p.same.symm, by simpa using p.value.inv⟩

lemma trans (p : PhaseShift x y g) (q : PhaseShift y z h) : PhaseShift x z (g+h) :=
  ⟨p.same.trans q.same, by
    rw [add_comm g]
    simpa only [div_mul_div_cancel] using q.value.mul p.value⟩

lemma drifts_compare (p : PhaseShift x y g) (q : PhaseShift x z h) :
    PhaseEquivalentOn univ y.phase z.phase ↔ g = h := by
  rw [(p.symm.trans q).drifts, neg_add_eq_zero]

lemma unary (p : PhaseShift x y g) (f : UnaryOp s t) :
    PhaseShift (f.obj x) (f.obj y) (push f.embedding.embedding 1 g) :=
  ⟨congrArg f.underlying.obj p.same, p.value.push f.embedding.embedding
    (congrArg₂ (·/·) (f.over y) (f.over x))
    (fun _ hz => div_eq_one.mpr (f.out _ _ hz))⟩

lemma left (p : PhaseShift x y g) (f : BinaryOp s t r) (w : PhasedTangle t) :
    PhaseShift (f.obj x w) (f.obj y w) (push f.leftEmbedding.embedding 1 g) := by
  refine ⟨congrArg (fun a => f.underlying.obj a w.tangle) p.same,
      p.value.push f.leftEmbedding.embedding
    (congrArg₂ (·/·) (f.overL y w) (f.overL x w)) ?_⟩
  intro a ha
  apply div_eq_one.mpr
  by_cases h : a ∈ range f.rightEmbedding.f
  · obtain ⟨b, rfl⟩ := h
    exact congrFun ((f.overR y w).trans (f.overR x w).symm) b
  exact f.out y w x w (show a ∈ _ from fun e => e.elim ha h)

lemma right (p : PhaseShift x y g) (f : BinaryOp t s r) (w : PhasedTangle t) :
    PhaseShift (f.obj w x) (f.obj w y) (push f.rightEmbedding.embedding 1 g) := by
  refine ⟨congrArg (fun a => f.underlying.obj w.tangle a) p.same,
      p.value.push f.rightEmbedding.embedding
    (congrArg₂ (·/·) (f.overR w y) (f.overR w x)) ?_⟩
  intro a ha
  apply div_eq_one.mpr
  by_cases h : a ∈ range f.leftEmbedding.f
  · obtain ⟨b, rfl⟩ := h
    exact congrFun ((f.overL w y).trans (f.overL w x).symm) b
  exact f.out w y w x (show a ∈ _ from fun e => e.elim h ha)

lemma pair (p : PhaseShift x y g) {w v : PhasedTangle t} {k} (q : PhaseShift w v k)
    (f : BinaryOp s t r) :
    PhaseShift (f.obj x w) (f.obj y v) (push f.leftEmbedding.embedding 1 g +
        push f.rightEmbedding.embedding 1 k) :=
  (p.left f w).trans (q.right f y)

open Skein.PhasedTangle

private lemma far_phase (x : PhasedTangle s) : x.phase =ᶠ[atInfinity s.piece] 1 :=
  (eventually_atInfinity _ _).mpr ⟨_, x.compactSupport, fun _ hx =>
    Classical.byContradiction fun e =>
      hx (subset_closure (mem_image_of_mem _ (show _ ∈ mulSupport x.phase from e)))⟩

private lemma edge_phase (x : PhasedTangle s) :
    ∀ᶠ z in nearBoundary s.piece, x.phase (s.piece.body.innerCollar z) = s.ends.phase z.1 :=
  x.collar

private lemma on_phase (x : PhasedTangle s) :
    (phaseLine _ x.tangle.w).SectionOn x.phase univ :=
  (compatiblePhase_lit_iff (fun a _ _ => regularFrameAt_tangle x.tangle a)).mp x.compatiblePhase

lemma classify (e : x.tangle = y.tangle) : ∃ g, PhaseShift x y g := by
  have ct : Continuous (y.phase / x.phase) := continuousOn_univ.mp
    ((on_phase y).continuous (by rw [← e]; exact on_phase x))
  have h : y.phase / x.phase =ᶠ[cocompact _] 1 := by
    apply off_compact s.piece
    · exact ((far_phase y).and (far_phase x)).mono fun _ hy =>
        div_eq_one.mpr (hy.1.trans hy.2.symm)
    · exact ((edge_phase y).and (edge_phase x)).mono fun _ hy =>
        div_eq_one.mpr (hy.1.trans hy.2.symm)
  exact ⟨_, e, phase_spec _ ct h⟩

def shiftLift (x : PhasedTangle s) {u : s.piece.inside.X → Circle} (p : IsPhase u g) :
    PhaseData (s := s) x.tangle where
  phase := u * x.phase
  compatiblePhase := by
    rw [compatiblePhase_lit_iff (fun a _ _ => regularFrameAt_tangle x.tangle a)]
    simpa only [one_mul] using
      (Line.on_one.mpr p.continuous.continuousOn).mul (on_phase x)
  collar := by
    show ∀ᶠ z in nearBoundary s.piece, (u*x.phase) (s.piece.body.innerCollar z) = _
    filter_upwards [edge_phase x, (nearBoundary_tends s.piece).eventually p.tail] with z e h
    rw [Pi.mul_apply, h, Pi.one_apply, one_mul, e]
  compactSupport := by
    have h : u * x.phase =ᶠ[atInfinity s.piece] 1 := by
      simpa using (p.tail.filter_mono (atInfinity_le s.piece)).mul (far_phase x)
    obtain ⟨K, hk, e⟩ := (eventually_atInfinity _ _).mp h
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hk.isClosed
    rintro _ ⟨a, ha, rfl⟩
    exact Classical.byContradiction fun h => ha (e a h)

lemma shiftLift_rule (x : PhasedTangle s) {u} (p : IsPhase u g) :
    PhaseShift x (shiftLift x p).toTangle g :=
  ⟨rfl, by
    change IsPhase (u*x.phase / x.phase) g
    rwa [mul_div_cancel_right]⟩

lemma dipping (x : PhasedTangle s) (g : Hc s.piece.inside.X 1) :
    ∃ c : PhaseData (s := s) x.tangle, PhaseShift x c.toTangle g := by
  obtain ⟨u, c, h, rfl⟩ := phase_surj g
  exact ⟨_, shiftLift_rule _ (phase_spec u c h)⟩

lemma fundamental {x : PhasedTangle s} {I : Type*} {v : I → PhaseData (s := s) x.tangle}
    {f : I → Hc s.piece.inside.X 1} (bij : Bijective f)
    (rep : ∀ i, PhaseShift x (v i).toTangle (f i)) (u : PhaseData (s := s) x.tangle) :
    ∃! i, PhaseEquivalentOn univ u.phase (v i).phase := by
  obtain ⟨g, p⟩ := classify (x := x) (y := u.toTangle) rfl
  obtain ⟨i, rfl⟩ := bij.surjective g
  exact ⟨i, (p.drifts_compare (rep i)).mpr rfl, fun j d =>
    bij.injective ((p.drifts_compare (rep j)).mp d).symm⟩

end PhaseShift
end VertexCharge

end

end OAI.Geometry.ExoticSphere
