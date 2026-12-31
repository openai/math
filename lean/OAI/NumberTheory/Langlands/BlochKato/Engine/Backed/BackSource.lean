module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.BackDark
import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed.BackSignal
import OAI.NumberTheory.Langlands.BlochKato.Pickup.ReadLaw

/-!
# Replication of energy fields

P9 SW X4-X8: replay along proximal realizations, weak-star convergence
of phase readings, and field recovery on any free lifts allow exact
replication of all energy laws.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine.Backed

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}

variable {d : PosReal} {x : State (replica d E.X) A} {y : RepSeq E.X A}

open HS _root_.MeasureTheory
open scoped RealInnerProductSpace
variable [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [TraceAPI]
  (h : E.Backed d) (g : E.Source)
include h g


lemma replica_spectral (hs : s.Valid) (hx : x ∈ ((E.repl d).free A).dom)
    {f} (hf : B.score.Test f) :
    ⟪(E.repl d).w s x - (E.repl d).w 0 x, B.score.vec f⟫ = (E.repl d).spectral s f x := by
  obtain ⟨y,hy⟩ := h.exists_cover hx
  rw [inner_sub_left]
  refine tendsto_nhds_unique ((h.plays g hs hx y hy _).sub (h.plays_zero g hx hy _))
    ((h.limit_spectral hy.rep hs hf).congr' ?_)
  filter_upwards [hy.mem] with n hn
  rw [← g.spectral (hs.copies n) hn hf, inner_sub_left, mul_sub]

variable {P : Plan (E.repl d).remote A} {F : Fan} {t : Tilts G F P.both A}

lemma limit_background (hx : x ∈ ((E.repl d).free A).dom) (hy : E.Covers x y)
    (ht : (E.repl d).Allows P t) {v : Pickup G F P.both} (hv : v.Valid B t) :
    Tendsto (fun n => repScale d n ^ 2 * E.background v (y n))
      UFrame.omega.f (𝓝 ((E.repl d).background v x)) := by
  simp only [background, mul_add]
  refine (h.plays_zero g hx hy _).add (Pickup.read_tendsto hv ?_)
  intro k p j w hw
  simp only [mul_comm (w _)]
  exact (h.shades g (ht.good _ p.property) (F.mesh.pos _ j.property) hx).weak y hy
    (hw.mono_exponent le_top)

variable [SecondCountableTopology G]

private lemma feeds (hp : P.Valid) (ht : (E.repl d).Allows P t)
    (R : Rail G F P.both) {r} (hr : E.remote.RepRefs r P.rig)
    (hs : ∀ n, E.Feeds (P.below n (r n)) (t.below d n) R) :
    (E.repl d).Feeds P t R := by
  choose W tr z read using hs
  obtain ⟨w,zw,tw,hw⟩ := h.play hp hr tr z (Pays.tendsto_net h.pays hp t hr)
  refine ⟨w,tw,zw,fun v hv => ⟨(read 0 v (hv.below ..)).1, fun x hx => ?_⟩⟩
  obtain ⟨y,hy⟩ := h.exists_cover hx
  refine tendsto_nhds_unique (hw x hx y hy (R.test v))
    (((h.limit_background g hx hy ht hv).add
      (h.limit_signal hy.rep hp ht hv r)).congr' ?_)
  filter_upwards [hy.mem] with n hn
  rw [real_inner_smul_left, (read n v (hv.below ..)).2 _ hn, mul_add]


/-- Preservation of spectral and dark fields and all energy laws. -/
theorem source : (E.repl d).Source where
  relOnly := g.rel_w d
  spectral hs _ hx := h.replica_spectral g hs hx
  trace := h.trace g
  zero := h.w_zero g
  solo := h.solo g
  rails F :=
    let ⟨R,hR⟩ := g.rails F
    ⟨R,fun P _ hp ht => feeds h g hp ht _ (realizer_refs P)
      (fun _ => hR _ _ (hp.below ..) (ht.below hp ..))⟩

end OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
