module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Chirp
public import OAI.NumberTheory.Langlands.BlochKato.Eye.Tail
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Trail
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
import OAI.NumberTheory.Langlands.BlochKato.Doubling

/-!
# Solar prism in the replica

Along doubling trails, invoke relay superadditivity at a fixed target
of the current stage. The scaled sum of dark and ping is nondecreasing
along the trail. It is bounded above by limiting dark, because scaled
ping vanishes as the observer is cloned and target stays fixed.

Thus a diagonal with moving target still has scaled ping bounded
above by the deficit to limiting dark. Hence replica ping is nonpositive.
By the sector test we have prism in the replica.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Boiler EN Lab Filter _root_.MeasureTheory Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {E : Engine B} {d : PosReal}
  {A U C : Lab finiteKit}
  {x : State (replica d E.X) A} {y : State (replica d E.X) U}
  {a b : ℝ} {u : RepSeq E.X A} {v : RepSeq E.X U}
  {σ τ : ℕ → ℝ}

private lemma haunt {f : ℕ → ℝ} {F : ℝ} (hf : Tendsto f UFrame.omega.f (𝓝 F))
    {g : ℕ → ℕ → ℝ} (hg : ∀ n, Tendsto (g n) UFrame.omega.f (𝓝 0))
    (h : ∀ᶠ m in atTop, ∀ n, f m + g n m ≤ f (m+1) + g n (m+1))
    {z} (hz : Tendsto (fun n => g n n) UFrame.omega.f (𝓝 z)) : z ≤ 0 := by
  apply le_of_add_le_add_left (a := F)
  apply le_of_tendsto (hf.add hz)
  obtain ⟨M,k⟩ := eventually_atTop.mp h
  filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop M)] with n hn
  apply ge_of_tendsto (hf.add (hg n))
  filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop n)] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (k m (hn.trans hm) n)

variable
  [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [HS.TraceAPI]

lemma Backed.ping_le (h : E.Backed d) (S : E.Sonar)
    {p} (hp : p ∈ B.good) {s} (hs : 0 < s) (t : E.Trail x u) (y : State (replica d E.X) U) :
    ((E.repl d).ray p s).ping (legMeasure G p) x y ≤ 0 := by
  have := h.cone
  have l := S.law hp hs
  obtain ⟨_,_,r⟩ := t.riser
  obtain ⟨m,c⟩ := r.covers h.toCoreLaw
  refine haunt (h.chirp_dark S.toSource hp hs MeasurableSet.univ m c)
    (fun n => l.limit_ping_fixed c.rep (repRealizer y n)) ?_
    ((h.repRay hp hs).limit_ping l c.rep (repTo_realizer y))

  filter_upwards [t.step] with m hm
  obtain ⟨_,hx⟩ := hm.1
  intro n
  rw [hm.2, ← mul_add, ← mul_add, repScale_succ_sq]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (S.ping hp hs hx (repRealizer y n)) (by positivity))

theorem Backed.prismatic (h : E.Backed d) (S : E.Sonar)
    {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : ((E.repl d).ray p s).Prismatic := by
  have := h.cone
  exact fun ω => ⟨fun {A} {_} _ _ =>
    (h.repRay hp hs).sector_dense (dense_trail S.sharp d A)
      (fun _ ⟨_,t⟩ => h.ping_le S hp hs t) ω⟩

end OAI.NumberTheory.Langlands.BlochKato.Engine
