module

public import OAI.NumberTheory.Langlands.Jensen.Graphed
public import OAI.NumberTheory.Langlands.STFun.LocalTensor.SampleEmbedding
public import OAI.NumberTheory.Langlands.Negative
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom

/-!
# Sampling an arithmetic shelf

Pass to a local category realizing an evaluation via a local tensor functor.
All literal diagrams and generators push forward. The local generators coincide
on the region with the images of the arithmetic generators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf

open CategoryTheory.Langlands

open Arith BLine

variable {R : Arith} {v : R.Place} [v.Central] [SlopeTensor R]
  {p : ℕ} [Fact p.Prime] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]

variable (d : Shelf p v.L) {F : STFun v.Tors C} (h : F.LocalTensor)

/-- Shelf over FB of a local model. -/
@[instance_reducible]
def sample : Shelf p (BF C) := d.negative.after h.bf

variable {r : Request p}

lemma sample_dry (y : r.f.Space) :
    (d.sample h).dry r y = h.bl (d.negative.dry r y) := by
  unfold dry imprint
  rw [h.toLocalExact.bl_push, h.toLocalExact.bl_move, h.toLocalExact.bl_base]
  rfl

variable {d} (e : v.Eval) (k : ∀ X, len C (F X) = e.length X)
  (hd : d.reel.Valid)
include hd k

lemma sample_ready : (d.sample h).Ready where
  law a := ((negative_ready hd).law a).after _
  rank_eq a X :=
    (k (win 1 (d.negative.obj a X))).trans ((negative_eval hd e).rank_eq a X)
  cost_bound a _ _ _ _ m b := h.bound ((negative_ready hd).cost_bound a m b)

variable [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]

lemma sample_point_dry (g : r.f.Clean) (pos : 0 < (d.reel.base r).rank)
    {y} (hy : y ∈ r.f.blue) :
    ((h.rows e k).row (d.reel.row r pos)).point ((d.sample h).dry r y) =
      h.emb e k (d.reel.pt r pos e (d.reel.dry r y)) := by
  rw [ReelCase.pt, h.emb_pt]
  exact congrArg _ ((sample_dry d h y).trans (congrArg _ (negative_dry hd g hy).symm))

variable [PaintAPI] [R.Complete] {S : StudyOf p} {U : Region p}

lemma sample_continuation_iff (g : r.Good S U)
    (a : FB.Active ((d.sample h).carrier r))
    (x : Ground p → FB.system C a.row) :
    (d.sample h).continuation r U a x ↔
      ∀ z, pt z ∈ U → x z = h.emb e k (d.reel.trace r (hd.rank_pos g) e z) := by
  let pos := hd.rank_pos g
  let u (z) : FB.system C a.row := h.emb e k (d.reel.trace r pos e z)
  have cu : (d.sample h).continuation r U a u := by
    intro z hz ε hε
    obtain ⟨δ, hδ, w⟩ := g.uniform _ (half_pos hε)
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    calc
      _ = dist (d.reel.pt r pos e (d.reel.paint r y)) (d.reel.trace r pos e z) := by
        rw [(hd.paintFacts g).paint_eq hy, ← (h.emb e k).dist_map]
        exact congrArg₂ dist (sample_point_dry h e k hd g.info.toClean pos hy) rfl
      _ ≤ ε/2 := ((w hd).paint (g.info.subset hy) (g.info.valid hz) hxy.le).eval pos e
      _ < ε := half_lt_self hε
  change _ ↔ ∀ z, pt z ∈ U → x z = u z
  constructor
  · intro hx z hz
    by_contra ne
    let ε := dist (x z) (u z)
    have hε : 0 < ε := dist_pos.mpr ne
    apply lt_irrefl ε
    obtain ⟨δ, hδ, w⟩ := hx z hz _ (half_pos hε)
    obtain ⟨δ', hδ', w'⟩ := cu z hz _ (half_pos hε)
    obtain ⟨y, hy, hxy⟩ := g.info.dense (g.info.valid hz) _ (half_pos (lt_min hδ hδ'))
    obtain ⟨s, t⟩ := lt_min_iff.mp (hxy.trans_lt (half_lt_self (lt_min hδ hδ')))
    exact (dist_triangle_left ..).trans_lt
      ((add_lt_add (w y hy s) (w' y hy t)).trans_eq (add_halves ε))
  · intro he z hz
    rw [he z hz]
    exact cu z hz

open Jensen

lemma literals_le_graphed :
    (d.sample h).literals S U ≤ graphed (h.emb e k) U (d.reel.generators e S U) := by
  intro B y hy
  cases hy with
  | request r g a q =>
    have hx : d.reel.trace r (hd.rank_pos g) e ∈ d.reel.generators e S U _ :=
      ReelCase.stroke_mem g _
    exact ⟨_, _, hx, .refl _, fun z hz =>
      ((FB.system C).act_refl _).trans ((sample_continuation_iff h e k hd g a _).mp q z hz).symm⟩

lemma sample_mem {A x} (hx : x ∈ d.reel.generators e S U A) :
    (fun z => h.emb e k (x z)) ∈ (d.sample h).literals S U ((h.rows e k).row A) := by
  obtain ⟨_, hx, rfl⟩ := hx
  cases hx with
  | @of_request r g pos =>
    have a : FB.Active ((d.sample h).carrier r) :=
      active (sample_ready h e k hd) _ g.rank_pos
    exact (Literal.request r g a
      ((sample_continuation_iff h e k hd g a _).mpr (fun _ _ => rfl)) :
      (fun z => h.emb e k (d.reel.trace r pos e z)) ∈ (d.sample h).literals S U a.row)

variable [IsAlgClosed (Ground p)] [GraphedAPI]

/-- Passage of the joint hypothesis of `LoomAPI` to the local model.
Need arithmetic jointness with literals also on each subdomain. -/
lemma sample_tie (conv : (FB.system C).Convolution)
    (g : Rack.Gens e.system (Ground p))
    (tame : ∀ ⦃A x⦄, x ∈ g A → TameOn U x)
    (joint : ∀ V, IsOpen V → V ⊆ U → On e.system V (d.reel.generators e S V ⊔ g)) :
    (d.sample h).Tie S U (graphed (h.emb e k) U g) := by
  intro V o i
  have t : ∀ ⦃A x⦄, x ∈ (d.reel.generators e S V ⊔ g) A → TameOn V x := by
    rintro A x (hx | hx)
    · obtain ⟨_, hx, rfl⟩ := hx
      cases hx with
      | of_request good pos => exact hd.trace_tame good pos e o
    · exact ⟨fun z hz => (tame hx).tail z (i hz), fun z hz => (tame hx).small z (i hz)⟩
  have j := GraphedAPI.preserve (h.emb e k) conv o (joint V o i) t
  have m := sup_le
    ((literals_le_graphed (S := S) h e k hd).trans
      (graphed_mono (h.emb e k) Set.Subset.rfl le_sup_left))
    (graphed_mono (h.emb e k) i (le_sup_right (b := g)))
  exact {
    reg hx := j.reg (m _ hx)
    rank hx := j.rank (m _ hx)
    test hp _ _ hx := j.test hp (hx.subst (fun hy => .var (m _ hy))) }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf
