module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Gleam
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.UFrame.BrewDist

/-!
# Regular readings strengthened to flash readings

* `Read.copper`: echo distances, including pushing along a wire map
  after reading, converge to weather distances.
* `flashRead_of_copper`: if even after fixing almost any angle, the
  echo distances converge this way, a reading gives a flash reading.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {s : Stage σ S} {G H : Stock K S}
  {I : Type} {U : UFrame I}

namespace Sky

variable {g : Sky s G H}

omit [Serre.Available] [Brew] in
private lemma emb_dist {A B : Cloud} (e : A.Emb B)
    {d} {X} (p q : Sb (A.W.eval d X)) :
    dist (e.sub p) (e.sub q) = dist p q := by
  rw [Sb.dist_eq, Sb.dist_eq, Length.sbDist, Length.sbDist,
    ← e.sub_sup, ← e.sub_inf,e.sb_sub,e.sb_sub]

/-- Distances after pushforward commute with readings. -/
lemma Read.copper {b : Light s G U} {e : b.Emb} (h : g.Read b e) :
    g.Copper U b.ray := by
  constructor
  intro d X Y f p q
  rw [← emb_dist e.emb, e.emb.sub_push, e.emb.arr_eval, h.cut,h.cut]
  dsimp only [Cloud.EmbOver.emb_F]
  rw [← U.bedge_map, ← U.bsub_push]
  simp only [Sb.dist_eq]
  have t := U.bsub_dist b.air d (b.send (s.root Y))
    (fun i => (((b.ray i).B.W.eval d).map ((b.ray i).F.map f)).push ((b.ray i).live d p))
    (fun i => (b.ray i).live d q)
  exact t

lemma flashRead_of_copper {t : Tie G H} (law : g.Laws t)
    (b : Light s G U) (e : b.Emb) (he : g.Read b e)
    (a : s.U.Branch U) (ad : a.base = b.here)
    (hc : ∀ᶠ θ in s.U.f, g.Copper (a.over θ) b.ray) :
    g.FlashRead b e := by
  refine ⟨he, ?_⟩
  intro d X x p ex
  obtain ⟨code,c⟩ := law.coverage d X x
  rw [law.expand c] at ex
  rw [he.read c]
  apply (U.bsub_eq_iff ..).mpr
  let w θ :=
    dist (((s.D.W.eval d).map (s.root.map bip.snd)).push (g.w.cut d (code θ))) (g.w.cut d (p θ))
  have hw : Tendsto w s.U.f (𝓝 0) := by
    rw [s.U.bsub_eq_iff] at ex
    simp only [w,Sb.dist_eq]
    exact ex
  simp only [← Sb.dist_eq]
  rw [tendsto_nhds]
  intro D o hz
  apply a.eventually_iff.mpr
  filter_upwards [hc, hw.eventually (o.mem_nhds hz)] with θ hr hθ
  filter_upwards [(hr.test d bip.snd (code θ) (p θ)).eventually (o.mem_nhds hθ), a.back θ]
    with i hi ha
  rw [ad] at ha
  subst θ
  exact hi

end Sky

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
