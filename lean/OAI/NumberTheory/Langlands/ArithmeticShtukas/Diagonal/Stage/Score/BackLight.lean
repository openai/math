module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

import OAI.NumberTheory.Langlands.Store.PortableTwins
import OAI.NumberTheory.Langlands.UFrame.Flatten
import OAI.NumberTheory.Langlands.UFrame.BlendNat

import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Assembling FFV: flattening covered voices
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage.Score
variable [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S}
    {M : PackOn B K} {G H : Stock K.op S} {P Q : WireSys K}
    {σ : SpoolData K.op} {s : Stage σ S} {O : Orchestra σ G H} {p : s.Score O.motif}
    {k : Sky s G H}
    (g : Console M.op P.op G)
    (wt : ∀ X, σ.mass X = P.mass X.unop)
    (b : s.I → Breeze M P)

local notation "U" => (fun i => Breeze.U (b i))
local notation "R" => (fun i => Breeze.rooms (b i))

/-- The literal forecast beams. -/
@[expose, instance_reducible] def light : Light s G (s.U.bind U) where
  here i := i.1
  tends := (s.U.bindFst U).tendsto
  ray i :=
    let a := (b i.1).site i.2
    { B := a.room
      F := a.route
      rank X := (a.mass X.unop).trans (wt X).symm
      region := a.lamp.hop.region
      move := a.lamp.hop.move
      live := a.live g }

variable {g b} {h : Console M.op Q.op H} {r : P.Spec Q} {inc : Q.Emb P}
  {w : ∀ i, (b i).Air G H} {v : ∀ i, O.motif.Voice (b i).field (b i).route}
  (e : s.D.EmbOver (s.U.brew (fun i => (b i).field)) (far v))

local notation "L" => (light g wt b)
local notation "fl" => s.U.flatten U R
local notation "mid" => (e.emb.seq (fl))


private lemma mul (X Y : s.D.N) :
    ((L).send.mul X Y).hom = ((mid).F.mul X Y).hom :=
  (Mor.aid_seq _).symm

variable (g)

private def beam : (L).Emb where
  mat := (mid).mat
  mat_wire f := (mid).mat_wire f
  mat_seq f u := (mid).mat_seq f u
  mat_add f u := (mid).mat_add f u
  wr_square f Z := by
    rw [mul (e := e), mul (e := e)]
    exact (mid).wr_square f Z
  mat_rk f d := (mid).mat_rk f d

local notation "bk" => Cloud.EmbOver.emb (beam g wt e)

private lemma beam_sub {d X} (a : Sb (s.D.W.eval d X)) :
    (bk).sub a = (fl).sub (e.emb.sub a) := by
  suffices (bk).sub a = (mid).sub a from this.trans (e.emb.seq_sub _ a)
  obtain ⟨f,rfl⟩ := s.D.W.column a
  rw [(bk).sub_range, (mid).sub_range, (bk).arr_coeff, (mid).arr_coeff]
  rfl

variable {g e}
    (hb : ∀ i, (b i).Forecast g h r inc (w i))
    (hv : p.Sees w v k e)

local notation "both" => s.U.bind U

include hb hv

private lemma beam_move (m : s.I → S.Move)
    (n : ∀ i, ((L).air i).S.Move)
    (hn : ∀ i, ((L).air i).S.Agree (((L).ray i).region ⊤) (n i) (((L).ray i).move (m i.1))) :
    (bk).Move (s.U.cls m) ((both).cls n) := by
  refine Cloud.Emb.Move.seq (hv.move m _ ?_) (s.U.flatten_move U R n)
  intro i d X a
  refine ((hb i).move (m i) d a).trans ?_
  symm
  have la : G.ctrl.Supports ⊤ a := Storage.supports_top _ _
  apply (hb i).supports ⊤ d la
  exact ((b i).U.store_agree _ _ _ _).2 (Eventually.of_forall fun j => hn ⟨i,j⟩)

private lemma carries (a : s.I → S.Region) :
    (bk).Carries (s.U.cls a) ((both).cls fun i => ((L).ray i).region (a i.1)) := by
  choose m n t h using fun i => Store.exists_portable_twins (a i)
  choose x y t' hx hy using fun i : Σ i, (b i).I =>
    h i.1 ((b i.1).site i.2).lamp.hop
  refine ⟨s.U.cls m,s.U.cls n,(both).cls x,(both).cls y,?_,?_,
    beam_move wt hb hv m x hx,beam_move wt hb hv n y hy⟩
  · exact (s.U.twins_store_of_forall _ t).agree
  · exact (both).twins_store_of_forall _ t'

theorem back_light : ∃ a, k.Read L a := by
  refine ⟨beam g wt e,
    fun m => beam_move wt hb hv m _ (fun _ => .refl),
    carries wt hb hv, ?_, ?_⟩
  · intro d X a
    rw [beam_sub, hv.cut]
    simp only [fun i => (hb i).cut d a]
    exact s.U.flatten_sub_nest U R d (far v (s.root X))
      (fun i => ((L).ray i).live d a)
  intro d X a code hc
  rw [beam_sub, hv.read hc]
  refine Eq.trans ?_ (s.U.flatten_sub_nest U R d (far v X) ((L).page d X code))
  unfold UFrame.Flatten.nest
  congr 2
  funext i
  rw [(hb i).cut, ← (b i).U.bedge_map, ← (b i).U.bsub_push]
  rfl

end Stage.Score
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
