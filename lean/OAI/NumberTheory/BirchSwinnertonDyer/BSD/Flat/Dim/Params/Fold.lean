module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Flow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Easy.Point
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow

/-!
# Fold back and diagonalize

* Replace static computation, via Noncat and the compiler, by a sum of
  worker aggregations (emissions). This can be done to each cue.
* Collect into one score; crucially this score has low cost.
* Add a point that emits the rail identity. Program the side engine with
  this modified score. Now taking that same program as tape, we get:
  play = rail identity + replay (up to tail).
* We've not yet used accuracy of the catalyst. When we have it,
  play - replay is cheap, which will give the desired shortcut on the
  rail identity itself.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
namespace Fold

open scoped Classical
open Fintype (card)

variable (p : Params)

def adjustmentCost := 512 * (2*p.h + 1)

def compilerCost := powS p.n 1 1 (-(4/10)) 0

def scoreCost :=
  p.pubSize + p.tiny + adjustmentCost p + p.compressCost + compilerCost p

structure Room : Prop where
  exp : 10*p.c*p.E + p.S ≤ p.S ^ 2
  bits : 10*p.c*p.E + p.S < 2 ^ (2*p.h)
  pins : card p.Static * p.H ≤ p.S
  loss : p.tiny + (p.pubSize + p.tiny) ≤ p.c * p.E
  cost : 16 * (scoreCost p + 2*p.B + 1) ≤ p.M

lemma room : EventuallySized Room := by
  intro k a s c hk ha ha' hc
  abegin n =>
    intro p hs
    constructor
    · grow
    · grow
    · rw [hs.stat]
      grow [litSize]
    · grow [pubSize,pubRows]
    · grow [scoreCost,pubSize,pubRows,adjustmentCost,compressCost,compilerCost]

variable {p}

def exp (h : Room p) (b : p.Blocks) (a : p.Cue b) : p.InExp :=
  ⟨p.adjustExp b a, Set.mem_Icc.mpr (by
    have := Set.mem_Icc.mp a.1.2.property
    have := a.2.abs_exponent
    have := h.exp
    unfold adjustExp
    omega)⟩

lemma exp_cost (h : Room p) (b : p.Blocks) :
    Runs (adjustmentCost p) (exp h b) := by
  have wx : Wired (fun a : p.Cue b ↦ a.1.2.val) :=
    (Wired.comap Subtype.val Subtype.val_injective).comp Wired.id.fst.snd
  have wy : Wired (fun a : p.Cue b ↦ a.2.exponent) :=
    (Cataly.Desc.wired_raw.comp Wired.id.snd).snd.snd
  refine (Honors.of_comap Subtype.val Subtype.val_injective ?_).reads
  refine Honors.pre id (wx.pair wy) (Honors.int_add (b := 2*p.h) ?_ ?_)
  · intro a
    have := Set.mem_Icc.mp a.1.2.property
    have := h.bits
    simp only [id_eq]
    omega
  · exact fun a ↦ lt_of_le_of_lt
      (a.2.abs_exponent.trans (Nat.le_add_left _ _)) h.bits

variable {w : p.Kernel} {b : p.Blocks} {f : p.Front}

/-- A sum of emissions per cue, with the coefficient and routing costs. -/
lemma compiled (h : Room p) (r : p.Reflects w) (nc : p.Noncat) (s : p.StaticReady b f) :
    ∃ (D : Type) (_ : Fintype D) (_ : View D) (weight : p.InExp × D → ℚ)
      (call : p.Cue b × D → p.Call),
      Easy p.compressCost weight ∧ Runs (compilerCost p) call ∧
      ∀ a t x, Through (3*p.c*p.E) (2 ^ p.adjustExp b a * p.body b f a t x)
        (∑ d, weight (exp h b a,d) * p.emit w t x (call (a,d))) := by
  obtain ⟨cost,k,l,sz,sim,wl,eq⟩ := s
  obtain ⟨A,V,fA,fV,lut,cf,_,_,easy,acc⟩ := nc _ h.pins k cost sim sz
  obtain ⟨build,rc,realize⟩ := r.compiler A V lut
  let D := p.OutExp × Plate.Typed p A V p.StaticQ
  let input (z : p.Cue b × D) := (z.2.2,z.1.1.1,l z.1)
  let out z := build (input z)
  let call (z : p.Cue b × D) : p.Call := (((out z).1,z.2.1),(out z).2)
  refine ⟨D, inferInstance, inferInstance, cf, call, easy, ?_, ?_⟩
  · have wi : Wired input :=
      Wired.id.snd.snd.pair (Wired.id.fst.fst.fst.pair (wl.comp Wired.id.fst))
    have run : Reads (compilerCost p) id out :=
      ((Reads.wired id wi).trans (rc.reads _)).mono (by simp [compilerCost])
    exact run.both.map ((Wired.id.snd.fst.pair Wired.id.fst.snd.fst).pair Wired.id.snd.snd)
  · intro a t x
    rw [← eq,Fintype.sum_prod_type]
    simp only [call,out,input,emit,realize,← mul_assoc]
    exact acc (exp h b a) (p.staticVal a.1.1 (l a) t x)

lemma play_map {A : Type} [Fintype A] (c : A → ℚ) (call : A → p.Call)
    (t : p.Tape) (x : p.Rails) :
    p.play w (fun q ↦ ∑ a, if call a = q then c a else 0) t x =
      ∑ a, c a * p.emit w t x (call a) := by
  unfold play
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

lemma fold (h : Room p) (head : p.Headroom) (r : p.Reflects w)
    (nc : p.Noncat) (s : p.StaticReady b f) :
    ∃ g : p.Score, Easy (scoreCost p) g ∧
      ∀ t x, Through (2*p.c*p.E) (p.replay b f t x) (p.play w g t x) := by
  obtain ⟨D,fD,vD,weight,call,easy,run,acc⟩ := compiled h r nc s
  have hd : Easy (p.pubSize+p.tiny) (fun a : p.Cue b ↦ b.desc a.2) := by
    simpa only [one_mul] using head.header.easy.tensor b.easy_desc
  refine ⟨_, (hd.bind easy (exp_cost h b)).map_runs run, ?_⟩
  intro t x
  rw [play_map, Fintype.sum_prod_type]
  simp_rw [mul_assoc,← Finset.mul_sum]
  have count : card (p.Cue b) ≤ 2^(p.pubSize+p.tiny) := by
    rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul head.header.thin.card b.count
  refine (Through.sum count (k := 3*p.c*p.E - p.tiny) ?_).mono ?_
  · intro a
    apply (acc a t x).mul_left
    · obtain ⟨z,e⟩ := b.easy_desc.integral a.2
      rw [e]
      exact (IntVal.cast z).high.mono (by omega)
    · rw [PowBd,zpow_natCast]
      exact b.easy_desc.abs_le a.2
  · have := h.loss
    rw [mul_assoc]
    omega

lemma call_zero (r : p.Reflects w) :
    ∃ q, ∀ t x, p.emit w t x q = railId x := by
  obtain ⟨y,i,hy⟩ := r.identity
  refine ⟨((y,⟨0,Set.mem_Icc.mpr (by omega)⟩),i), ?_⟩
  simp [emit,hy]

lemma diagonal (h : Room p) (head : p.Headroom) (r : p.Reflects w)
    (nc : p.Noncat) (s : p.StaticReady b f) :
    ∃ t, ∀ x, Through (2*p.c*p.E) (p.replay b f t x) (p.play w (f.score t) t x - railId x) := by
  obtain ⟨g,e,acc⟩ := fold h head r nc s
  obtain ⟨q,hq⟩ := call_zero r
  obtain ⟨t,ht⟩ := f.universal _ ((e.add_point head.calls q).mono h.cost)
  have fix : f.score t = _ := funext ht
  refine ⟨t, fun x ↦ ?_⟩
  simpa [fix,play,add_mul,Finset.sum_add_distrib,ite_mul,hq] using acc t x

end Fold

public theorem eventually_diagonal :
    EventuallySized fun p ↦ p.Headroom → ∀ (w : p.Kernel), p.Reflects w → p.Noncat →
      ∀ (b : p.Blocks) (f : p.Front), p.StaticReady b f →
        ∃ t, ∀ x, Through (2*p.c*p.E) (p.replay b f t x)
          (p.play w (f.score t) t x - railId x) := by
  intro k a s c hk ha ha' hc
  exact (Fold.room k a s c hk ha ha' hc).mono fun _ h hs head _ r nc _ _ ↦
    Fold.diagonal (h hs) head r nc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
