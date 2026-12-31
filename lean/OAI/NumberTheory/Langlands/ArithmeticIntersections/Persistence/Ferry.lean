module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.HorizonRange
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.ConvexSet
import OAI.NumberTheory.Langlands.BT.CAT

/-! # Transport on Horizon states -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open EN Carry Arith Lab

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSys]
    {r : Base.Relay U A B} {p : Nat.Primes}

structure Ferry (r : Base.Relay U A B) (p : Nat.Primes) where
  F (i) : Regs finiteKit.groupoid (A i).R
  G : Regs finiteKit.groupoid B.R
  j : Junction r.p F G
  D (i) : Horizon ((A i).prime p) (F i)
  E : Horizon (B.prime p) G
  ok (i) : (D i).Valid
  out : E.Valid
  gen (L) : Generated r p (j.row L) (fun i => (D i).Regular) E.Regular
  loc (L t) :
    (r.prime p).Loc (j.row L) (fun i => (D i).rep.line L t) (E.rep.line L t)
  bound (L t) : ∃ C, ∀ i ω, dist (anchor ((D i).fiber ω) L t) 0 ≤ C

namespace Ferry
variable (f : Ferry r p) {L M : Lab finiteKit}

abbrev Sources (L) := ∀ i, State (f.D i).loc L

def src (x : f.Sources L) := fun i => (f.D i).rep (x i)

structure Small (x : f.Sources L) : Prop where
  reg (i) : (f.D i).reg (x i)
  bound : ∃ C, ∀ i ω, dist ((f.D i).eval ω (x i)) 0 ≤ C

structure Goes (x : f.Sources L) (y : State f.E.loc L) : Prop extends f.Small x where
  loc : (r.prime p).Loc (f.j.row L) (f.src x) (f.E.rep y)

def Dest (L) : Set (State f.E.loc L) := {y | ∃ x, f.Goes x y}

variable {f} {x : f.Sources L} {y : State f.E.loc L}

private lemma norm (i ω) (hi : (f.D i).reg (x i)) :
    dist ((f.D i).eval ω (x i)) 0 =
      dist (((A i).prime p).sections.rep (f.src x i) ω) 0 := by
  rw [src,(f.ok i).eval _ _ hi, ← ((f.D i).image ω).map_zero, Print.dist_eq]
  simp

private lemma Small.cross (hx : f.Small x) :
    ∃ y, f.E.reg y ∧
      (r.prime p).Placed (f.j.row L) (f.src x) (f.E.rep y) := by
  obtain ⟨C,hC⟩ := hx.bound
  obtain ⟨_,⟨y,hy,rfl⟩,g⟩ := (f.gen L).1 (f.src x)
    ⟨fun i => ⟨_,hx.reg i,rfl⟩,C,fun i ω => (norm i ω (hx.reg i)).symm.trans_le (hC i ω)⟩
  exact ⟨y,hy,g⟩

lemma Small.goes (hx : f.Small x) : ∃ y, f.Goes x y :=
  let ⟨y,_,g⟩ := hx.cross
  ⟨y,hx,g.loc⟩

variable [GoodModelAPI]

lemma Goes.cross (h : f.Goes x y) :
    f.E.reg y ∧ (r.prime p).Placed (f.j.row L) (f.src x) (f.E.rep y) := by
  obtain ⟨z,hz,g⟩ := h.toSmall.cross
  have := (f.E.rep.inj ..).mp (h.loc.agree g.loc (.of_forall fun _ => rfl))
  exact this ▸ ⟨hz,g⟩

open _root_.Filter _root_.Topology

lemma Goes.tendsto_dist {x' y'} (h : f.Goes x y) (k : f.Goes x' y') :
    Tendsto (fun i => dist (x i) (x' i)) U.f (𝓝 (dist y y')) := by
  simpa [src, Print.dist_eq] using h.loc.tendsto_dist k.loc

lemma Goes.unique {y'} (h : f.Goes x y) (k : f.Goes x y') : y = y' :=
  (f.E.rep.inj ..).mp (h.loc.agree k.loc (.of_forall fun _ => rfl))

lemma dense (f : Ferry r p) (L) : Dense (f.Dest L) := by
  have iso : Isometry (f.E.rep.app (A := L)) :=
    Isometry.of_dist_eq fun _ _ => by simp [Print.dist_eq]
  intro y
  rw [iso.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  apply closure_minimal _ isClosed_closure
    (show f.E.rep y ∈ closure {u | f.E.Regular u} by rw [← f.out.integrated]; exact ⟨_,rfl⟩)
  intro u hu
  refine closure_mono ?_ ((f.gen L).2 hu)
  rintro z ⟨xs,⟨hi,C,hC⟩,g⟩
  choose x hx eq using hi
  have : f.src x = xs := funext eq
  subst xs
  have k : f.Small x := ⟨hx,C,fun i ω => (norm i ω (hx i)).trans_le (hC i ω)⟩
  obtain ⟨w,l⟩ := k.goes
  exact ⟨w,⟨_,l⟩,l.loc.agree g.loc (.of_forall fun _ => rfl)⟩

omit [GoodModelAPI] in
lemma goes_anchor (f : Ferry r p) (L t) :
    f.Goes (fun _ => anchor _ L t) (anchor _ L t) := by
  refine ⟨⟨fun i => (f.ok i).good.reg_warm _ ((f.ok i).good.reg_zero L), ?_⟩, ?_⟩
  · obtain ⟨C,hC⟩ := f.bound L t
    refine ⟨C,fun i ω => ?_⟩
    rw [anchor,(f.ok i).good.eval_warm _ _ ((f.ok i).good.reg_zero L),(f.ok i).good.eval_zero]
    exact hC i ω
  · exact f.loc L t

lemma Goes.push (h : f.Goes x y) (e : Gate L M) :
    f.Goes (fun i => push e (x i)) (push e y) := by
  refine ⟨⟨fun i => (f.ok i).good.reg_push e (h.reg i), ?_⟩, ?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    refine ⟨C,fun i ω => ?_⟩
    rw [(f.ok i).good.eval_push _ _ (h.reg i),dist_push_zero]
    exact hC i ω
  · unfold src; simp only [Print.map_push]
    exact h.loc.act (f.j.iso e)

lemma Goes.tens (h : f.Goes x y) {x' : f.Sources M} {y'} (h' : f.Goes x' y') :
    f.Goes (fun i => x i ⊗ₑ x' i) (y ⊗ₑ y') := by
  refine ⟨⟨fun i => (f.ok i).good.reg_tens (h.reg i) (h'.reg i), ?_⟩, ?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    obtain ⟨D,hD⟩ := h'.bound
    refine ⟨C+D,fun i ω => ?_⟩
    rw [(f.ok i).good.eval_tens _ (h.reg i) (h'.reg i), ← zero_tens_zero]
    exact (dist_tens_le ..).trans (add_le_add (hC i ω) (hD i ω))
  · unfold src; simp only [Print.map_tens]
    exact (h.loc.mul h'.loc).act (f.j.mul ..)

lemma Goes.interp (h : f.Goes x y) {x' y'} (h' : f.Goes x' y')
    {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    f.Goes (fun i => interp (x i) (x' i) t) (interp y y' t) := by
  refine ⟨⟨fun i => (f.ok i).good.reg_interp _ (h.reg i) (h'.reg i), ?_⟩, ?_⟩
  · obtain ⟨C,hC⟩ := h.bound
    obtain ⟨D,hD⟩ := h'.bound
    refine ⟨max C D,fun i ω => ?_⟩
    rw [(f.ok i).good.eval_interp _ _ (h.reg i) (h'.reg i)]
    exact geoConvex_closedBall 0 (max C D) (le_max_of_le_left (hC i ω))
      (le_max_of_le_right (hD i ω)) ht ht'
  · unfold src; simp only [Print.map_interp]
    exact h.loc.interp h'.loc t

omit [GoodModelAPI] in
private lemma Small.split₀ {u : f.Sources (L.prod M)} (h : f.Small u) :
    f.Small (fun i => (split (u i)).1) ∧ f.Small (fun i => (split (u i)).2) := by
  obtain ⟨C,hC⟩ := h.bound
  have e (i ω) := ((lipschitz_split _ _ _).dist_le_mul ((f.D i).eval ω (u i)) 0)
  simp only [(f.ok _).good.eval_split _ (h.reg _),split_zero,Prod.dist_eq,
    NNReal.coe_one,one_mul,max_le_iff] at e
  exact ⟨⟨fun i => ((f.ok i).good.reg_split (h.reg i)).1, C,
      fun i ω => (e i ω).1.trans (hC ..)⟩,
    ⟨fun i => ((f.ok i).good.reg_split (h.reg i)).2, C,
      fun i ω => (e i ω).2.trans (hC ..)⟩⟩

lemma Goes.split {u : f.Sources (L.prod M)} {v} (h : f.Goes u v) :
    f.Goes (fun i => (split (u i)).1) (split v).1 ∧
    f.Goes (fun i => (split (u i)).2) (split v).2 := by
  obtain ⟨a,ha⟩ := h.toSmall.split₀.1.goes
  obtain ⟨b,hb⟩ := h.toSmall.split₀.2.goes
  suffices EN.split v = (a,b) by rw [this]; exact ⟨ha,hb⟩
  refine split_eq_of_min v a b fun c d => ?_
  refine closure_minimal
    (t := {x : State f.E.loc L × State f.E.loc M | dist v (a ⊗ₑ b) ≤ dist v (x.1 ⊗ₑ x.2)}) ?_
    (isClosed_le continuous_const (by fun_prop)) (((f.dense L).prod (f.dense M)) (c,d))
  rintro ⟨c,d⟩ ⟨⟨_,hc⟩,⟨_,hd⟩⟩
  exact le_of_tendsto_of_tendsto' (h.tendsto_dist (ha.tens hb)) (h.tendsto_dist (hc.tens hd))
    fun _ => splitProj_min ..

omit [GoodModelAPI] in
lemma goes_zero (f : Ferry r p) (L) : f.Goes (L := L) (fun _ => 0) 0 := by
  simpa only [anchor_zero] using f.goes_anchor L 0

lemma Goes.tendsto_lon (h : f.Goes x y) :
    Tendsto (fun i => lon (x i)) U.f (𝓝 (lon y)) := by
  have h₀ := f.goes_zero L
  have h₁ := f.goes_anchor L 1
  simp only [lon_eq, pairing]
  exact ((((h.tendsto_dist h₀).pow _).add ((h₁.tendsto_dist h₀).pow _)).sub ((h.tendsto_dist h₁).pow _)).div_const _

lemma Goes.warm (h : f.Goes x y) (t) :
    f.Goes (fun i => warm (x i) t) (warm y t) := by
  have k : f.Small (fun i => EN.warm (x i) t) := by
    obtain ⟨C,hC⟩ := h.bound
    obtain ⟨D,hD⟩ := f.bound L t
    refine ⟨fun i => (f.ok i).good.reg_warm t (h.reg i), C+D, fun i ω => ?_⟩
    rw [(f.ok i).good.eval_warm _ _ (h.reg i)]
    exact (dist_triangle _ _ _).trans
      (add_le_add ((dist_warm ..).trans_le (hC i ω)) (hD i ω))
  obtain ⟨z,hz⟩ := k.goes
  have g : Tendsto (fun i => dist (EN.warm (x i) t) (EN.warm (x i) t) ^ 2)
      U.f (𝓝 (dist (EN.warm y t) z ^ 2)) := by
    conv => arg 1; ext i; rw [dist_warm_sq,rate_eq]
    rw [dist_warm_sq,rate_eq]
    exact (((h.tendsto_dist hz).pow _).add (tendsto_const_nhds.mul
      (h.tendsto_lon.sub hz.tendsto_lon))).add
      (tendsto_const_nhds.mul (((f.goes_anchor L 1).tendsto_dist (f.goes_zero L)).pow _))
  have : EN.warm y t = z := by simpa using tendsto_nhds_unique g ((hz.tendsto_dist hz).pow 2)
  exact this ▸ hz

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
