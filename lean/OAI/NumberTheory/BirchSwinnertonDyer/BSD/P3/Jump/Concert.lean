module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ActorReduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Console.Map

/-!
# Simultaneous recovery

See `Actor.Concert.time` and `Actor.Concert.scalar`. To recover at
p-power coefficients we first recover modulo p. Given a target,
augment our approximation condition to require commuting with
that target (retaining the given consoles). Then power its
mod-p approximations: these powers approximate the powered target,
by `Reduction.power_bound`. This suffices by idempotency for time,
and Teichmüller p-power roots for scalars.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {u : Pitch}

namespace Reduction
variable {Y : C} (c : Reduction p X Y)

def player (A : Actor p X) : Actor p Y where
  time := A.time.map c.rho
  scalar := c.rho.comp A.scalar
  range := by simp [A.range]
  countable := A.countable.map c.rho c.continuous_rho
  comm B a := (A.comm B a).map c.rho

open Actor

lemma resonates {A : Actor p X} {k : Console (Cp p) (End X) u} {cap}
    (h : A.Resonates k cap) :
    (c.player A).Resonates (k.map c.rho) cap where
  time B := (h.time B).map c.rho
  scalar a := (h.scalar a).map c.rho
  near hl hr hw := by
    obtain ⟨U,hU,hs⟩ := h.near hl hr hw
    refine ⟨U,hU,?_⟩
    intro B mb hb b I J hi hj hd hi' hj' f hf
    obtain ⟨ht,hb'⟩ := FM.mem_inf.mp hf
    obtain ⟨g,rfl⟩ := c.drop_surj f
    let g' := A.time B ❯ k.P I ❯ g
    have hq : ap c.drop g' = ap c.drop g := by
      unfold g'
      rw [c.rho_links,c.rho_links]
      change (c.player A).time B ❯ (k.map c.rho).P I ❯ _ = _
      rw [(k.map _).mem_band.mp hb', Actor.mem_space.mp ht]
    have hg' : g' ∈ A.space B ⊓ k.band I :=
      FM.mem_inf.mpr ⟨act_mem_reach ..,(h.time B).band (k.apply_P ..)⟩
    have ht := hs B mb hb b hi hj hd hi' hj' hg'
    rw [← hq,residue_zero c.hp,sup_bot_eq]
    change (c.rho (k.shift _) - c.rho (A.twist _ _)) ❯ _ ∈ _
    rw [← map_sub, ← c.rho_links]
    obtain ⟨x,hx,y,hy,e⟩ := FM.mem_sup.mp ht
    have e0 : ap c.drop y = 0 := by
      rw [← mem_kernelSubobject,c.drop_kernel]
      exact hy
    rw [← e,map_add,e0,add_zero]
    exact (c.rho_links _).dead_mem hx

end Reduction

namespace Actor
open Sun

lemma Centered.eval {A : Actor p X} {k : Console (Cp p) (End X) u}
    (h : A.Centered k) : ∀ a, k.Central (A.eval a)
  | .inl B => h.time B
  | .inr a => h.scalar a

variable {ι : Type*} {V : ι → C} {A : ∀ i, Actor p (V i)} {R : Subring (Log V)}
  {cap : ℝ} {full : Prop}

namespace Concert

lemma commute (h : Concert A R cap full) (a) :
    Concert A (R ⊓ Subring.centralizer {fun i => (A i).eval a}) cap full := by
  intro m
  obtain ⟨u,k,hu,e⟩ := h m
  have ok {z : Log V} (hz : ∀ i, z i ∈ (k i).ring) :
      z ∈ Subring.centralizer {fun i => (A i).eval a} := by
    rintro _ rfl
    exact funext fun i => (e.resonates i).toCentered.eval a _ (hz i)
  exact ⟨u,k,hu,{
    low := fun d => ⟨e.low d,ok fun i => (k i).low_mem d⟩
    shift := fun hi => ⟨e.shift hi,ok fun i => (k i).shift_mem _⟩
    resonates := e.resonates
    tay := fun c hf => ⟨e.tay c hf,ok fun i => (k i).tay_mem _ _⟩
  }⟩

section
variable {Y : ι → C} (c : ∀ i, Reduction p (V i) (Y i))

def red : Log V →+* Log Y :=
  RingHom.pi fun i => (c i).rho.comp (Pi.evalRingHom _ i)

lemma reduce (h : Concert A R cap full) :
    Concert (fun i => (c i).player (A i)) (R.map (red c)).topologicalClosure cap full := by
  intro m
  obtain ⟨u,k,hu,e⟩ := h m
  have ok {z : Log V} (hz : z ∈ R) : red c z ∈ (R.map (red c)).topologicalClosure :=
    (Subring.le_topologicalClosure _) ⟨_, hz, rfl⟩
  exact ⟨u, fun i => (k i).map (c i).rho, hu, {
    low := fun d => ok (e.low d)
    shift := fun hi => ok (e.shift hi)
    resonates := fun i => (c i).resonates (e.resonates i)
    tay := fun a hf => ok (e.tay a hf)
  }⟩

end

variable [Finite ι]
  {n : ℕ} (hp : ∀ i, (p : End (V i))^n = 0) (hc : IsClosed (R : Set (Log V)))
  (h : Concert A R cap full)

include hp hc h

lemma powered {a : Set ℝ ⊕ AInf p}
    (ha : (∃ B, a = .inl B) ∨ (full ∧ ∃ b, a = .inr (AInf.teich b))) :
    (fun i => (A i).eval a) ^ (p^n : ℕ) ∈ R := by
  let z : Log V := fun i => (A i).eval a
  let S := R ⊓ Subring.centralizer {z}
  choose Y hY using fun i => Reduction.exists_reduction p (V i)
  let c (i) := (hY i).some
  have low : red c z ∈ (S.map (red c)).topologicalClosure := by
    have h := (h.commute a).reduce c
    rcases ha with ⟨B,rfl⟩ | ⟨hf,b,rfl⟩
    · exact h.low_time (fun i => (c i).hp) isClosed_closure B
    · exact h.low_note (fun i => (c i).hp) isClosed_closure hf b
  change red c z ∈ closure ((S.map (red c)) : Set (Log Y)) at low
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp low
  choose y hy e using (show ∀ j, ∃ y ∈ S, red c y = u j from hu)
  rw [← (funext e)] at ht
  suffices Tendsto (fun j => (y j)^(p^n : ℕ)) atTop (𝓝 (z^(p^n : ℕ))) from
    hc.mem_of_tendsto this (Eventually.of_forall fun j => pow_mem (hy j).1 _)
  refine tendsto_pi_nhds.mpr fun i => ?_
  have ht' := tendsto_iff_dist_tendsto_zero.mp (tendsto_pi_nhds.mp ht i)
    |>.const_mul (n:ℝ)
  rw [mul_zero] at ht'
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun j => ?_) ht')
  have cp : Commute z (y j) := (hy j).2 z rfl
  exact (c i).power_bound (hp i) (cp.symm.map (Pi.evalRingHom _ i)) le_rfl

theorem time (B) : times A B ∈ R := by
  rw [← ((times A).idempotent B).pow_eq (pow_pos p.prop.pos n).ne']
  exact h.powered hp hc (Or.inl ⟨B,rfl⟩)

theorem scalar (hf : full) (b) : (fun i => (A i).scalar b) ∈ R := by
  let s := RingHom.pi fun i => (A i).scalar
  have teich (a) : s (AInf.teich a) ∈ R := by
    obtain ⟨y,rfl⟩ := (phi n).surjective a
    rw [phi_nat,map_pow,map_pow]
    exact h.powered hp hc (Or.inr ⟨hf,y,rfl⟩)

  have hp : (p : Log V)^n = 0 := by
    funext i
    rw [Pi.pow_apply,Pi.natCast_apply]
    exact hp i
  suffices ∀ j ≤ n, ∀ b, (p : Log V)^j * s b ∈ R by
    simpa using! this 0 n.zero_le b
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => intro b; rw [hp,zero_mul]; exact zero_mem _
  | of_succ j _ ih =>
    intro b
    obtain ⟨a,ha⟩ := AInf.teich_mod b
    rw [sub_eq_iff_eq_add.mp ha,map_add,map_mul,map_natCast,mul_add,← mul_assoc,← pow_succ]
    exact add_mem (ih a) (mul_mem (pow_mem (natCast_mem ..) _) (teich _))

end Concert
end Actor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
