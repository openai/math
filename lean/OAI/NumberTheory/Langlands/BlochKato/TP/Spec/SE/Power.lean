module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cert.Shell
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Power shelling via tokens

Job outcomes requested at one tilt: along each face, geometric stair tail
orders for driver and special atoms, strip order for passenger and special atoms.

Implies all the needed clipping accuracy (Clean). The special atoms have the
difficulty of not being narrow by definition. Their powers are polynomials
with narrow ingredients. Use the purchased strip in the token root lemma.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

namespace Sky

variable {ι : Type}

/-- Exterior of a halfspace on home page. -/
def high (X : Sky ι) (u : Ray ι) (b : ℝ) := X.slice home (-u) (-b)

/-- Slice between b and b'. -/
def strip (X : Sky ι) (u : Ray ι) (b b' : ℝ) (x : X.R) :=
  X.high u b (X.slice home u b' x)

def Stair (X : Sky ι) (s : ℝ≥0) (p : Dial) (L : ℕ) (u : Ray ι) (b : ℝ) (x : X.R) : Prop :=
  ∀ i : ℕ, i ≤ p.n → X.Tick s (-((p.r.α*L)*(b*L^i))) (X.high u (b*L^i) x)

theorem Stair.token {X : Sky ι} {s : ℝ≥0} {p : Dial} {L : ℕ} {u : Ray ι} {a b : ℝ} {x : X.R}
    (h : X.Stair s p L u b x) (hL : 1 ≤ (L:ℝ)) (hb : 0 ≤ b)
    (hM : p.r.M ≤ b*L^(p.n+1))
    (ha : 0 ≤ a) (hx : X.Tick s a x) :
    X.Token s u p.r a b x :=
  Token.staircase _ hL hb hM hx (fun i hi => (h i hi).mono (by linarith))

end Sky

namespace Cert

variable {ι T : Type} [Fintype ι] {B : T → Band ι} {wide : Set T}
    {K C L N : ℕ} {δ : ℝ} {A Atom : Type} [Ring A]
    (c : Cert B wide K C L N δ A Atom)

variable {X Y : Sky ι} {s : ℝ≥0} {p : Dial}
    {u : Option ι → X.R} {G : Extras Atom wide → X.R}

/-- Job outcomes at a face. -/
structure Guard (X : Sky ι) (s : ℝ≥0) (p : Dial)
    (G : Extras Atom wide → X.R) (j : Face ι) : Prop where
  drivers (i) : c.passenger i = false →
    X.Stair s p L (normal p.e j) p.D (G (.inl i))
  passengers (i) : c.passenger i = true →
    X.Tick s (-p.d) (X.strip (normal p.e j) p.P (p.P+2*p.g) (G (.inl i)))
  special (t : wide) :
    let b := caption B K p.η t j
    X.Stair s p L (normal p.e j) p.W (G (.inr t)) ∧
    X.Tick s (-(p.η/4)) (X.strip (normal p.e j) (b-2*p.γ) b (G (.inr t)))

namespace Active

variable {c} (r : c.Active X s p u G) {j : Face ι}

include r

theorem power_token (g : c.Guard X s p G j) (t : wide) :
    X.Token s (normal p.e j) p.r (c.k t * p.β L)
      (c.k t * (caption B K p.η t j - 2*p.γ)) (G (.inr t) ^ c.k t) := by
  rw [r.genuine.power]
  let v := normal p.e j
  let b := caption B K p.η t j - 2*p.γ
  let k := (c.k t : ℝ)
  have atom i (h : c.passenger i = false) :
      (X.tokens s v p.r).Cap (p.a,p.P) (G (.inl i)) :=
    (((g.drivers i h).token r.tune.L_one r.tune.D.le r.tune.reach
      r.tune.a.le (r.ordinary i)).mono le_rfl r.tune.DP).cap
  change (X.tokens s v p.r).Cap (k*p.β L, k*b) _
  apply Gauge.Cap.poly
  intro x hx
  obtain ⟨hw,hlen,h⟩ := c.power_bound t x hx
  have hopB : (X.tokens s v p.r).Cap (0,k*(b - L*p.P)) (hop u x.1) :=
    (Sky.Token.both (r.plant.tick_hop _)
      (r.reserved (m := k) (by unfold k; exact_mod_cast c.k_pos t) t
        (by unfold k; exact_mod_cast hw) (c.power_slot t x hx) j)).cap
  have he : (k*p.β L, k*b) =
      (0,k*(b - L*p.P)) + (c.k t * L) • (p.a,p.P) := by
    ext <;> simp [k,Dial.β] <;> ring
  rw [he]
  have hg : 0 ≤ (p.a,p.P) := ⟨r.tune.a.le,r.tune.P.le⟩
  refine hopB.mul (Gauge.Cap.list_le hg hlen ?_)
  rintro (i|w) hm
  · exact atom i (h _ hm).2
  · cases (h _ hm).1

theorem expensive (g : c.Guard X s p G j) (t : wide) :
    X.Tick s (p.β L-p.d)
      (X.high (normal p.e j) (caption B K p.η t j) (G (.inr t))) := by
  obtain ⟨ht,hs⟩ := g.special t
  have token := ht.token r.tune.L_one r.tune.W.le r.tune.reach_W
    r.tune.β_pos.le (r.special t)
  have gain := Sky.Token.root (c.k_pos t) r.tune.m r.tune.γ.le
    (r.power_token g t) token r.tune.W.le (r.tune.within t j)
    (le_trans (by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast c.k_bound t
      · linarith [r.tune.W]) r.tune.many)
    r.tune.trunc (hs.mono (by linarith [r.tune.shell_charge,r.tune.β_pos]))
  exact gain.mono (by linarith [r.tune.win])

theorem clean (guard : ∀ j, c.Guard X s p G j) : c.Clean X s p G where
  drivers i hi := by
    apply Sky.tick_outside
    intro j
    have he : c.target p (.inl i) j = p.D := by simp [target,cube,hi]
    rw [he]
    have h := (guard j).drivers i hi 0 (Nat.zero_le _)
    rw [pow_zero,mul_one] at h
    exact h.mono (by linarith [r.tune.driver,r.tune.a])
  passengers i hi :=
    Sky.tick_shell (fun _ => by dsimp; linarith [r.tune.g])
      (fun j => ((guard j).passengers i hi).mono (by linarith [r.tune.a]))
  special t := Sky.tick_outside (fun j => r.expensive (guard j) t)

end Active
end Cert
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
