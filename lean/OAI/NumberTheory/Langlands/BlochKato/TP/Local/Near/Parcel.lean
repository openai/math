module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Ticket

/-!
# Packing inequality with a bonus term
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function Tower

def Duo.Cinch {p : ℕ} [Fact p.Prime] {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (D : Duo p R M) (I J : Gap p) (r s : Light p) : Prop :=
  ∀ v, D.mask I J v ∈ D.hole r s → D.x I.zone.ind v ∈ LinearMap.range (D.x r)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {T : Finset ℕ} {x y z : ℕ}
variable {c d : Paint K} {C : Set (Paint K)} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "X" => S.spools.warp p
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
local notation:max "Σ₀" M:arg => LiftChain.cycles M 0
variable (g : Gleam p (S.spools.warp p) (tack K)) {r s : Light p}
variable (plan : Plan (timer p (tack K x)) (timer p (tack K y)) L)
variable {m : ℕ} {a b : ℝ} {I J : Gap p}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0

def joint (xc : ℕ) (yc : ℕ) (hy : (F m).CapSeen (τ yc) [τ xc] C d) :=
  duet (g.clock m) xc yc ((F m).capSeen_of_mem (by simp)) hy

variable {e : Paint K}

/-- Bonus counted after enforcing vanishing. -/
def tip (le : e ≤ d) (r s m I J) :=
  S.E.rk (mic g plan d r s m I J ∘ₗ Γ ((F m).capUp L ∅ le))

namespace Forum
variable (w : Forum S)
include w

lemma parcel (ne : x ≠ y) (f : Float S {x,y} d)
    (rf : Light.Fast r a) (sf : Light.Fast s b)
    (h : Leaf {x} y c t) (q : Pay (F m) (τ x) (τ y) c)
    (cinch : (joint g x y (q.co.cap_seen d)).Cinch I J r s)
    (le : e ≤ d) (sub : e ≤ d - c) :
    S.E.rk (flash g x {c} d r m I) + tip g plan le r s m I J ≤
      S.E.rk (mic g plan d r s m I J) := by
  rw [← S.E.rk_comp_surjective (flash ..) _ ((w.weave _).pay_surj plan h q f)]
  refine S.E.rk_pair_ker ?_ _ ?_ (w.couple_fin g plan ne f rf sf m)
  · intro v hv
    rw [mic, LinearMap.comp_apply, rest_zero] at hv
    rw [LinearMap.comp_apply, flash_zero]
    refine cinch _ ?_
    have l := duet_link (g.clock m) plan.seen plan.flip.seen
      ((F m).capSeen_of_mem (by simp)) (q.co.cap_seen d) (q.edge plan)
    exact (l.mask I J v) ▸ l.hole hv
  · intro z
    have dl := sub_le_self d q.nn
    let T := fun {u v} (i : u ≤ v) => (F m).capUpTo L ∅ i
    have eq : Γ ((F m).capUp L ∅ le) z =
        Γ ((F m).capUp L ∅ dl) (Γ (T sub).map z) := Subtype.ext ((T sub).map_trans (T dl) _).symm
    have k := q.sections plan dl ((w.weave _).van ne plan (f.sub h.inside))
    rw [LinearMap.comp_apply, eq]
    have z' := (k.ex _).mpr ⟨Γ (T sub).map z,rfl⟩
    rw [z', map_zero]

lemma sub_tip (ne : x ≠ y) (f : Float S {x,y} d)
    (rf : Light.Fast r a) (sf : Light.Fast s b) (le : e ≤ d) :
    Cell.SubBi (tip g plan le r s m) :=
  Cell.rk_sub_bi _ (score (g.clock m) plan d).x (score (g.clock m) plan d).y
    (Γ ((F m).capUp L ∅ le)) ((rest g plan d r s).f m)
    (w.couple_fin g plan ne f rf sf m)

lemma zero_tip (ne : x ≠ y) (f : Float S {x,y} d)
    (rf : Light.Fast r a) (sf : Light.Fast s b) (le : e ≤ d)
    (z : tip g plan le r s m I J ≤ 0) (v) :
    (score (g.clock m) plan d).mask I J (Γ ((F m).capUp L ∅ le) v) ∈
      (score (g.clock m) plan d).hole r s := by
  rw [← rest_zero]
  have zero := S.E.zero_of_rk_le _
    ((w.couple g plan ne f rf sf.ne).stone m) (w.couple_fin g plan ne f rf sf m) z
  exact LinearMap.congr_fun zero v

end Forum

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
