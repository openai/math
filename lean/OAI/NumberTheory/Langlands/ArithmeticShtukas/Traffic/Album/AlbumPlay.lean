module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Album
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Manifest.Turnpike.TurnpikePath
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.MotorAct
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Outing.PostcardMove
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park

/-!
# Walks by postcards

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {N : Type} {Z : UFrame N} {r : X.Reindex Z}
    {x y z : Lander g K s N} {v : N → Vista g K} {e : s.Packet → TimeGroup K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i : G.Pad U} {j j' : R.Pad V}

variable {u : Traffic R G s} {b : U.Branch V}

open Traffic

open scoped MotionKit
variable {Ξ : Galaxy g K} {o : Payroll D R Ξ} {m : H → Ξ.Table}

namespace Traffic.Album

variable [MotionKit] {μ : I → Multiplier} {c : H → Multiplier}
    {Y : Donor K → (G.hub D p.face i).C.Obj → ℂ}
    {a : (G.hub D p.face i).C.Obj}

variable (al : u.Album o q S p i μ Y)
include al

section
variable (w : M.Turnpike r b i.tempo t)
include w

omit [MotionKit] in
lemma runway : Runway G b p i t := ⟨al.short, al.apt, w.time⟩

lemma photo (hx : Lander.Path S Z x y v) (c) (a : (G.hub D p.face i).C.Obj) :
    ∃ m,
      (M.solo (v ∘ r) (y.map r)).Postcard o u S b t p i c m (x.map r) a ∧
      ∀ᶠ k in X.f, Ξ.Horizontal (m k) := by
  obtain ⟨j, hj⟩ := w.arrival hx al.day al.short
  obtain ⟨m, post, hor⟩ := al.postcard w.ci hj i c a
  exact ⟨m, al.retreat (al.runway w) Camp.right
    (Camp.right_secure M (hx.toParks.map r)) post, hor⟩


lemma compare (post : (M.solo (v ∘ r) (y.map r)).Postcard o u S b t p i c m (x.map r) a)
    (eq : c ∘ M.row = μ ∘ b.base) (v0 : ∀ n, (v n).r = x.lag n)
    (hz : Lander.Path S Z z y v) (he : g.Stabilizes s e) (cmp : x.Compares z Z e) (hd) :
    Tendsto (fun k => m k z.d hd (Ξ.refund z.d hd (z.turns (r k))))
      X.f (𝓝 (g.amp (g.lag s e) * Y z.d ((u.turn D p i e).h.obj a))) := by
  obtain ⟨j, hj⟩ := w.arrival hz al.day al.short
  have hw : g.Weave s U (fun _ => e) :=
    ⟨.of_forall (fun _ => he), e, tendsto_const_nhds⟩
  have start := al.runway w
  have mid := al.transfer w.ci start post Camp.right hj hw (w.near cmp)
  have dist : Tendsto (z.distance v) Z.f (𝓝 (g.lag s e)) :=
    cmp.lag.congr fun n => by unfold Lander.distance; rw [v0]; rfl
  have f := w.launch hz al.short dist
  have endpt := al.retreat start Camp.left f.secure mid
  have lim := al.reads w.ci start eq f endpt hd
  exact lim

end

lemma crosswalk :
    Crosswalk Ξ S s Y (fun a e => (u.turn D p i e).h.obj a) where
  one f hf a := by
    rw [al.transit.turn_one al.short al.apt]
    exact congrFun (al.charge f hf).pull_id a
  play {N Z x y v} hx v0 a := by
    have ti := (location al.short al.apt s).valid
    obtain ⟨_, _, X, _, M, r, _, _, w⟩ := Manifest.turnpike ti Z
    obtain ⟨c, eq⟩ := w.meets.descend μ
    obtain ⟨m, post, hor⟩ := al.photo w hx c a
    exact ⟨_, X, r, m, hor, fun _ hz _ he cmp hd => al.compare w post eq v0 hz he cmp hd⟩

end Traffic.Album
end OAI.NumberTheory.Langlands.ArithmeticShtukas
