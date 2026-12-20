module

public import OAI.NumberTheory.EllipticRank.Housing.Pack
public import OAI.NumberTheory.EllipticRank.Housing.Canon
public import OAI.NumberTheory.EllipticRank.Housing.PanelFrame

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank Wind Apex ACT

/-- The seven special axes for ACT (vertical plus tags). -/
def mutableAxes (d : ℕ) : Finset (Option (Axis d)) :=
  (Finset.univ : Finset (Option Tag)).image (Option.map Sum.inr)

def actSpec (e : Env) : Spec (Axis e.d) where
  q := e.s^2
  h := e.eps * e.s^10
  δ := e.delta
  P := 1 / e.s^100
  axes := mutableAxes e.d

@[simp] theorem none_mem (e : Env) : none ∈ (actSpec e).axes := by
  simp [actSpec, mutableAxes]

@[simp] theorem tag_mem (e : Env) (i : Tag) : some (.inr i) ∈ (actSpec e).axes := by
  simp [actSpec, mutableAxes]

@[simp] theorem ball_not_mem (e : Env) (i : Fin e.d) : some (.inl i) ∉ (actSpec e).axes := by
  simp [actSpec, mutableAxes]

@[simp] theorem axes_card (e : Env) : (actSpec e).axes.card = 7 := by
  unfold actSpec mutableAxes
  dsimp
  rw [Finset.card_image_of_injective]
  · simp [Tag]
  · exact Option.map_injective Sum.inr_injective

variable {e : Env} {S : Stock e.d}

theorem valid_spec (v : e.Valid) : (actSpec e).Valid := by
  constructor
  all_goals first | exact none_mem _ | rw [axes_card]; decide | dsimp [actSpec]; housing v

namespace Panel

variable (A : Panel e S)

def C (j : A.J) (H : ℝ) : Momentum e.d
  | none => 1
  | some (.inl i) => A.c j i
  | some (.inr i) => A.tagH H i

def D (u : A.T) : Momentum e.d
  | none => e.delta
  | some (.inl i) => A.b u i
  | some (.inr i) => A.shift i

def width : Momentum e.d
  | none => (actSpec e).h
  | some (.inl i) => (1 - e.s^4) * A.w i
  | some (.inr _) => (1 - e.s^4) * e.eps

def chi : Face (Axis e.d) :=
  A.shift A.active • coord (some (.inr A.active))

theorem thin_chi (v : e.Valid) {p : Momentum e.d} {u : A.T}
    (hp : Frame.Thin e p (A.ry u) A.shift) (hs : |A.shift A.active| = 1) :
    |A.chi p - 1| ≤ (actSpec e).h / 8 := by
  rw [show A.chi p = p (some (.inr A.active)) * A.shift A.active by simp [chi,mul_comm]]
  apply (hp.pin _ hs).trans
  dsimp [actSpec]; housing v

end Panel
namespace Pack

variable (M : Pack e S) {U : Type} [Finite U] (h : U → ℝ)

abbrev prob := activation e S M.out.table h
abbrev grp := Canon.group (M.prob h)

def gx (k : M.K) (i : (M.A k).I) (j : (M.A k).J) (d : U) : (M.grp h).X :=
  ⋃ x ∈ (M.A k).X i j, Canon.x (M.prob h) (x,d)

def gy (k : M.K) (r : (M.A k).R) (i : (M.A k).I) (u : (M.A k).T) : (M.grp h).Y :=
  ⋃ y ∈ (M.A k).Y r i u, Canon.y (M.prob h) y

def gz (k : M.K) (r : (M.A k).R) (j : (M.A k).J) (d : U) : (M.grp h).Z :=
  ⋃ z ∈ (M.A k).Z r j, Canon.z (M.prob h) (z,d)

/-- ACT block for one panel and tile, with lanes indexed by pairs
(panel copy, repetition). Tag-0 recentering depends on repetition. -/
def block (k : M.K) (u : (M.A k).T) : Block (M.grp h) where
  I := (M.A k).I
  R := (M.A k).R
  J := (M.A k).Pairs u × U
  x i j := M.gx h k i j.1.val j.2
  y r i := M.gy h k r i u
  z r j := M.gz h k r j.1.val j.2
  t := (M.A k).t
  C j := (M.A k).C j.1.val (h j.2)
  D := (M.A k).D u
  w := (M.A k).width
  Rx := Frame.radius e (M.A k).z
  Ry := Frame.radius e ((M.A k).t * (M.A k).z)
  χ := (M.A k).chi
  fx _ j p := (M.A k).fx j.1.val (ballast p)
  fy _ _ q := (M.A k).fy u (ballast q)
  fz _ j p := (M.A k).fz j.1.val (ballast p)

/-- The certificate from activation panels (`cert_valid` in Housing/Cert). -/
def cert : Cert (M.prob h) where
  G := M.grp h
  s := actSpec e
  Key := (k : M.K) × (M.A k).T
  B i := M.block h i.1 i.2

end Pack
end OAI.NumberTheory.EllipticRank.Housing
