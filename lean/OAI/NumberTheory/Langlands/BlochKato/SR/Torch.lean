module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Caloric
public import OAI.NumberTheory.Langlands.BlochKato.SR.GroveFrost
public import OAI.NumberTheory.Langlands.BlochKato.SR.Wind
import OAI.NumberTheory.Langlands.BlochKato.SR.Box

/-!
# Single activating lines

SR §§29–31. A torch singles out the prospective hot directions for one marker.
When the scalar passive insertion has diminishing hot deficit exponentially,
we can rewind to get a genuine line ('activation') asymptotic to that insertion.
We prove the commutations we need, including one with dropping passive markers,
and a projection lemma for two activations. We will assemble more complicated
activations from these.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c u v r : Rack E}

structure Torch (G : Grove E) (b : Rack E) where
  side : Bool
  tip {a c : Rack E} : Join a b c → Tits (G.X c)

namespace Torch

def act (T : Torch G b) (j : Join a b c) (x : G.X a) : ℝ → G.X c :=
  rewind (T.tip j) (G.split j x)

def opp (T : Torch G b) := !T.side

structure Lit (T : Torch G b) : Prop where
  base : G.Ready
  unit : G.mass b = 1
  speed {a c : Rack E} (j : Join a b c) : dist (T.tip j) 0 ^ 2 = 1
  other {a c : Rack E} (j : Join a b c) {s} : 0 ≤ s →
    Raises (SR.side (G.d c) T.opp) (SR.side (G.d c) T.opp) ((T.tip j).ray · s)
  carry {a c u v r : Rack E} {j : Join a b u} {k : Join u c r}
    {l : Join a c v} {m : Join v b r} :
    j.Square k l m → ∀ P Q x y,
      (T.tip m).busemann (G.ins k x P) (G.ins k y Q) = (T.tip j).busemann x y
  spark {a c : Rack E} (j : Join a b c) : ∀ x ∈ (G.d a).dom,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s → ∀ t, s ≤ t → t ≤ s+1 →
      (t-s) + (T.tip j).busemann (G.split j x t) (G.split j x s) ≤ C * Real.exp (-(3/2)*s)

variable {T : Torch G b} {U : Torch G c}
namespace Lit

lemma start (H : T.Lit) (j : Join a b c) {x} (hx : x ∈ (G.d a).dom) :
    Windy (T.tip j) (G.split j x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      dist (T.act j x t) (G.split j x t) ≤ C * Real.exp (-(3/4)*t) := by
  obtain ⟨C,hC,e⟩ := H.spark j x hx
  have w := wind_of_deficit (h := T.tip j) (s := G.split j x) (b := 0)
    (fun s t => by rw [H.base.split_dist, H.unit, H.speed]; simp) hC
    (show (3:ℝ)/4 ≤ 3/2 by norm_num)
    (by simpa only [H.speed, mul_one, sub_zero] using e)
  refine ⟨w.1, 4*(C+1), by positivity, fun t ht => (w.2 t ht).trans ?_⟩
  rw [mul_assoc, sub_zero, show (3:ℝ)/2/2 = 3/4 by norm_num]

lemma windy (H : T.Lit) (j : Join a b c) (x) :
    Windy (T.tip j) (G.split j x) := by
  apply windy_of_approx
  intro ε he
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.1 (H.base.dense a x) ε he
  exact ⟨_, (H.start j hy).1, fun t => (H.base.ins_dist ..).trans_le d.le⟩

lemma faces (H : T.Lit) (j : Join a b c) (x) :
    Faces (T.act j x) (T.tip j) :=
  (H.windy j x).faces

lemma chills (H : T.Lit) (j : Join a b c) (x) :
    Chills (T.act j x) (G.split j x) :=
  (H.windy j x).chills

lemma metric (H : T.Lit) (j : Join a b c) (x y s t) :
    dist (T.act j x s) (T.act j y t)^2 = dist x y ^ 2 + (s-t)^2 := by
  rw [← zero_add s, ← zero_add t]
  apply ((H.faces j x).shift s).separation ((H.faces j y).shift t)
    ((H.chills j x).shift s) ((H.chills j y).shift t)
  intro r
  rw [H.base.split_dist,H.unit]; ring

lemma distance (H : T.Lit) (j : Join a b c) (x y t) :
    dist (T.act j x t) (T.act j y t) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [H.metric]; simp

lemma iso (H : T.Lit) (j : Join a b c) (t) : Isometry (T.act j · t) :=
  Isometry.of_dist_eq fun _ _ => H.distance ..

lemma env (H : T.Lit) (j : Join a b c) (x s) {t} (ht : 0 < t) :
    (SR.side (G.d c) T.opp).M t (T.act j x s) =
      (SR.side (G.d a) T.opp).M t x :=
  H.base.env_eq j _ x (H.faces j x) (H.chills j x)
    (fun _ hr => H.other j hr) ht s

lemma prox (H : T.Lit) (j : Join a b c) (x s) {t} (ht : 0 < t) :
    (SR.side (G.d c) T.opp).prox t (T.act j x s) =
      T.act j ((SR.side (G.d a) T.opp).prox t x) s :=
  prox_commute (H.iso j s) (fun _ hr y => H.env j y s hr) x ht

variable {j : Join a b u} {k : Join u c r} {l : Join a c v} {m : Join v b r}

private lemma natural (H : T.Lit) (j : Join a b u) (m : Join v b r)
    (p : G.X a → G.X v) (f : G.X u → G.X r)
    (iso : Isometry f)
    (carry : ∀ x y, (T.tip m).busemann (f x) (f y) = (T.tip j).busemann x y)
    (comm : ∀ x t, f (G.split j x t) = G.split m (p x) t) (x t) :
    f (T.act j x t) = T.act m (p x) t := by
  have h : Faces (fun t => f (T.act j x t)) (T.tip m) := by
    intro s z hs
    apply ray_eq (sub_nonneg.mpr hs)
    · rw [iso.dist_eq, (H.faces j x).ruler, H.speed, H.speed]
    · rw [carry, (H.faces j x).b, H.speed, H.speed]
      linarith
  refine congrFun (h.unique (H.faces m _) (Chills.trans ?_ (H.chills m _).symm)) t
  simpa only [Chills,←comm,iso.dist_eq] using H.chills j x

lemma ins (H : T.Lit) (q : j.Square k l m) (x t P) :
    G.ins k (T.act j x t) P = T.act m (G.ins l x P) t :=
  H.natural _ _ _ _ (H.base.ins_iso k P) (H.carry q P P)
    (fun _ _ => H.base.square q ..) x t

lemma drop (H : T.Lit) (q : j.Square k l m) (x t) :
    G.drop k (T.act m x t) = T.act j (G.drop l x) t := by
  let z := G.o a
  have h : Faces (fun t => G.drop k (T.act m x t)) (T.tip j) := by
    refine (H.faces j z).cross (R := dist x (G.ins l z 1)^2) ?_ ?_
    · intro s t
      refine (pow_le_pow_left₀ dist_nonneg (H.base.drop_le ..) _).trans ?_
      rw [(H.faces m x).ruler,H.speed,H.speed]
    · intro s t
      rw [←H.base.drop_ins k (T.act j z t) 1]
      refine (pow_le_pow_left₀ dist_nonneg (H.base.drop_le ..) _).trans ?_
      rw [H.ins q, H.metric, H.speed]
      exact le_of_eq (by ring)
  refine congrFun (h.unique (H.faces j _) (Chills.trans ?_ (H.chills j _).symm)) t
  apply squeeze_zero (fun _ => dist_nonneg) _ (H.chills m x)
  intro s
  rw [Grove.split, ←H.base.drop_square q.symm]
  exact H.base.drop_le ..

lemma home (H : T.Lit) (j : Join a b u) (x) :
    Tendsto (fun t => G.drop j (T.act j x t)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ (H.chills j x)
  intro t
  simpa only [Grove.split,H.base.drop_ins] using H.base.drop_le j (T.act j x t) (G.split j x t)

end Lit

/-- Commuting activations on opposite sides. -/
structure Pair (T : Torch G b) (U : Torch G c) : Prop where
  left : T.Lit
  right : U.Lit
  sides : T.side = U.opp
  comm {a u v r : Rack E} {j : Join a b u} {k : Join u c r} {l : Join a c v} {m : Join v b r} :
    j.Square k l m → ∀ x s t, U.act k (T.act j x s) t = T.act m (U.act l x t) s

private lemma level {f : ℝ → ℝ} {c}
    (mono : Monotone f)
    (mid : ∀ s t, 2 * f ((s+t)/2) ≤ f s + f t)
    (tends : Tendsto f atTop (𝓝 c)) (s) :
    f s = c := by
  have m : Monotone fun s => -f s :=
    uphill (fun s t => by linarith [mid s t])
      ((tends.eventually_le_const (show c < c+1 by linarith)).mono fun _ h => neg_le_neg h)
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_ge_atTop s).mono fun _ h =>
      le_antisymm (mono h) (neg_le_neg_iff.mp (m h)))) tends

lemma pair_of_polar (H : T.Lit) (I : U.Lit) (side : T.side = U.opp)
    (polar : ∀ {a u v r : Rack E} {j : Join a b u} {k : Join u c r}
      {l : Join a c v} {m : Join v b r}, j.Square k l m →
      ∀ (x : G.X r) (t : ℝ), 0 ≤ t → (T.tip m).busemann x ((U.tip k).ray x t) ≤ 0) :
    T.Pair U := by
  refine ⟨H,I,side,?_⟩
  intro a u v r j k l m q x s t
  have b (z y : G.X u) :
      (T.tip m).busemann (G.ins k z 1) (U.act k y t) = (T.tip j).busemann z y := by
    apply level (f := fun w => (T.tip m).busemann (G.ins k z 1) (U.act k y w))
    · intro p q' h
      dsimp only
      rw [←(I.faces k y) h, ← Tits.busemann_add _ _ (U.act k y q')]
      exact add_le_of_nonpos_right (polar q _ _ (sub_nonneg.mpr h))
    · intro p q'
      rw [(I.faces k y).ruler.mid]
      exact b_mid ..
    · rw [tendsto_iff_dist_tendsto_zero]
      have d := Tendsto.const_mul (dist (T.tip m) 0) (I.chills k y).symm
      rw [mul_zero] at d
      apply squeeze_zero (fun _ => dist_nonneg) _ d
      intro p
      rw [Real.dist_eq, ←Tits.busemann_add _ _ (G.split k y p), Grove.split, H.carry q, add_sub_cancel_left]
      exact b_lip ..
  refine H.natural j m (U.act l · t) _ (I.iso k t) ?_ ?_ x s
  · intro y z
    linarith [b y z,b y y,Tits.busemann_self (T.tip j) y,
      Tits.busemann_add (T.tip m) (G.ins k y 1) (U.act k y t) (U.act k z t)]
  · exact fun _ _ => (I.ins q.symm ..).symm

lemma Pair.symm (p : T.Pair U) : U.Pair T :=
  ⟨p.right,p.left,by simp [opp,p.sides],fun q x t s => (p.comm q.symm x s t).symm⟩

/-- Projection used to split a common mixed target (§31). -/
lemma Pair.project (p : T.Pair U)
    {j : Join a b u} {k : Join u c r} {l : Join a c v} {m : Join v b r}
    (q : j.Square k l m) (s) (y) :
    ∃ x, ∀ t z, dist (U.act k (T.act j x s) t) (T.act m z s) ≤
      dist (U.act k y t) (T.act m z s) := by
  let : Nonempty (G.X a) := ⟨G.o a⟩
  exact proj_box _ _ (fun t x => U.act l x t) _
    (p.left.iso j s) (p.left.iso m s) (p.right.iso k)
    (fun t x => p.comm q x s t) (fun y => (p.right.faces k y).ruler)
    (G.drop k) (p.left.base.drop_le k) (fun _ => ⟨_,(p.left.drop q ..).symm⟩)
    (p.right.home k) y

end Torch
end OAI.NumberTheory.Langlands.BlochKato.SR
