module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena.Fuse
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.Solar

/-!
# Tracking the local experiments at long durations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj _root_.Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A B M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}

variable {p : Nat.Primes} {H : Geo finiteKit}
  (N : ℝ → Fr p.val ι)

abbrev wheel (M : PhysicalModel p H) (e : Env p ι) (t : ℝ) : Dial ι H :=
  ⟨e.lab,e.dest,t,e.point M N t⟩

lemma wheel_good [PlayedAPI] {M : PhysicalModel p H} {w : ℝ}
    (h : Player M w) {t} (ht : 0 ≤ t) (e : Env p ι)
    (b : Fr.Bounds e.g e.b N t) :
    (wheel N M e t).Good w :=
  ⟨h.good,(h.play _).valid _,(h.play _).caps _ ht b⟩

structure Track (Λ : Period ι) (j : Post E) where
  path : ℝ → Fr j.1.val ι

namespace Track
variable {j : Post E} (P : Track Λ j)

abbrev Prec (_ : Track Λ j) := GL ι ℚ_[j.1.val]

abbrev env (b : P.Prec) : Env j.1 ι := ⟨Λ,Λ.fin _,b⟩

abbrev through (b : P.Prec) := Fr.Bounds (P.env b).g b P.path

abbrev dial (D : Arena E) (b : P.Prec) := wheel P.path (D.meter j) (P.env b)

end Track

namespace Arena
variable (D : Arena E) {j : Post E} (P : Track Λ j)

abbrev track (s : Scene ι E κ) (j : Post E) : Track s.Λ j := ⟨s.path D.P j.2⟩

def Rails (R : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∃ b, P.through b t ∧ (P.dial D b t).Dawn R

def NearLive (m : Msg ι Unit M) (x : State D.gen M) (a : Bow ι)
    (t : ℝ) (b : P.Prec) (η : ℝ) : Prop :=
  dist (D.send j t x) (a.live (P.dial D b t) m) ≤ η * t

def Tuned (m : Msg ι Unit M) (x : State D.gen M) (a : Bow ι) (η : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∀ b, P.through b t → D.NearLive P m x a t b η

def Tracks (m : Msg ι Unit M) (x : State D.gen M) : Prop :=
  ∀ η > 0, ∀ T : ℝ, ∃ a t b, T ≤ t ∧ P.through b t ∧ D.NearLive P m x a t b η

end Arena

lemma basket {X : Type*} [MetricSpace X] [CompleteSpace X] (S : Set X) (hs : IsClosed S)
    (P : ℝ → X → Prop) (C : ℝ)
    (ex : ∀ ε > 0, ∃ x ∈ S, P ε x)
    (close : ∀ ε > 0, ∀ δ > 0, ∀ x y, P ε x → P δ y → dist x y ≤ ε*C + δ*C) :
    ∃ x ∈ S, ∀ ε > 0, ∀ y, P ε y → dist x y ≤ ε*C := by
  obtain ⟨t,_,ht,l⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose x hx p using fun n => ex _ (ht n)
  have h : Tendsto (fun n => t n * C) atTop (nhds 0) := by simpa using l.mul_const C
  have c : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨N,fun i hi j hj => (close _ (ht i) _ (ht j) _ _ (p i) (p j)).trans_lt ?_⟩
    linarith [hN i hi,hN j hj]
  obtain ⟨z,k⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨_,hs.mem_of_tendsto k (Eventually.of_forall hx),?_⟩
  intro ε he y hy
  simpa using le_of_tendsto_of_tendsto (k.dist tendsto_const_nhds)
    (h.add_const _) (Eventually.of_forall fun i => close _ (ht i) _ he _ _ (p i) hy)

namespace Arena
variable {D : Arena E} [D.Good] {j : Post E} {P : Track Λ j}

lemma send_lip {t} (ht : 0 ≤ t) (x y : State D.gen M) :
    dist (D.send j t x) (D.send j t y) ≤ dist x y * t :=
  (Solar.dist_le ..).trans_eq ((dist_dilate _ _ ht).trans (mul_comm ..))

lemma send_small (x y : State D.gen M) (d : ℝ)
    (h : ∀ᶠ t in atTop, dist (D.send j t x) (D.send j t y) ≤ d * t) :
    dist x y ≤ d := by
  apply Good.recognize j
  intro t ht
  obtain ⟨u,htu,h⟩ := ((eventually_gt_atTop t).and h).exists
  have hu := ht.trans htu
  have a : 0 ≤ t/u := by positivity
  have b : t/u ≤ 1 := (div_le_one hu).mpr htu.le
  have e (x : State D.gen M) : interp 0 ((D.W.sun j) (dilate u x)) (t/u) = (D.W.sun j) (dilate t x) := by
    rw [← (D.W.sun j).map_interp_zero,interp_zero_left _ a b,dilate_dilate _ a hu.le,
      div_mul_cancel₀ _ hu.ne']
  rw [← e,← e]
  apply (dist_interp_interp_le _ _ _ _ a b).trans
  rw [dist_self,mul_zero,zero_add]
  exact (mul_le_mul_of_nonneg_left h a).trans_eq (by field_simp)

lemma dial_good [PlayedAPI] {t} (ht : 0 ≤ t) {b} (h : P.through b t) :
    (P.dial D b t).Good D.w :=
  wheel_good _ (Good.player j) ht _ h

variable {v : ℝ → Twine ι}

lemma center [PlayedAPI] {R} (hp : D.Rails P R) (cz : Bow.Cozy m R v)
    {hor : D.Zone} (hh : D.Stable hor)
    (ex : ∀ η > 0, ∃ y, hor _ y ∧ ∃ u, D.Tuned P m y ⟨u,v η⟩ η) :
    ∃ x, hor _ x ∧ ∀ η > 0, ∀ {y u}, D.Tuned P m y ⟨u,v η⟩ η →
      dist x y ≤ η * (1+√D.w) := by
  have h := basket _ (hh.closed M) (fun η y => ∃ u, D.Tuned P m y ⟨u,v η⟩ η)
    (1+√D.w) ex (by
      rintro η he δ hd x y ⟨u,hx⟩ ⟨w,hy⟩
      apply send_small (j := j)
      filter_upwards [hp,hx,hy,eventually_ge_atTop 0] with t r x' y' ht
      obtain ⟨b,hb,f⟩ := r
      exact (dist_triangle4 ..).trans ((add_le_add (add_le_add (x' b hb)
        (cz (dial_good ht hb) f _ _ he hd u w)) ((dist_comm ..).le.trans (y' b hb))).trans_eq
          (by rw [show (P.dial D b t).scale D.w = t * √D.w from rfl]; ring)))
  obtain ⟨x,a,k⟩ := h
  exact ⟨x,a,fun η he _ u t => k _ he _ ⟨u,t⟩⟩

variable {x y : State D.gen M} {a : Bow ι} {η t : ℝ} {b : P.Prec}

lemma NearLive.pays (h : D.NearLive P m y a t b η)
    (ht : 0 ≤ t) {η'} (le : dist x y + η ≤ η') : D.NearLive P m x a t b η' :=
  (dist_triangle ..).trans ((add_le_add (send_lip ht _ _) h).trans
    (by rw [← add_mul]; gcongr))

lemma Tuned.pays (h : D.Tuned P m y a η) {η'} (le : dist x y + η ≤ η') :
    D.Tuned P m x a η' := by
  filter_upwards [h,eventually_ge_atTop 0] with t w ht b hb
  exact (w b hb).pays ht le

lemma Tracks.bound [PlayedAPI] [BraidAPI] [RealAPI] (h : D.Tracks P m x) (hm : m.Valid) :
    dist x 0 ≤ 1 + (realC + tug ι (Bow.bulk m)) * √D.w := by
  obtain ⟨a,t,b,ht,hb,l⟩ := h 1 zero_lt_one 1
  have t0 := zero_lt_one.trans_le ht
  have k := a.bounded (dial_good (D := D) t0.le hb) hm
  rw [show (P.dial D b t).scale D.w = t * √D.w from rfl] at k
  have e : dist (D.send j t x) 0 = t * dist x 0 :=
    ((D.W.sun j).atLab M).norm _ |>.trans (dist_dilate_zero x t0.le)
  apply le_of_mul_le_mul_left _ t0
  rw [← e]
  exact (dist_triangle ..).trans ((add_le_add l k).trans_eq (by ring))

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Uniform arithmetic simulation under a mask
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj _root_.Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A B M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}

namespace Arena

variable (D : Arena E)

structure Level (hor : D.Zone) : Prop extends D.Stable hor where
  wide {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : Scene ι E κ} {A : Lab finiteKit} {z : Watch s.Λ A} (hz : s.Wide z) :
    hor _ (D.sit s z)

/-- Required accuracy when mask is available, including after
perturbation to sheet endpoints. -/
def Screened (s : Scene ι E κ) (m : Msg ι Unit M) (x : State D.gen M)
    (a : Bow ι) (R δ d η : ℝ) (j : Post E) (t : ℝ) : Prop :=
  ∀ Z : Sheet ι κ, s.S.Near Z δ → (s.change Z).Good j.2 → D.Mask (s.change Z) j t (4*R) d →
    ∀ b, (D.track (s.change Z) j).through b t →
      D.NearLive (D.track (s.change Z) j) m x a t b η

def Shows (hor : D.Zone) (R C : ℝ) (κ : Type) [Fintype κ] (m : Msg ι Unit M) : Prop :=
  ∀ η > 0, ∀ v : Twine ι, ∃ (u : Twine ι) (K : ℝ) (δ d : ℝ),
    0 ≤ K ∧ 0 < δ ∧ 0 < d ∧
    ∀ s : Scene ι E κ, D.Kit s R C → ∀ t, s.Before t →
      ∃ x, hor _ x ∧ D.W.height x ≤ (K * Real.exp t : ℝ) ∧
        Almost (K * Real.exp t) (D.Screened s m x ⟨u,v⟩ R δ d η)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
