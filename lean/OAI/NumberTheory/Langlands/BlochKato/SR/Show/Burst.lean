module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Cable

/-!
# Hot wires

Hot pointwise response at targets in both auditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open EN Lab Cal _root_.MeasureTheory Filter
open scoped Topology GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Flies


lemma triad_hot (r : Render a) (d c j : r.Row) (t) i z
    (p : r.full i → T.Block i)
    (h : ∀ x y, d i z x = d i z y → c i z x = c i z y → j i z x = j i z y → p x = p y)
    (x y) (ne : p x ≠ p y) :
    t ≤ r.triad d c j t i z x y := by
  unfold Render.triad Tone.single
  split
  · rename_i e
    simp only [Prod.mk.injEq] at e
    exact False.elim (ne (h x y e.1 e.2.1 e.2.2))
  exact le_rfl

namespace Recital
variable (s : Solo T) (N : ℕ+) (j : s.h.I)

abbrev inv (T : Screen B S) {p : Nat.Primes} (k : ℤ) i (z : PhasePair (T.Gr i) p) :=
  T.V i (T.lamp i k z)⁻¹

lemma stripe (v : s.A.toVenue.Good)
    (k : ℤ) i (z : s.A.Face i)
    (e : T.record i (s.A.pose (s.h.core j) i z) = T.lamp i k z)
    (x) :
    (s.r N).channel i (s.ν N j) x - inv T k i z *ᵥ (s.r N).channel i (s.C N) x =
      s.rRow N j i z x - s.dRow N i z x - inv T k i z *ᵥ s.cRow N i z x := by
  rw [Solo.rRow,Solo.read,e,v.splits_tilde,Solo.cRow,Render.cRow,Matrix.mulVec_add]
  let V := inv T k i z
  let c := s.A.stripe (!s.o) i (T.mark i z.2) x.1.1
  let d := s.A.stripe s.o i (T.mark i z.1) x.1.1
  let Y := (s.r N).channel i (s.ν N j) x
  let Z := (s.r N).channel i (s.C N) x
  change Y - V *ᵥ Z = (V *ᵥ c + d) + x.1.2 + Y - (d + x.1.2) - (V *ᵥ Z + V *ᵥ c)
  abel

lemma vacant d i z x v :
    s.target N j i z x (offset (s.r N) i ((s.r N).stake true d) x v) = 0 := by
  unfold Solo.target Render.triad Tone.single
  rw [ite_eq_left]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only
    rw [Solo.cRow,Render.cRow,Render.cRow,offset_channel _ _ _ _ (by simp [Solo.C,Render.aux,Render.stake])]
    rfl
  · dsimp only
    rw [Solo.rRow,Solo.rRow,offset_take _ _ _ _ (by simp [Solo.ν,Render.priv,Render.stake])]

abbrev Lookout := (wing (s.r N) s.ray (s.h.core j)).Spot

lemma hot_at (v : s.A.toVenue.Good) (k) i z
    (e : T.record i (s.A.pose (s.h.core j) i z) = T.lamp i k z) :
    let p := pay (s.r N) i (s.ν N j) (s.C N) (s.C N) (inv T k i z) 0
    ∀ x y, p x ≠ p y → 2*s.α ≤ s.target N j i z x y := by
  intro p
  refine triad_hot _ _ _ _ _ _ _ _ (fun x y d c r => ?_)
  unfold p pay
  rw [Matrix.zero_mulVec, Matrix.zero_mulVec,add_zero,add_zero,
    stripe s N j v _ _ _ e,stripe s N j v _ _ _ e,r,d,c]

lemma kit_pair :
    stand (s.r N) (s.C N) =
      (portKit n s.o true (.central _) 1).stack ∧
    stand (s.r N) (s.ν N j) =
      (portKit n s.o false (.central _) 1).stack := by
  change (centerKit n _ (!s.o) 1).stack = _ ∧ (centerKit n _ s.o 1).stack = _
  cases s.o <;> exact ⟨rfl,rfl⟩


lemma blast [Hearing] [Compression] (v : s.A.toVenue.Good) (ha : 0 < s.α)
    (room : s.A.toVenue.HasRoom s.h) {ε}
    (tiny : ∀ z : T.music.Time, z.1.toAdd ≤ s.h.belt.hi →
      weight s.privateLog s.auxLog (T.audio z⁻¹) * (2*s.α) ≤ ε)
    (w : Lookout s N j) u :
    ∃ g, (hall s j).Sings (s.r N) (s.target N j) w u g ∧
      2*s.α - ε ≤ g (s.ν N j) ∧ ∀ k, g ((s.r N).stake true k) = 0 := by
  have hs : 0 < s.ray := div_pos ha s.h.pos
  have fit := room.fits_core j
  have fly : Flies (s.r N) s.ray (s.h.core j) (s.target N j) (2*s.α) :=
    (Launch.trio s N j).flies v hs fit (by positivity) (Launch.tour s v ha.le room N j)
  refine ⟨_,fly.sings w u,?_,fun d => fly.spare w u _
    (Eventually.of_forall fun i => vacant s N j d _ _)⟩
  obtain ⟨z,hz,k,tim,e⟩ :=
    timbre v hs fit (o := s.o) w s.h.belt (s.h.belt_sub j)
  let M := T.audio z⁻¹
  have link : Flies.patch w (s.C N) (s.ν N j)
      (fun i => inv T k i.1 i.2) M := by
    rw [Flies.patch,(kit_pair s N j).1,(kit_pair s N j).2]
    exact tim.inv _ 1 1
  have blank : Flies.patch w (s.C N) (s.ν N j) 0 0 := (light w).circuit.zero _ _
  have step := fly.linked w u _ _ _ link blank (e.mono fun i hi => hot_at s N j v _ _ _ hi)
  rw [weight_zero,zero_mul,add_zero] at step
  rw [sub_le_comm]
  exact step.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (fly.nonneg ..))
    (weight_nonneg ..)).trans (tiny z hz.2))
end Recital

namespace Chorale

abbrev aux (T : Screen B S) : Shade T.top :=
  (Shade.nat (min B.d T.top) (min_le_right ..)).turn true

lemma aux_exp (v : T.Running) :
    (Shade.central T.top).val - (aux T).val = (B.d : ℤ) := by
  simp [aux, Shade.turn, min_eq_left v.colors]

abbrev scalar (T : Screen B S) i (g : T.Label i) := T.twist i true B.d g

lemma scalar_eq (v : T.Running) i g :
    ((B.F.omega _ (g : T.Label i)) ^ ((Shade.central T.top).val - (aux T).val)).val =
      scalar T i g := by
  rw [aux_exp v,zpow_natCast,Units.val_pow_eq_pow_val]
  rfl

lemma scalar_mul (T : Screen B S) i g :
    scalar T i g * T.twist i false B.d g = 1 := by
  change (B.F.omega _ g).val ^ B.d * (B.F.omega _ g⁻¹).val ^ B.d = _
  rw [← mul_pow, map_inv, Units.mul_inv, one_pow]

abbrev costMatrix (_T : Screen B S) (z : ℝ) : Cap n :=
  (Real.exp (-(B.d:ℝ) * z) : ℂ) • 1

abbrev times (T : Screen B S) i (g : T.Label i) : MatrixAt T i :=
  scalar T i g • 1

variable (s : Duet T) (N) (j : s.h.I) (d c : (s.r N).Stake)

lemma kit_probe :
    stand (s.r N) (s.ν N j) =
      (portKit n s.o true (aux T) 1).stack := by
  have eq : s.shade = (aux T).turn s.o := by
    apply Subtype.ext
    unfold aux Duet.shade
    cases s.o <;> simp [Shade.turn]
  change (kit n (!s.o) s.shade 1).stack = _
  rw [eq]
  cases s.o <;> rfl


lemma kit_pair :
    stand (s.r N) (s.D N d) =
      (portKit n s.o false (.central _) 1).stack ∧
    stand (s.r N) (s.C N c) =
      (portKit n s.o true (.central _) 1).stack := by
  have eq : (Shade.central T.top).turn s.o = .central _ := by cases s.o <;> rfl
  unfold portKit
  rw [eq]
  exact ⟨rfl,rfl⟩

lemma stripe (v : s.A.toVenue.Good)
    (k : ℤ) i (z : s.A.Face i)
    (e : T.record i (s.A.pose (s.h.core j) i z) = T.lamp i k z)
    (x) :
    let g := T.lamp i k z
    pay (s.r N) i (s.C N c) (s.D N d) (s.ν N j) (-(T.V i g)) (times T i g) x =
      s.cRow N c i z x + T.V i g *ᵥ s.dRow N d i z x -
        scalar T i g • s.rRow N j i z x := by
  dsimp only
  rw [Duet.rRow,Duet.read,e,v.splits_O,smul_add,smul_smul,scalar_mul,one_smul]
  rw [pay,Matrix.neg_mulVec,times,Matrix.smul_mulVec,Matrix.one_mulVec,Duet.cRow,
    Render.cRow,Duet.dRow,Render.dRow, Matrix.mulVec_add]
  let C := s.A.stripe (!s.o) i (T.mark i z.2) x.1.1
  let V := T.V i (T.lamp i k z)
  let D := V *ᵥ s.A.stripe s.o i (T.mark i z.1) x.1.1
  let X := (s.r N).channel i (s.C N c) x
  let Y := V *ᵥ (s.r N).channel i (s.D N d) x
  let Z := scalar T i (T.lamp i k z) • (s.r N).channel i (s.ν N j) x
  change X - (-Y + Z) = X+C+(Y+D)-(Z+(C+D))
  abel

lemma hot_at (v : s.A.toVenue.Good) (k) i z
    (e : T.record i (s.A.pose (s.h.core j) i z) = T.lamp i k z) :
    let g := T.lamp i k z
    let p := pay (s.r N) i (s.C N c) (s.D N d) (s.ν N j) (-(T.V i g)) (times T i g)
    ∀ x y, p x ≠ p y → refrain T.d ≤ s.target N j d c i z x y := by
  intro g p
  refine triad_hot _ _ _ _ _ _ _ _ (fun x y d c r => ?_)
  unfold p g
  simp only [stripe s N j _ _ v _ _ _ e,r,d,c]

lemma pitch_load {I : Type} {U : UFrame I}
    (v : T.Running) {l : Lantern T U} {o g z} (h : l.Timbre o g z) :
    Wire l (portKit n o true (aux T) 1).stack (portKit n o true (.central _) 1).stack
      (fun i => times T (l.i i) (g i)) (costMatrix T z.1.toAdd) := by
  refine l.circuit.congr (h.tate true (aux T) (.central _) 1 1) (Eventually.of_forall ?_) ?_
  · intro i
    rw [scalar_eq v]
  · rw [aux_exp v,Int.cast_natCast]

/-- Choose constant C so the vertical error is small. -/
lemma pick (T : Screen B S) (τ d lo hi) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ Set.Icc lo hi, weight 0 τ (costMatrix T z) * d ≤ C := by
  have c : Continuous (fun z => weight 0 τ (costMatrix T z) * d) := by
    unfold weight costMatrix
    fun_prop
  obtain ⟨C,h⟩ := isCompact_Icc (a := lo) (b := hi) |>.exists_bound_of_continuousOn
    c.continuousOn
  exact ⟨max C 0, le_max_right ..,fun z hz =>
    le_trans (le_of_abs_le (by simpa using h z hz)) (le_max_left ..)⟩

lemma tune [Hearing] [Compression] (v : s.A.toVenue.Good)
    (room : s.A.toVenue.HasRoom s.h)
    (tiny : ∀ z : T.music.Time, s.h.belt.lo ≤ z.1.toAdd →
      weight 0 5 (T.audio z) ≤ 1000⁻¹)
    {C} (cost : ∀ z ∈ Set.Icc s.h.belt.lo s.h.belt.hi,
      weight 0 s.τ (costMatrix T z) * refrain T.d ≤ C) :
    Tune s C := by
  intro N j d c w u
  change (wing (s.r N) (1/2) (s.h.core j)).Spot at w
  have hs : (0:ℝ) < 1/2 := by norm_num
  have fit := room.fits_core j
  have da : 0 < refrain T.d := by have := v.d_pos; unfold refrain; positivity
  have fly := (Probe.trio s N j d c).flies v hs fit da.le (Probe.tour s v room N j d c)
  refine ⟨_,fly.sings w u,fly.cap w u,fun le => ?_⟩
  obtain ⟨z,hz,k,tim,e⟩ :=
    timbre v hs fit (o := s.o) w s.h.belt (s.h.belt_sub j)
  have link : Flies.patch w (s.D N d) (s.C N c)
      (fun i => -T.V i.1 (T.lamp i.1 k i.2)) (-T.audio z) := by
    rw [Flies.patch,(kit_pair s N d c).1,(kit_pair s N d c).2]
    exact (light w).circuit.neg (tim.op _ 1 1)
  have post : Flies.patch w (s.ν N j) (s.C N c)
      (fun i => times T i.1 (T.lamp i.1 k i.2)) (costMatrix T z.1.toAdd) := by
    rw [Flies.patch,kit_probe,(kit_pair s N d c).2]
    exact pitch_load v.toRunning tim
  have step := fly.linked w u _ _ _ link post
    (e.mono fun i hi => hot_at s N j d c v _ _ _ hi)
  refine step.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (fly.cap ..))) ?_)
  · rw [weight_neg]
    refine le_trans (weight_mono ?_ _) (tiny z hz.1)
    change 5*(d.1.val:ℝ)-5*(c.1.val:ℝ) ≤ 5-0
    have z : (d.1.val:ℝ) ≤ c.1.val+1 := by exact_mod_cast le
    linarith only [z]
  · refine (mul_le_mul_of_nonneg_left (sub_le_self _ (fly.nonneg ..)) (weight_nonneg ..)).trans ?_
    rw [weight_shift,mul_right_comm]
    have exp : -2*(5*(c.1.val:ℝ)) = -10*c.1.val := by ring
    rw [←exp]
    exact mul_le_mul_of_nonneg_right (cost _ hz) (Real.exp_pos _).le

lemma play [Hearing] [Compression] {Y : Sky T} (v : Y.Stable) :
    Start Y := by
  obtain ⟨cut,x⟩ := silence T 0 5 (by norm_num : (0:ℝ) < 1000⁻¹)
  refine ⟨cut,fun o h far τ => ?_⟩
  obtain ⟨_,c,b⟩ := pick T τ (refrain T.d) h.belt.lo h.belt.hi
  exact ⟨_,c,fun p room => tune _ (v.arena p).toGood room (fun z hz => x z (far.trans hz)) b⟩
end Chorale

end OAI.NumberTheory.Langlands.BlochKato.SR.Show
