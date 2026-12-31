module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Chord

/-!
# Longitudinal solve at ordinary membranes

We prove the rates estimates at all valid modulations and the contraction
argument solving the longitudinal stationarity equations. The rate
and update calculations use the two-path spot calculus. This prepares
for proving sharp Fog estimates on the resulting solution.

Also some general tools for getting joint results, Lipschitz regularity
and arc results via spots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ZoomCalc.KGrow
open Hart Pack ZoomCalc.Cart

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
variable {P R : Type} [Reps P R] {s : Spot P}

section
variable {M : K} {f : P → K → K × K}

theorem Gem.fst (h : Gem s M f) : Gem s M (fun x t => (f x t).1) :=
  ⟨fun x => (h.per x).post Prod.fst, h.lifts.fst,
    fun t => ⟨fun i => (fog_prod_iff.mp (h.fog t i)).1,
      (fog_prod_iff.mp (h.streak t).diff).1⟩⟩

theorem Gem.snd (h : Gem s M f) : Gem s M (fun x t => (f x t).2) :=
  ⟨fun x => (h.per x).post Prod.snd, h.lifts.snd,
    fun t => ⟨fun i => (fog_prod_iff.mp (h.fog t i)).2,
      (fog_prod_iff.mp (h.streak t).diff).2⟩⟩

theorem Gem.pair {a b : P → K → K} (h : Gem s M a) (g : Gem s M b) :
    Gem s M (fun x t => (a x t,b x t)) where
  per x := (h.per x).pair (g.per x)
  lifts := h.lifts.pair g.lifts
  streak t := ⟨fun i => fog_prod_iff.mpr ⟨h.fog t i, g.fog t i⟩,
    fog_prod_iff.mpr ⟨(h.streak t).diff,(g.streak t).diff⟩⟩

theorem σ_sum (i : Species) : i.σ ^ 2 = 1 := by unfold Species.σ; split <;> norm_num

theorem σ_one (i : Species) {b : Budget} : i.σ ≐ₖ[b] 1 := by kgrow [σ_sum i]

theorem gem_σ (i) : Gem s 1 (fun _ _ => Species.σ i) := Gem.constK (σ_one i).1
end

theorem params_fits : Selection.params.Fits := ⟨Selection.plain,Selection.small⟩

section
variable {p : Reel} {x : Modulation}
theorem reel_sound (h : p.Reach) (g : x.Valid) : (p.pair x).Sound false :=
  (distant h g).sound params_fits

theorem valid_tol (g : x.Valid) : Peek haze (tol^2) x :=
  fun i ψ => .of_le (size_nonneg _) (g.size i ψ)

theorem valid_peek (g : x.Valid) : Peek haze 1 x :=
  fun i ψ => (valid_tol g i ψ).trans (by kgrow [tol_haze])

theorem valid_f (g : x.Valid) (i ψ) : 1 + (x i ψ).2 ≐ₖ[haze] 1 := by
  kgrow [(pair_cost.mp (valid_tol g i ψ)).2, tol_haze]
theorem valid_m (g : x.Valid) (i ψ) : 1 + (x i ψ).1 ≐ₖ[haze] 1 := by
  kgrow [(pair_cost.mp (valid_tol g i ψ)).1, tol_haze]
end

section
variable {p : P → Reel} {x : P → Modulation}

theorem Film.freqCoin (h : Film s p) (i) :
    Coin s ((p s.eye).freq i) (fun v => (p v).freq i) where
  toGem := Gem.token (h.freq i) (by simp_rw [h.same]; exact .constK .rfl)
  nz v _ := ((h.reach v).freq_pos i).ne'
  cover _ _ := by dsimp only; rw [h.same]

theorem Film.part (h : Film s p) (i) :
    Token s 1 (fun v => (p v).part i) :=
  (Gem.one.add ((gem_σ i).mulL h.j)).half

theorem Film.piece (h : Film s p) (i) :
    Token s 1 (fun v => (p v).piece i) :=
  (h.part i).mulL (h.z.frac i)

namespace Frame
variable (h : Frame s p x)
include h

theorem sound (v) : ((p v).pair (x v)).Sound false := reel_sound (h.reach _) (h.valid _)

theorem strip (i) : Gem s 1 (fun v => (p v).strip (x v) i) :=
  (h.piece i).mulL (Gem.one.add (h.shimmering i).fst)

theorem f (i) :
    Rich s ((p s.eye).freq i) (fun v => ((p v).pair (x v)).f i) where
  toGem := (h.freqCoin i).toGem.mulR (Gem.one.add (h.shimmering i).snd)
  nz v _ := ((h.sound v).freq_pos (present_false i) _).ne'
  cover r ψ := by
    simpa only [Reel.pair,h.same,mul_one] using (KBound.rfl (x := (p s.eye).freq i)).mul
      ((valid_f (h.valid (s.see r 0)) i ψ).2.mono s.hb)

theorem D (i) :
    Rich s (K.sqrt ((p s.eye).freq i)) (fun v => ((p v).pair (x v)).D i) := by
  unfold Pairing.D
  simpa only [Reel.pair,one_mul] using
    Rich.root (N := K.sqrt ((p s.eye).freq i))
      (by rw [K.sq_sqrt ((h.reach _).freq_pos i).le]; exact h.f i)
      (fun v => (h.sound v).freq_pos (present_false i))

theorem width (i) :
    Rich s (K.sqrt ((p s.eye).freq i))⁻¹ (fun v => ((p v).pair (x v)).width i) := by
  rw [← one_div]; exact Rich.one.div (h.D i)

theorem gate (i) {j} (hj : activeOrd j) :
    Gate s 0 0 1 (fun v => ((p v).pair (x v)).width i)
      (fun v => ((p v).pair (x v)).width j) := by
  refine (h.width i).gate (h.width j)
    (fun v => (h.sound v).width_pos (present_false _))
    (fun v => (h.sound v).width_pos (present_false _)) (fun v ψ φ => ?_) ?_ ?_
  · simpa using ((h.sound v).width_price (present_false i) ψ).div
      ((h.sound v).width_exact hj φ).low
  · refine ((h.width i).cover false 0).trans (KBound.mono ?_ s.hb)
    by_cases hi : i = .sat
    · subst i; exact ((h.sound _).width_sat rfl 0).bound
    · exact ((h.sound _).width ((activeOrd_iff i).mpr hi) 0).1
  · exact ((h.width j).val' false zero_mem_delta 0).symm.trans
      (((h.sound _).width hj 0).mono s.hb)

theorem core (i) {d} (hd : Short d) :
    Gem s 1 (fun v ψ => (p v).core (x v) i ψ ((p v).U (x v)) ((p v).U (x v)) d) := by
  unfold Reel.core
  refine Gem.sum (fun j hj => ?_)
  have g := h.gate i (Finset.mem_filter.mp hj).1
  have q := g.listen (h.strip j) (h.U j) (h.U j) (h.U i) (h.U i) hd i.σ
  simp only [one_pow,one_mul] at q
  exact q.congr fun v ψ =>
    (g.localMatch v ψ).hear_mean ((h.strip j).left _) ((h.U j).left _) ((h.U j).left _)
      ((h.U i).band _ _) ((h.U i).band _ _).lifts _

theorem finite (i) : Gem s 1 (fun v => (p v).finite (x v) i) :=
  (((Gem.sum (fun j _ => (h.strip j).hitLog _)).sub Gem.one).sub
    (Gem.sum (fun j _ => (h.strip j).thru))).sub (h.core i (by constructor <;> simp))

theorem d (i) : Gem s 1 (fun v => (p v).d (x v) i) :=
  (h.core i (by constructor <;> simp)).half

end Frame
end

/-! ## Testing angular Lipschitz regularity -/

open Filter

structure Slide (b : Budget) where
  a : K
  e : K
  small : e ≲ₖ[b] 1

section
variable {b : Budget} [Wispy b] {hb : haze ≤ b} {D M : K}

def Slide.Pays (s : Slide b) (D : K) := D*s.a ≲ₖ[b] s.e

abbrev Slide.test (s : Slide b) (hb : haze ≤ b) :=
  edge hb s.small (0:K) 0 s.a

def flat (b : Budget) : Slide b := ⟨0,1,.rfl⟩
theorem flat_pays : (flat b).Pays D := by
  unfold Slide.Pays flat; dsimp only; rw [mul_zero]; exact .zero

variable {A Q : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A Q]

def Sliding (hb : haze ≤ b) (D M : K) (f : K → A) :=
  ∀ s : Slide b, s.Pays D → Gem (s.test hb) M (fun _ => f)

theorem sliding {f : K → A} (l : Lifts f) (p : PeriodicAngle f)
    (g : ∀ t, size (f t) ≲ₖ[b] M)
    (h : ∀ x y, size (f x - f y) ≲ₖ[b] D*(x-y)*M) :
    Sliding hb D M f :=
  fun s e => gem_edge hb s.small ((LiftsOn.id.snd).post l) (fun _ => p) g g fun t =>
    (h _ _).trans (.mul (by rw [add_sub_cancel_left]; exact e) .rfl)

namespace Sliding
variable {f : K → A} (h : Sliding hb D M f)
include h

theorem test : Gem ((flat b).test hb) M (fun _ => f) := h _ flat_pays

theorem lifts : Lifts f := h.test.left 0
theorem per : PeriodicAngle f := h.test.per 0

theorem bound (t) : size (f t) ≲ₖ[b] M := h.test.start _

theorem sub (x y) : size (f x - f y) ≲ₖ[b] D*(x-y)*M := by
  by_cases c : D*(x-y) ≲ₖ[b] 1
  · have g := (h ⟨x-y,_,c⟩ KBound.rfl).edge y
    dsimp only at g
    rwa [add_sub_cancel] at g
  rw [sub_eq_add_neg]
  refine (KBound.of_le (size_nonneg _) (size_add_le ..)).trans ?_
  rw [size_neg]
  exact ((h.bound x).add (h.bound y)).trans
    (by simpa only [one_mul] using (KStrict.bound c).mul (KBound.rfl (x := M)))

theorem lip : ∃ L, ∀ x y, size (f x - f y) ≤ L * |x-y| := by
  refine ⟨mon (-1) * |D*M|, fun x y => ?_⟩
  rw [mul_assoc,←abs_mul,mul_right_comm D M]
  have q (z w : K) (g : z ≲ₖ[b] w) : z ≤ mon (-1)*|w| := by
    kgrow [g.mono (Wispy.le_thin (b := b))]
  exact q _ _ (h.sub x y)

end Sliding

theorem Sliding.slow {f : K → K} (h : Sliding hb D M f) (e : ∀ t, f (t+K.pi) = f t) :
    Slow f := ⟨h.lifts,h.per,e,by simpa only [size_k] using h.lip⟩

theorem Sliding.val {f : K → K} (h : Sliding hb D M f) (t) : f t ≲ₖ[b] M :=
  h.test.val false zero_mem_delta _

theorem sliding_lip {f : K → A} (hb : haze ≤ b)
    (l : Lifts f) (p : PeriodicAngle f)
    (g : ∀ t, size (f t) ≲ₖ[b] 1) (h : ∃ L, ∀ x y, size (f x - f y) ≤ L * |x-y|) :
    ∀ᶠ D in atTop, Sliding hb D 1 f := by
  obtain ⟨L,h⟩ := h
  filter_upwards [eventually_ge_atTop L] with D d
  refine sliding l p g (fun x y => KBound.of_abs_le ?_)
  rw [abs_of_nonneg (size_nonneg _),mul_one,abs_mul]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (d.trans (le_abs_self _)) (abs_nonneg _))

theorem sliding_ink {I : Type} {x : Profile I}
    (h : ∀ i, Sliding hb D M (x i)) : Ink x :=
  ⟨fun i => (h i).per,fun i => (h i).lifts,fun i => (h i).lip⟩
end

abbrev sliding_haze (D M) (f : K → K) := Sliding (le_refl haze) D M f

section
variable {p : Reel} {x : Modulation}

private theorem shift_core (h : p.Reach) (g : x.Valid) (t i ψ d) :
    p.core (x.shift t) i ψ (p.U (x.shift t)) (p.U (x.shift t)) d =
      p.core x i (ψ+t) (p.U x) (p.U x) d := by
  have w i θ : (p.pair (x.shift t)).width i θ = (p.pair x).width i (θ+t) := rfl
  have f i θ : p.strip (x.shift t) i θ = p.strip x i (θ+t) := rfl
  simp only [Reel.core,w,f,U_shift h g,add_sub_right_comm ψ]

private theorem shift_finite (h : p.Reach) (g : x.Valid) (t i ψ) :
    p.finite (x.shift t) i ψ = p.finite x i (ψ+t) := by
  have f i θ : p.strip (x.shift t) i θ = p.strip x i (θ+t) := rfl
  simp only [Reel.finite,shift_core h g,thruDelay,hitLog,hit,f,add_sub_right_comm ψ]

private theorem shift_d (h : p.Reach) (g : x.Valid) (t i ψ) :
    p.d (x.shift t) i ψ = p.d x i (ψ+t) := by
  rw [Reel.d,shift_core h g]; rfl

theorem shift_half (g : x.Valid) : x.shift K.pi = x :=
  funext fun i => funext fun ψ => (sang g).twist i ψ

theorem low_z (h : p.Reach) : p.z ≲ₖ[haze] 1 :=
  (softVerse h zero_valid).low

theorem still (h : p.Reach) (e : s.b = haze) : Film s (fun _ => p) :=
  ⟨e,fun _ => h, fun _ => .const _,fun _ _ => rfl,
    Gem.constK ((low_z h).mono s.hb), Gem.constK (h.j_small.bound.mono s.hb)⟩

theorem slides (g : x.Valid) :
    ∀ᶠ D in atTop, ∀ i, Sliding (le_refl haze) D 1 (x i) :=
  eventually_all.mpr fun i =>
    sliding_lip le_rfl ((sang g).lifts i) ((sang g).per i) (valid_peek g i) ((sang g).lip i)

theorem rates (h : p.Reach) (g : x.Valid) : p.Rates x := by
  obtain ⟨D,w⟩ := (slides g).exists
  have frame (t : Slide haze) (e : t.Pays D) :
      Frame (t.test le_rfl) (fun _ => p) (fun _ => x) :=
    ⟨still h rfl,fun _ => g,fun i => w i t e⟩
  have f i : sliding_haze D 1 (p.finite x i) := fun t e => (frame t e).finite i
  have d i : sliding_haze D 1 (p.d x i) := fun t e => (frame t e).d i
  exact
   { allowed := distant h g
     finite i := (f i).slow (fun _ => by rw [←shift_finite h g,shift_half g])
     d i := (d i).slow (fun _ => by rw [←shift_d h g,shift_half g])
     finite_bound i := (f i).val
     d_bound i := (d i).val
     finite_shift := shift_finite h g
     d_shift := shift_d h g
     U_shift := U_shift h g }
end

/-! ## Joint testing -/

structure Test (S : Set P) where
  X : Type
  R' : Type
  [reps : Reps X R']
  x : X
  app : X → P
  lifts : Lifts app
  maps (y) : app y ∈ S

attribute [instance] Test.reps

section
variable {S : Set P} {A Q B D : Type} [Reps A Q] [Reps B D]
  {f : P → A} {g : P × B → A}

theorem Test.single (T : Test S) (h : LiftsOn f S) : Lifts (fun x => f (T.app x)) :=
  lift_app h T.lifts T.maps

theorem Test.twin (T : Test S) (h : LiftsOn g (S ×ˢ Set.univ)) :
    Lifts (fun p : T.X × B => g (T.app p.1, p.2)) :=
  lift_app h ((LiftsOn.id.fst.post T.lifts).pair (.snd .id)) (fun _ => ⟨T.maps _,trivial⟩)

variable [Nonempty A]

theorem test_single (h : ∀ T : Test S, Lifts (fun x => f (T.app x))) : LiftsOn f S := by
  refine lift_test (fun {X _} _ {_} l r => ?_)
  rcases isEmpty_or_nonempty X with _|⟨⟨x⟩⟩
  · exact (LiftsOn.const (Classical.ofNonempty : A)).congr (fun y => isEmptyElim y)
  exact h ⟨_,_,x,_,l,r⟩

theorem test_twin (h : ∀ T : Test S, Lifts (fun p : T.X × B => g (T.app p.1,p.2))) :
    LiftsOn g (S ×ˢ Set.univ) := by
  refine test_single fun T =>
    (LiftsOn.id.pair T.lifts.snd).post (h ⟨_,_,T.x,_,T.lifts.fst,fun _ => (T.maps _).1⟩)
end

/-- A spot used mainly for joint lifting. -/
abbrev eyeSpot (x : P) := edge (le_refl haze) (KBound.rfl (x := 1)) x x 0

theorem gem_eye {A Q : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] [Reps A Q] {x : P} {M} {f : P → K → A}
    (l : Lifts (Function.uncurry f)) (p : ∀ y, PeriodicAngle (f y))
    (h : ∀ t, size (f x t) ≲ₖ[haze] M) :
    Gem (eyeSpot x) M f :=
  gem_edge le_rfl .rfl l p h h (fun t => by
    rw [add_zero,sub_self,size_zero]; exact .zero)

theorem token_eye {f : P → K} {x M} (l : Lifts f) (h : f x ≲ₖ[haze] M) :
    Token (eyeSpot x) M f :=
  Gem.token l ((Streak.constK (s := eyeSpot x) h).congr (fun i _ _ => by cases i <;> rfl))

structure Bundle (p : P → Reel) : Prop where
  reach (v) : (p v).Reach
  lifts : Lifts p

namespace Bundle
variable {p : P → Reel} (h : Bundle p)
include h

theorem ell : Lifts (fun v => (p v).ell) :=
  (Reel.lifts_iff.mp h.lifts).fst.fst
theorem ts : Lifts (fun v => (p v).ts) :=
  (Reel.lifts_iff.mp h.lifts).fst.snd.fst
theorem j : Lifts (fun v => (p v).j) :=
  (Reel.lifts_iff.mp h.lifts).fst.snd.snd.fst
theorem w : Lifts (fun v => (p v).w) :=
  (Reel.lifts_iff.mp h.lifts).fst.snd.snd.snd
theorem sine : Lifts (fun v => (p v).s) :=
  (Reel.lifts_iff.mp h.lifts).snd.fst
theorem c : Lifts (fun v => (p v).c) :=
  (Reel.lifts_iff.mp h.lifts).snd.snd.fst
theorem σ : Lifts (fun v => (p v).σ) :=
  (Reel.lifts_iff.mp h.lifts).snd.snd.snd.fst
theorem z : Lifts (fun v => (p v).z) :=
  (Reel.lifts_iff.mp h.lifts).snd.snd.snd.snd

theorem absent : DetectOn Set.univ (fun v => (p v).ts = 0) := by
  refine (DetectOn.highK h.ts a₁).congr (fun v _ => ⟨fun q => ?_,fun e => e.symm ▸ High.zero⟩)
  by_contra e
  have g := (ghost_price (h.reach v)).2
  rw [Reel.ghost,ite_eq_right e] at g
  kgrow [q,g]

theorem present : DetectOn Set.univ (fun v => (p v).ts ≠ 0) :=
  DetectOn.neK h.ts (.const _)

theorem ghost : Lifts (fun v => (p v).ghost) := by
  unfold Reel.ghost
  exact .glue₂ h.absent h.present (fun _ _ => em _)
    ((LiftsOn.const _).congr (fun _ he => (ite_eq_left he.2).symm))
    ((h.ts.restrict _).congr (fun _ he => (ite_eq_right he.2).symm))

theorem freq (i) : Lifts (fun v => (p v).freq i) := by
  unfold Reel.freq
  split
  · exact .div (.const _) (h.ghost.pow _) (fun v _ => (pow_pos (h.reach v).ghost_pos _).ne')
  · exact .const _

theorem Λ : Lifts (fun v => (p v).Λ) :=
  (h.ell.log (fun v _ => (h.reach v).ell_pos.ne')).neg

theorem k : Lifts (fun v => (p v).k) :=
  ((h.j.mul h.Λ).div (.const _) (fun _ _ => two_ne_zero)).add (h.w.mul h.c)

theorem eye (v : P) : Film (eyeSpot v) p :=
  ⟨rfl,h.reach,h.freq,fun i _ => by cases i <;> rfl,
    token_eye h.z (low_z (h.reach v)), token_eye h.j (h.reach v).j_small.bound⟩

theorem frame (v : P) {x} (g : ∀ v, (x v : Modulation).Valid) (l : Flow x) :
    Frame (eyeSpot v) p x :=
  ⟨h.eye v,g,fun i =>
    gem_eye (l i) (fun v => (sang (g v)).per i) (valid_peek (g v) i)⟩

end Bundle

theorem Orb.evol {M q} {u} (h : Orb s q M u) :
    Lifts (fun p : P × K × Y => u p.1 p.2.1 p.2.2) :=
  lift_app h.clear.lifts ((LiftsOn.id.fst.pair (.fst (.snd .id))).pair (.snd (.snd .id)))
    (fun _ => ⟨trivial,trivial⟩)

theorem rates_joint {S : Set P} {p : P → Reel} {x : P → Modulation} (l : LiftsOn p S)
    (g : ∀ i, LiftsOn (fun s : P × K => x s.1 i s.2) (S ×ˢ Set.univ))
    (h : ∀ v ∈ S, (p v).Reach) (k : ∀ v ∈ S, (x v).Valid) : Reel.RatesJoint p x S := by
  have f (T : Test S) := Bundle.frame ⟨fun v => h _ (T.maps v), T.single l⟩ T.x
    (fun v => k _ (T.maps v)) (fun i => T.twin (g i))
  exact ⟨fun i => test_twin fun T => ((f T).finite i).lifts,
    fun i => test_twin fun T => ((f T).d i).lifts,
    fun i => test_twin fun T => ((f T).U i).evol⟩

/-! ## A spot for Fog tests

We use paired arcs, clipped outside the small-parameter set.
-/

abbrev Dial := Ice (Bool × K)
def Dial.bit (d : Dial) := d.val.1
open Classical in
def Dial.time (d : Dial) := if d.val.2 ∈ delta then d.val.2 else 0

theorem Dial.mem (d : Dial) : d.time ∈ delta := by
  unfold Dial.time; split; assumption; exact zero_mem_delta

def arcSpot (n : ℕ) {e} (he : e ≲ₖ[haze] 1) : Spot Dial where
  b := haze
  hb := le_rfl
  n := n
  cost := e
  small := he
  see i t := ⟨(i,t)⟩
  tilt _ _ := 0

section
variable {A Q : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A Q]
variable {n : ℕ} {e M} (he : e ≲ₖ[haze] 1)
local notation "clk" => arcSpot n he

theorem dialTime (i) {t} (ht : t ∈ delta) : ((clk).see i t).time = t := ite_eq_left ht
theorem dialEye : (clk).eye.time = 0 := dialTime he _ zero_mem_delta

theorem dialGem {f : K → K → A}
    (l : ∀ t ∈ delta, Lifts (f t)) (p : ∀ t ∈ delta, PeriodicAngle (f t))
    (g : ∀ ψ, Fog haze n M (fun t => f t ψ)) :
    Gem clk M (fun d => f d.time) where
  per d := p _ d.mem
  lifts := over_ice fun (d : Dial) => l _ d.mem
  streak ψ := by
    have h : Streak clk M (fun _ t => f t ψ) :=
      ⟨fun _ => g ψ, by simp only [sub_self]; exact .zero⟩
    refine h.congr fun i t ht => ?_
    change f t ψ = f _ (ψ+0)
    rw [add_zero,dialTime he i ht]

theorem dialToken {f : K → A} (h : Fog haze n M f) : Token clk M (fun d => f d.time) :=
  dialGem he (fun _ _ => .const _) (fun _ _ => .const _) (fun _ => h)

theorem dialFilm {p : K → Reel}
    (h : ∀ t ∈ delta, (p t).Reach)
    (e : ∀ t ∈ delta, (p t).ts = (p 0).ts)
    (j : Fog haze n 1 (fun t => (p t).j)) (z : Fog haze n 1 (fun t => (p t).z)) :
    Film clk (fun d => p d.time) where
  hazy := rfl
  reach d := h _ d.mem
  freq _ := ice _
  same _ _ := by
    funext i
    rw [dialEye]
    simp only [Reel.freq,Reel.ghost,e _ (Dial.mem _)]
  j := dialToken he j
  z := dialToken he z

variable {he}

theorem dial_fog {f : K → K → A} (h : Gem clk M (fun d => f d.time)) (ψ) :
    Fog haze n M (fun t => f t ψ) :=
  (h.fog ψ false).congr fun t ht => by
    change f _ (ψ+0) = f _ ψ
    rw [add_zero,dialTime he _ ht]

theorem dial_cap {f : K → K → Orbital} (h : Orb clk 0 M (fun d => f d.time)) (ψ) :
    FogCap haze n M (fun t => f t ψ) :=
  ((h.curl ψ).tr false).pristine.congr fun t ht => by
    change f _ (ψ+0) = f _ ψ
    rw [add_zero,dialTime he _ ht]
end

theorem rates_fog {n} {p : K → Reel} {x : K → Modulation}
    (h : ∀ t ∈ delta, (p t).Reach) (g : ∀ t ∈ delta, (x t).Valid)
    (e : ∀ t ∈ delta, (p t).ts = (p 0).ts)
    (j : Fog haze n 1 (fun t => (p t).j)) (z : Fog haze n 1 (fun t => (p t).z))
    (f : ∀ i ψ, Fog haze n 1 (fun t => x t i ψ)) : Reel.RatesFog n p x := by
  have frame : Frame (arcSpot n KBound.rfl) (fun d => p d.time) (fun d => x d.time) :=
    ⟨dialFilm _ h e j z, fun d => g _ d.mem,fun i => dialGem _
      (fun t ht => (sang (g t ht)).lifts i)
      (fun t ht => (sang (g t ht)).per i) (f i)⟩
  exact
   { finite i ψ := dial_fog (frame.finite i) ψ
     d i ψ := dial_fog (frame.d i) ψ
     U i ψ := dial_cap (frame.U i) ψ }

/-! ## Unit expansions

First-order expansions with remainder, suited to taking reciprocals
and normalizing by longitude means.
-/

theorem mean_le {b : Budget} {f : K → K} (h : Lifts f) :
    ∃ t, integralZ circleZ f ≲ₖ[b] f t := by
  rcases size_integralZ_le_or_zero (μ := circleZ) (h.restrict _) with e | ⟨x,_,q⟩
  · exact ⟨0,by rw [e]; exact .zero⟩
  · exact ⟨x,.of_abs_le (by simpa only [size_k,circleZ_mass,abs_one,one_mul] using q)⟩

theorem mean_const {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (a : A) : integralZ circleZ (fun _ => a) = a := by
  rw [integralZ_const, circleZ_mass, one_smul]

structure UnitJet (s : Spot P) (c : K) (k : P → K) (f a : P → K → K) : Prop where
  small : c ≲ₖ[s.b] 1
  tiny (x t) : f x t - 1 ≺ₖ[haze] 1
  diff : Gem s c (fun x t => f x t - 1)
  main : Gem s 1 a
  err : Gem s c (fun x t => k x * (f x t - 1) - a x t)

namespace UnitJet
variable {c k} {f g a b : P → K → K} (h : UnitJet s c k f a)
include h

theorem unit : Rich s 1 f where
  toGem := ((h.diff.mono h.small).add Gem.one).congr (fun _ _ => sub_add_cancel ..)
  nz x t := by kgrow [h.tiny x t]
  cover i t := (KBound.mono (by kgrow [h.tiny (s.see i 0) t]) s.hb)

theorem mul (j : UnitJet s c k g b) :
    UnitJet s c k (fun x t => f x t*g x t) (fun x t => a x t + b x t) where
  small := h.small
  tiny x t := by
    rw [show f x t * g x t - 1 = (f x t-1)*g x t + (g x t-1) by ring]
    kgrow [h.tiny x t,j.tiny x t]
  diff := ((h.diff.mulR j.unit.toGem).add j.diff).congr fun _ _ => by ring
  main := h.main.add j.main
  err := (((h.err.mulR j.unit.toGem).add j.err).add (h.main.mulL j.diff)).congr
    fun _ _ => by ring

theorem inv : UnitJet s c k (fun x t => (f x t)⁻¹) (fun x t => -a x t) := by
  have i := h.unit.inv.toGem
  rw [inv_one] at i
  exact
   { small := h.small
     tiny x t := by
       rw [show (f x t)⁻¹ - 1 = -(f x t-1)*(f x t)⁻¹ by
         rw [neg_sub,sub_mul,one_mul,mul_inv_cancel₀ (h.unit.nz _ _)]]
       kgrow [h.tiny x t]
     diff := (h.diff.neg.mulR i).congr fun _ _ => by
       rw [neg_sub,sub_mul,one_mul,mul_inv_cancel₀ (h.unit.nz _ _)]
     main := h.main.neg
     err := ((h.err.neg.add (h.main.mulL h.diff)).mulR i).congr fun x t => by
       field_simp [h.unit.nz x t]; ring }

theorem mean : UnitJet s c k (fun x _ => integralZ circleZ (f x))
    (fun x _ => integralZ circleZ (a x)) where
  small := h.small
  tiny x _ := by
    obtain ⟨t,e⟩ := mean_le (b := haze) (h.diff.left x)
    rw [integralZ_sub, mean_const] at e
    kgrow [e,h.tiny x t]
  diff := h.diff.mean.congr fun _ _ => by dsimp only; rw [integralZ_sub,mean_const]
  main := h.main.mean
  err := h.err.mean.congr fun _ _ => by
    dsimp only
    rw [integralZ_sub,integralZ_const_mul,integralZ_sub,mean_const]

theorem normalized (r : P → K) (nr : ∀ x, r x ≠ 0)
    (e : ∀ x t, f x t = r x * g x t) :
    UnitJet s c k (fun x => Reel.normalize (g x))
      (fun x t => a x t - integralZ circleZ (a x)) := by
  have q : (fun x => Reel.normalize (g x)) =
      (fun x t => f x t * (integralZ circleZ (f x))⁻¹) := by
    funext x t
    rw [funext (e x),integralZ_const_mul,←div_eq_mul_inv,mul_div_mul_left _ _ (nr x)]
    rfl
  simp only [q,sub_eq_add_neg]
  exact h.mul h.mean.inv

end UnitJet

/-! ## Mounting a frame on fields -/

structure Cam (s : Spot P) (p : P → Reel) (V : P → K → K) : Prop extends Film s p where
  canvas (v) : Canvas (V v)
  field : Gem s 1 V
  k : Coin s (p s.eye).k (fun v => (p v).k)
  corr : Token s 1 (fun v => (p v).j^2 * (p v).Λ)

structure Mount (s : Spot P) (p : P → Reel) (V : P → K → K) (x : P → Modulation) : Prop
    extends Cam s p V, Frame s p x

theorem corr_bound {p : Reel} (h : p.Reach) : p.j^2 * p.Λ ≲ₖ[haze] 1 := by
  kgrow [h.imbal,K.sq_sqrt h.Λ_pos.le]

theorem still_cam {p : Reel} (h : p.Reach) (e : s.b = haze) {V : P → K → K}
    (g : ∀ v, Canvas (V v)) (q : Gem s 1 V) : Cam s (fun _ => p) V :=
  ⟨still h e,g,q, Rich.const h.k_ne,Gem.constK ((corr_bound h).mono s.hb)⟩

namespace Cam
variable {p : P → Reel} {V : P → K → K} {x : P → Modulation}
variable (h : Cam s p V)
include h

theorem small : (p s.eye).k⁻¹ ≲ₖ[s.b] 1 := by
  kgrow [(h.reach s.eye).k_large,s.hb]

theorem mount (g : ∀ v, (x v).Valid) (q : Shimmer s 1 x) :
    Mount s p V x := ⟨h, g,q⟩

end Cam

structure Canister (p : P → Reel) (V : P → K → K) : Prop extends Bundle p where
  canvas (v) : Canvas (V v)
  field : Lifts (Function.uncurry V)

theorem one_can {p : Reel} {V} (h : p.Reach) (g : Canvas V) :
    Canister (P := K) (fun _ => p) (fun _ => V) :=
  ⟨⟨fun _ => h, .const _⟩,fun _ => g, LiftsOn.id.snd.post g.ribbon.lifts⟩

theorem Canister.cam {p : P → Reel} {V} (h : Canister p V) (v) :
    Cam (eyeSpot v) p V where
  toFilm := h.eye v
  canvas := h.canvas
  field := gem_eye h.field (fun v => (h.canvas v).ribbon.periodic)
    (fun t => by rw [size_k]; kgrow [(h.canvas v).size t])
  k := ⟨token_eye h.k .rfl, fun v _ => (h.reach v).k_ne,fun i _ => by cases i <;> exact .rfl⟩
  corr := token_eye ((h.j.pow _).mul h.Λ) (corr_bound (h.reach v))

theorem Canister.mount {p : P → Reel} {V} (h : Canister p V) (v)
    {x : P → Modulation} (g : ∀ v, (x v).Valid) (l : Flow x) :
    Mount (eyeSpot v) p V x :=
  (h.cam v).mount g (h.frame v g l).shimmering

theorem onemount {p : Reel} {V} {x : Modulation}
    (h : p.Reach) (g : Canvas V) (q : x.Valid) :
    Mount (eyeSpot (0:K)) (fun _ => p) (fun _ => V) (fun _ => x) :=
  (one_can h g).mount 0 (fun _ => q) (fun i => LiftsOn.id.snd.post ((sang q).lifts i))

def minorRate (p : Reel) (V : K → K) (x : Modulation) (i : Species) (ψ : K) :=
  V ψ + p.finite x i ψ - p.offset V x

namespace Mount
variable {p : P → Reel} {V : P → K → K} {x : P → Modulation}
variable (h : Mount s p V x)
include h

theorem offset : Token s 1 (fun v => (p v).offset (V v) (x v)) :=
  (Gem.one.half.sub h.corr.half).add (Gem.sum fun i _ =>
    ((h.strip i).mulR (h.field.add (h.finite i))).mean)

theorem mr (i) : Gem s 1 (fun v => minorRate (p v) (V v) (x v) i) :=
  (h.field.add (h.finite i)).sub h.offset

theorem low_mr (i v ψ) : minorRate (p v) (V v) (x v) i ψ ≲ₖ[haze] 1 :=
  ((onemount (h.reach _) (h.canvas _) (h.valid v)).mr i).val false zero_mem_delta _

/-! ## Two unit expansions -/
local notation "K₀" => Reel.k (p (Spot.eye s))
local notation "Jet" => UnitJet s K₀⁻¹ (fun v => Reel.k (p v))

private theorem denom (i : Species) {m d : P → K → K} (g : Gem s 1 m)
    (q : ∀ v ψ, m v ψ ≲ₖ[haze] 1)
    (e : ∀ v ψ, d v ψ = -i.σ * (p v).k + m v ψ) :
    Jet (fun v ψ => d v ψ / (-i.σ * (p v).k)) (fun v ψ => -(i.σ * m v ψ)) := by
  have f v ψ : d v ψ / (-i.σ * (p v).k) - 1 = (p v).k⁻¹ * -(i.σ * m v ψ) := by
    rw [e]
    have nz : i.σ ≠ 0 := by kgrow [σ_sum i]
    field_simp [(h.reach v).k_ne]
    linear_combination m v ψ * σ_sum i
  have a := ((gem_σ i).mulR g).neg
  exact
   { small := h.small
     tiny v ψ := by rw [f]; kgrow [(h.reach v).k_large,σ_sum i,q v ψ]
     diff := (h.k.inv.toGem.mulR a).congr (fun _ _ => (f _ _).symm)
     main := a
     err := Gem.zero.congr fun v _ => by rw [f,mul_inv_cancel_left₀ (h.reach v).k_ne,sub_self] }

local notation "star(" v "," i ")" => -Species.σ i * Reel.k (p v)
local notation "R(" v ")" => minorRate (p v) (V v) (x v)
local notation "H(" v ")" => Reel.h (p v) (V v) (x v)
local notation "D(" v ")" => Reel.d (p v) (x v)

theorem hJet (i) : Jet (fun v ψ => H(v) i ψ / (star(v,i)))
    (fun v ψ => -(i.σ * R(v) i ψ)) :=
  h.denom i (h.mr i) (h.low_mr i) (fun _ _ => rfl)

theorem payJet (i) : Jet (fun v ψ => (H(v) i ψ + D(v) i ψ) / (star(v,i)))
    (fun v ψ => -(i.σ * (R(v) i ψ + D(v) i ψ))) :=
  h.denom i ((h.mr i).add (h.d i))
    (fun _ _ => (h.low_mr ..).add ((rates (h.reach _) (h.valid _)).d_bound ..))
    (fun _ _ => add_assoc ..)

theorem starCoin (i) : Coin s K₀ (fun v => star(v,i)) :=
  ((Rich.const (a := -i.σ) (by kgrow [σ_sum i])).mul h.k).mono (by kgrow [σ_sum i])

theorem hRich (i) : Rich s K₀ (fun v => H(v) i) := by
  have g := (h.hJet i).unit.mul (h.starCoin i)
  rw [one_mul] at g
  exact g.congr fun v _ => div_mul_cancel₀ _ ((h.starCoin i).nz v 0)

theorem payRich (i) : Rich s K₀ (fun v ψ => H(v) i ψ + D(v) i ψ) := by
  have g := (h.payJet i).unit.mul (h.starCoin i)
  rw [one_mul] at g
  exact g.congr fun v _ => div_mul_cancel₀ _ ((h.starCoin i).nz v 0)

abbrev centeredPart (f : K → K) := fun ψ => f ψ - integralZ circleZ f

theorem fJet (i) :
    Jet (fun v => Reel.normalize (fun ψ => (H(v) i ψ)⁻¹))
      (fun v => centeredPart (fun ψ => i.σ * R(v) i ψ)) := by
  have q := (h.hJet i).inv
  simp only [neg_neg] at q
  exact q.normalized _ (fun v => (h.starCoin i).nz v 0)
    (fun _ _ => by rw [inv_div,div_eq_mul_inv])

theorem mJet (i) :
    Jet (fun v => Reel.normalize (fun ψ => (H(v) i ψ)⁻¹ / (H(v) i ψ + D(v) i ψ)))
      (fun v => centeredPart (fun ψ => i.σ * R(v) i ψ + i.σ * (R(v) i ψ + D(v) i ψ))) := by
  have q := (h.hJet i).inv.mul (h.payJet i).inv
  simp only [neg_neg] at q
  exact q.normalized (fun v => (star(v,i))^2) (fun v => pow_ne_zero _ ((h.starCoin i).nz v 0))
    (fun _ _ => by rw [inv_div,inv_div]; ring)

theorem update :
    Shimmer s K₀⁻¹ (fun v => (p v).update (V v) (x v)) :=
  fun i => (h.mJet i).diff.pair (h.fJet i).diff

end Mount

theorem finite_zero {p : Reel} (h : p.Reach) (i ψ) :
    p.finite 0 i ψ = p.finite 0 i 0 := by
  simpa only [zero_add,show Modulation.shift 0 ψ = 0 from rfl] using
    (shift_finite h zero_valid ψ i 0).symm

theorem d_zero {p : Reel} (h : p.Reach) (i ψ) : p.d 0 i ψ = p.d 0 i 0 := by
  simpa only [zero_add,show Modulation.shift 0 ψ = 0 from rfl] using
    (shift_d h zero_valid ψ i 0).symm

theorem Cam.zeroMount {p : P → Reel} {V} (h : Cam s p V) :
    Mount s p V (fun _ => 0) :=
  h.mount (fun _ => zero_valid) (fun _ => Gem.zero)

theorem Cam.first {p : P → Reel} {V} (h : Cam s p V) (i) :
    Gem s (p s.eye).k⁻¹
      (fun v ψ => (p v).k • (p v).update (V v) 0 i ψ - Reel.screen (V v) i ψ) := by
  refine ((h.zeroMount.mJet i).err.pair (h.zeroMount.fJet i).err).congr fun v ψ => ?_
  simp only [Prod.smul_mk,Prod.mk_sub_mk,smul_eq_mul, Reel.update, Reel.screen,
    Mount.centeredPart, minorRate]
  -- use rw funext to avoid self loop
  rw [funext (finite_zero (h.reach v) i),funext (d_zero (h.reach v) i)]
  simp only [integralZ_add,integralZ_const_mul,integralZ_sub,mean_const]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-! ## The modulation solve -/

theorem hol_move {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {p q r : ℝ} {f : K → A} (h : ∀ x, Hol f (disc r x)) (b : ∀ x, Price p (f x))
    {x y} (d : Price q (x-y)) : Price (p+q-r) (f x - f y) := by
  rcases le_or_gt q r with le|lt
  · exact ((b x).sub (b y)).mono (by linarith)
  exact (h y).price_sub_disc (fun z _ => b z) (d.high lt) mem_disc_self d

theorem cash_lip {f : K → K} {p r} (h : ∀ x, Hol f (disc r x)) (b : ∀ x, Price p (f x)) :
    ∃ L, ∀ x y, size (f x - f y) ≤ L * |x-y| := by
  refine ⟨mon (p-r-1), fun x y => ?_⟩
  rw [size_k]
  by_cases e : x=y
  · subst x; simp
  obtain ⟨q,g⟩ := exists_exact (sub_ne_zero.mpr e)
  kgrow [hol_move h b g.price,g]

variable {p : Reel} {V : K → K} {x : Modulation}

theorem canvas_slides (g : Canvas V) :
    ∀ᶠ D in atTop, sliding_haze D 1 V :=
  sliding_lip le_rfl g.ribbon.lifts g.ribbon.periodic
    (fun t => by rw [size_k]; kgrow [g.size t])
    (cash_lip g.ribbon.hol (fun t => haze_price (g.size t)))

theorem shift_canvas (g : Canvas V) (a : K) : Canvas (fun t => V (t+a)) where
  ribbon := {
    periodic := fun ψ _ hk => by dsimp only; rw [add_right_comm, g.ribbon.periodic _ hk]
    lifts := (LiftsOn.id.add (.const _)).post g.ribbon.lifts
    hol := fun t => (g.ribbon.hol (t+a)).comp (.add .id (.const a))
      (fun _ h => by rwa [mem_disc,add_sub_add_right_eq_sub]) }
  half ψ := by rw [add_right_comm, g.half]
  size _ := g.size _

section
variable (h : p.Reach) (g : Canvas V) (w : x.Valid)
include h g w

theorem shift_offset (a : K) :
    p.offset (fun t => V (t+a)) (x.shift a) = p.offset V x := by
  unfold Reel.offset
  refine congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => ?_))
  simp only [shift_finite h w]
  have m := onemount h g w
  have f := (m.strip i).mulR (m.field.add (m.finite i))
  exact circleZ_translate a (f.per 0) (f.left 0)

theorem shift_h (a i ψ) : p.h (fun t => V (t+a)) (x.shift a) i ψ = p.h V x i (ψ+a) := by
  rw [Reel.h,shift_offset h g w,shift_finite h w]; rfl

omit h g w in
private theorem norm_shift {f} (l : Lifts f) (p : PeriodicAngle f) (a ψ) :
    Reel.normalize (fun t => f (t+a)) ψ = Reel.normalize f (ψ+a) := by
  unfold Reel.normalize; rw [circleZ_translate a p l]

theorem shift_update (a : K) : p.update (fun t => V (t+a)) (x.shift a) =
    (p.update V x).shift a := by
  funext i ψ
  simp only [Modulation.shift,Reel.update]
  have m := onemount h g w
  have f := (m.hRich i).inv
  have r := f.div (m.payRich i)
  simp only [shift_h h g w, shift_d h w]
  rw [norm_shift (f.left 0) (f.per 0), norm_shift (r.left 0) (r.per 0)]

end

private theorem mean_change {f} (nz : Reel.normalize f 0 ≠ 0) :
    integralZ circleZ (fun ψ => Reel.normalize f ψ - 1) = 0 := by
  unfold Reel.normalize at *
  have k : integralZ circleZ f ≠ 0 := fun e => nz (by rw [e,div_zero])
  simp only [div_eq_mul_inv, integralZ_sub, integralZ_mul_const,mean_const,
    mul_inv_cancel₀ k,sub_self]

theorem narrow_valid (w : Song x) (b : Peek haze (tol^3) x) : x.Valid :=
  valid_of_song w (fun i ψ => by kgrow [b i ψ,tol_haze,tol_pos])

theorem eps_tol (h : p.Reach) : p.k⁻¹ ≲ₖ[haze] tol^4 := by
  kgrow [h.left,h.Λ_same,tol_pow,K.sq_sqrt h.Λ_pos.le]

theorem update_peek (h : p.Reach) (g : Canvas V) (w : x.Valid) :
    Peek haze p.k⁻¹ (p.update V x) :=
  fun i ψ => ((onemount h g w).update i).start ψ

theorem update_valid (h : p.Reach) (g : Canvas V) (w : x.Valid) :
    (p.update V x).Valid := by
  refine narrow_valid ⟨?_,?_,?_⟩ (fun i ψ =>
    (update_peek h g w i ψ).trans (by kgrow [eps_tol h,tol_haze]))
  · obtain ⟨D,gv,ix⟩ := ((canvas_slides g).and (slides w)).exists
    refine sliding_ink (hb := le_refl haze) (M := p.k⁻¹) (D := D) (fun i t e => ?_)
    exact ((still_cam h rfl (fun _ => g) (gv t e)).mount (fun _ => w) (fun j => ix j t e)).update i
  · intro i t
    change (p.update V x).shift K.pi i t = _
    rw [←shift_update h g w,funext g.half, shift_half w]
  · intro i
    have m := onemount h g w
    unfold Reel.update
    dsimp only
    rw [integralZ_pair,mean_change ((m.mJet i).unit.nz 0 0),mean_change ((m.fJet i).unit.nz 0 0)]
    rfl

section
variable {I : Type} {x y : Profile I} {b : Budget} {M N : K}
theorem Peek.sub (h : Peek b M x) (g : Peek b M y) : Peek b M (x-y) := by
  intro i ψ
  change size (x i ψ - y i ψ) ≲ₖ[b] M
  rw [sub_eq_add_neg]
  refine (KBound.of_le (size_nonneg _) (size_add_le ..)).trans ?_
  rw [size_neg]
  exact (h i ψ).add (g i ψ)

theorem Peek.mono (h : Peek b M x) (e : M ≲ₖ[b] N) : Peek b N x :=
  fun i ψ => (h i ψ).trans e

theorem Shimmer.mono {z : P → Profile I} (h : Shimmer s M z) (e : M ≲ₖ[s.b] N) :
    Shimmer s N z :=
  fun i => (h i).mono e
end

theorem canvas_edge (g : Canvas V) {e} (he : e ≲ₖ[haze] 1) (v z : P) :
    Gem (edge le_rfl he v z 0) 1 (fun _ => V) :=
  have b t : size (V t) ≲ₖ[haze] 1 := by rw [size_k]; kgrow [g.size t]
  gem_edge _ he (LiftsOn.id.snd.post g.ribbon.lifts) (fun _ => g.ribbon.periodic)
    b b (fun _ => by rw [add_zero,sub_self,size_zero]; exact .zero)

theorem reel_shrinks (h : p.Reach) (g : Canvas V) : Shrinks Modulation.Valid (p.update V) where
  ink f := (sang f).toInk
  next := update_valid h g
  shrink {x y e} f j q := by
    refine ⟨p.k⁻¹, by kgrow [h.k_large], ?_⟩
    by_cases he : e ≲ₖ[haze] 1
    · let r (v : Ice Bool) := bif v.val then x else y
      have a v : Modulation.Valid (r v) := by unfold r; cases v.val <;> assumption
      have c := still_cam h rfl (fun _ => g) (canvas_edge g he (⟨false⟩ : Ice Bool) ⟨true⟩)
      have m := c.mount a (fun i =>
        gem_edge _ he (over_ice fun v => (sang (a v)).lifts i) (fun v => (sang (a v)).per i)
          (valid_peek j i) (valid_peek f i) (fun t => by rw [add_zero,mul_one]; exact q i t))
      intro i ψ
      rw [mul_comm]
      have w := (m.update i).edge ψ
      rw [add_zero] at w
      exact w
    · exact ((update_peek h g f).sub (update_peek h g j)).mono
        (by simpa using (KBound.rfl (x := p.k⁻¹)).mul (KStrict.bound he))

private theorem reel_project (f : Ink x) (q : Peek haze (tol^3) x) :
    Modulation.Valid (window id x) :=
  narrow_valid (form_window f (fun _ => rfl)) (q.window f id)

private theorem reel_pier (h : p.Reach) (g : Canvas V) :
    Pier (fun _ => tol^3) Modulation.Valid (window id) (p.update V) where
  toShrinks := reel_shrinks h g
  project := reel_project
  keep f := (sang f).window_eq
  berth := by
    obtain ⟨D,q⟩ := (canvas_slides g).exists
    refine ⟨0,D,fun {x a e} f d he j => ⟨tol,tol_haze,?_⟩⟩
    have c := still_cam h rfl (fun _ => g) (q ⟨a,e,he⟩ d)
    have t := (slant_shimmer le_rfl he (0:K) f j).window id
    have k : tol^3 ≲ₖ[haze] 1 := by kgrow [tol_haze]
    have m := c.mount (fun _ => reel_project f j.peek) (t.mono k)
    exact (m.update.mono (show p.k⁻¹ ≲ₖ[haze] tol * tol^3 by kgrow [eps_tol h])).slant

private theorem reel_harbor {p : P → Reel} {V} (h : Canister p V) :
    Harbor (fun _ => tol^3) (fun _ => Modulation.Valid) (fun _ => window id)
      (fun v => (p v).update (V v)) where
  pier _ := reel_pier (h.reach _) (h.canvas _)
  project _ l i := l.window i _
  step {X _} _ {r x} f l w := by
    rcases isEmpty_or_nonempty X with _|⟨⟨z⟩⟩
    · exact fun _ => (LiftsOn.const 0).congr (fun v => isEmptyElim v.1)
    have c : Canister (fun v => p (r v)) (fun v => V (r v)) :=
      ⟨⟨fun _ => h.reach _, f.post h.lifts⟩, fun _ => h.canvas _,
        ((LiftsOn.id.fst.post f).pair (.snd .id)).post h.field⟩
    exact (c.mount z w l).update.flow

private theorem rolled (h : p.Reach) (g : Canvas V) :
    (p.roll V).Valid ∧ p.update V (p.roll V) = p.roll V :=
  Classical.epsilon_spec ((reel_harbor (one_can h g)).exists_fixed 0)

private theorem shift_roll (h : p.Reach) (g : Canvas V) (a : K) :
    p.roll (fun ψ => V (ψ+a)) = (p.roll V).shift a := by
  have t := shift_canvas g a
  obtain ⟨w,e⟩ := rolled h g
  obtain ⟨q,r⟩ := rolled h t
  exact (reel_shrinks h t).unique q (shift_valid w _) r (by rw [shift_update h g w,e])

theorem roll (h : p.Reach) (g : Canvas V) : p.RollOK V where
  valid := (rolled h g).1
  update := (rolled h g).2
  unique w e := (reel_shrinks h g).unique w (rolled h g).1 e (rolled h g).2
  shift := shift_roll h g
  flat f := by
    funext i ψ
    have e a := shift_roll h g a
    have same a : p.roll V = (p.roll V).shift a := by
      simpa only [show (fun t => V (t+a)) = V from funext (fun _ => f ..)] using e a
    have c : p.roll V i = fun _ => p.roll V i ψ := by
      funext θ
      simpa only [Modulation.shift,add_sub_cancel] using
        (congrFun (congrFun (same (θ-ψ)) i) ψ).symm
    have q := (rolled h g).1.mean i
    rwa [c,mean_const] at q

theorem roll_peek (h : p.Reach) (g : Canvas V) : Peek haze p.k⁻¹ (p.roll V) := by
  rw [←(roll h g).update]
  exact update_peek h g (roll h g).valid

theorem Canister.roll {p : P → Reel} {V} (h : Canister p V) :
    Flow (fun v => (p v).roll (V v)) :=
  (reel_harbor h).joint (fun _ => (rolled (h.reach _) (h.canvas _)).1)
    (fun _ => (rolled (h.reach _) (h.canvas _)).2)

theorem roll_joint {S : Set P} {p : P → Reel} {V : P → K → K}
    (l : LiftsOn p S) (q : LiftsOn (Function.uncurry V) (S ×ˢ Set.univ))
    (h : ∀ v ∈ S, (p v).Reach) (g : ∀ v ∈ S, Canvas (V v)) (i) :
    LiftsOn (fun s : P × K => (p s.1).roll (V s.1) i s.2) (S ×ˢ Set.univ) :=
  test_twin fun T => Canister.roll
    ⟨⟨fun x => h _ (T.maps x), T.single l⟩, fun x => g _ (T.maps x), T.twin q⟩ i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
