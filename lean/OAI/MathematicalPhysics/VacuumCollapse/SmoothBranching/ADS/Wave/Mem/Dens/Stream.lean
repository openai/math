module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Pour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapSob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Streams of transverse profiles

Reflecting proof, ADS hcell-isynth. Schwartz-bounded families of oscillator
states with longitude estimates. Pass to sliced density profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open ZoomCalc Ultra

open Pack
open scoped ComplexConjugate

variable [Zoom]

def up (u : Y → KC) (z : Y) := difZ u z (arr2 0 1)

def slit (u v : Y → KC) (y : K) : K :=
  ∫ᶻ x, pairZ (u (arr2 x y)) (v (arr2 x y))

def duet (u v : Pattern KC) (y φ : K) : K :=
  slit (u φ) (v φ) y

structure Chime (b : Budget) (n : ℕ) (M : K) (f : K → KC) : Prop where
  re : Fret b n M (fun φ => (f φ).re)
  im : Fret b n M (fun φ => (f φ).im)

def sack (z : Y) (d : ℕ) : K := ((1 + Cart.size z)^d)⁻¹

/-- Weighted decay with longitude regularity, through all vertical derivatives. -/
structure Brook (p : ℝ) (b : Budget) (n : ℕ) (M : K) (u : Pattern KC) : Prop where
  web : Web p 0 0 u
  note (z d k) : Chime b n (sack z d * M) (fun φ => (up^[k]) (u φ) z)

variable {p q : ℝ} {b : Budget} {M N : K} {n : ℕ} {f g : K → KC}

namespace Chime

theorem mono (h : Chime b n M f) (e : M ≲ₖ[b] N) : Chime b n N f :=
  ⟨h.re.mono e, h.im.mono e⟩

theorem eq (h : Chime b n M f) (e : ∀ x, g x = f x) : Chime b n M g := funext e ▸ h

variable [IntegrationTheory] [GenericTheory]

theorem add (h : Chime b n M f) (k : Chime b n M g) : Chime b n M (fun φ => f φ + g φ) :=
  ⟨(h.re.add k.re).eq (fun _ => by simp), (h.im.add k.im).eq (fun _ => by simp)⟩

variable [Wispy b]

theorem smul (h : Chime b n M f) {w} (e : Fret b n N w) :
    Chime b n (N*M) (fun φ => w φ • f φ) :=
  ⟨(e.mul h.re).eq (fun _ => by simp), (e.mul h.im).eq (fun _ => by simp)⟩

theorem pair (h : Chime b n M f) (k : Chime b n N g) :
    Fret b n (M*N) (fun φ => pairZ (f φ) (g φ)) :=
  ((h.re.mul k.re).add (h.im.mul k.im)).eq (fun _ => by simp [pairZ_kc])

end Chime

variable {u v : Pattern KC}

namespace Brook

theorem mono (h : Brook p b n M u) (e : M ≲ₖ[b] N) : Brook p b n N u :=
  ⟨h.web, fun z d k => (h.note z d k).mono (.mul .rfl e)⟩

theorem larger (h : Brook p b n M u) {c} (e : b ≤ c) : Brook p c n M u :=
  ⟨h.web, fun z d k => ⟨(h.note z d k).re.up e, (h.note z d k).im.up e⟩⟩

theorem down (h : Brook p b n M u) {m} (l : m ≤ n) : Brook p b m M u :=
  ⟨h.web, fun z d k => ⟨(h.note z d k).re.down l, (h.note z d k).im.down l⟩⟩

theorem chime (h : Brook p b n M u) (z) : Chime b n M (fun φ => u φ z) := by
  simpa only [sack, pow_zero, inv_one, one_mul] using! h.note z 0 0

theorem climb [RibbonTheory] (h : Brook p b n M u) :
    Brook p b n M (fun φ => up (u φ)) :=
  ⟨h.web.deriv_y _, fun z d k => h.note z d (k+1)⟩

end Brook

theorem up_iter (u : Y → KC) (k : ℕ) :
    up^[k] u = fun z => iterZ k u z (fun _ => arr2 0 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem up_minus [ArcTheory] {u v : Y → KC} (h : Band q u) (l : Band q v) (k z) :
    up^[k] (u-v) z = up^[k] u z - up^[k] v z := by
  rw [up_iter, up_iter, up_iter]
  exact (h.holAt z).iterZ_sub (l.holAt z) k _

variable [GenericTheory]

theorem size_at (z : Y) (i : Fin 2) : |z i| ≤ Cart.size z :=
  by have a := Cart.abs_coord_le_size z (⟨i, ()⟩ : Cart.Index Y); exact a

theorem axis_small : Cart.size (arr2 (0:K) 1) ≤ 1 := by
  refine Cart.size_le_iff.mpr ⟨zero_le_one, ?_⟩
  rintro ⟨i, _⟩
  change |(arr2 (0:K) 1 i)| ≤ 1
  fin_cases i <;> simp

theorem valve {u : Y → KC} (h : SchwartzCap b M u) (z d k) :
    (up^[k] u z).re ≲ₖ[b] sack z d * M ∧ (up^[k] u z).im ≲ₖ[b] sack z d * M := by
  have v : Cart.size (up^[k] u z) ≲ₖ[b] sack z d * M := by
    rw [up_iter, sack]
    have nz : 1 + Cart.size z ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (Cart.size_nonneg _)).ne'
    kgrow [nz, h.bound d k z (fun _ => arr2 0 1) (fun _ => axis_small)]
  have r i := (KBound.of_abs_le ((Cart.abs_coord_le_size (up^[k] u z) i).trans
    (le_abs_self _))).trans v
  exact ⟨r false, r true⟩

omit [GenericTheory] in
theorem up_web [RibbonTheory] (h : Web p 0 0 u) (k : ℕ) :
    Web p 0 0 (fun φ => up^[k] (u φ)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.deriv_y _

namespace Brook

theorem flat {w : Y → KC} (h : SchwartzCap b M w) : Brook p b n M (fun _ => w) :=
  ⟨.const h.band, fun z d k => ⟨.const (valve h z d k).1, .const (valve h z d k).2⟩⟩

variable [ArcTheory]

theorem lip [RibbonTheory] (h : Web p 0 0 u) (v : ∀ φ, SchwartzCap b M (u φ))
    (s : ∀ φ ψ, SchwartzCap b (M*(φ-ψ)) (u φ - u ψ)) :
    Brook p b 1 M u := by
  refine ⟨h, fun z d k => ?_⟩
  have r := (up_web h k).ribbon z
  have t (a φ) := valve (s (φ+a) φ) z d k
  simp only [add_sub_cancel_left] at t
  refine ⟨.ofLip r.re.lifts (fun φ => (valve (v φ) z d k).1) (fun a φ => ?_),
    .ofLip r.im.lifts (fun φ => (valve (v φ) z d k).2) (fun a φ => ?_)⟩
  · rw [← KC.sub_re, ← up_minus (h.band _) (h.band _), mul_assoc]
    exact (t a φ).1
  · rw [← KC.sub_im, ← up_minus (h.band _) (h.band _), mul_assoc]
    exact (t a φ).2

variable [IntegrationTheory]

theorem add (h : Brook p b n M u) (l : Brook p b n M v) :
    Brook p b n M (u+v) :=
  ⟨h.web.add l.web, fun z d k =>
    ((h.note z d k).add (l.note z d k)).eq (fun φ => by
      rw [up_iter, up_iter, up_iter]
      exact ((h.web.band φ).holAt z).iterZ_add ((l.web.band φ).holAt z) ..)⟩

theorem turn (h : Brook p b n M u) : Brook p b n M (fun φ => KC.I • u φ) := by
  refine ⟨h.web.const_smul KC.I, fun z d k => ?_⟩
  have e φ : up^[k] (KC.I • u φ) z = KC.I * up^[k] (u φ) z := by
    rw [up_iter, up_iter]
    exact ((h.web.band φ).holAt z).iterZ_linear (KC.I • LinearMap.id) ..
  exact ⟨(h.note z d k).im.neg.eq (fun φ => by simp [e, KC.mul_re]),
    (h.note z d k).re.eq (fun φ => by simp [e, KC.mul_im])⟩

variable [Wispy b]

theorem smul (h : Brook p b n M u) {w} (r : Ribbon p w) (s : Fret b n N w) :
    Brook p b n (N*M) (fun φ => w φ • u φ) :=
  ⟨r.smul_web h.web, fun z d k => by
    rw [mul_left_comm]
    exact ((h.note z d k).smul s).eq (fun φ => by
      rw [up_iter, up_iter]
      exact ((h.web.band φ).holAt z).iterZ_const_smul (w φ) ..)⟩

end Brook

variable [ArcTheory]
variable [IntegrationTheory] [Wispy b] [RibbonTheory] [ElemTheory] {V : K → K}

theorem Air.sound {G : (K → K) → K} (a : Air p b M G) (v : Bolt p b 1 V)
    (bv : bend V ≲ₖ[b] 1) {f} (r : Ribbon q f) (e : ∀ φ, f φ = G (slide V φ)) :
    Fret b n M f := by
  obtain rfl := funext e
  exact fret_bend r (fun _ => a.val (v.slide' _)) (a.sail v bv r)

variable [TransferTheory] [FilterTheory]

omit [RibbonTheory] [ElemTheory] in
theorem up_lift {w : K → Y → KC} (l : Lifts (Function.uncurry w))
    (a : ∀ t, Band 0 (w t)) (k : ℕ) :
    Lifts (Function.uncurry (fun t => up^[k] (w t))) := by
  induction k generalizing w with
  | zero => exact l
  | succ k ih =>
    refine ih ?_ (fun t => (a t).difZ (arr2 0 1))
    exact (((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post l).restrict _).difZ_family
      (fun t _ => (a t.1).hol t.2) LiftsOn.id.snd (.const (arr2 0 1))

/-- Covariant plane-valued response on a bounded-bend input. -/
theorem brook_air (G : (K → K) → Y → KC) (v : Bolt p b 1 V) (bv : bend V ≲ₖ[b] 1)
    (l : ∀ W : K → K → K, Lifts (Function.uncurry W) → (∀ t, Bolt p b 1 (W t)) →
      Lifts (Function.uncurry (fun t => G (W t))))
    (t : ∀ W T, Bolt p b 1 W → Bolt p b 1 T → FogCap b 2 M (fun t => G (W+t•T)))
    (w : Web q 0 0 u) (e : ∀ φ, u φ = G (slide V φ)) :
    Brook q b n M u := by
  refine ⟨w, fun z d k => ?_⟩
  have a T (h : Bolt p b 1 T) : Band 0 (G T) := by
    simpa using ((t T 0 h .zero).cap zero_mem_delta).band
  let H W := up^[k] (G W) z
  have l' W (lW : Lifts (Function.uncurry W)) (h : ∀ t, Bolt p b 1 (W t)) :
      Lifts (fun t => H (W t)) :=
    (LiftsOn.id.pair (.const z)).post (up_lift (l W lW h) (fun i => a _ (h i)) k)
  have t' {W T} (h : Bolt p b 1 W) (j : Bolt p b 1 T) :
      Fog b 2 (sack z d * M) (fun t => H (W+t•T)) := by
    simp only [H, up_iter]
    rw [mul_comm, sack, ← div_eq_mul_inv]
    exact (t W T h j).fog _ _ _ _ (fun _ => axis_small)
  have r := (up_web w k).ribbon z
  exact ⟨Air.sound (G := fun W => (H W).re)
      ⟨fun i j => (l' _ i j).re, fun i j => (t' i j).re⟩ v bv r.re (fun φ => by rw [e]),
    Air.sound (G := fun W => (H W).im)
      ⟨fun i j => (l' _ i j).im, fun i j => (t' i j).im⟩ v bv r.im (fun φ => by rw [e])⟩

end

/-! ### Integrating over a line -/

section
open ZoomCalc Ultra Pack

variable [Zoom]

theorem bag_pos (x : K) (d) : 0 < bag x d := by unfold bag; positivity

theorem bag_lift (d) : Lifts (fun x => bag x d) :=
  (((LiftsOn.const 1).add LiftsOn.id.abs).pow d).inv (fun x _ => by positivity)

variable [IntegrationTheory]

theorem bag_cost {r : K} (h : 0 ≤ r) :
    (∫ᶻ x in (-r)..r, bag x 2) ≤ 2 := by
  have a (x) (hx : x ∈ Set.uIcc (-r) 0) : x ≤ 0 :=
    ((Set.uIcc_of_le (neg_nonpos.mpr h)) ▸ hx : x ∈ Set.Icc (-r) 0).2
  have b (x) (hx : x ∈ Set.uIcc 0 r) : 0 ≤ x :=
    ((Set.uIcc_of_le h) ▸ hx : x ∈ Set.Icc 0 r).1
  have a' (x : K) hx : 1 - x ≠ 0 := sub_ne_zero.mpr ((a x hx).trans_lt one_pos).ne'
  have b' (x : K) hx : 1 + x ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (b x hx)).ne'
  rw [← boxZ_add_k (b := 0) ((bag_lift 2).restrict _),
    integralZ_eq_sub (((LiftsOn.const 1).sub .id).inv a') ((bag_lift 2).restrict _),
    integralZ_eq_sub ((((LiftsOn.const 1).add .id).inv b').neg) ((bag_lift 2).restrict _)]
  · simp only [sub_zero, add_zero, inv_one, sub_neg_eq_add]
    karith [show 0 ≤ (1+r)⁻¹ by positivity]
  · intro x hx
    have hx := Set.uIoo_subset_uIcc_self hx
    rw [bag, abs_of_nonneg (b x hx)]
    simpa [neg_div] using! (((HasDifZ.const (v := 1) 1).add .id).inv (b' x hx)).neg
  · intro x hx
    have hx := Set.uIoo_subset_uIcc_self hx
    rw [bag, abs_of_nonpos (a x hx), ← sub_eq_add_neg]
    simpa using! (((HasDifZ.const (v := 1) 1).sub .id).inv (a' x hx))

def rail : MeasureZ K := boxZ (-(mon (-1))) (mon (-1))

instance : rail.Finite := by unfold rail; infer_instance

instance [GenericTheory] : rail.Pos := boxZ_pos_of_le (fun _ =>
  (neg_nonpos.mpr (mon_pos _).le).trans (mon_pos _).le)

theorem toRail {f : K → K} (h : Lifts f) (s : ∀ x, f x ≠ 0 → Price 0 x) :
    integralZ volumeZ f = integralZ rail f :=
  volumeZ_eq_boxZ h (fun _ => (neg_nonpos.mpr (mon_pos _).le).trans (mon_pos _).le)
    (fun x e => by rw [boxZ_set_k]
                   refine Set.Icc_subset_uIcc (abs_le.mp ?_)
                   kgrow [s x e])

variable [GenericTheory] {b : Budget} {M N : K} {n : ℕ}

theorem bag_pay : (∫ᶻ x, |bag x 2 * M| ∂rail) ≲ₖ[b] M := by
  simp only [abs_mul, abs_of_pos (bag_pos _ _), integralZ_mul_const]
  have a := KBound.of_le (b := b) (integralZ_nonneg (μ := rail) ((bag_lift 2).restrict
    _).integrableZ (fun _ _ => (bag_pos ..).le)) (bag_cost (mon_pos _).le)
  kgrow [a]

variable [Wispy b]

theorem fret_line {f : Sheet} (l : Lifts (Function.uncurry f))
    (s : ∀ x φ, f x φ ≠ 0 → Price 0 x) (h : ∀ x, Fret b n (bag x 2 * M) (f x)) :
    Fret b n M (fun φ => ∫ᶻ x, f x φ) :=
  ((fret_integral (((LiftsOn.id.snd.pair LiftsOn.id.fst).post l).restrict _)
    (μ := rail) (fun x _ => h x)
    (((bag_lift 2).mul (.const M)).restrict _)).mono bag_pay).eq
    (fun φ => toRail ((LiftsOn.id.pair (.const φ)).post l) (fun x => s x φ))

variable {p : ℝ}

def collect (f : Sheet) (φ : K) := ∫ᶻ x, f x φ

theorem Pour.collect' {f : Sheet} {k} (h : Pour p b n k M f) :
    Fret b n M (collect f) :=
  fret_line h.warp.lifts (fun _ φ nz => by_contra fun a => nz (h.warp.off a φ))
    (fun x => h.dry x 2)

omit [GenericTheory] in
theorem Warp.collect' [RibbonTheory] {f : Sheet} (h : Warp p f) :
    Ribbon p (collect f) := by
  have e : collect f = (fun φ => ∫ᶻ x, f x φ ∂rail) :=
    funext fun φ => toRail (h.strip φ)
      (fun _ nz => by_contra fun a => nz (h.off a φ))
  rw [e]
  exact ribbon_integral (h.lifts.restrict _) (fun x _ => h.ribbon x)

end

/-! ### Duets -/

section
open ZoomCalc Ultra Pack

variable [Zoom] {p q : ℝ}

def board : K × K →ₗ[K] Y where
  toFun a := arr2 a.1 a.2
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem deck {A R : Type} [Reps A R] {U : Set A} {x y : A → K}
    (a : LiftsOn x U) (b : LiftsOn y U) :
    LiftsOn (fun t => arr2 (x t) (y t)) U :=
  (a.pair b).linear board

theorem deck_d (x) {y z : K} (h : z ∈ disc q y) :
    arr2 x z ∈ disc q (arr2 x y) := by
  refine mem_disc.mpr (high_pi_iff.mpr ?_)
  intro i
  fin_cases i
  · exact mem_disc.mp (mem_disc_self (x := x))
  · exact mem_disc.mp h

theorem slit_hol {u : Y → KC} (a : Band q u) (y) (x) :
    Hol (fun t => u (arr2 x t)) (disc q y) :=
  (a.hol _).comp (((Hol.const x).pair .id).linear board) (fun _ => deck_d _)

variable [IntegrationTheory]

theorem sl_int {u v : Y → KC} {r} (a : Band q u) (b : Band r v) (y) :
    IntegrableZ (fun x => pairZ (u (arr2 x y)) (v (arr2 x y))) volumeZ := by
  refine integrableZ_volumeZ.mpr ⟨((deck .id (.const y)).post a.lifts).pairZ
    ((deck .id (.const y)).post b.lifts), -q, fun x nz => ?_⟩
  exact (a.support (arr2 x y) (fun e => nz (by simp [e]))).apply 0

theorem slit_has [ArcTheory] {u v : Y → KC} (a : Band q u) (b : Band q v) (y) :
    HasDifZ (slit u v) y 1 (slit (up u) v y + slit u (up v) y) := by
  refine (hasDifZ_integralZ_hol
    (fun x _ => (slit_hol a y x).bilinear (slit_hol b y x) pairZLinear)
    (fun _ _ => sl_int a b _) (.disc ..) 1).congr_value ?_
  unfold slit
  rw [← integralZ_add]
  refine integralZ_congr' (fun x _ => ?_)
  have D := ((HasDifZ.const (x := y) (v := 1) x).pair .id).linear board
  exact ((D.comp (a.holAt _)).bilinear (D.comp (b.holAt _)) pairZLinear).difZ

variable {u v : Pattern KC}

omit [IntegrationTheory] in
theorem radar {A R : Type} [Reps A R] (h : Web p 0 0 u) (k : Web p q q v)
    {φ x y : A → K} (a : Lifts φ) (b : Lifts x) (c : Lifts y) :
    Lifts (fun t => pairZ (u (φ t) (arr2 (x t) (y t))) (v (φ t) (arr2 (x t) (y t)))) :=
  ((a.pair (deck b c)).post h.lifts).pairZ ((a.pair (deck b c)).post k.lifts)

omit [IntegrationTheory] in
theorem intercept (h : Web p 0 0 u) {φ x y}
    (nz : pairZ (u φ (arr2 x y)) (v φ (arr2 x y)) ≠ 0) :
    Price 0 x ∧ Price 0 y := by
  have t := h.support φ (arr2 x y) (fun e => nz (by simp [e]))
  rw [neg_zero] at t
  exact ⟨t.apply 0, t.apply 1⟩

variable [GenericTheory]

theorem duet_warp (h : Web p 0 0 u) (k : Web p q q v) (a : 0 ≤ p) (e : q ≤ p) :
    Warp p (duet u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y φ t d
    rw [duet, h.periodic _ d, k.periodic _ d, duet]
  · have l : Lifts (fun t : K × K => ∫ᶻ x,
        pairZ (u t.2 (arr2 x t.1)) (v t.2 (arr2 x t.1)) ∂rail) :=
      LiftsOn.integralZ_finite
        ((radar h k LiftsOn.id.fst.snd LiftsOn.id.snd LiftsOn.id.fst.fst).restrict _)
    exact l.congr (fun t _ =>
      (toRail (radar h k (.const t.2) .id (.const t.1)) (fun _ n => (intercept h n).1)).symm)
  · rintro ⟨y, φ⟩
    rw [disc_prod]
    refine hol_integralZ (fun x _ => ?_) (fun t _ => sl_int (h.band _) (k.band _) _)
    have d : Hol (fun t : K × K => (t.2, arr2 x t.1)) (disc p y ×ˢ disc p φ) :=
      Hol.id.snd.pair (((Hol.const x).pair Hol.id.fst).linear board)
    exact ((h.hol φ (arr2 x y)).comp d
      (fun _ t => ⟨t.2, disc_anti a (deck_d _ t.1)⟩)).bilinear
        ((k.hol φ (arr2 x y)).comp d (fun _ t => ⟨t.2, disc_anti e (deck_d _ t.1)⟩))
        pairZLinear
  · intro y z φ
    unfold duet slit
    refine (integralZ_congr' (fun _ _ => by_contra fun n => z (intercept h n).2)).trans ?_
    exact integralZ_zero _

variable {b : Budget}

omit [IntegrationTheory] in
theorem sack_at (z : Y) (i : Fin 2) (d) : sack z d ≲ₖ[b] bag (z i) d := by
  have nz := Cart.size_nonneg z
  exact .of_le (by unfold sack; positivity) (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (size_at z i)) d))

variable [ArcTheory] [Wispy b] [TransferTheory] [FilterTheory] [RibbonTheory]
  {n : ℕ} {M N : K}

theorem Brook.sound (h : Brook p b n M u) (j : Brook p b n N v) (a : 0 ≤ p) :
    Run p b n (M*N) (duet u v) := by
  intro k
  induction k using Nat.strong_induction_on generalizing u v with | h k ih =>
  refine Pour.build (duet_warp h.web j.web a a) ?_ ?_
  · intro y d
    refine fret_line (radar h.web j.web LiftsOn.id.snd LiftsOn.id.fst (.const y))
      (fun _ _ nz => (intercept h.web nz).1) (fun x => ?_)
    refine ((h.note (arr2 x y) 2 0).pair (j.note _ d 0)).mono ?_
    have s : sack (arr2 x y) 2 ≲ₖ[b] bag x 2 := sack_at _ 0 _
    have t : sack (arr2 x y) d ≲ₖ[b] bag y d := sack_at _ 1 _
    kgrow [s, t]
  · intro i l
    exact ((ih i l h.climb j).add (ih i l h j.climb)).eq
      (fun y φ => (slit_has (h.web.band φ) (j.web.band φ) y).difZ)

end

/-! ### A low-regularity estimate

In responding to activation one argument in the slit can have a
larger bandwidth and only low oscillator Sobolev control.
-/

section
open ZoomCalc Ultra Pack

variable [Zoom] {p q r : ℝ}

def toss (x : Y) := arr2 (x 1) (x 0)

theorem toss_orth : KOrth toss := by
  intro x y
  rw [pairZ_pi, pairZ_pi, Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_comm ..

theorem toss_band {u : Y → KC} (h : Band q u) : Band q (fun x => u (toss x)) := by
  refine ⟨(deck (LiftsOn.id.apply 1) (LiftsOn.id.apply 0)).post h.lifts, ?_, ?_⟩
  · intro x nz
    have t := h.support (toss x) nz
    intro i
    fin_cases i
    · exact t 1
    · exact t 0
  · intro x
    have d : Hol id (disc q x) := .id
    refine (h.hol (toss x)).comp
      (((d.apply 1).pair (d.apply 0)).linear board) ?_
    intro z hz
    refine mem_disc.mpr (high_pi_iff.mpr (fun i => ?_))
    have a := high_pi_iff.mp (mem_disc.mp hz)
    fin_cases i
    · exact a 1
    · exact a 0

variable [SobTheory]

theorem vert_norm {u : Y → KC} (a : Band q u) (y) :
    knorm2 (fun x => u (arr2 x y)) ≲ₖ sob 1 u := by
  rw [← sob_orth a.softZ toss_orth]
  exact trace_sob (toss_band a).softZ y

variable [IntegrationTheory]

omit [SobTheory] in
theorem slit_int {u : Y → KC} (a : Band q u) (y) :
    IntegrableZ (fun x => u (arr2 x y)) volumeZ :=
  integrableZ_volumeZ.mpr ⟨(deck .id (.const y)).post a.lifts,
    -q, fun x nz => (a.support (arr2 x y) nz).apply 0⟩

variable [KIPTheory]

theorem slit_bound {u v : Y → KC} (a : Band q u) (b : Band r v) (y) :
    slit u v y ≲ₖ sob 1 u * sob 1 v :=
  (KBound.of_abs_le (((slit_int a y).abs_integralZ_pairZ_le (slit_int b y)).trans
    (le_abs_self _))).trans ((vert_norm a y).mul (vert_norm b y))

/-- Control at Sobolev order k, Lipschitz in longitude if n is positive. -/
structure Wet (p q : ℝ) (n k : ℕ) (u : Pattern KC) : Prop where
  web : Web p q q u
  val (φ) : sob k (u φ) ≲ₖ[thin] 1
  step : 1 ≤ n → ∀ φ ψ, sob k (u φ - u ψ) ≲ₖ[thin] φ-ψ

namespace Wet

variable {n k : ℕ} {u v : Pattern KC}

omit [IntegrationTheory] [KIPTheory] in
theorem cut (h : Wet p q n k u) {i} (l : i ≤ k) : Wet p q n i u :=
  ⟨h.web, fun φ => (KBound.of_le (sob_nonneg ..)
    (sob_mono (h.web.band φ).softZ l)).trans (h.val φ),
    fun t φ ψ => (KBound.of_le (sob_nonneg ..)
      (sob_mono ((h.web.band φ).sub (h.web.band ψ)).softZ l)).trans (h.step t φ ψ)⟩

variable [ArcTheory] [RibbonTheory]

omit [IntegrationTheory] [KIPTheory] in
theorem up' (h : Wet p q n (k+1) u) : Wet p q n k (fun φ => up (u φ)) := by
  have a : knorm (arr2 (0:K) 1) = 1 := by
    rw [knorm, pairZ_pi, Fin.sum_univ_two, pairZ_k, pairZ_k]
    simp
  have s {f : Y → KC} (l : Band q f) : sob k (up f) ≲ₖ[thin] sob (k+1) f := by
    have t := sob_dif l.softZ k (arr2 0 1)
    rw [a, one_mul] at t
    exact t.mono (Budget.base_le _)
  refine ⟨h.web.deriv_y _, fun φ => (s (h.web.band φ)).trans (h.val φ), fun t φ ψ => ?_⟩
  rw [show up (u φ) - up (u ψ) = up (u φ - u ψ) from
    (funext (up_minus (h.web.band φ) (h.web.band ψ) 1)).symm]
  exact (s ((h.web.band φ).sub (h.web.band ψ))).trans (h.step t φ ψ)

end Wet

omit [SobTheory] [IntegrationTheory] [KIPTheory] in
theorem slit_diff (u v w z : Y → KC) (y) :
    slit u v y - slit w z y = slit (u-w) v y + slit w (v-z) y := by
  simp only [slit, Pi.sub_apply, pairZ_sub_left, pairZ_sub_right, integralZ_sub]
  karith

namespace Wet
variable {n k : ℕ} {u v : Pattern KC}

theorem dry (h : Wet p 0 n 1 u) (j : Wet p q n 1 v) (l : n ≤ 1)
    (w : Warp p (duet u v)) : Dry thin n 1 (duet u v) := by
  intro y d
  by_cases t : Price 0 y
  · have pay : 1 ≲ₖ[thin] bag y d * 1 := by unfold bag; kgrow [t]
    refine Fret.mono ⟨(w.ribbon y).lifts,
      fun φ => ((slit_bound (h.web.band φ) (j.web.band φ) y).mono
        (Budget.base_le _)).trans ((h.val φ).mul_left (j.val φ)),
      ?_, fun a => by omega⟩ pay
    intro a x φ
    rw [duet, duet, slit_diff, one_mul]
    have t := h.step a (φ+x) φ
    have s := j.step a (φ+x) φ
    rw [add_sub_cancel_left] at t s
    exact (((slit_bound ((h.web.band _).sub (h.web.band _)) (j.web.band _) _).mono
      (Budget.base_le _)).trans ((t.mul_right (j.val _)))).add
        (((slit_bound (h.web.band _) ((j.web.band _).sub (j.web.band _)) _).mono
          (Budget.base_le _)).trans ((h.val _).mul_left s))
  exact Fret.zero.eq (w.off t)

variable [ArcTheory] [GenericTheory] [RibbonTheory] [TransferTheory] [FilterTheory]

theorem sound (h : Wet p 0 n (k+1) u) (j : Wet p q n (k+1) v)
    (a : 0 ≤ q) (e : q ≤ p) (l : n ≤ 1) :
    Pour p thin n k 1 (duet u v) := by
  induction k using Nat.strong_induction_on generalizing u v with | h k ih =>
  have w := duet_warp h.web j.web (a.trans e) e
  refine Pour.build w ((h.cut (by omega)).dry (j.cut (by omega)) l w) (fun i d => ?_)
  exact ((ih i d (h.up'.cut d) (j.cut (by omega))).add
    (ih i d (h.cut (by omega)) (j.up'.cut d))).eq
      (fun y φ => (slit_has ((h.web.band φ).mono a a) (j.web.band φ) y).difZ)

end Wet

end

/-! ### Vector bounded variation at price zero -/

open ZoomCalc Ultra Pack

variable [Zoom] {p : ℝ}

theorem net_d [ArcTheory] {A I : Type} [AddCommGroup A] [Module K A] [Prices A]
    [Arcs A] [Cart A] {f : K → I → A} {x : K} {r : ℝ}
    (h : ∀ i, Hol (fun t => f t i) (disc p x))
    (v : ∀ t ∈ disc p x, Price r (f t)) :
    HasDifZ f x 1 (fun i => difZ (fun t => f t i) x 1) := by
  intro s
  let m := max (p+1) (s+2*p-r)
  refine ⟨m, fun t ht nz i => ?_⟩
  obtain ⟨q, d⟩ := exists_exact nz
  have mq : m ≤ q := by kgrow [ht, d]
  have pq : p < q := (lt_add_one p).trans_le ((le_max_left ..).trans mq)
  have a := (h i).price_sub_difZ_disc (fun _ y => v _ y i)
    (mem_disc.mpr (by simpa using d.price.high pq) : x+t ∈ disc p x)
    (by simpa using d.price)
  rw [add_sub_cancel_left, (show HolAt (fun t => f t i) x from ⟨_, h i⟩).difZ_eq_smul] at a
  have b := d.inv.price.smul a
  rw [smul_sub, inv_smul_smul₀ nz] at b
  rw [smul_eq_mul, mul_one]
  exact b.mono (by
    have := (le_max_right _ _).trans mq
    linarith only [this])

variable {u : Pattern KC}

section
variable [IntegrationTheory] [GenericTheory]

theorem plane_cost {f : K → Y → K}
    (l : Lifts (Function.uncurry f)) (s : ∀ φ z, f φ z ≠ 0 → Price 0 z)
    (h : ∀ z, Toll thin 1 (fun φ => f φ z)) :
    Price 0 (∫ᶻ φ, ∫ᶻ z, f φ z ∂volumeZ ∂circleZ) := by
  classical
  rw [integralZ_swap (l.restrict _)]
  · have a (z) : Price 0 (∫ᶻ φ, f φ z ∂circleZ) := by kgrow [(h z).avg]
    simpa using price_volumeZ
      (LiftsOn.integralZ_finite (((LiftsOn.id.snd.pair LiftsOn.id.fst).post l).restrict _)) a
      (p := 0) (fun z nz => by_contra fun n => nz (by
        simp_rw [show ∀ φ, f φ z = 0 from fun φ => by_contra fun e => n (s _ _ e)]
        exact integralZ_zero _))
  · have b : BoundSupportZ (fun z : Y => if Price 0 z then (1:ℕ) else 0) :=
      ⟨0, fun z e => by_contra fun n => e (ite_eq_right n)⟩
    obtain ⟨t, ct, _, sub⟩ := b.hasCompactSupport
    rw [volumeZ_set]
    refine ⟨_, circleZ.compact_set.prod ct, fun _ a => ⟨a.1, trivial⟩, ?_⟩
    rintro ⟨φ, z⟩ a nz
    exact ⟨a.1, sub z trivial (by simp [s φ z nz])⟩

variable [KIPTheory]

theorem mass_cost (h : Web p 0 0 u)
    (r : ∀ z, Toll thin 1 (fun φ => (u φ z).re))
    (i : ∀ z, Toll thin 1 (fun φ => (u φ z).im)) :
    Price 0 (∫ᶻ φ, knorm2 (u φ) ∂circleZ) := by
  -- Normalize each slice into an L² ball: this bounds values by
  -- zero-bandwidth, so pairing with u has bounded cost by Fubini.
  let n φ := knorm2 (u φ)
  have l : Lifts n := liftsOn_knorm2 (h.lifts.restrict _) (fun _ _ => h.support _)
  have pos φ : 0 < 1+n φ := add_pos_of_pos_of_nonneg one_pos (knorm2_nonneg _)
  have sm φ : (1+n φ)⁻¹ * n φ ≲ₖ[thin] 1 := by
    kgrow [(KBound.of_le (b := thin) (show 0 ≤ n φ from knorm2_nonneg _)
      (le_add_of_nonneg_left zero_le_one))]
  let g φ := (1+n φ)⁻¹ • u φ
  have lin := ((LiftsOn.const 1).add l).inv (fun _ _ => (pos _).ne')
  have lg : Lifts (Function.uncurry g) := (LiftsOn.id.fst.post lin).smul h.lifts
  have val φ : Price 0 (g φ) := by
    have a : Price 0 (knorm2 (g φ)) := by
      rw [knorm2_smulK, abs_of_pos (inv_pos.mpr (pos _))]
      change Price 0 (_ * n φ)
      kgrow [sm φ]
    have w : Band 0 (g φ) := (h.band φ).const_smul (1+n φ)⁻¹
    simpa using w.price_of_price_knorm2 a
  have toll (z) : Toll thin 1 (fun φ => pairZ (g φ z) (u φ z)) := by
    have x : Lifts (fun φ => g φ z) := (LiftsOn.id.pair (.const z)).post lg
    have a φ : (g φ z).re ≲ₖ[thin] 1 := by kgrow [(val φ z).1]
    have c φ : (g φ z).im ≲ₖ[thin] 1 := by kgrow [(val φ z).2]
    simp only [pairZ_kc]
    simpa only [one_mul] using! ((r z).mul x.re a).add ((i z).mul x.im c)
  have e : Price 0 (∫ᶻ φ, (1+n φ)⁻¹ * n φ ∂circleZ) := by
    kgrow [glow (lin.mul l) sm]
  have t := (plane_cost (f := fun φ z => pairZ (g φ z) (u φ z))
    (lg.pairZ h.lifts) (fun φ z nz => by
    simpa using h.support φ z (fun c => nz (by rw [c]; simp))) toll).add e
  rw [← integralZ_add] at t
  convert t using 1
  refine integralZ_congr' (fun φ _ => ?_)
  simp only [g, Pi.smul_apply, pairZ_smul_left, integralZ_const_mul]
  rw [← (h.band φ).integrableZ.knorm2_sq]
  change n φ = (1+n φ)⁻¹ * n φ ^ 2 + _
  karith [inv_mul_cancel₀ (pos φ).ne' * (n φ)]

def peal (u : Pattern KC) (φ) := difZ u φ 1

end

variable [ArcTheory] [RibbonTheory]

theorem peal_eq (h : Web p 0 0 u) :
    peal u = fun φ z => difZ (fun t => u t z) φ 1 := by
  obtain ⟨_, v⟩ := h.exists_web_price
  exact funext fun φ => (net_d (fun z => (h.ribbon z).hol φ) (fun t _ => v t)).difZ

theorem peal_web (h : Web p 0 0 u) : Web p 0 0 (peal u) :=
  peal_eq h ▸ h.deriv_ψ

theorem peal_lin (h : Web p 0 0 u) (L : KC →ₗ[K] K) (z) :
    (fun φ => L (peal u φ z)) = slope (fun φ => L (u φ z)) := by
  rw [peal_eq h]
  exact (funext (fun φ => (((h.ribbon z).holAt φ).hasDifZ 1 |>.linear L).difZ)).symm

theorem peal_toll [IntegrationTheory] [GenericTheory] [ElemTheory] (h : Web p 0 0 u) (L : KC →ₗ[K] K) (z)
    (f : Fret thin 2 1 (fun φ => L (u φ z))) :
    Toll thin 1 (fun φ => L (peal (peal u) φ z)) := by
  have r := (h.ribbon z).linear L
  rw [peal_lin (peal_web h), peal_lin h]
  exact ⟨(rslope (rslope r)).lifts, f.bend' r le_rfl⟩

theorem peal_speed [IntegrationTheory] (h : Web p 0 0 u) (L : KC →ₗ[K] K) (φ z)
    (f : Fret thin 2 1 (fun φ => L (u φ z))) :
    Price 0 (L (peal u φ z)) := by
  rw [congrFun (peal_lin h L z) φ]
  kgrow [f.speed' ((h.ribbon z).linear L) (by decide) φ]

variable [IntegrationTheory] [GenericTheory] [KIPTheory]

theorem Brook.mass [ElemTheory] (h : Brook p thin 2 1 u) :
    Price 0 u ∧
    (∀ φ, Price 0 (knorm2 (peal u φ))) ∧
    Price 0 (∫ᶻ φ, knorm2 (peal (peal u) φ) ∂circleZ) := by
  have v := peal_web h.web
  refine ⟨fun φ z => ⟨?_, ?_⟩, fun φ => ?_, mass_cost (peal_web v)
    (fun z => peal_toll h.web KC.reₗ z (h.chime z).re)
    (fun z => peal_toll h.web KC.imₗ z (h.chime z).im)⟩
  · kgrow [(h.chime z).re.val φ]
  · kgrow [(h.chime z).im.val φ]
  · have a : Price 0 (peal u φ) := fun z =>
      ⟨peal_speed h.web KC.reₗ _ z (h.chime z).re, peal_speed h.web KC.imₗ _ z (h.chime z).im⟩
    simpa using (v.band φ).price_knorm2 a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
