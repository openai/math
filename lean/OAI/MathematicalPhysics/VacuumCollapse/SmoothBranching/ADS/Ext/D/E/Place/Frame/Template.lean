module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorDEPlaceChirpEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Meridian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Formal templates and assembly

F §§D1–2. The actual Penrose metrics, made analytic in dilation; a polynomial
template description of dilation coefficients and estimates for them.

Completes the construction for `FrameTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped RealArith
open ZoomCalc T.Glide Glass
open scoped FastAdd Matrix

/-!
# Universal dilation series

Calculus for template coefficients. A `Known` number is a polynomial
in germ data and XS, with a degree bound in the latter. A `Script`
is an actual holomorphic function of the dilation parameter whose
coefficients are known, with this degree bound growing by one per order.
-/

section

open MvPolynomial

structure Face [Zoom] where
  s : Salon
  ok : s.OK
  lam : K
  q : V
  patch_mem : q ∈ patch

namespace Face
variable [Zoom] (a : Face)

abbrev disc := ZoomCalc.disc (10000*a.s.w) (0 : K)
abbrev germ := a.s.tc.germ a.s.b a.lam
abbrev read : XS Recipe →+* K :=
  (eval (xs a.q)).comp (map (aeval a.germ).toRingHom)

end Face

def Known (d : ℕ) (f : ∀ [Zoom], Face → K) : Prop :=
  ∃ p : XS Recipe, p.totalDegree ≤ d ∧ ∀ [Zoom] (a : Face), a.read p = f a

namespace Known

variable {f g : ∀ [Zoom], Face → K} {d d' : ℕ}

lemma congr (hf : Known d f) (h : ∀ [Zoom] (a : Face), f a = g a) : Known d g := by
  obtain ⟨p,hp,e⟩ := hf
  exact ⟨p,hp,fun a => (e a).trans (h a)⟩

lemma mono (hf : Known d f) (h : d ≤ d') : Known d' f :=
  let ⟨p,hp,e⟩ := hf
  ⟨p,hp.trans h,e⟩

lemma add (hf : Known d f) (hg : Known d g) : Known d (fun a => f a + g a) :=
  let ⟨p,hp,ep⟩ := hf
  let ⟨q,hq,eq⟩ := hg
  ⟨p+q,(totalDegree_add ..).trans (max_le hp hq), fun a => by rw [map_add, ep, eq]⟩

lemma mul (hf : Known d f) (hg : Known d' g) : Known (d+d') (fun a => f a * g a) :=
  let ⟨p,hp,ep⟩ := hf
  let ⟨q,hq,eq⟩ := hg
  ⟨p*q,(totalDegree_mul ..).trans (add_le_add hp hq), fun a => by rw [map_mul, ep, eq]⟩

lemma neg (hf : Known d f) : Known d (fun a => - f a) :=
  let ⟨p,hp,e⟩ := hf
  ⟨-p,by rwa [totalDegree_neg], fun a => by rw [map_neg, e]⟩

lemma sub (hf : Known d f) (hg : Known d g) : Known d (fun a => f a - g a) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma seed (c : Recipe) : Known 0 (fun a => aeval a.germ c) :=
  ⟨C c,(totalDegree_C _).le, fun _ => by rw [Face.read,RingHom.comp_apply,map_C,eval_C];rfl⟩

lemma real (c : ℝ) : Known 0 (fun _ => algebraMap ℝ K c) :=
  (seed (C c)).congr fun _ => by rw [aeval_C]

lemma zero : Known d (fun _ => 0) :=
  ⟨0,by simp, fun _ => map_zero _⟩

lemma one : Known d (fun _ => 1) :=
  ⟨1,by simp, fun _ => map_one _⟩

lemma sum {ι : Type} {s : Finset ι} {u : ∀ [Zoom], Face → ι → K}
    (h : ∀ i ∈ s, Known d (fun a => u a i)) :
    Known d (fun a => ∑ i ∈ s, u a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr fun _ => (Finset.sum_empty).symm
  | @insert i s hi ih =>
    exact ((h i (Finset.mem_insert_self ..)).add (ih
      (fun _ hi => h _ (Finset.mem_insert_of_mem hi)))).congr fun _ => (Finset.sum_insert hi).symm

lemma var (v : Touch.GermVar) : Known 0 (fun a => a.germ v) :=
  (seed (X v)).congr fun _ => by rw [aeval_X]

lemma coord (i : Fin 2) : Known 1 (fun a => xs a.q i) :=
  ⟨X i,(totalDegree_X _).le, fun _ => by simp [Face.read]⟩

end Known

structure Script (d : ℕ) (f : ∀ [Zoom], Face → K → K) : Prop where
  hol [Zoom] (a : Face) : Hol (f a) a.disc
  known (n : ℕ) : Known (d+n) (fun a => Cal.coeff n (f a) 0)

namespace Script

variable {d d' : ℕ} {f g : ∀ [Zoom], Face → K → K}

lemma nice [Zoom] (hf : Script d f) (a : Face) : Cal.niceAt (f a) 0 :=
  Cal.niceAt_zoom.mpr ((hf.hol a).at_disc mem_disc_self)

lemma congr (hf : Script d f) (e : ∀ [Zoom] (a : Face) (t), f a t = g a t) :
    Script d g :=
  (show @f = @g by funext _ a t; exact e a t) ▸ hf

lemma mono (hf : Script d f) (h : d ≤ d') : Script d' f :=
  ⟨hf.hol,fun n => (hf.known n).mono (by omega)⟩

variable [Cal.ZoomTheory]

lemma const {c : ∀ [Zoom], Face → K} (hc : Known d c) : Script d (fun a _ => c a) := by
  refine ⟨fun a => .const (c a),?_⟩
  rintro (_|n)
  · exact hc.congr fun _ => by rw [Cal.coeff_zero]
  · exact Known.zero.congr fun _ => (Cal.coeff_succ_const ..).symm

lemma real (c : ℝ) : Script 0 (fun _ _ => algebraMap ℝ K c) := const (.real c)

lemma zero : Script d (fun _ _ => 0) := const .zero

lemma one : Script 0 (fun _ _ => 1) := const .one

lemma add (hf : Script d f) (hg : Script d g) : Script d (fun a t => f a t + g a t) :=
  ⟨fun a => (hf.hol a).add (hg.hol a), fun n => ((hf.known n).add (hg.known n)).congr
    fun a => (Cal.coeff_add (hf.nice a) (hg.nice a) n).symm⟩

lemma neg (hf : Script d f) : Script d (fun a t => -f a t) :=
  ⟨fun a => (hf.hol a).neg, fun n => (hf.known n).neg.congr
    fun a => (Cal.coeff_neg (hf.nice a) n).symm⟩

lemma sub (hf : Script d f) (hg : Script d g) : Script d (fun a t => f a t - g a t) :=
  (hf.add hg.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

lemma mul (hf : Script d f) (hg : Script d' g) : Script (d+d') (fun a t => f a t * g a t) := by
  refine ⟨fun a => (hf.hol a).mul (hg.hol a), fun n => Known.congr ?_
    (fun a => (Cal.coeff_mul (hf.nice a) (hg.nice a) n).symm)⟩
  apply Known.sum
  intro ij h
  rw [Finset.mem_antidiagonal] at h
  exact ((hf.known ij.1).mul (hg.known ij.2)).mono (by omega)

lemma sum {ι : Type} [Fintype ι] {u : ∀ [Zoom], Face → K → ι → K}
    (h : ∀ i, Script d (fun a t => u a t i)) : Script d (fun a t => ∑ i, u a t i) :=
  ⟨fun a => Hol.sum fun i _ => (h i).hol a, fun n => Known.congr
    (Known.sum fun i _ => (h i).known n)
    (fun a => (Cal.coeff_sum (u := u a) (fun i => (h i).nice a) n).symm)⟩

lemma pow (hf : Script d f) (n : ℕ) : Script (n*d) (fun a t => f a t ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact one.congr fun _ _ => (pow_zero _).symm
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih.mul hf).congr fun _ _ => (pow_succ ..).symm

lemma advance (hf : Script d f) (m : ℕ) (hm : d ≤ m) :
    Script 0 (fun a t => t ^ m * f a t) := by
  refine ⟨fun a => (Hol.id.pow m).mul (hf.hol a), fun n => ?_⟩
  refine Known.congr ?_ (fun a => (Cal.coeff_pow_smul (hf.nice a) n m).symm)
  by_cases h : m ≤ n
  · simp only [ite_eq_left h]
    exact (hf.known _).mono (by omega)
  · simp only [ite_eq_right h]
    exact .zero

lemma time (m : ℕ) : Script 0 (fun _ t => t^m) :=
  (one.advance m (Nat.zero_le _)).congr fun _ _ => mul_one _

lemma two : Script 0 (fun _ _ => 2) := (real 2).congr fun _ _ => by simp only [map_ofNat]

lemma three : Script 0 (fun _ _ => 3) := (real 3).congr fun _ _ => by simp only [map_ofNat]

lemma four : Script 0 (fun _ _ => 4) := (real 4).congr fun _ _ => by simp only [map_ofNat]

lemma ih2 : Script 0 (fun _ _ => 2⁻¹) := (real 2⁻¹).congr fun _ _ => by rw [map_inv₀,map_ofNat]

lemma div2 (hf : Script d f) : Script d (fun a t => f a t / 2) :=
  (hf.mul ih2).congr fun _ _ => (div_eq_mul_inv ..).symm

lemma div6 (hf : Script d f) : Script d (fun a t => f a t / 6) :=
  (hf.mul (real 6⁻¹)).congr fun _ _ => by rw [map_inv₀,map_ofNat,div_eq_mul_inv]

lemma prod {ι : Type} (s : Finset ι) {u : ∀ [Zoom], Face → K → ι → K}
    (h : ∀ i, Script 0 (fun a t => u a t i)) :
    Script 0 (fun a t => ∏ i ∈ s, u a t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one.congr fun _ _ => Finset.prod_empty.symm
  | @insert i s hi ih => exact ((h i).mul ih).congr fun _ _ => (Finset.prod_insert hi).symm

omit [Cal.ZoomTheory] in
lemma dot [ArcTheory] (hf : Script d f) : Script (d+1) (fun a => Cal.dot (f a)) :=
  ⟨fun a => (hf.hol a).hol_difZ_const (WideZ.disc ..) 1,
    fun n => (((Known.real ((n:ℝ)+1)).mul (hf.known (n+1))).mono (by omega)).congr
      fun _ => by rw [map_add,map_natCast,map_one,Cal.coeff_dot]⟩

end Script

section
variable [Zoom]

lemma sum_e (v : V) : ∑ i, v i • e i = v := by
  funext i
  simp [Finset.sum_apply,e,Pi.single_apply]

namespace Face
variable [ArcTheory] (a : Face) (i j : I) {n : ℕ}

abbrev jet (v : Fin n → I) (x : V) := iterZ n (fun z => a.s.g z i j) x (fun k => e (v k))

lemma jet_hol (v : Fin n → I) : Hol (a.jet i j v) a.s.floor :=
  (a.ok.hol_g.entryZ i j).hol_iterZ_const (WideZ.disc ..) n _

lemma expand (n : ℕ) (v : V) :
    iterZ n a.s.g 0 (fun _ => v) i j =
    ∑ y : Fin n → I, (∏ k, v (y k)) * a.jet i j y 0 := by
  let l : Mat →ₗ[K] K := ⟨⟨(· i j),fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h := (a.ok.hol_g.entryZ i j).at_disc mem_disc_self
  refine (a.ok.at_g.iterZ_linear l n _).symm.trans ?_
  have m := (h.iterZMultilinear n).map_sum (fun _ k => v k • e k)
  rw [sum_e] at m
  exact m.trans (Finset.sum_congr rfl fun y _ => h.iterZ_dir_smul (v ∘ y) (e ∘ y))

lemma partial_jet (v : Fin n → I) {x : V} (hx : x ∈ a.s.floor) (w : V) :
    difZ (a.jet i j v) x w = ∑ k, w k * a.jet i j (Fin.cons k v) x := by
  have h := (a.jet_hol i j v).at_disc hx
  conv => lhs; arg 3; rw [← sum_e w]
  rw [h.difZ_dir_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h.difZ_dir_smul]
  simp [jet,iterZ_succ]

variable {p : K → V} (hp : Hol p a.disc) (hm : Set.MapsTo p a.disc a.s.floor)
include hp hm

lemma chain [Cal.ZoomTheory] (v : Fin n → I) (m : ℕ) :
    Cal.coeff (m+1) (fun t => a.jet i j v (p t)) 0 =
    (∑ k, ∑ r ∈ Finset.antidiagonal m,
      Cal.coeff r.1 (Cal.dot fun t => p t k) 0 *
      Cal.coeff r.2 (fun t => a.jet i j (Fin.cons k v) (p t)) 0) *
      ((m:K)+1)⁻¹ := by
  let J {n : ℕ} (u : Fin n → I) (t : K) := a.jet i j u (p t)
  let P (t : K) (k) := Cal.dot (fun t => p t k) t * J (Fin.cons k v) t
  have nj {n : ℕ} (u : Fin n → I) : Cal.niceAt (J u) 0 :=
    Cal.niceAt_zoom.mpr (((a.jet_hol i j u).comp hp hm).at_disc mem_disc_self)
  have nd (k) : Cal.niceAt (Cal.dot fun t => p t k) 0 :=
    (Cal.niceAt_zoom.mpr ((hp.apply k).at_disc mem_disc_self)).diff
  have chain : Cal.dot (J v) =ᶠ[Cal.hoodAt 0] fun t => ∑ k, P t k := by
    rw [Cal.hoodAt_zoom]
    filter_upwards [disc_mem_nhdsZ (10000*a.s.w)] with t ht
    have ht' := hp.at_disc ht
    refine (((a.jet_hol i j v).at_disc (hm ht)).difZ_comp ht' 1).trans ?_
    rw [partial_jet a i j v (hm ht)]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (ht'.difZ_apply k 1).symm
  change Cal.coeff _ (J v) 0 = _
  rw [Cal.coeff_succ,div_eq_mul_inv,Cal.coeff_congr (nj v).diff chain,
    Cal.coeff_sum (u := P) (fun k => (nd k).mul (nj _))]
  exact congrArg (· * _) (Finset.sum_congr rfl fun k _ => Cal.coeff_mul (nd k) (nj _) m)

end Face
end

lemma Known.jet {n : ℕ} (v : Fin n → I) (i j) : Known 0 (fun a => a.jet i j v 0) :=
  Known.var (some (⟨n,v⟩,i,j))

variable [ArcTheory] [Cal.ZoomTheory]

lemma Script.iter {v : ∀ [Zoom], Face → K → V}
    (hv : ∀ k, Script 0 (fun a t => v a t k)) (i j : I) (n : ℕ) :
    Script 0 (fun a t => iterZ n a.s.g 0 (fun _ => v a t) i j) := by
  refine Script.congr ?_ (fun a t => (a.expand i j n (v a t)).symm)
  exact Script.sum fun y => (Script.prod _ (fun k => hv (y k))).mul (.const (.jet y i j))

lemma Script.dif {v : ∀ [Zoom], Face → K → V}
    (hv : ∀ k, Script 0 (fun a t => v a t k)) (i j : I) :
    Script 0 (fun a t => difZ a.s.g 0 (v a t) i j) :=
  (Script.iter hv i j 1).congr fun _ _ => by rw [iterZ_one]

lemma Script.second {v : ∀ [Zoom], Face → K → V}
    (hv : ∀ k, Script 0 (fun a t => v a t k)) (i j : I) :
    Script 0 (fun a t => half a.s.g (v a t) i j) :=
  (ih2.mul (Script.iter hv i j 2)).congr fun _ _ => by
    rw [iterZ_succ 1]
    simp only [iterZ_one]
    rfl

lemma Script.path {p : ∀ [Zoom], Face → K → V}
    (hp : ∀ k, Script 0 (fun a t => p a t k))
    (hm : ∀ [Zoom] (a : Face), Set.MapsTo (p a) a.disc a.s.floor)
    (hz : ∀ [Zoom] (a : Face), p a 0 = 0) (i j : I) :
    Script 0 (fun a t => a.s.g (p a t) i j) := by
  have hol [Zoom] (a : Face) : Hol (p a) a.disc := fun _ h m k => (hp k).hol a h m
  suffices ∀ m {n} (v : Fin n → I),
      Known m (fun a => Cal.coeff m (fun t => a.jet i j v (p a t)) 0) by
    refine ⟨fun a => (a.ok.hol_g.entryZ i j).comp (hol a) (hm a), fun m => ?_⟩
    simpa only [Face.jet,iterZ_zero,zero_add] using (this m Fin.elim0)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n v
    cases m with
    | zero =>
      exact (Known.jet v i j).congr fun _ => by rw [Cal.coeff_zero,hz]
    | succ m =>
      refine Known.congr ?_ (fun a => (a.chain i j (hol a) (hm a) v m).symm)
      have inv : Known 0 (fun _ => ((m:K)+1)⁻¹) :=
        (Known.real (((m:ℝ)+1)⁻¹)).congr fun _ => by rw [map_inv₀,map_add,map_one,map_natCast]
      refine Known.mul (d := m+1) (Known.sum fun k _ => Known.sum ?_) inv
      intro r hr
      rw [Finset.mem_antidiagonal] at hr
      exact (((hp k).dot.known r.1).mul (ih r.2 (by omega) _)).mono (by omega)

end

/-!
# Unscaled metric as a script

`block` is metric times the tenth power of dilation parameter.
It is script of degree zero.
-/

section

def middle (n : ℕ) := ((Finset.antidiagonal n).erase (0,n)).erase (n,0)

section
variable [Zoom]

lemma yaw_zero : yaw 0 = 1 := by simp [yaw,pitch,K.sqrt_one]

namespace Face
variable (a : Face)

lemma ride_of_exact {t : K} {p : ℝ} (ht : t ∈ a.disc) (he : ExactPrice p t) :
    a.s.Ride t (5*p) := by
  rw [mem_disc, sub_zero] at ht
  refine ⟨a.ok,a.ok.w0,by rarith [ht.lt he.low],?_⟩
  rwa [show 5*p/5=p by rarith]

lemma ride {t : K} (ht : t ∈ a.disc) (ne : t ≠ 0) : ∃ d, a.s.Ride t d :=
  let ⟨_,he⟩ := exists_exact ne
  ⟨_,a.ride_of_exact ht he⟩

variable [ElemTheory]

lemma yaw_hol : Hol yaw a.disc := by
  refine (hol_sqrt ExactPrice.one.low).comp
    ((Hol.const 1).sub ((Hol.id.pow 2).pow 2)) (fun t ht => ?_)
  rw [mem_disc]
  rw [mem_disc,sub_zero] at ht
  simpa [pitch] using (((ht.mono (show 0 ≤ _ by rarith [a.ok.w0])).pow (by decide : 0 < 2)).pow
    (by decide : 0 < 2)).neg

include a in
lemma yaw_rec [Cal.ZoomTheory] {n : ℕ} (hn : n ≠ 0) :
    Cal.coeff n yaw 0 =
      (Cal.coeff n (fun t => 1 - pitch t ^ 2) 0 -
      ∑ p ∈ middle n, Cal.coeff p.1 yaw 0 * Cal.coeff p.2 yaw 0) * 2⁻¹ := by
  have e : (fun t => yaw t * yaw t) =ᶠ[Cal.hoodAt 0] fun t => 1 - pitch t ^ 2 := by
    rw [Cal.hoodAt_zoom]
    filter_upwards [disc_mem_nhdsZ (10000*a.s.w)] with t ht
    by_cases hz : t = 0
    · simp [hz, yaw_zero, pitch]
    · obtain ⟨d,h⟩ := a.ride ht hz
      rw [← sq,h.square_yaw]
  have h := Cal.niceAt_zoom.mpr (a.yaw_hol.at_disc mem_disc_self)
  have m : (0,n) ∈ Finset.antidiagonal n := by simp
  have m' : (n,0) ∈ (Finset.antidiagonal n).erase (0,n) := by simp [hn]
  rw [← Cal.coeff_congr (h.mul h) e, Cal.coeff_mul h h,
    ← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ _ m', Cal.coeff_zero,yaw_zero]
  unfold middle
  ring

end Face
end

namespace Script
variable [Cal.ZoomTheory]

lemma ofYaw [ElemTheory] : Script 0 (fun _ => yaw) := by
  refine ⟨fun a => a.yaw_hol,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; exact Known.one.congr fun _ => by rw [Cal.coeff_zero,yaw_zero]
    refine Known.congr ?_ (fun a => (a.yaw_rec hn).symm)
    have inv : Known 0 (fun _ => 2⁻¹) :=
      (Known.real 2⁻¹).congr fun _ => by rw [map_inv₀,map_ofNat]
    have top : Script 0 (fun _ t => 1 - pitch t ^ 2) := one.sub ((time 2).pow 2)
    refine ((top.known n).sub (Known.sum ?_)).mul inv
    rintro ⟨i,j⟩ hj
    simp only [middle,Finset.mem_erase,Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hj
    exact ((ih i (by omega)).mul (ih j (by omega))).mono (by omega)

abbrev Vec (d : ℕ) (f : ∀ [Zoom], Face → K → V) :=
  ∀ i, Script d (fun a t => f a t i)

abbrev Tensor (f : ∀ [Zoom], Face → K → Mat) :=
  ∀ i j, Script 0 (fun a t => f a t i j)

variable {d d' : ℕ} {v z : ∀ [Zoom], Face → K → V} {f : ∀ [Zoom], Face → K → K}
  {m : ∀ [Zoom], Face → K → Mat}

lemma Vec.add (hv : Vec d v) (hz : Vec d z) : Vec d (fun a t => v a t + z a t) :=
  fun i => (hv i).add (hz i)

omit [Cal.ZoomTheory] in
lemma Vec.mono (hv : Vec d v) (h : d ≤ d') : Vec d' v :=
  fun i => (hv i).mono h

lemma smul (hf : Script d f) (hv : Vec d' v) : Vec (d+d') (fun a t => f a t • v a t) :=
  fun i => hf.mul (hv i)

lemma scale (hv : Vec d v) (h : d ≤ 5) : Vec 0 (fun a t => D₅ t • v a t) :=
  fun i => (hv i).advance 5 h

lemma Tensor.mulVec (hm : Tensor m) (hv : Vec 0 v) : Vec 0 (fun a t => m a t *ᵥ v a t) :=
  fun i => Script.sum fun j => (hm i j).mul (hv j)

lemma Tensor.pair (hm : Tensor m) (hv : Vec 0 v) (hz : Vec 0 z) :
    Script 0 (fun a t => pair (m a t) (v a t) (z a t)) :=
  Script.sum fun i => (hv i).mul (hm.mulVec hz i)

lemma basis (i) : Vec 0 (fun _ _ => e i) := by
  intro j
  by_cases h : j = i
  · exact one.congr fun _ _ => by simp [e,h]
  · exact zero.congr fun _ _ => by simp [e,h]

lemma eta : Tensor (fun _ _ => η) := by
  intro i j
  unfold η keta
  by_cases h : i = j
  · subst j
    by_cases g : i.val = 0
    · exact one.neg.congr fun _ _ => by simp only [Matrix.diagonal_apply_eq, ite_eq_left g]
    · exact one.congr fun _ _ => by simp only [Matrix.diagonal_apply_eq, ite_eq_right g]
  · exact zero.congr fun _ _ => by simp only [Matrix.diagonal_apply_ne _ h]

lemma x : Script 1 (fun a _ => a.q 2) := const (.coord 0)
lemma s : Script 1 (fun a _ => a.q 3) := const (.coord 1)

lemma ofScreen : Vec 0 (fun _ => screen) := by
  intro i
  fin_cases i
  · exact (time 2).neg
  · exact one
  · exact zero
  · exact zero

variable [ElemTheory]

lemma ofRay : Vec 0 (fun _ => ray) := by
  intro i
  fin_cases i
  · exact one
  · exact (time 2).neg
  · exact zero
  · exact ofYaw

variable [ArcTheory]

lemma rate : Tensor (fun a t => difZ a.s.g 0 (ray t)) := dif ofRay

omit [ElemTheory] in
lemma axis (k) : Tensor (fun a _ => difZ a.s.g 0 (e k)) := dif (basis k)

lemma cross : Script 0 (fun a => a.s.cross) := ((axis 2).pair ofRay ofRay).div2

lemma acc : Vec 0 (fun a => a.s.acc) := by
  have inv : Tensor (fun a _ => (a.s.g 0)⁻¹) :=
    fun i j => (eta i j).congr fun a _ => by simp only [a.ok.std,η_inv]
  unfold Salon.acc connection
  refine ih2.neg.smul (inv.mulVec fun i => ?_)
  exact (rate.mulVec ofRay i).sub (((axis i).pair ofRay ofRay).div2)

lemma cube : Script 0 (fun a => a.s.cube) :=
  have ha : Tensor (fun a t => difZ a.s.g 0 (a.s.acc t) + half a.s.g (ray t)) :=
    fun i j => (dif acc i j).add (second ofRay i j)
  (((ha.pair ofRay ofRay).add (two.mul ((rate.pair ofRay acc).add
    (rate.pair acc ofRay)))).add (four.mul (eta.pair acc acc))).div6

lemma lateral : Vec 1 (fun a t => a.s.lateral t a.q) := (s.mul cross).smul (basis 0)

lemma head : Vec 1 (fun a t => a.s.head t a.q) := (two.mul s).smul acc

lemma tip : Vec 2 (fun a t => a.s.tip t a.q) :=
  (((x.mul cross).mono (by decide : 1+0 ≤ 2)).add ((three.mul (s.pow 2)).mul cube)).smul (basis 0)

lemma Y (i) : Vec 0 (fun a t => a.s.Y t a.q (D₅ t) i) := by
  fin_cases i
  · exact basis 0
  · exact ofScreen
  · exact (basis 2).add (scale lateral (by decide))
  · exact ofRay.add (scale (head.add ((scale tip (by decide)).mono (by decide))) (by decide))

lemma secondTerm : Vec 2 (fun a t => a.s.W₂ t a.q) :=
  ((s.pow 2).smul acc).add ((x.smul (basis 2)).mono (by decide))

lemma thirdTerm : Vec 3 (fun a t => a.s.W₃ t a.q) :=
  ((((s.mul x).mul cross).mono (by decide : 1+1+0 ≤ 3)).add ((s.pow 3).mul cube)).smul (basis 0)

lemma centerline : Vec 0 (fun a t => a.s.path t a.q) :=
  have h := scale (secondTerm.add ((scale thirdTerm (by decide)).mono (by decide))) (by decide)
  scale ((s.smul ofRay).add (h.mono (by decide))) (by decide)

lemma moving : Tensor (fun a t => a.s.g (a.s.path t a.q)) := by
  have hz [Zoom] (a : Face) : a.s.path 0 a.q = 0 := by simp [Salon.path,Salon.W,D₅]
  refine Script.path centerline ?_ hz
  intro _ a t ht
  by_cases he : t = 0
  · simp only [he,hz]
    exact mem_disc_self
  obtain ⟨_,h⟩ := a.ride ht he
  exact h.path_in a.patch_mem

lemma gram (i j) : Script 0 (fun a t => a.s.gram t a.q i j (D₅ t)) :=
  moving.pair (Y i) (Y j)

end Script

namespace Face
section
variable [Zoom]

def slot (t : K) : V := ![D₅ t ^ 2, D₅ t, D₅ t, 1]

def block (a : Face) (i j : I) (t : K) :=
  slot t i * slot t j * a.s.gram t a.q i j (D₅ t)

lemma slot_eq {t : K} (ne : t ≠ 0) : slot t = D₅ t • Salon.factor (D₅ t) := by
  funext i
  fin_cases i <;> simp [slot,Salon.factor,sq,D₅,ne]

lemma block_eq {t : K} (ne : t ≠ 0) (a : Face) (i j) :
    a.block i j t = t^10 * a.s.paper t a.q i j := by
  rw [block,slot_eq ne,Salon.paper,Matrix.of_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,show t^10 = D₅ t ^ 2 by rw [D₅, ←pow_mul]]
  ring

end

open Script

lemma slot_script [Cal.ZoomTheory] : Vec 0 (fun _ => slot) := by
  intro i
  fin_cases i
  · exact (time 5).pow 2
  · exact time 5
  · exact time 5
  · exact one

lemma block_script [ArcTheory] [ElemTheory] [Cal.ZoomTheory] (i j) :
    Script 0 (fun a => a.block i j) :=
  ((slot_script i).mul (slot_script j)).mul (gram i j)

end Face
end

/-!
# The metric and cometric as analytic functions of dilation
-/

section

section
variable [Zoom]

open Filter
variable [ArcTheory]

section

variable {r : ℝ} {f g : K → K}

lemma punct_limit (hf : Hol f (disc r 0)) : LimZ (puncturedZ 0) f (f 0) :=
  LimZ.punctured.cont (hf.at_disc mem_disc_self).contAtZ

lemma across (hf : Hol f (disc r 0)) (hg : LimZ (puncturedZ 0) g (g 0))
    (e : ∀ t, t ≠ 0 → f t = g t) : f = g := by
  funext t
  by_cases ne : t = 0
  · subst t
    exact ((punct_limit hf).congr (eventually_ne_puncturedZ.mono (fun t => e t))).uniq hg
  exact e t ne

lemma cancel (hf : Hol (fun t => t * f t) (disc r 0))
    (hc : LimZ (puncturedZ 0) f (f 0)) : Hol f (disc r 0) := by
  let a := mon r
  let k (t : K) := a*t * f (a*t)
  let h (t : K) := a⁻¹ * shiftZ k (a⁻¹*t)
  have ha := ExactPrice.mon r
  have hh : Hol h (disc r 0) := by
    refine (Hol.const _).mul (hf.arc_scaled.shift.hol.comp ((Hol.const _).mul .id)
      (fun t ht => mem_delta.mpr ?_))
    rw [mem_disc,sub_zero] at ht
    simpa using ha.inv.price.mul_high ht
  refine (across hh hc ?_) ▸ hh
  intro t ne
  apply mul_left_cancel₀ ne
  unfold h
  rw [←mul_assoc,mul_comm t,←smul_eq_mul,smul_shiftZ]
  simp [k,a,mul_inv_cancel_left₀ ha.ne_zero]

lemma limit_time {f : K → K} (hc : LimZ (puncturedZ 0) f (f 0)) (n : ℕ) :
    LimZ (puncturedZ 0) (fun t => t ^ n * f t) (0 ^ n * f 0) :=
  (punct_limit (r := 0) (Hol.id.pow n)).mul hc

lemma cancel_pow (hc : LimZ (puncturedZ 0) f (f 0)) (n : ℕ)
    (hf : Hol (fun t => t ^ n * f t) (disc r 0)) : Hol f (disc r 0) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    exact ih (cancel (by simpa only [pow_succ',mul_assoc] using hf) (limit_time hc n))

end

namespace Face
variable (a : Face)

/-- Extended metric through dilation zero. -/
def front (t : K) := if t = 0 then plane else a.s.paper t a.q
def rear (t : K) := (a.front t)⁻¹

omit [ArcTheory] in
lemma zero : a.front 0 = plane := ite_eq_left rfl

variable [PocketTheory]

lemma diff {t : K} {p : ℝ} (hp : 10000*a.s.w < p) (ht : Price p t) :
    Price (4*p) (a.front t - plane) := by
  unfold front
  split
  · rw [sub_self]; exact .zero
  · rename_i ne
    obtain ⟨q,he⟩ := exists_exact ne
    have h := a.ride_of_exact (by rw [mem_disc,sub_zero]; exact ht.high hp) he
    exact (h.flat a.patch_mem).mono (by rarith [ht.le he.low])

section
omit [ArcTheory] [PocketTheory]

lemma plane_sq : (plane : Mat) * plane = 1 := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [plane]

lemma plane_price : Price 0 (plane : Mat) :=
  price_matrix_iff.mpr fun i j => by
    fin_cases i <;> fin_cases j <;>
      first | exact Price.zero | exact Price.one | exact Price.one.neg

lemma rear_zero : a.rear 0 = plane := by
  rw [rear,a.zero]
  exact Matrix.inv_eq_right_inv plane_sq

end

lemma tight {t} (ht : t ∈ a.disc) : Tight (a.front t) := by
  rw [mem_disc,sub_zero] at ht
  obtain ⟨p,hp,he⟩ := ht
  exact (Tight.of_left plane_price plane_price plane_sq).perturb
    ((a.diff hp he).high (by rarith [hp,a.ok.w0]))

lemma front_limit (i j) :
    LimZ (puncturedZ 0) (fun t => a.front t i j) (a.front 0 i j) := by
  rw [a.zero]
  intro p
  obtain ⟨q,hq⟩ := exists_gt (max (p/4) (10000*a.s.w))
  rw [max_lt_iff] at hq
  rw [eventually_puncturedZ_zero_iff]
  exact ⟨q,fun _ ht _ => ((a.diff hq.2 ht).mono (by rarith [hq.1])).entry i j⟩

variable [Cal.ZoomTheory] [ElemTheory]

lemma block_front (i j) :
    a.block i j = fun t => t^10 * a.front t i j :=
  across ((block_script i j).hol a) (limit_time (a.front_limit i j) 10)
    (fun _ ne => by rw [a.block_eq ne, front, ite_eq_right ne])

lemma hol_front : Hol a.front a.disc := by
  have entry (i j) : Hol (fun t => a.front t i j) a.disc :=
    cancel_pow (a.front_limit i j) 10
      (show Hol (fun t => t^10 * a.front t i j) _ from a.block_front i j ▸ (block_script i j).hol a)
  exact fun _ h m i j => entry i j h m

lemma hol_rear : Hol a.rear a.disc :=
  a.hol_front.matrix_invZ fun _ ht => (a.tight ht).det

lemma nice : Cal.niceAtM a.front 0 := Cal.niceAtM_zoom.mpr ⟨_,a.hol_front⟩

lemma rear_rec (n : ℕ) :
    Cal.coeffM (n+1) a.rear 0 =
      plane * -(∑ p ∈ Finset.antidiagonal n,
        Cal.coeffM (p.1+1) a.front 0 * Cal.coeffM p.2 a.rear 0) := by
  have h := Cal.niceAtM_zoom.mpr (a.hol_rear.at_disc mem_disc_self)
  have prod : (fun t => a.front t * a.rear t) =ᶠ[Cal.hoodAt 0] fun _ => 1 := by
    rw [Cal.hoodAt_zoom]
    filter_upwards [disc_mem_nhdsZ (10000*a.s.w)] with _ ht
    exact (a.tight ht).right
  have c := Cal.coeffM_congr (a.nice.mul h) prod (n+1)
  rw [Cal.coeffM_mul a.nice h, Cal.coeffM_succ_const,
    Finset.Nat.sum_antidiagonal_succ, Cal.coeffM_zero,a.zero] at c
  rw [←eq_neg_of_add_eq_zero_left c,←mul_assoc,plane_sq,one_mul]

lemma front_coeff (n : ℕ) (i j) :
    Cal.coeff (n+10) (a.block i j) 0 = Cal.coeffM n a.front 0 i j := by
  rw [a.block_front]
  exact (Cal.coeff_pow_smul (a.nice i j) (n+10) 10).trans (by simp; rfl)

end Face

end

lemma plane_read (i j : I) :
    (plane i j : XS Recipe).totalDegree ≤ 0 ∧
    ∀ [Zoom] (a : Face), a.read (plane i j) = plane i j := by
  let P (p : XS Recipe) (f : ∀ [Zoom], Face → K) :=
    p.totalDegree ≤ 0 ∧ ∀ [Zoom] (a : Face), a.read p = f a
  have zero : P 0 (fun _ => 0) := ⟨by simp,fun _ => map_zero _⟩
  have one : P 1 (fun _ => 1) := ⟨by simp,fun _ => map_one _⟩
  have neg : P (-1) (fun _ => -1) := ⟨by simp, fun _ => by rw [map_neg,map_one]⟩
  fin_cases i <;> fin_cases j <;> first | exact zero | exact one | exact neg

lemma plane_known (i j) : Known 0 (fun _ => plane i j) :=
  ⟨_,plane_read i j⟩

structure Written (g : ∀ [Zoom], Face → K → Mat) : Prop where
  start [Zoom] (a : Face) : g a 0 = plane
  hol [Zoom] (a : Face) : Hol (g a) a.disc
  mild [Zoom] (a : Face) : ∀ t ∈ a.disc, Price 0 (g a t)
  known (n i j) : Known (100*n) (fun a => Cal.coeffM n (g a) 0 i j)

variable [ArcTheory] [PocketTheory] [Cal.ZoomTheory] [ElemTheory]

lemma face_written : Written Face.front where
  start a := a.zero
  hol a := a.hol_front
  mild a _ h := (a.tight h).price
  known n i j := by
    cases n with
    | zero => exact (plane_known i j).congr fun a => by rw [Cal.coeffM_zero,a.zero]
    | succ n =>
      have k := (Face.block_script i j).known (n+1+10)
      exact (k.congr fun a => a.front_coeff ..).mono (by omega)

lemma rear_written : Written Face.rear where
  start a := a.rear_zero
  hol a := a.hol_rear
  mild a _ h := (a.tight h).price_inv
  known := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j
      cases n with
      | zero => exact (plane_known i j).congr fun a => by rw [Cal.coeffM_zero,a.rear_zero]
      | succ n =>
        simp_rw [Face.rear_rec, Matrix.mul_apply, Matrix.neg_apply, Matrix.sum_apply,
          Matrix.mul_apply]
        refine Known.sum fun k _ => ?_
        refine ((plane_known i k).mul (d' := 100*(n+1)) (Known.sum ?_).neg).mono (by omega)
        intro p hp
        rw [Finset.mem_antidiagonal] at hp
        exact Known.sum fun _ _ =>
          ((face_written.known _ _ _).mul (ih _ (by omega) _ _)).mono (by omega)

end

/-!
# Universal patterns and conclusion
-/

section

open MvPolynomial
section
variable [Zoom] [ArcTheory]

lemma price_coeff {σ : Type} [Fintype σ] {b : ℝ} {p : MvPolynomial σ K}
    (h : ∀ x, Price 0 x → Price b (eval x p)) (m) : Price b (p.coeff m) := by
  classical
  induction m using Finsupp.induction₂ generalizing p with
  | zero =>
    have h0 := h 0 .zero
    rw [eval_zero] at h0
    exact h0
  | add_single i n v _ hn step =>
    clear hn
    induction n generalizing p with
    | zero => simpa using step h
    | succ n ih =>
      have d (x : σ → K) (hx : Price 0 x) : Price b (eval x (pderiv i p)) := by
        have hh : Hol (fun y => eval y p) (disc 0 x) := .mv_eval p (Hol.id.apply)
        have he : Price 0 (Pi.single i 1 : σ → K) :=
          price_pi_iff.mpr fun j => by
            rw [Pi.single_apply]
            split
            · exact .one
            · exact .zero
        have k := hh.price_difZ_disc (fun y hy => h y (add_back (mem_disc.mp hy).price hx))
          mem_disc_self he
        simpa [difZ_mv_eval,Pi.single_apply] using k
      let w := v + Finsupp.single i n
      have low : Low 0 ((w i : K)+1) :=
        ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact le_trans (by simp) (le_abs_self _))
      have k := (ih d).div low
      rw [coeff_pderiv, mul_div_cancel_right₀ _ low.ne_zero] at k
      simpa only [add_assoc, ←Finsupp.single_add, sub_zero] using k

end

namespace Written

variable {g : ∀ [Zoom], Face → K → Mat}

def Match (g : ∀ [Zoom], Face → K → Mat) (p : Pattern) :=
  ∀ [Zoom] (a : Face) n i j, a.read (p.term n i j) = Cal.coeffM n (g a) 0 i j

lemma exists_match (h : Written g) : ∃ p, Match g p := by
  choose u degree e using h.known
  let term : ℕ → Matrix I I (XS Recipe)
    | 0 => plane
    | n+1 => Matrix.of (u (n+1))
  refine ⟨⟨term,rfl,?_⟩,?_⟩
  · rintro (_|n) i j
    · exact (plane_read i j).1
    · exact degree _ i j
  · intro _ a n i j
    cases n with
    | zero =>
      simp only [Cal.coeffM_zero,h.start]
      exact (plane_read i j).2 a
    | succ n => exact e _ i j a

variable {p : Pattern} [Zoom]

lemma eval_at (hp : Match g p) (a : Face) (n i j) :
    eval (xs a.q) (p.specialize a.germ n i j) = coeffZ (fun t => g a t i j) n :=
  (hp a n i j).trans (Cal.coeff_zoom ..)

variable [ArcTheory]

lemma fits (h : Written g) (hp : Match g p) {s : Salon} {l : Lamp} {d : ℝ}
    (hr : s.Ride l.τ d) (lam : K) (f : V → Mat)
    (same : ∀ q (hq : q ∈ patch), f q = g ⟨s, hr.toOK, lam, q, hq⟩ l.τ) :
    Fits s.w d l p (s.tc.germ s.b lam) f where
  coeff n i j := price_coeff fun x hx => by
    let a : Face := ⟨s, hr.toOK, lam, ![0,0,x 0,x 1], hx.apply 0, hx.apply 1⟩
    have ex : x = xs a.q := by funext k; fin_cases k <;> rfl
    change Price (-10000 * n * a.s.w) (eval x (p.specialize a.germ n i j))
    rw [ex, eval_at hp]
    exact (((h.hol a).entryZ i j).price_coeffZ_disc
      (fun _ ht => (h.mild a _ ht).entry i j) n).mono (by rarith)
  error := by
    intro n q hq i j
    let a : Face := ⟨s, hr.toOK, lam, q, hq⟩
    have w : 10000*a.s.w < d/5 := by
      change 10000*s.w < _
      rarith [hr.fast]
    have e := ((h.hol a).entryZ i j).price_sub_sum_range
      (fun _ ht => (h.mild a _ ht).entry i j) w hr.exact.price n
    rw [same q hq]
    change Price _ (g a l.τ i j - ∑ k ∈ Finset.range n,
      l.τ ^ k * eval (xs a.q) (p.specialize a.germ k i j))
    simp_rw [eval_at hp]
    rw [zero_add] at e
    exact e

end Written

variable [ArcTheory] [Cal.ZoomTheory] [PocketTheory] [ElemTheory]

lemma prints : ∃ p p', ∀ [Zoom], Prints p p' := by
  obtain ⟨p,hp⟩ := face_written.exists_match
  obtain ⟨p',hp'⟩ := rear_written.exists_match
  refine ⟨p,p',?_⟩
  intro _ lam l s d h
  have e (q) (hq : q ∈ patch) :
      s.metric l.τ q = Face.front ⟨s, h.toOK, lam, q, hq⟩ l.τ := by
    rw [Face.front,ite_eq_right h.exact.ne_zero]
    exact h.metric_eq hq
  exact ⟨face_written.fits hp h lam _ e,
    rear_written.fits hp' h lam _ (fun q hq => congrArg Inv.inv (e q hq))⟩

variable [Geo.OrthoTheory]

omit [ArcTheory] [Cal.ZoomTheory] [PocketTheory] [ElemTheory] in
lemma unique [Zoom] : UniqueFrame := by
  intro g F h t
  refine Geo.Meridian.ortho_unique h (t.gram.trans η_mink.symm) t.positive ?_
    t.fiber₀.1 t.fiber₀.2 t.tangent
  intro i hi
  fin_cases i
  · exact t.axial
  · exact (hi rfl).elim
  · exact t.fiber₁.1
  · exact t.fiber₁.2

variable [IntegrationTheory] [GenericTheory] [FilterTheory] [TransferTheory]

@[expose] public section

theorem exists_frame : Nonempty FrameTheory :=
  let ⟨_,_,h⟩ := prints
  ⟨⟨_, _, readable, furnish unique h⟩⟩

@[instance_reducible]
def theory : FrameTheory := Classical.choice exists_frame

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.Frame.theory

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame
