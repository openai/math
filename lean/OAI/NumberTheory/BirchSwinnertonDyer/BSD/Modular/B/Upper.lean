module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Cycle.Axes

/-!
# Local bound at p in the exceptional case

Three cochains A,B,C. Give A high weight (2 or 3), C very high
weight (10). They are almost additive/cyclotomic. Pairing relations
derived by evaluating on a chain and keeping initials imply toric
chart bounds.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Cycle Weight

lemma scale {R : Type*} [CommRing R] {I : Ideal R} {x : R} (hx : x ∈ I) (y : R) :
    x*y ∈ I := I.mul_mem_right _ hx

variable {p : Primes} {R : Type*} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
    {k : Residue p R}

structure Input (k : Residue p R) where
  ρ : GRep (Gq p) R
  cyc : ρ.Cyclo p
  low (g) : k (ρ g 1 0) = 0
  sq (g) : k (ρ g 0 0) ^ 2 = 1
  loc : k.Local
  odd : (2 : ZMod p) ≠ 0

namespace Input
variable (F : Input k)

local notation "π" => algebraMap ℤ_[p] R

def A (g : Gq p) : R := (F.ρ g 0 0)^2 - 1
def B (g : Gq p) : R := F.ρ g 0 0 * F.ρ g 0 1 * π (ψ g)
def D (g : Gq p) : R := F.ρ g 1 1 * π (ψ g)
def C (g : Gq p) : R := F.D g * F.ρ g 1 0

lemma det (g) :
    (F.ρ g 0 0 * F.ρ g 1 1 - F.ρ g 0 1 * F.ρ g 1 0) * π (ψ g) = 1 := by
  rw [← Matrix.det_fin_two,F.cyc,← map_mul]
  exact (congrArg π (cancel g)).trans (map_one _)

lemma units (g) : IsUnit (F.ρ g 0 0) ∧ IsUnit (F.D g) := by
  rw [← IsUnit.mul_iff]
  apply F.loc
  have h := congrArg k (F.det g)
  rw [map_mul,map_sub,map_mul,map_mul,F.low,mul_zero,sub_zero,mul_assoc,map_one] at h
  rw [map_mul,D,map_mul,h]
  exact one_ne_zero

abbrev Level := {n : ℕ // 2 ≤ n ∧ n ≤ 3}
variable (l : Level)

def plan : Plan k where
  extra n := {x | n = l ∧ x ∈ Set.range F.A ∨ n = 10 ∧ x ∈ Set.range F.C}
  valid := by
    rintro _ _ (⟨rfl,g,rfl⟩|⟨rfl,g,rfl⟩)
    · refine ⟨?_,l.2.2.trans (by decide)⟩
      change k _ = 0
      simp [A,F.sq]
    · exact ⟨show k _ = 0 by simp [C,F.low],le_rfl⟩

local notation "W" => Plan.w (plan F l)

lemma a_w (g) : F.A g ∈ W l := (F.plan l).special (.inl ⟨rfl,g,rfl⟩)
lemma a_low (g) : F.A g ∈ W 2 := lower (F.a_w l g) l.2.1

lemma c_w (g) : F.C g ∈ W 10 := (F.plan l).special (.inr ⟨rfl,g,rfl⟩)

lemma low_w (g) : F.ρ g 1 0 ∈ W 10 :=
  (Ideal.unit_mul_mem_iff_mem _ (F.units g).2).mp (F.c_w l g)

lemma a_add (g h) : F.A (g*h) - (F.A g + F.A h) ∈ W 4 := by
  convert add_mem ((W).mul (F.a_low l g) (F.a_low l h))
    (scale (lower (F.low_w l h) (by decide : 4 ≤ 10))
      (F.ρ g 0 1 * (2 * F.ρ g 0 0 * F.ρ h 0 0 + F.ρ g 0 1 * F.ρ h 1 0))) using 1
  simp only [A,map_mul,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma b_add (g h) :
    F.B (g*h) - (F.B g + (1 + F.A g) * (ψ g • F.B h)) ∈ W 4 := by
  convert scale (lower (F.low_w l h) (by decide : 4 ≤ 10))
    (π (ψ g) * π (ψ h) * F.ρ g 0 1 *
      (2 * F.ρ g 0 0 * F.ρ h 0 1 + F.ρ g 0 1 * F.ρ h 1 1)) using 1

  simp only [A,B,map_mul,Matrix.mul_apply,Fin.sum_univ_two,Algebra.smul_def]
  linear_combination F.det h * F.ρ g 0 0 * F.ρ g 0 1 * π (ψ g)

lemma dual_sq (g) : (F.D g)^2 - (1 - F.A g) ∈ W 4 := by
  have e : F.ρ g 0 0 * F.D g - 1 ∈ W 4 := by
    unfold D
    convert scale (lower (F.low_w l g) (by decide : 4 ≤ 10))
      (F.ρ g 0 1 * π (ψ g)) using 1
    linear_combination F.det g
  have h : F.ρ g 0 0 - F.D g ∈ W 2 := by
    apply (Ideal.unit_mul_mem_iff_mem _ (F.units g).1).mp
    convert sub_mem (F.a_low l g) (lower e (by decide : 2 ≤ 4)) using 1
    unfold A; ring
  convert add_mem ((W).mul h h) (scale e 2) using 1
  unfold A; ring

lemma c_step (g h) :
    F.C (g*h) - (F.C g + F.D g * F.ρ g 1 1 * F.C h) ∈ W 14 := by
  apply (W).anti (by decide : 14 ≤ 10+10)
  convert add_mem
    (scale ((W).mul (F.low_w l g) (F.low_w l g)) (π (ψ g)*π (ψ h)*F.ρ h 0 0 * F.ρ h 0 1))
    (scale ((W).mul (F.low_w l g) (F.low_w l h)) (2*π (ψ g)*π (ψ h)*F.ρ g 1 1 * F.ρ h 0 1))
    using 1
  simp only [C,D,map_mul,Matrix.mul_apply,Fin.sum_univ_two]
  linear_combination F.det h * F.ρ g 1 0 * F.ρ g 1 1 * π (ψ g)

lemma c_diff (g h) : diff F.C g h + F.A g * (χ g • F.C h) ∈ W 14 := by
  have e : F.D g * π (χ g) = F.ρ g 1 1 := by
    rw [D,mul_assoc,← map_mul,mul_comm (ψ g),cancel,map_one,mul_one]
  convert add_mem (F.c_step l g h)
    (scale ((W).mul (F.dual_sq l g) (F.c_w l h)) (π (χ g))) using 1
  rw [diff,Algebra.smul_def,← e]
  ring

lemma c_cross (g h) : diff F.C g h ∈ W 11 := by
  have : F.A g * (χ g • F.C h) ∈ W 11 := product (F.a_low l g)
    (show _ ∈ W 10 by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (F.c_w l h)) (by decide)
  simpa using sub_mem (lower (F.c_diff l g h) (by decide : 11 ≤ 14)) this

lemma b_cross (g h) : F.B (g*h) - (F.B g + ψ g • F.B h) ∈ W 2 := by
  convert add_mem (lower (F.b_add l g h) (by decide : 2 ≤ 4))
    (scale (F.a_low l g) (ψ g • F.B h)) using 1
  ring

variable {l} (d : Tangent k)

lemma quiet (hd : d.Kills (W 2)) (b : ∀ g, d (F.B g) = 0) :
    d.Quiet F.ρ := by
  intro g
  have e := ((F.units g).1.map k).ne_zero
  have u := hd _ (F.a_low l g)
  have m : d (F.ρ g 0 0) = 0 := by
    rw [A,pow_two,map_sub,d.one,sub_zero,d.mul] at u
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero F.odd e)
    linear_combination u

  have m' : d (F.ρ g 1 0) = 0 := hd _ (lower (F.low_w l g) (by decide))
  have n : d (F.ρ g 0 1) = 0 := by
    have unit := ((((Group.isUnit g).map ψ).map π).map k).ne_zero
    have h := b g
    rwa [B,d.mul,d.algebraMap_eq,mul_zero,add_zero,mul_eq_zero,or_iff_left unit,
      d.mul,m,zero_mul,zero_add,mul_eq_zero,or_iff_right e] at h
  have n' : d (F.ρ g 1 1) = 0 := by
    have h := congrArg d (F.cyc g)
    rw [Matrix.det_fin_two,map_sub,d.mul,d.mul] at h
    simpa [m,m',n,e] using h
  exact Matrix.ext (by intro i j; fin_cases i <;> fin_cases j <;> assumption)

variable [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R]

omit [ContinuousSMul ℤ_[p] R] in
lemma a_cont : Continuous F.A := by unfold A; fun_prop
lemma b_cont : Continuous F.B := by unfold B; fun_prop
lemma c_cont : Continuous F.C := by unfold C D; fun_prop

variable [Module.Finite ℤ_[p] R] [T2Space R]

lemma derivative (hd : d.Kills (W 2)) :
    (fun g => d (F.B g)) ∈ crosses (ψ (p:=p)) (ZMod p) := by
  refine ⟨d.continuous.comp F.b_cont, fun g h => ?_⟩
  have e := hd _ (F.b_cross l g h)
  rwa [map_sub,map_add,d.smul,sub_eq_zero] at e

structure Snap (F : Input k) extends Axes p where
  c : Chain p
  τ : Gq p
  tuned : Tuned a
  sharp : Sharp toAxes c τ
  bdiv : (p:R)^7 ∣ run (diff F.B) c
  cdiv : (p:R)^7 ∣ run (diff F.C) c

lemma snap : Nonempty (Snap F) := by
  obtain ⟨a,h⟩ := axes F.odd
  obtain ⟨c,τ,s,b,e⟩ := detect_pair a (by decide : 7 ≠ 0) F.b_cont F.c_cont
  exact ⟨a,c,τ,h,s,b,e⟩

namespace Snap

variable {F} (l) (S : Snap F)

def x := F.A S.s
def v := F.A S.t
def y := probe S.c S.a F.C
def z := probe S.c S.b F.C
def r := probe S.c S.a F.B
def u := probe S.c S.b F.B

lemma expansion (g) :
    F.A g - ((S.a.val g).val • S.x + (S.b.val g).val • S.v) ∈ W 4 :=
  expand_mod F.odd S.toAxes (fun _ hx => (W).mul (F.plan l).prime hx)
    F.a_cont (F.a_low l) (F.a_add l) g

omit [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R] [T2Space R] in
lemma deep {w : R} (h : (p:R)^7 ∣ w) : w ∈ W 14 := by
  obtain ⟨a,rfl⟩ := h
  exact scale (Weight.pow (F.plan l).prime 7) _

lemma rel₁ : S.x*S.y + S.v*S.z ∈ W 14 := by
  apply relation _ _ _ _ (deep (F:=F) l S.cdiv)

  intro g h
  convert sub_mem (F.c_diff l g h)
    (scale ((W).mul (S.expansion l g) (F.c_w l h)) (π (χ g))) using 1
  simp only [pulse,Algebra.smul_def]
  ring

omit [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R] [T2Space R] in
lemma upper (dbl : Doubles p) (g h) :
    diff F.B g h + (((p:R)*(S.a.val g).val - F.A g) * (χ g • F.B h)) ∈ W 4 := by
  obtain ⟨m,e,f⟩ := S.tuned dbl g
  have hδ : (S.a.val g).val - π m ∈ W 2 := by
    rw [← map_natCast π,← map_sub]
    apply (F.plan l).base
    rw [map_sub,e,map_natCast,ZMod.natCast_zmod_val,sub_self]
  have err : (S.a.val g).val - π m - F.A g * π m ∈ W 2 :=
    sub_mem hδ (scale (F.a_low l g) _)
  convert add_mem (F.b_add l g h)
    (scale ((W).mul (F.plan l).prime err) (π (χ g) * F.B h)) using 1
  rw [diff,Algebra.smul_def,Algebra.smul_def,f,map_mul,map_sub,map_mul,map_one,map_natCast]
  ring

lemma rel₂ (dbl : Doubles p) : (S.x-p.val)*S.r + S.v*S.u ∈ W 4 := by
  rw [← neg_mem_iff,neg_add,← neg_mul,← neg_mul]
  apply relation _ _ _ _ (lower (deep (F:=F) l S.bdiv) (by decide : 4 ≤ 14))
  intro g h
  convert add_mem (S.upper l dbl g h)
    (scale (S.expansion l g) (χ g • F.B h)) using 1
  simp only [pulse,nsmul_eq_mul]
  ring

section
omit [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R] [Module.Finite ℤ_[p] R] [T2Space R]
lemma xw : S.x ∈ W l := F.a_w l S.s
lemma vw : S.v ∈ W l := F.a_w l S.t
lemma yw : S.y ∈ W 10 := probe_mem _ _ (F.c_w l)
lemma zw : S.z ∈ W 10 := probe_mem _ _ (F.c_w l)

variable {l}

lemma more {j n : ℕ} (K : Cover W j) (npos : 0 < n) {t : R} (h : t ∈ W n) :
    ∃ K' : Cover W (j+1), (∀ i, K.fill i ≤ K'.fill i) ∧ t ∈ K'.fill n := by
  obtain ⟨D,t,pureD⟩ := Cover.single_aux 1 npos h
  obtain ⟨K',le,le',-⟩ := K.attach D (pureD (by decide)) le_rfl
  exact ⟨K',le,le' _ t⟩

lemma add_var {j : ℕ} (K : Cover W j) (t : R) :
    ∃ K' : Cover W (j+1), (∀ i, K.fill i ≤ K'.fill i) ∧ k.center t ∈ K'.fill 1 :=
  more K (by decide) ((F.plan l).center _)
end

lemma finish (K : Cover W 5)
    (hp : (p:R) ∈ K.fill 2)
    (hx : S.x ∈ K.fill l) (hv : S.v ∈ K.fill l)
    (hy : S.y ∈ K.fill 10) (hz : S.z ∈ K.fill 10)
    (sees : ∀ d : Tangent k, d.Kills (K.fill 1) → d.Kills (W 2) →
      ∀ g, d (F.B g) = 0) :

    Here k F.ρ := by
  obtain ⟨D,le,t⟩ := more K (by decide) (F.c_w l S.τ)
  refine ⟨_,D,⟨le _ hp,?_⟩,?_⟩
  · rintro _ _ (⟨rfl,g,rfl⟩|⟨rfl,g,rfl⟩)
    · have e := D.le_fill _ (lower (S.expansion l g) (Nat.succ_le_succ l.2.2))
      have add : (S.a.val g).val • S.x + (S.b.val g).val • S.v ∈ D.fill l :=
        le _ (add_mem (nsmul_mem hx _) (nsmul_mem hv _))
      simpa using add_mem e add
    · exact S.sharp.mem
        (fun _ hw => D.le_fill _ (product (F.plan l).prime hw (by decide)))
        F.c_cont (F.c_w l) (fun g h => D.le_fill _ (F.c_cross l g h)) (le _ hy) (le _ hz) t g
  · intro d hd
    have hd₂ : d.Kills (W 2) := fun _ hw => hd _ (D.le_fill _ hw)
    exact F.quiet d hd₂ (sees d (fun _ hw => hd _ (le _ hw)) hd₂)

lemma twin (dbl : Doubles p) (K : Cover W 4)
    (hp : (p:R) ∈ K.fill 2)
    (hx : S.x ∈ K.fill l) (hv : S.v ∈ K.fill l)
    (hy : S.y ∈ K.fill 10) (hz : S.z ∈ K.fill 10)
    (hr : k.center S.r ∈ K.fill 1) (hu : k.center S.u ∈ K.fill 1) :
    Here k F.ρ := by
  obtain ⟨D,le,t⟩ := add_var K (F.B S.τ)
  apply S.finish l D (le _ hp) (le _ hx) (le _ hv) (le _ hy) (le _ hz)

  intro d hd hd₂ g
  have e := F.derivative d hd₂
  let y : Y p := ⟨_,e.1,fun g h => by simpa [Algebra.smul_def,dbl g] using e.2 g h⟩
  have dy (a) (h : k.center (probe S.c a F.B) ∈ K.fill 1) : probe S.c a y.val = 0 :=
    (map_probe d.linear _ _ _).symm.trans (show d _ = 0 by simpa using hd _ (le _ h))
  exact congrArg (fun v => v.val g) (S.sharp y (dy _ hr) (dy _ hu)
    (show d _ = 0 by simpa using hd _ t))

lemma rel_quad : S.x * S.y - S.v * -S.z ∈ W 13 := by
  rw [mul_neg,sub_neg_eq_add]
  exact lower (S.rel₁ l) (by decide)

include S in
lemma distinct (hn : ¬ Doubles p) : Here k F.ρ := by
  let l₀ : Level := ⟨2,by decide⟩
  obtain ⟨j,det⟩ := psi_detect hn
  obtain ⟨K,hx,hy,hv,hz⟩ := Cover.quadric _ _ _ _ (S.xw l₀) (S.yw l₀)
    (S.vw l₀) (neg_mem (S.zw l₀)) (S.rel_quad l₀)
  obtain ⟨D,m,hp⟩ := more K (by decide) (F.plan l₀).prime
  obtain ⟨E,pE,hE⟩ := Cover.free (fun _ => 1) _ (by simp)
    (fun i => (F.plan l₀).center (F.B (j i))) (Nat.card_fin 2).le
  obtain ⟨L,left,right,-⟩ := D.attach E pE le_rfl
  have le n := (m n).trans (left n)
  rw [neg_mem_iff] at hz
  refine S.finish l₀ L (left _ hp) (le _ hx) (le _ hv) (le _ hy) (le _ hz)
    (fun d hd hd₂ => det _ (F.derivative d hd₂) (fun i => ?_))
  simpa using hd _ (right _ (hE i))

omit [TopologicalSpace R] [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [T2Space R] in
lemma center_eq {w : R} (h : k w = 0) : k.center w = w := by simp [Residue.center,h]

variable (dbl : Doubles p)
include dbl

lemma split (hr : k S.r = 0) (hu : k S.u = 0) : Here k F.ρ := by
  let i : Level := ⟨2,by decide⟩
  have wr := (F.plan i).center S.r
  have wu := (F.plan i).center S.u
  rw [center_eq hr] at wr
  rw [center_eq hu] at wu
  obtain ⟨K,hx,hy,hv,hz,tu,hp,tr⟩ := Cover.paired _ _ _ _ _ _ _
    (S.xw i) (S.yw i) (S.vw i) (neg_mem (S.zw i)) wu (F.plan i).prime wr (S.rel_quad i)
    (by convert S.rel₂ i dbl using 1; ring)
  exact S.twin i dbl K hp hx hv hy (neg_mem_iff.mp hz)
    (by rwa [center_eq hr]) (by rwa [center_eq hu])

lemma first (hr : IsUnit S.r) : Here k F.ρ := by
  let i : Level := ⟨2,by decide⟩
  obtain ⟨t,e⟩ := hr.dvd (a:=S.u)
  have f : S.x - p.val + S.v * t ∈ (F.plan i).w 4 := by
    apply (Ideal.unit_mul_mem_iff_mem _ hr).mp
    have h := S.rel₂ i dbl
    rw [e] at h
    convert h using 1; ring
  have z := sub_mem (S.zw i) (scale (S.yw i) t)
  have rel : (p:R) * S.y - S.v * -(S.z - S.y*t) ∈ (F.plan i).w 14 := by
    convert sub_mem (S.rel₁ i) (product f (S.yw i) (by decide)) using 1; ring
  obtain ⟨K,hp,hy,hv,hz⟩ := Cover.quadric _ _ _ _ (F.plan i).prime (S.yw i)
    (S.vw i) (neg_mem z) (lower rel (by decide))
  have hx : S.x ∈ K.fill 2 := by
    convert add_mem (sub_mem (K.le_fill 2 (lower f (by decide))) (scale hv t)) hp using 1
    ring
  have hz' : S.z ∈ K.fill 10 := by simpa using add_mem (neg_mem_iff.mp hz) (scale hy t)
  obtain ⟨D,m,rD⟩ := add_var K S.r
  obtain ⟨L,n,uL⟩ := add_var D S.u
  have le j := (m j).trans (n j)
  exact S.twin i dbl L (le _ hp) (le _ hx) (le _ hv) (le _ hy) (le _ hz') (n _ rD) uL

lemma second (hr : k S.r = 0) (hu : IsUnit S.u) : Here k F.ρ := by
  let i : Level := ⟨3,by decide⟩
  obtain ⟨t,e⟩ := hu.dvd (a:=S.r)
  have wt : t ∈ (F.plan i).w 1 := by
    apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
    rw [← e,Plan.one]
    exact hr
  have f : S.v - p.val*t ∈ (F.plan i).w 4 := by
    have h : (S.x - p.val)*t + S.v ∈ (F.plan i).w 4 := by
      apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
      have h := S.rel₂ i dbl
      rw [e] at h
      convert h using 1; ring
    convert sub_mem h (product (S.xw i) wt (by decide)) using 1; ring

  obtain ⟨K,hx,hy,hp,ht,hz⟩ := Cover.cube _ _ _ _ _
    (S.xw i) (S.yw i) (F.plan i).prime wt (neg_mem (S.zw i))
    (by convert sub_mem (S.rel₁ i) (product f (S.zw i) (by decide)) using 1; ring)
  have hv : S.v ∈ K.fill 3 := by
    simpa using add_mem (K.le_fill 3 f) (product hp ht (by decide : 3 ≤ 2+1))
  obtain ⟨L,m,uL⟩ := add_var K S.u
  refine S.twin i dbl L (m _ hp) (m _ hx) (m _ hv) (m _ hy) (m _ (neg_mem_iff.mp hz)) ?_ uL
  rw [center_eq hr,e,mul_comm]
  exact m _ (scale ht _)

end Snap

lemma bound : Here k F.ρ := by
  obtain ⟨S⟩ := F.snap
  by_cases dbl : Doubles p
  · by_cases hr : k S.r = 0
    · by_cases hu : k S.u = 0
      · exact S.split dbl hr hu
      · exact S.second dbl hr (F.loc hu)
    · exact S.first dbl (F.loc hr)
  · exact S.distinct dbl

end Input

/-- Unrestricted local chart. -/
public theorem here [IsTopologicalRing R] [ContinuousSMul ℤ_[p] R] [T2Space R]
    [Module.Finite ℤ_[p] R] {r : GRep (Gq p) (ZMod p)} {ρ : GRep (Gq p) R}
    (odd : Odd p.val) (two : (2 : ZMod p) ≠ 0) (hk : k.Local) (lift : Lift k r ρ) :
    Here k ρ := by
  apply Here.of_upper odd two hk lift
  intro r ρ h u
  exact Input.bound ⟨ρ,h.cyclo,
    by intro g; rw [h.entry,u.low],
    by intro g; rw [h.entry,u.sq], hk,two⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
