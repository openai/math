module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Folio
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BEETop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward

/-!
# Einstein polynomial estimates for squarefree coefficients

Implements `FolioTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Recipe

set_option autoImplicit false
noncomputable section

section
open Ext.Tree (V M)

/-! ## Paying for field equations

An `EE.Rel` for families of series, coefficientwise through L, and its
reserved version. In that version a positive label is allowed 15
extra expense (once, or even once per leg if the bill offers no discount).
This makes $\delta=(\mathrm{di})\det g - 1$ free, allowing us to take
the inverse- and square-root-series for $1+\delta$ at no further cost
to the reserved relation. We never have to count the number of terms
in the series or even guarantee head invertibility. -/

namespace Paying
variable {σ X Z R S : Type} [Finite σ] [Field R] [Field S] [CharZero R] [CharZero S]

/-! [`EE.Rel`] as in its `_pi` API, but both sides familial. -/

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  (Q : EE.Rel (X → A) (Z → B)) {p : ℕ}
open EE.Rel (eval)

abbrev zip (g : X → M A) : M (X → A) := Matrix.of fun i j x => g x i j

abbrev pairM (p : ℕ) (g : X → M A) (g' : Z → M B) := Q.mat_pi p (zip g) g'

theorem family {a b : X → A} {d : Z → B} (h : Q.r p a d)
    (e : ∀ x, (eval x).r p a (b x)) : Q.r p b d := by
  have f : a = b := funext e
  exact f ▸ h

variable {Λ μ : X → A} {Λ' μ' : Z → B}
variable {g u h : X → M A} {g' u' h' : Z → M B}
variable {dg dh : X → Fin 4 → M A} {dg' dh' : Z → Fin 4 → M B}
variable {ddg ddh : X → Fin 4 → Fin 4 → M A} {ddg' ddh' : Z → Fin 4 → Fin 4 → M B}

theorem det (hg : pairM Q p g g') :
    Q.r (4 * p) (fun x => (g x).det) (fun z => (g' z).det) := by
  refine family Q (Q.det_pi hg) fun x => ?_
  apply (eval x).det (p := p)
  intro i j
  rfl

theorem adj (hg : pairM Q p g g') :
    pairM Q (4 * p) (fun x => (g x).adjugate) (fun z => (g' z).adjugate) := by
  intro i j
  refine family Q (Q.adjugate_pi hg i j) fun x => ?_
  apply (eval x).adjugate (p := p)
  intro i' j'
  rfl

variable (hΛ : Q.r p Λ Λ') (hμ : Q.r p μ μ') (hg : pairM Q p g g') (hu : pairM Q p u u')
variable (hdg : ∀ i, pairM Q p (fun x => dg x i) (fun z => dg' z i))
variable (hddg : ∀ i j, pairM Q p (fun x => ddg x i j) (fun z => ddg' z i j))
variable (hh : pairM Q p h h')
variable (hdh : ∀ i, pairM Q p (fun x => dh x i) (fun z => dh' z i))
variable (hddh : ∀ i j, pairM Q p (fun x => ddh x i j) (fun z => ddh' z i j))

include hΛ hμ hg hu hdg hddg in
theorem density :
    pairM Q (9 * p)
      (fun x => EE.density (Λ x) (μ x) (g x) (u x) (dg x) (ddg x))
      (fun z => EE.density (Λ' z) (μ' z) (g' z) (u' z) (dg' z) (ddg' z)) := by
  intro i j
  refine family Q (Q.density_pi hΛ hμ hg hu hdg hddg i j) fun x => ?_
  apply (eval x).density (p := p) <;> (repeat' intro) <;> rfl

include hu hdg in
theorem christ (i j k : Fin 4) :
    Q.r (p + p)
      (fun x => EE.christ (u x) (dg x) i j k)
      (fun z => EE.christ (u' z) (dg' z) i j k) := by
  refine family Q (Q.christ_pi hu hdg i j k) fun x => ?_
  apply (eval x).christ (p := p) (q := p) <;> (repeat' intro) <;> rfl

include hΛ hμ hu hdg hddg in
theorem lagr :
    Q.r (6 * p)
      (fun x => EE.lagr (Λ x) (μ x) (u x) (dg x) (ddg x))
      (fun z => EE.lagr (Λ' z) (μ' z) (u' z) (dg' z) (ddg' z)) := by
  refine family Q (Q.lagr_pi hΛ hμ hu hdg hddg) fun x => ?_
  apply (eval x).lagr (p := p) <;> (repeat' intro) <;> rfl

include hΛ hμ hu hdg hddg hh hdh hddh in
theorem linLagr :
    Q.r (8 * p)
      (fun x => EE.linLagr (Λ x) (μ x) (u x) (dg x) (ddg x) (h x) (dh x) (ddh x))
      (fun z => EE.linLagr (Λ' z) (μ' z) (u' z) (dg' z) (ddg' z) (h' z) (dh' z) (ddh' z)) := by
  refine family Q (Q.linLagr_pi hΛ hμ hu hdg hddg hh hdh hddh) fun x => ?_
  apply (eval x).linLagr (p := p) <;> (repeat' intro) <;> rfl

include hμ hu hdg hh hdh in
theorem boundary (i : Fin 4) :
    Q.r (6 * p)
      (fun x => EE.boundary (μ x) (u x) (dg x) (h x) (dh x) i)
      (fun z => EE.boundary (μ' z) (u' z) (dg' z) (h' z) (dh' z) i) := by
  refine family Q (Q.boundary_pi hμ hu hdg hh hdh i) fun x => ?_
  apply (eval x).boundary (p := p) <;> (repeat' intro) <;> rfl

include hg in
theorem mul {q} (h : pairM Q q u u') :
    pairM Q (p + q) (fun x => g x * u x) (fun z => g' z * u' z) := by
  intro i j
  have e := Q.sum fun k => Q.mul (hg i k) (h k j)
  change Q.r _ (fun x => (g x * u x) i j) (fun z => (g' z * u' z) i j)
  convert e using 1 <;> ext <;> rw [Finset.sum_apply] <;> rfl

end

variable (P : Bill σ (X → R) (Z → S)) (L : Finset σ) {p : ℕ}

/-! ### Relation on series -/

def through (p : ℕ) (f : X → Series σ R) (g : Z → Series σ S) :=
  ∀ I, I ⊆ L → P.r I p (fun x => f x (MI.mark I)) (fun z => g z (MI.mark I))

theorem const {a b} (h : P.r ∅ p a b) :
    through P L p (fun x => Series.C (a x)) (fun z => Series.C (b z)) := by
  intro I _
  by_cases hi : I = ∅
  · subst I
    simpa
  · have ne : MI.mark I ≠ 0 := by rwa [← MI.mark_empty, ne_eq, MI.mark_inj]
    simp only [Series.C_ne _ ne]
    exact P.zero'

theorem half_apply {A} [CommRing A] [Algebra ℚ A] (x : X) :
    (EE.half : X → A) x = EE.half := EE.map_half (Pi.evalRingHom (fun _ => A) x)

def rel : EE.Rel (X → Series σ R) (Z → Series σ S) where
  r := through P L
  mono h pq I hi := P.mono (h I hi) pq
  add h k I hi := P.add (h I hi) (k I hi)
  neg h I hi := P.neg (h I hi)
  zero I _ := P.zero I
  one := by simpa using! const P L P.one
  half := by
    convert const P L P.half using 1 <;>
      (funext x; rw [half_apply, half_apply, EE.map_half])
  mul := by
    classical
    intro p q a b c d h k I hi
    let u (J : Finset σ) x := a x (MI.mark J) * b x (MI.mark (I \ J))
    let v (J : Finset σ) z := c z (MI.mark J) * d z (MI.mark (I \ J))
    have claim J (hj : J ∈ I.powerset) : P.r I (p + q) (u J) (v J) := by
      have hj := Finset.mem_powerset.mp hj
      have e := P.mul Finset.disjoint_sdiff (h J (hj.trans hi))
        (k (I \ J) (Finset.sdiff_subset.trans hi))
      rw [Finset.union_sdiff_of_subset hj] at e
      exact e
    convert P.sum claim using 1 <;>
      (funext; rw [Pi.mul_apply, Series.mul_mark, Finset.sum_apply])

theorem inv1 {a b} (h : (rel P L).r 0 a b) :
    (rel P L).r 0 (fun x => Series.inv1 (a x)) (fun z => Series.inv1 (b z)) := by
  have it k : (rel P L).r 0 (fun x => Series.inv1It k (a x))
      (fun z => Series.inv1It k (b z)) := by
    induction k with
    | zero =>
      simp only [Series.inv1It_zero]
      exact (rel P L).one
    | succ k ih =>
      simp only [Series.inv1It_succ]
      exact (rel P L).sub (rel P L).one ((rel P L).mul h ih)
  exact fun I hi => it (MI.mark I).size I hi

theorem sqrt1 {a b} (h : (rel P L).r 0 a b) :
    (rel P L).r 0 (fun x => Series.sqrt1 EE.half (a x))
      (fun z => Series.sqrt1 EE.half (b z)) := by
  have half : (rel P L).r 0 (fun _ => EE.half) (fun _ => EE.half) := by
    convert (rel P L).half using 1 <;> exact (funext half_apply).symm
  have it k : (rel P L).r 0 (fun x => Series.sqrt1Tail k EE.half (a x))
      (fun z => Series.sqrt1Tail k EE.half (b z)) := by
    induction k with
    | zero =>
      simp only [Series.sqrt1Tail_zero]
      exact (rel P L).zero
    | succ k ih =>
      simp only [Series.sqrt1Tail_succ]
      exact (rel P L).mul half ((rel P L).sub h ((rel P L).mul ih ih))
  intro I hi
  exact (rel P L).add (rel P L).one (it (MI.mark I).size) I hi

/-! ### Reserved relation -/

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  (Q : Bill σ A B)

structure Reserve where
  w : Finset σ → ℕ
  enough I : I ≠ ∅ → 15 ≤ w I
  mul [DecidableEq σ] {I J p q a b c d} :
    Disjoint I J → Q.r I (p + w I) a c → Q.r J (q + w J) b d →
      Q.r (I ∪ J) (p + q + w (I ∪ J)) (a * b) (c * d)

def Reserve.bill {Q : Bill σ A B} (e : Reserve Q) : Bill σ A B where
  r I p := Q.r I (p + e.w I)
  mono h pq := Q.mono h (Nat.add_le_add_right pq _)
  add := Q.add
  neg := Q.neg
  zero _ := Q.zero'
  one := Q.mono Q.one (Nat.zero_le _)
  half := Q.mono Q.half (Nat.zero_le _)
  mul := e.mul

def linear : Reserve Q where
  w I := 15 * I.card
  enough I hi := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi)
    omega
  mul dj h k := Q.mono (Q.mul dj h k) (by rw [Finset.card_union_of_disjoint dj]; omega)

def flat (hs : Q.Discount) : Reserve Q where
  w I := min 15 (15 * I.card)
  enough I hi := by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hi)
    omega
  mul := by
    intro _ I J p q a b c d dj h k
    rcases Finset.eq_empty_or_nonempty I with rfl|hi
    · exact Q.mono (Q.mul dj h k) (by simp [add_assoc])
    rcases Finset.eq_empty_or_nonempty J with rfl|hj
    · exact Q.mono (Q.mul dj h k) (by rw [Finset.card_empty, Finset.union_empty]; omega)
    exact Q.mono (hs.mul hi hj dj h k) (by rw [Finset.card_union_of_disjoint dj]; omega)
end

variable {P L}
namespace Reserve
variable (e : Reserve P) {c : X → Coffer σ R} {d : Z → Coffer σ S} (H : P.Input L c d)

theorem more {q a b} (h : (rel P L).r p a b) (pq : p ≤ q) :
    (rel e.bill L).r q a b :=
  fun I hi => P.mono (h I hi) (pq.trans (Nat.le_add_right ..))

include H

theorem base :
    pairM (rel P L) 3 (fun x => (c x).rod.g) (fun z => (d z).rod.g) :=
  fun i j I hi => (H.jet I hi).g i j

def prod (k : Coffer σ R) : Series σ R :=
  Series.C k.di * k.rod.g.det

omit H [CharZero R] in
theorem prod_head (k : Coffer σ R) : prod k 0 = k.di * k.root.det := by
  rw [prod, Series.mul_apply_zero, Series.C_zero, Series.det_zero]
  rfl

theorem delta :
    (rel e.bill L).r 0 ((fun x => prod (c x)) - 1) ((fun z => prod (d z)) - 1) := by
  refine (rel e.bill L).sub ?_ (rel e.bill L).one
  have raw : (rel P L).r 15 (fun x => prod (c x)) (fun z => prod (d z)) :=
    (rel P L).mul (const P L H.di) (det _ (base H))
  intro I hi
  by_cases hem : I = ∅
  · subst I
    simp only [MI.mark_empty, prod_head]
    exact P.mono H.unit (Nat.zero_le _)
  · exact P.mono (raw I hi) ((e.enough _ hem).trans (Nat.le_add_left ..))

theorem upper :
    pairM (rel e.bill L) 15
      (fun x => (c x).upperSeries) (fun z => (d z).upperSeries) := by
  intro i j
  have hadj := adj _ (base H) i j
  have hu := inv1 _ _ (e.delta H)
  exact (rel e.bill L).mul
    ((rel e.bill L).mul (e.more (const P L H.di) le_rfl) hu)
    (e.more hadj le_rfl)

theorem vol :
    (rel e.bill L).r 15 (fun x => (c x).volSeries) (fun z => (d z).volSeries) := by
  exact (rel e.bill L).mul
    (e.more (const P L H.μ) (by decide : 3 ≤ 15)) (sqrt1 _ _ (e.delta H))

omit H in
theorem collect {k a b} (h : (rel e.bill L).r p a b) (hp : p ≤ 150)
    (hk : 150 + e.w L ≤ k) :
    P.r L k (fun x => a x (MI.mark L)) (fun z => b z (MI.mark L)) :=
  P.mono (h L (Finset.Subset.refl _)) ((Nat.add_le_add_right hp _).trans hk)

omit H in
theorem rod {u v} (h : P.HasDir L u v) :
    pairM (rel e.bill L) 15 (fun x => (u x).g) (fun z => (v z).g) ∧
    (∀ i, pairM (rel e.bill L) 15 (fun x => (u x).dg i) (fun z => (v z).dg i)) ∧
    ∀ i j, pairM (rel e.bill L) 15 (fun x => (u x).ddg i j) (fun z => (v z).ddg i j) := by
  have hp : 3 ≤ 15 := by decide
  exact ⟨fun a b => e.more (fun I hi => (h I hi).g a b) hp,
    fun i a b => e.more (fun I hi => (h I hi).dg i a b) hp,
    fun i j a b => e.more (fun I hi => (h I hi).ddg i j a b) hp⟩

theorem pay {k} (hk : 150 + e.w L ≤ k) : P.Output L c d k := by
  have hu := e.upper H
  have hv := e.vol H
  have hl := e.more (const P L H.Λ) (by decide : 3 ≤ 15)
  have hr : P.HasDir L (fun x => (c x).rod) (fun z => (d z).rod) := H.jet
  obtain ⟨hg, hd, hdd⟩ := e.rod hr
  have hden := density _ hl hv hg hu hd hdd
  constructor
  · exact fun i j => e.collect (hu i j) (by decide) hk
  · exact e.collect hv (by decide) hk
  · exact fun i j l => e.collect (christ _ hu hd i j l) (by decide) hk
  · exact fun i j => e.collect (hden i j) (by decide) hk
  · exact fun i j => e.collect (Paying.mul _ hden hg i j) (by decide) hk
  · exact e.collect (lagr _ hl hv hu hd hdd) (by decide) hk
  · intro u v h
    obtain ⟨ha, hb, hc⟩ := e.rod h
    exact e.collect (linLagr _ hl hv hu hd hdd ha hb hc) (by decide) hk
  · intro u v h i
    obtain ⟨ha, hb, _⟩ := e.rod h
    exact e.collect (boundary _ hv hu hd ha hb i) (by decide) hk
end Reserve

theorem pay {c d} (H : P.Input L c d) : P.Output L c d (200 + 15 * L.card) :=
  (linear P).pay H (Nat.add_le_add_right (by decide) _)

theorem discount {c d} (H : P.Input L c d) (hs : P.Discount) :
    P.Output L c d 200 :=
  (flat P hs).pay H (by simp only [flat]; omega)

end Paying

/-! ## Rotation: first derivative and volume scaling on whole series,
then leaf scaling via a bill through L. -/

variable {σ R : Type} [Finite σ] [Field R] [CharZero R]
namespace Spin
open Series (C)
open Coffer

variable (c : Coffer σ R) (t δ a : R) (h : Rod (Series σ R))

def scale : Coffer σ R :=
  ⟨t ^ 2 * c.Λ, δ * c.μ, c.rod.scale (C t)⟩

def dir : Rod (Series σ R) :=
  (C a : Series σ R) • h.scale (C t)

omit [CharZero R] in
theorem part_scale (I : Finset σ) :
    (h.scale (C t)).part I = (h.part I).scale t := by
  unfold Rod.scale
  rw [← map_pow]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact funext fun i => Matrix.ext fun j k => Series.C_mul_apply _ (h.dg i j k) _
  · exact funext fun i => funext fun j => Matrix.ext fun k l => Series.C_mul_apply _ (h.ddg i j k l) _

omit [CharZero R] in
theorem jet_scale (I : Finset σ) :
    (scale c t δ).jet I = (c.jet I).scale t :=
  part_scale ..

omit [CharZero R] in
theorem part_dir (I : Finset σ) :
    (dir t a h).part I = a • (h.part I).scale t := by
  rw [← part_scale, dir]
  generalize h.scale _ = h'
  refine Prod.ext (Matrix.ext fun i j => Series.C_mul_apply a (h'.g i j) _) (Prod.ext ?_ ?_)
  · exact funext fun i => Matrix.ext fun j k => Series.C_mul_apply a (h'.dg i j k) _
  · exact funext fun i => funext fun j => Matrix.ext fun k l => Series.C_mul_apply a (h'.ddg i j k l) _

omit [CharZero R] in
theorem upperS : (scale c t δ).upperSeries = c.upperSeries := by
  rfl

theorem volS : (scale c t δ).volSeries = C δ * c.volSeries := by
  unfold volSeries Series.volM
  rw [show (scale c t δ).μ = δ * c.μ from rfl]
  rw [map_mul, mul_assoc]
  rfl

omit [CharZero R] in
theorem lambdaS : C (scale c t δ).Λ = (C t : Series σ R) ^ 2 * C c.Λ := by
  rw [← map_pow, ← map_mul]
  rfl

theorem christS :
    (scale c t δ).christSeries = (C t : Series σ R) • c.christSeries := by
  unfold christSeries
  rw [upperS]
  simpa only [one_smul, one_mul] using!
    EE.christ_rescale (one_mul 1) (C t) c.upperSeries c.rod.dg

theorem densityS :
    (scale c t δ).densitySeries = (C (δ * t ^ 2) : Series σ R) • c.densitySeries := by
  unfold densitySeries
  rw [upperS, volS, lambdaS, map_mul, map_pow]
  simpa only [one_smul, one_pow, one_mul, mul_one] using!
    EE.density_rescale (one_mul 1) (C t) (C δ) (C c.Λ) c.volSeries c.rod.g c.upperSeries
      c.rod.dg c.rod.ddg

theorem mixedS :
    (scale c t δ).mixedSeries = (C (δ * t ^ 2) : Series σ R) • c.mixedSeries := by
  rw [mixedSeries, mixedSeries, densityS, Matrix.smul_mul]
  rfl

theorem lagrS :
    (scale c t δ).lagrSeries = C (δ * t ^ 2) * c.lagrSeries := by
  unfold lagrSeries
  rw [upperS, volS, lambdaS, map_mul, map_pow]
  simpa only [one_smul, one_mul, mul_one] using!
    EE.lagr_rescale (one_mul 1) (C t) (C δ) (C c.Λ) c.volSeries c.upperSeries
      c.rod.dg c.rod.ddg

theorem linS :
    (scale c t δ).linLagrSeries (dir t a h) = C (a * δ * t ^ 2) * c.linLagrSeries h := by
  let k := h.scale (C t)
  unfold linLagrSeries
  rw [upperS, volS, lambdaS]
  change EE.linLagr _ _ _ _ _
    ((C a : Series σ R) • k.g) ((C a : Series σ R) • k.dg) ((C a : Series σ R) • k.ddg) = _
  rw [(EE.linLagr_linear ..).smul, smul_eq_mul, mul_assoc a, map_mul, mul_assoc]
  apply congrArg
  rw [map_mul, map_pow]
  simpa only [one_smul, one_mul, mul_one] using!
    EE.linLagr_rescale (one_mul 1) (C t) (C δ) (C c.Λ) c.volSeries c.upperSeries
      c.rod.dg c.rod.ddg h.g h.dg h.ddg

theorem boundaryS :
    (scale c t δ).boundarySeries (dir t a h) =
      (C (a * δ * t) : Series σ R) • c.boundarySeries h := by
  let k := h.scale (C t)
  unfold boundarySeries
  rw [upperS, volS]
  change EE.boundary _ _ _
    ((C a : Series σ R) • k.g) ((C a : Series σ R) • k.dg) = _
  rw [(EE.boundary_linear ..).smul, mul_assoc a, map_mul, mul_smul]
  apply congrArg
  rw [map_mul]
  simpa only [one_smul, one_mul, mul_one] using!
    EE.boundary_rescale (one_mul 1) (C t) (C δ) c.volSeries c.upperSeries c.rod.dg h.g h.dg

variable {c t δ a h} {θ : σ → R} {d : Coffer σ R} {L : Finset σ}

def leaf (θ : σ → R) : Bill σ (Unit → R) (Unit → R) where
  r I _ u v := v () = (∏ i ∈ I, θ i) * u ()
  mono h _ := h
  add h k := by rw [Pi.add_apply, Pi.add_apply, h, k, mul_add]
  neg h := by rw [Pi.neg_apply, Pi.neg_apply, h, mul_neg]
  zero _ := by simp
  one := by simp
  half := by simp
  mul dj h k := by rw [Pi.mul_apply, Pi.mul_apply, h, k, Finset.prod_union dj, mul_mul_mul_comm]

omit [Finite σ] in
theorem leafRod {u v : Rod R} (e : v = (∏ i ∈ L, θ i) • u) :
    (leaf θ).HasRod L 3 (fun _ => u) (fun _ => v) := by
  subst v
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

omit [Finite σ] in
theorem leaf_zero {u v p} (e : v = u) :
    (leaf θ).r ∅ p (fun _ => u) (fun _ => v) := by
  change v = _
  rwa [Finset.prod_empty, one_mul]

theorem leafDir {k} (T : Turns L t θ a h k) :
    (leaf θ).HasDir L (fun _ => dir t a h) (fun _ => k) := by
  intro I hi
  apply leafRod
  rw [part_dir, T I hi, smul_smul, mul_comm a]

theorem input (rot : c.Rotation d L t δ θ) :
    (leaf θ).Input L (fun _ => scale c t δ) (fun _ => d) := by
  have jet I (hi : I ⊆ L) : d.jet I = (∏ i ∈ I, θ i) • (scale c t δ).jet I := by
    rw [rot.jet I hi, jet_scale]
  have r : d.root = (scale c t δ).root := by
    rw [← jet_empty_g, jet _ (Finset.empty_subset _), Finset.prod_empty, one_smul, jet_empty_g]
  have di' : d.di = (scale c t δ).di := by rw [di, di, r]
  exact ⟨leaf_zero rot.Λ, leaf_zero rot.μ, leaf_zero di', leaf_zero (by rw [di', r]),
    fun I hi => leafRod (jet I hi)⟩

omit [Finite σ] in
theorem stitch {u v w f : R} {p} (h : (leaf θ).r L p (fun _ => u) (fun _ => v))
    (e : u = f * w) : v = (f * ∏ i ∈ L, θ i) * w := by
  change v = (∏ i ∈ L, θ i) * u at h
  rw [h, e, ← mul_assoc, mul_comm _ f]

theorem rotation (rot : c.Rotation d L t δ θ) : c.RotationFacts d L t δ θ := by
  have out := Paying.pay (input rot)
  constructor
  · have e : (scale c t δ).upper L = c.upper L := by rw [upper, upper, upperS]
    rw [← e]
    exact Matrix.ext fun i j => out.upper i j
  · exact stitch out.vol (by rw [vol, vol, volS, Series.C_mul_apply])
  · funext i j k
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact stitch (out.christ i j k) (by
      rw [christ, christ, christS, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        Series.C_mul_apply])
  · ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    exact stitch (out.density i j) (by
      rw [density, density, densityS, Series.mat_apply, Series.mat_apply, Matrix.smul_apply,
        smul_eq_mul, Series.C_mul_apply])
  · ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    exact stitch (out.mixed i j) (by
      rw [mixed, mixed, mixedS, Series.mat_apply, Series.mat_apply, Matrix.smul_apply,
        smul_eq_mul, Series.C_mul_apply])
  · exact stitch out.lagr (by rw [lagr, lagr, lagrS, Series.C_mul_apply])
  · intro _ _ _ T
    exact stitch (out.linLagr (leafDir T)) (by rw [linLagr, linLagr, linS, Series.C_mul_apply])
  · intro _ _ _ T
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    exact stitch (out.boundary (leafDir T) i) (by
      rw [boundary, boundary, boundaryS, Pi.smul_apply, smul_eq_mul, Series.C_mul_apply])

end Spin

/-! ## Empty and top coefficients

Applies the affine formula on multi-indices to squarefree ones. -/
namespace Affine
open Coffer Series

variable (c : Coffer σ R)

theorem vol_head : c.volSeries 0 = c.μ := by rw [volSeries, volM_zero, C_zero]

omit [CharZero R] in
theorem upper_head : mat c.upperSeries 0 = c.root⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  ext i j
  rw [mat_apply, upperSeries, invM_zero, C_zero]
  rfl

theorem density_empty :
    c.density ∅ =
      EE.density c.Λ c.μ c.root c.root⁻¹ (c.jet ∅).dg (c.jet ∅).ddg := by
  rw [density, densitySeries, jet, Rod.part, MI.mark_empty]
  ext i j
  rw [mat_apply]
  change (EE.Rel.graph (head : Series σ R →+* R)).r (9 * 0)
    (EE.density (C c.Λ) c.volSeries c.rod.g c.upperSeries c.rod.dg c.rod.ddg i j) _
  apply (EE.Rel.graph (head : Series σ R →+* R)).density
  · exact C_zero _
  · exact vol_head _
  · intro i j; rfl
  · intro i j; exact congrArg (fun m => m i j) (upper_head c)
  · intro i j k; rfl
  · intro i j k l; rfl

variable {c}
omit [CharZero R] in
theorem di_ok (hg : EE.IsMetric c.root) :
    C c.di (0 : MI σ) * c.rod.g.det 0 = 1 := by
  rw [C_zero, di, det_zero]
  exact inv_mul_cancel₀ hg.isUnit_det.ne_zero

omit [CharZero R] in
theorem upper_ok (hg : EE.IsMetric c.root) :
    c.upperSeries = c.rod.g⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  exact invM_mul (di_ok hg)

theorem vol_ok (hg : EE.IsMetric c.root) :
    c.volSeries * c.volSeries = (C c.μ * C c.μ * C c.di) * c.rod.g.det :=
  volM_sq (di_ok hg) EE.half_add_half

variable {L : Finset σ} {d : Coffer σ R}

omit [Finite σ] in
theorem mark_ne (ne : L.Nonempty) : MI.mark L ≠ 0 := by
  rw [← MI.mark_empty, ne_eq, MI.mark_inj]
  exact ne.ne_empty

omit [Finite σ] [Field R] [CharZero R] in
theorem agree {f g : Series σ R}
    (h : ∀ I, I ⊂ L → f (MI.mark I) = g (MI.mark I)) :
    Agree {m | m < MI.mark L} f g := by
  intro m hm
  change m < MI.mark L at hm
  obtain ⟨I, hi, rfl⟩ := MI.exists_mark hm.le
  exact h I ⟨hi, fun h' => hm.not_ge (MI.mark_le_mark.mpr h')⟩

variable (ne : L.Nonempty) (same : ∀ I, I ⊂ L → c.jet I = d.jet I)
include same

omit [Finite σ] [Field R] [CharZero R] in
theorem g : Agree {m | m < MI.mark L} (mat c.rod.g) (mat d.rod.g) :=
  agree fun I hi => congrArg Rod.g (same I hi)

include ne
omit [Finite σ] [Field R] [CharZero R] in
theorem root : c.root = d.root :=
  g same (MI.down_lt (mark_ne ne)).zero

omit [CharZero R] in
theorem upper_top (hg : EE.IsMetric c.root) :
    c.upper L - d.upper L = EE.linInv c.root⁻¹ ((c.jet L).g - (d.jet L).g) := by
  rw [upper, upper, upper_ok hg, upper_ok (root ne same ▸ hg)]
  exact ((Change.of_agree (g same)).inv_mat (mark_ne ne) hg.isUnit_det).diff

theorem density_top (e : c.Λ = d.Λ) (e' : c.μ = d.μ)
    (hg : EE.IsMetric c.root) (hm : c.μ ≠ 0) :
    c.density L - d.density L =
      EE.linDensity c.Λ c.μ c.root c.root⁻¹ (c.jet ∅).dg (c.jet ∅).ddg
        ((c.jet L).g - (d.jet L).g)
        ((c.jet L).dg - (d.jet L).dg)
        ((c.jet L).ddg - (d.jet L).ddg) := by
  have hd : EE.IsMetric d.root := root ne same ▸ hg
  have di' : c.di = d.di := by rw [di, di, root ne same]
  rw [density, density, densitySeries, densitySeries, ← e, upper_ok hg, upper_ok hd]
  rw [EE.density_top (mark_ne ne) (g same) hg _ _ (vol_ok hg) _ _ _]
  · rw [vol_head, C_zero, jet, Rod.part, MI.mark_empty]
    rfl
  · exact fun i => agree fun I hi => congrArg (fun r => r.dg i) (same I hi)
  · exact fun i j => agree fun I hi => congrArg (fun r => r.ddg i j) (same I hi)
  · rw [di', e', vol_ok hd]
  · rw [vol_head]; exact isUnit_iff_ne_zero.mpr hm
  · rw [vol_head, vol_head, e']

end Affine

public theorem folioTheory : FolioTheory where
  pay := Paying.pay
  discount := Paying.discount
  facts c := {
    rotation := Spin.rotation
    upper_empty := by rw [Coffer.upper, MI.mark_empty, Affine.upper_head]
    density_empty := Affine.density_empty c
    upper_top := Affine.upper_top
    density_top ne e e' same := Affine.density_top ne same e e'
  }

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Solo.Recipe.folioTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Recipe
