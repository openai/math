module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ButterflyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Agency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Boost.Fits

/-!
# Keyway Credit: accounting

Use the **actual solve**, bare and loaded as needed, to form an
invoice for a packet. Two independent audits are needed.

* In this file: the invoice pays for marker edits against stock.
  This is the step from ideal packets to *actual actuator*
  transactions (ADS F.C4). Oriented amplitudes are isolated
  exactly by clock rotations, before any slot analysis.
* In later files: the invoice has ideal charges, calculated from
  a formal packet. For this we'll need every squarefree degree
  of the bare experiment. At top degree we can withhold the
  metric and keep both mean charges.

We can do everything here in Cartesian coordinates, before
zooming to any particular pose.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith
open ZoomCalc E.Engine E.Engine.Butterfly
open scoped Classical FastAdd

variable [Zoom]

/-!
## Passing the clock wind through variations

The marker selection exploits the available Ward rotations at nonmask
clocks. Here we collect the basic rotation, multilinearity and face
lemmas in a form suited to arbitrary scalar readings.
-/

section

variable {ι σ : Type}

section

variable (θ : Clock ι)

/-- Translate a fuel in the clock coordinates only. -/
def wind : Fuel ι →ₗ[KC] Fuel ι where
  toFun v := (v.1, fun a x => v.2 a (x.1 + θ, x.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma wind_eq {u v} (h : u.1 = v.1)
    (e : ∀ a t x, u.2 a (t+θ, x) = v.2 a (t, x)) :
    wind θ u = v :=
  Prod.ext h (funext fun a => funext fun _ => e a _ _)

lemma wind_star (u : Fuel ι) : wind θ (star u) = star (wind θ u) := rfl

end

section

variable [Finite ι] [Axis.Theory] {h : Hearth ι} {f : Furnace ι} {l : Load}
  (hl : h.Lit f l)
include hl

variable {u v : σ → Fuel ι} {k : Fuel ι} (hk : h.Paid f l k)
include hk

lemma eventually_paid [Finite σ] (hu : ∀ i, h.Wild (u i)) :
    ∀ᶠ z in nhdsZ 0, h.Paid f l (affine k u z) := by
  obtain ⟨b, hb⟩ := (hl.scale_all hu).exists
  filter_upwards [disc_mem_nhdsZ b] using fun _ => hl.paid_disc hk hb

theorem rotate [Finite σ] (hu : ∀ i, h.Wild (u i)) (hv : ∀ i, h.Wild (v i))
    {r s : Fuel ι → KC} {θ}
    (hs : ∀ {x y}, h.Paid f l x → h.Paid f l y → wind θ x = y → r x = s y)
    (hw : wind θ k = k) (he : ∀ i, wind θ (u i) = v i) (S : Finset σ) :
    variation r k u S = variation s k v S := by
  rw [variation_eq_mixed, variation_eq_mixed]
  refine mixed_congr ?_ S
  filter_upwards [eventually_paid hl hk hu, eventually_paid hl hk hv] with z a b
  refine hs a b ((affine_map ((wind θ).restrictScalars K) k u z).trans ?_)
  simp only [LinearMap.restrictScalars_apply, hw, he]

open Function

variable [ButterflyTheory] [GenericTheory]
variable {r : Fuel ι → KC} (hr : Spark h f l r)
include hr

lemma variation_factors [Finite σ] (hu : ∀ i, h.Wild (u i)) (c : σ → KC) (S : Finset σ) :
    variation r k (fun i => c i • u i) S = (∏ i ∈ S, c i) * variation r k u S := by
  let v (T : Finset σ) i := if i ∈ T then c i • u i else u i
  have aux (T) (ht : T ⊆ S) :
      variation r k (v T) S = (∏ i ∈ T, c i) * variation r k u S := by
    induction T using Finset.induction_on with
    | empty => simp [v]
    | @insert i T hi ih =>
      obtain ⟨hiS, ht⟩ := Finset.insert_subset_iff.mp ht
      have hv (j) : h.Wild (v T j) := by
        unfold v
        split
        · exact hl.wild_smul (hu _) _
        · exact hu j
      have e : v (insert i T) = update (v T) i (c i • v T i) := by
        funext j
        by_cases hj : j = i <;> simp [hj, v, hi]
      rw [e, hr.slot_smul hl hk hv hiS (hv i), update_eq_self, ih ht, Finset.prod_insert hi, mul_assoc]
  rw [← aux S le_rfl]
  exact variation_congr_dir r k (fun i hi => by simp [v, hi])

omit [Axis.Theory] in
lemma difZ_add {a b} (ha : h.Wild a) (hb : h.Wild b) :
    difZ r k (a+b) = difZ r k a + difZ r k b := by
  simpa using hr.slot_add hl hk (fun _ => ha) (Finset.mem_singleton_self ()) ha hb

lemma difZ_mul {a} (ha : h.Wild a) (c : KC) :
    difZ r k (c • a) = c * difZ r k a := by
  simpa using hr.slot_smul hl hk (fun _ => ha) (Finset.mem_singleton_self ()) ha c

lemma difZ_vanish {a} (ha : h.Wild a) {θ}
    (hs : ∀ {x y}, h.Paid f l x → h.Paid f l y → wind θ x = y → r x = r y)
    (hw : wind θ k = k) (he : wind θ a = KC.I • a) :
    difZ r k a = 0 := by
  have e := rotate hl hk (fun _ => ha) (fun _ => hl.wild_smul ha KC.I)
    hs hw (fun _ => he) {()}
  rw [variation_singleton, variation_singleton, difZ_mul hl hk hr ha] at e
  have ne : (1:KC) ≠ KC.I := fun eq => by simpa using congrArg KC.im eq
  by_contra nz
  exact ne (mul_right_cancel₀ nz ((one_mul _).trans e))

variable [Fintype σ]

lemma two_vanish (hu : ∀ i, h.Wild (u i)) {θ}
    (hs : ∀ {x y}, h.Paid f l x → h.Paid f l y → wind θ x = y → r x = r y)
    (hw : wind θ k = k)
    {i j : σ} (ne : i ≠ j) (hi : wind θ (u i) = KC.I • u i)
    (hj : wind θ (u j) = KC.I • u j)
    (he : ∀ d, d ≠ i → d ≠ j → wind θ (u d) = u d) :
    variation r k u Finset.univ = 0 := by
  let c (d) := (if d = i then KC.I else 1) * (if d = j then KC.I else 1)
  have e (d) : wind θ (u d) = c d • u d := by
    by_cases di : d = i
    · simpa [di, c, ne]
    by_cases dj : d = j
    · simpa [dj, c, ne.symm]
    simpa [c, di, dj] using he d di dj
  have p := rotate hl hk hu (fun d => hl.wild_smul (hu d) (c d)) hs hw e Finset.univ
  have cp : ∏ d, c d = -1 := by
    unfold c
    rw [Finset.prod_mul_distrib]; simp
  rw [variation_factors hl hk hr hu, cp, neg_one_mul] at p
  exact self_eq_neg.mp p

end

/-! ## Analytic estimate on a union of faces -/

section

variable [Finite σ] [ArcTheory]

lemma faces_disc {f : (σ → K) → KC} {b p q : ℝ} {S : Finset σ}
    (hf : Hol f (disc b 0))
    (hp : ∀ z ∈ disc b 0, Price p (f z))
    (hv : ∀ z ∈ disc b 0, ∀ i ∈ S, z i = 0 → f z = 0)
    {z} (hq : b < q) (hz : Price q z) :
    Price (p + (q - b) + S.card * (q - b)) (f z - (∏ i ∈ S, z i) • mixed S f) := by
  let L := mon b • (LinearMap.id : (σ → K) →ₗ[K] σ → K)
  have hm (x) (hx : High 0 x) : L x ∈ disc b 0 := by
    simpa [disc, L] using (Price.mon b).smul_high hx
  have hf' : Hol (fun x => f (L x)) (disc 0 0) :=
    fun _ hg hg' => hf (hg.linear L) (fun _ ht => hm _ (by simpa [disc] using hg' ht))
  have hv' (x) (hx : High 0 x) (i) (hi : i ∈ S) (hz : x i = 0) : f (L x) = 0 :=
    hv _ (hm _ hx) i hi (by simp [L, hz])
  let y := mon (-b) • z
  have hy : Price (q-b) y := ((Price.mon _).smul hz).mono (by rarith)
  have hy' : L y = z := by simp [L, y, smul_smul, ← mon_add]
  have P := faces hf' (fun _ hx => hp _ (hm _ hx)) hv' (sub_pos.mpr hq) hy (fun i _ => hy i)
  have df : HolAt f 0 := ⟨_, hf⟩
  have e : mixed S (fun x => f (L x)) = (∏ _i ∈ S, mon b) • mixed S f := by
    rw [mixed, mixed, variation_eq, variation_eq, iterZ_linear, map_zero]
    simpa [L] using df.iterZ_dir_smul (fun _ => mon b) (fun i => Butterfly.unit (S.equivFin.symm i).val)
  have hyprod : (∏ i ∈ S, y i) * (∏ _i ∈ S, mon b) = ∏ i ∈ S, z i := by
    rw [mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun hy' i
  simpa only [hy', e, smul_smul, hyprod, Finset.sum_const, nsmul_eq_mul] using P

end

section

variable [Fintype σ] [ArcTheory] [DecidableEq σ]

theorem faces_marker {r : Fuel ι → KC} {k : Fuel ι} {w : σ → Fuel ι}
    {j : σ} {p q b : ℝ}
    (hf : Hol (fun z => r (affine k w z)) (disc b 0))
    (hp : ∀ z ∈ disc b 0, Price p (r (affine k w z)))
    (hv : ∀ z ∈ disc b 0, z j = 0 → ∀ i, i ≠ j → z i = 0 →
      difZ r (affine k w z) (w j) = 0)
    {t : K} (hq : b < q) (ht : Price q t) :
    Price (p - b + (q-b) + ↑(Fintype.card σ - 1) * (q-b))
      (difZ r (k + ∑ i ∈ Finset.univ.erase j, t • w i) (w j) -
        t ^ (Fintype.card σ - 1) • variation r k w Finset.univ) := by
  let P : (σ → K) →ₗ[K] (σ → K) :=
    LinearMap.id - LinearMap.smulRight (LinearMap.proj j) (Butterfly.unit j)
  have Pe (z) : P z = z - z j • Butterfly.unit j := rfl
  have Pj (z) : P z j = 0 := by simp [Pe]
  have Ph {z} (hz : z ∈ disc b 0) : P z ∈ disc b 0 := by
    simp only [Pe, disc, Set.mem_ofPred_eq, sub_zero] at hz ⊢
    exact hz.sub (by simpa using (hz.apply j).smul_price (price_unit j))
  let d x := variation r (affine k w x) w {j}
  have hd : Hol (fun x => d (P x)) (disc b 0) :=
    fun _ hg hg' => hol_variation hf (.disc ..) _ (hg.linear P) (fun _ ht => Ph (hg' ht))
  have hp' (x) (hx : x ∈ disc b 0) : Price (p-b) (d (P x)) := by
    unfold d
    rw [← variation_affine, variation_singleton]
    simpa using hf.price_difZ_disc hp (Ph hx) (price_unit j)
  have hv' (x) (hx : x ∈ disc b 0) (i) (hi : i ∈ Finset.univ.erase j) (hx' : x i = 0) :
      d (P x) = 0 := by
    have hij := (Finset.mem_erase.mp hi).1
    unfold d
    rw [variation_singleton]
    exact hv _ (Ph hx) (Pj x) i hij (by simp [Pe, hx', unit_of_ne hij])
  have e : mixed (Finset.univ.erase j) (fun x => d (P x)) = variation r k w Finset.univ := by
    rw [← mixed_project d]
    · unfold d
      rw [mixed_variation ⟨_, hf⟩]
      · simp
      · simp
    · intro i hi
      simp [Pe, unit_of_ne (Finset.mem_erase.mp hi).1.symm]
  have ea : affine k w (P (fun _ => t)) = k + ∑ i ∈ Finset.univ.erase j, t • w i := by
    rw [affine_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      Pj, zero_smul, add_zero]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    simp [Pe, unit_of_ne (Finset.mem_erase.mp hi).1]
  have g := faces_disc hd hp' hv' (z := fun _ => t) hq (fun _ => ht)
  rw [e] at g
  simpa [d, ea] using g

end

end

/-!
## The unit bare experiment

We pack the n seed legs into a "batch". At bare load they give a
pure coefficient system, by differentiating the actual solve. We cash
out the full coefficient for the two relevant mean outputs: effective
energy and optical J. For now we just note basic bounds and how to
carry symmetries of the energy.
-/

section

/-- A unit experiment. -/
structure Batch (ι : Type) (n : ℕ) extends Shop ι where
  w : Fin n → Sky → MP ι
  j : Fin n

variable {ι : Type} {n : ℕ}

namespace Batch

variable [Finite ι]

variable (b : Batch ι n)

structure Ready : Prop extends b.Open where
  usable (i) : b.Usable (b.w i)
  size : n ≤ 24

def till : Fuel ι := (b.nominal, 0)
def token (i : Fin n) : Fuel ι := (0, b.w i)

def slip : Finset (Fin n) → Output ι :=
  b.stove.response .bare b.till b.token

def invoice : Invoice := ((b.slip Finset.univ).eff, (b.slip Finset.univ).J)

/-- Small price loss per marked token. -/
def discount := -(b.B/100000)

/-- At the bare load, we can work on a disc as large as this. -/
def radius := b.B/1000

abbrev legit := b.hearth.Paid b.stove

namespace Ready

variable {b} (h : b.Ready)
include h

lemma valid : b.oracle.Valid := (h.lit .bare).valid

lemma facts :
    0 < b.oracle.w ∧ 10^20*b.oracle.w ≤ b.B ∧
    10^6*b.B ≤ b.M ∧ 10^6*b.M ≤ b.L :=
  ⟨h.valid.pos, h.fee, h.reserve, h.stock⟩

lemma B_pos : 0 < b.B := by rarith [h.facts]
lemma M_pos : 0 < b.M := by rarith [h.facts]
lemma L_pos : 0 < b.L := by rarith [h.facts]

lemma size_real : (n:ℝ) ≤ 24 := by exact_mod_cast h.size

lemma size_sub : (↑(n-1):ℝ) ≤ 24 := by
  exact_mod_cast (Nat.sub_le n 1).trans h.size

lemma bare : b.legit .bare b.till := (h.lit .full).paid_bare h.paid

lemma discount_token (i) : Price b.discount (b.token i) := ⟨.zero, (h.usable i).price⟩

lemma wild (i) : b.hearth.Wild (b.token i) where
  met := (h.lit .bare).wild_zero.met
  symm := (h.lit .bare).wild_zero.symm
  wave := (h.usable i).self
  bound := ⟨_, h.discount_token i⟩

lemma fits {p} {u : Fuel ι} (l)
    (hu : b.hearth.Wild u) (hp : Price p u)
    (he : b.oracle.floor l + b.oracle.w ≤ p) :
    b.hearth.Fits b.stove l u :=
  ⟨hu, hp.1.mono (by rarith [he, h.valid.pos]), hp.2.mono he⟩

variable [Axis.Theory]

lemma fits_token (i) : b.hearth.Fits b.stove .bare (mon b.radius • b.token i) :=
  h.fits _ ((h.lit .bare).wild_real_smul (h.wild i) _)
    ((Price.mon _).smul (h.discount_token i)) (by
      simp only [Oracle.floor, discount, radius]
      rarith [h.facts])

lemma fits_small {u : Fuel ι} (l) (hu : b.hearth.Wild u) (hp : Price b.discount u) :
    b.hearth.Fits b.stove l (mon b.M • u) :=
  h.fits l ((h.lit l).wild_real_smul hu _) ((Price.mon _).smul hp) (by
    unfold discount; rarith [h.facts, h.base, h.valid.floor_le l])

variable [ButterflyTheory]

omit [Axis.Theory] in
lemma burn (S) : Burn b.hearth b.stove .bare b.till b.token S :=
  (h.lit .bare).burn h.bare h.wild S

variable [ArcTheory]

lemma fee_token {r} (hr : Spark b.hearth b.stove .bare r)
    (hp : ∀ k, b.legit .bare k → Price 0 (r k - r b.till))
    {S : Finset (Fin n)} (hs : S.Nonempty) :
    Price (-(b.B/4)) (variation r b.till b.token S) := by
  have hf := hr.hol_disc (h.lit .bare) h.bare h.fits_token
  have hv := price_mixed (hf.sub (.const (r b.till)))
    (fun _ hz => hp _ ((h.lit .bare).paid_disc h.bare h.fits_token hz)) S
  rw [mixed_sub ⟨_, hf⟩ (.const _), mixed_const hs, sub_zero, ← variation_eq_mixed] at hv
  have card : (S.card:ℝ) ≤ 24 := by
    exact_mod_cast (S.card_le_univ.trans (Fintype.card_fin n).le).trans h.size
  exact hv.mono (by unfold radius; rarith [h.B_pos, h.B_pos * card])

section Energy

private abbrev curve (b : Batch ι n) z := (b.stove.solve .bare (affine b.till b.token z)).eff

omit [ArcTheory] [Axis.Theory] in
lemma eff_spark (l σ x a c) :
    Spark b.hearth b.stove l (fun k => (b.stove.solve l k).eff σ x a c) :=
  ((h.lit l).plume_eff a c).spark (x := (σ, 0, x)) (Set.mem_univ _)

omit [ArcTheory] in
private lemma curve_hol (σ x) : HolAt (fun z => curve b z σ x) 0 :=
  ⟨b.radius, fun _ hg hg' a c =>
    (h.eff_spark .bare σ x a c).hol_disc (h.lit .bare) h.bare h.fits_token hg hg'⟩

private lemma energy (S σ x) : (b.slip S).eff σ x = mixed S (fun z => curve b z σ x) := by
  ext a c : 1
  exact ((h.burn S).eff σ x a c).trans ((variation_eq_mixed ..).trans
    (mixed_linear (h.curve_hol σ x) (Matrix.entryLinearMap K KC a c) S))

lemma ties (σ x τ y) (f : KM →ₗ[KC] KM) (a : ℝ)
    (t : ∀ c, Price a c → b.bareEff b.w c σ x = f (b.bareEff b.w c τ y)) (S) :
    (b.slip S).eff σ x = f ((b.slip S).eff τ y) := by
  rw [h.energy, h.energy]
  refine (mixed_congr ?_ _).trans (mixed_linear (h.curve_hol τ y) (f.restrictScalars K) S)
  filter_upwards [disc_mem_nhdsZ a] with z hz
  have e : curve b z = b.bareEff b.w (fun i => z i) := by
    have k : affine b.till b.token z = (b.nominal, ∑ i, (z i : KC) • b.w i) := by
      apply Prod.ext <;> simp [affine_eq, till, token, Prod.fst_sum, Prod.snd_sum]
      exact Finset.sum_congr rfl fun _ _ => (IsScalarTower.algebraMap_smul KC _ _).symm
    unfold curve
    rw [k]
    rfl
  rw [e]
  have hz' : High a z := by simpa [disc] using hz
  exact t _ fun i => (hz'.price.apply i).ofK

lemma symm [BoilerTheory] (S σ x) : ((b.slip S).eff σ x).IsSymm := by
  rw [h.energy]
  let L : KM →ₗ[K] KM := (Matrix.transposeLinearEquiv ..).toLinearMap
  refine (mixed_linear (h.curve_hol σ x) L S).symm.trans ?_
  refine mixed_congr ?_ S
  filter_upwards [eventually_paid (h.lit .bare) h.bare h.wild] with z hz
  unfold curve Output.eff
  rw [← Clock.mean_map (fun _ => L)]
  refine Clock.mean_congr (fun θ => ?_)
  rw [Furnace.solve_F]
  exact h.valid.symm (((h.lit .bare).ticket hz).ready σ θ) x

end Energy

omit [Axis.Theory] [ArcTheory] in
lemma J_spark (l σ) {x} (hx : x ∈ b.Ω) :
    Spark b.hearth b.stove l (fun k => (b.stove.solve l k).J σ x) :=
  (h.lit l).plume_J.spark (x := (σ, 0, x)) hx

variable [BoilerTheory]

omit [Axis.Theory] [ArcTheory] [ButterflyTheory] in
lemma close {l k k'} (hk : b.legit l k) (hk' : b.legit l k') :
    (b.stove.solve l k).Close b.Ω 0 (b.stove.solve l k') := by
  have hp : Price (b.oracle.floor l) (k-k') :=
    ⟨fun σ => (hk.metric.2 σ).price.sub_trans (hk'.metric.2 σ).price.sub_symm,
      (hk.price.sub hk'.price).mono (by rarith [h.valid.pos])⟩
  exact ((h.lit l).stability hk hk' hp).mono (by rarith [h.valid.floor_large l, h.valid.pos])

lemma price_y {S : Finset (Fin n)} (hs : S.Nonempty) :
    Price (-(b.B/4)) (b.slip S).y :=
  fun σ x a c => h.fee_token (((h.lit .bare).plume_y a c).spark (Set.mem_univ (σ, x)))
    (fun _ hk => (h.close hk h.bare).y σ x a c) hs

lemma cost : b.Cost (-(b.B/4)) b.invoice := by
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨b.j, Finset.mem_univ _⟩
  constructor
  · intro σ x a c
    dsimp only [invoice, slip]
    rw [(h.burn _).eff]
    exact h.fee_token (h.eff_spark .bare σ x a c)
      (fun _ hk => (h.close hk h.bare).eff σ x a c) ne
  · intro σ x hx
    exact h.fee_token (h.J_spark .bare σ hx)
      (fun _ hk => (h.close hk h.bare).J σ x hx) ne

end Ready
end Batch

end

/-!
## Single-marker purification

Work with a reading of the mean outputs of a legitimate solve. Apply
the Ward protocol on the unmarked stock. This gives a precise
derivative in the lone marker direction by comparison with a full
ticket coefficient.

* The derivative vanishes on each face missing a stock wave.
* The coefficient sees only one orientation of each stock wave.
-/

section

variable {ι : Type} {n : ℕ}

namespace Batch

variable [Finite ι]

variable (b : Batch ι n)

/-- Any single site (eff or J). Rotations preserve the full reading. -/
structure Badge (r : Output ι → KC) : Prop where
  spark (l) : Spark b.hearth b.stove l (fun k => r (b.stove.solve l k))
  price {o o' p} : o.Close b.Ω p o' → Price p (r o - r o')
  shift (θ) {k k'} : b.Paid k → b.Paid k' → wind θ k = k' →
    r (b.stove.solve .full k) = r (b.stove.solve .full k')

/-- Subtract a constant so readings are cost-free. -/
def tillRead (r : Output ι → KC) (l) k :=
  r (b.stove.solve l k) - r (b.stove.solve l b.till)

/-- Stock: both orientations except at the marker. -/
def pair (i) := if i = b.j then b.token i else plus (b.token i)

/-- The clean experiment around fuel k. -/
def cart (k : Fuel ι) := k + ∑ i ∈ Finset.univ.erase b.j, b.amp • b.pair i

/-- A symmetric backdrop near nominal fuel. -/
structure Stock (k : Fuel ι) : Prop where
  paid : b.Paid k
  near : Price (100000*b.M) (k-b.till)
  ward : Shop.Ward b.w b.j k.2

omit [Finite ι] in
lemma pair_j : b.pair b.j = b.token b.j := ite_eq_left rfl

variable {b} {k : Fuel ι} {r : Output ι → KC}

lemma Stock.rotate (e : b.Stock k) {i} (hi : i ≠ b.j) :
    ∃ θ, wind θ k = k ∧ wind θ (b.token b.j) = KC.I • b.token b.j ∧
      wind θ (star (b.token i)) = KC.I • star (b.token i) ∧
      ∀ d, d ≠ i → d ≠ b.j →
        wind θ (b.token d) = b.token d ∧ wind θ (b.pair d) = b.pair d := by
  obtain ⟨θ, hk, hj, hn, hd⟩ := e.ward _ hi
  refine ⟨θ, wind_eq _ rfl hk, wind_eq _ (by simp [token]) hj, ?_, ?_⟩
  · have eq : wind θ (b.token i) = (-KC.I) • b.token i :=
      wind_eq _ (by simp [token]) hn
    rw [wind_star, eq, star_smul]
    simp
  · intro d di dj
    have eq : wind θ (b.token d) = b.token d := wind_eq _ rfl (hd d di dj)
    exact ⟨eq, by rw [pair, ite_eq_right dj, plus, map_add, wind_star, eq]⟩

namespace Ready

variable (h : b.Ready)
include h

lemma discount_star (i) : Price b.discount (star (b.token i)) := by
  refine ⟨?_, ?_⟩
  · change Price _ (star (0 : Sky → MF))
    rw [star_zero]; exact .zero
  · intro σ x a c
    exact ((h.usable i).price σ x c a).conj

lemma wild_star (i) : b.hearth.Wild (star (b.token i)) := by
  have e : (star (b.token i)).1 = 0 := star_zero _
  exact ⟨by rw [e]; exact (h.lit .bare).wild_zero.met,
    fun _ _ => by rw [e]; exact Matrix.isSymm_zero, (h.usable i).conj, ⟨_, h.discount_star i⟩⟩

lemma wild_pair (i) : b.hearth.Wild (b.pair i) := by
  unfold pair
  split
  · exact h.wild i
  · exact (h.lit .full).wild_add (h.wild i) (h.wild_star i)

lemma fits_pair [Axis.Theory] (i) :
    b.hearth.Fits b.stove .full (mon b.M • b.pair i) := by
  refine h.fits_small _ (h.wild_pair i) ?_
  unfold pair
  split
  · exact h.discount_token i
  · exact (h.discount_token i).add (h.discount_star i)

lemma amp_re : (b.amp.re : KC) = b.amp := by
  have e := congrArg KC.im h.real
  rw [KC.star_def, KC.conj_im] at e
  exact KC.ext (by simp) (by simp [self_eq_neg.mp e.symm])

lemma amp_smul (x : Fuel ι) : b.amp.re • x = b.amp • x := by
  exact (IsScalarTower.algebraMap_smul KC _ _).symm.trans (congrArg (· • x) h.amp_re)

lemma paid_cart [Axis.Theory] (hk : b.Paid k) : b.Paid (b.cart k) := by
  let c i := if i = b.j then (0 : K) else b.amp.re
  have p : Price b.L c := by
    intro i; unfold c
    split
    · exact .zero
    · exact h.amp.price.re
  have pc : c ∈ disc b.M 0 := by
    simpa [disc] using p.high (show b.M < b.L by rarith [h.facts])
  have e : affine k b.pair c = b.cart k := by
    rw [affine_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ b.j)]
    simp only [c, ite_true, zero_smul, add_zero, cart]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [ite_eq_right (Finset.mem_erase.mp hi).1, h.amp_smul]
  exact e ▸ (h.lit .full).paid_disc hk h.fits_pair pc

/-- Replace any buyer by a clean cart to high precision. -/
lemma buyer (hk : b.Buyer b.w b.j k) :
    ∃ z, b.Stock z ∧ Price (100*b.L) (k - b.cart z) := by
  obtain ⟨v, wave, pv, ward, err⟩ := hk.seed
  let z := (k.1, v)
  have paid : b.Paid z :=
    ⟨hk.paid.metric, wave, pv.mono (by
      rarith [h.facts, h.base, h.valid.floor_le .full])⟩
  have near : Price (100000*b.M) (z-b.till) :=
    ⟨hk.metric, by simpa [z, till]⟩
  refine ⟨z, ⟨paid, near, ward⟩, ?_, ?_⟩
  · have fst (i) : (b.pair i).1 = 0 := by
      unfold pair; split
      · rfl
      · simp [plus, token]
    simp [cart, z, Prod.fst_sum, fst]
  · rw [cart, Prod.snd_sub, Prod.snd_add, Prod.snd_sum]
    have snd (i) (hi : i ∈ Finset.univ.erase b.j) :
        (b.amp • b.pair i).2 = plus (b.amp • b.w i) := by
      rw [pair, ite_eq_right (Finset.mem_erase.mp hi).1]
      simp only [plus, smul_add, star_smul, h.real]
      rfl
    rw [Finset.sum_congr rfl snd]
    exact err

end Ready

namespace Badge

variable (hr : b.Badge r)
include hr

lemma lit (l) : Spark b.hearth b.stove l (b.tillRead r l) :=
  (hr.spark l).sub (.const _)

lemma shift' (θ) {k k'} (hk : b.Paid k) (hk' : b.Paid k')
    (e : wind θ k = k') :
    b.tillRead r .full k = b.tillRead r .full k' :=
  by unfold tillRead; rw [hr.shift _ hk hk' e]

variable (h : b.Ready)
include h

lemma price_full [BoilerTheory] (k) (hk : b.Paid k) :
    Price 0 (b.tillRead r .full k) :=
  hr.price (h.close hk h.paid)

variable [Axis.Theory] [ButterflyTheory] [GenericTheory]

/-- Marker derivative at a face. -/
private lemma face (e : b.Stock k)
    {z} (hz : z ∈ disc b.M 0) (hj : z b.j = 0) {i} (hi : i ≠ b.j) (hz' : z i = 0) :
    difZ (b.tillRead r .full) (affine k b.pair z) (b.pair b.j) = 0 := by
  rw [pair_j]
  obtain ⟨θ, hk, ht, _, hb⟩ := e.rotate hi
  refine difZ_vanish (h.lit .full) ((h.lit .full).paid_disc e.paid h.fits_pair hz)
    (hr.lit .full) (h.wild _) (hr.shift' θ) ?_ ht
  refine (affine_map ((wind θ).restrictScalars K) k b.pair z).trans ?_
  simp only [affine_eq, LinearMap.restrictScalars_apply, hk]
  refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
  by_cases di : d = i
  · simp [di, hz']
  by_cases dj : d = b.j
  · simp [dj, hj]
  rw [(hb d di dj).2]

open Function Finset

lemma orient (e : b.Stock k) :
    variation (b.tillRead r .full) k b.pair univ =
      variation (b.tillRead r .full) k b.token univ := by
  let w (s : Finset (Fin n)) d := if d ∈ s then b.pair d else b.token d
  let V (x : Fin n → Fuel ι) := variation (b.tillRead r .full) k x univ
  suffices ∀ s, V (w s) = V b.token from by simpa [w] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [w]
  | @insert i s hi ih =>
    have ins : w (insert i s) = update (w s) i (b.pair i) := by
      funext d
      by_cases di : d = i <;> simp [w, di]
    have upd : update (w s) i (b.token i) = w s :=
      (show w s i = b.token i from ite_eq_right hi) ▸ update_eq_self i (w s)
    rw [← ih, ins]
    by_cases ne : i = b.j
    · subst i; rw [pair_j, upd]
    have hw (d) : b.hearth.Wild (w s d) := by
      unfold w
      split
      · exact h.wild_pair d
      · exact h.wild d
    dsimp only [V]
    rw [pair, ite_eq_right ne, plus, (hr.lit .full).slot_add (h.lit .full) e.paid hw
      (mem_univ i) (h.wild i) (h.wild_star i), upd]
    obtain ⟨θ, hk, hj, hc, hb⟩ := e.rotate ne
    refine add_eq_left.mpr
      (two_vanish (h.lit .full) e.paid (hr.lit .full) ?_ (hr.shift' θ) hk ne ?_ ?_ ?_)
    · intro d
      by_cases di : d = i
      · simpa [di] using h.wild_star i
      simpa [di] using hw d
    · simpa
    · simpa [Ne.symm ne, w, pair_j]
    · intro d di dj
      rw [update_of_ne di]
      unfold w
      split
      · exact (hb d di dj).2
      · exact (hb d di dj).1

variable [ArcTheory] [BoilerTheory]

/-- Single-marker derivative in a clean cart. -/
lemma clean (e : b.Stock k) :
    Price (↑(n-1) * b.L + 5000*b.M)
      (difZ (b.tillRead r .full) (b.cart k) (b.token b.j) -
        b.amp^(n-1) * variation (b.tillRead r .full) k b.token univ) := by
  have p := faces_marker ((hr.lit .full).hol_disc (h.lit .full) e.paid h.fits_pair)
    (fun _ hz => hr.price_full h _ ((h.lit .full).paid_disc e.paid h.fits_pair hz))
    (fun _ hz hj _ hi => hr.face h e hz hj hi) (by rarith [h.facts]) h.amp.price.re
  have sm (x : KC) : (b.amp.re ^ (n-1)) • x = b.amp ^ (n-1) * x := by
    have ee : algebraMap K KC b.amp.re = b.amp := h.amp_re
    rw [Algebra.smul_def, map_pow, ee]
  simp only [Fintype.card_fin, pair_j, h.amp_smul, sm, hr.orient h e] at p
  exact p.mono (by rarith [h.M_pos * h.size_sub, h.facts])

end Badge
end Batch

end

/-!
## Cash value under an actual purchase

After marker purification, one only has to pay for:
* changing the backdrop to the nominal one (and dropping other
  stock); and
* toggling off the loads to get to the pure bare experiment.

Both have ample slack because they are paid *after* the cost of
bringing down every non-marker factor. The actual residual seed
edit is treated before purification, thus costs more; that seed is
appropriately more expensive. Cf. ADS F C4.
-/

section

variable {ι : Type} {n : ℕ}

namespace Batch

variable [Finite ι]

variable (b : Batch ι n)

/-- Close even through the entire load tower. -/
def Clear : Prop :=
  ∀ k, b.Paid k →
    (b.stove.solve .full k).Close b.Ω (100000*b.M) (b.stove.solve .bare k)

def watermark (r : Output ι → KC) :=
  variation (fun k => r (b.stove.solve .bare k)) b.till b.token Finset.univ

def letter (c : KC) := c / b.amp^(n-1)

abbrev edit (c : KC) := b.toShop.edit n (b.w b.j) c

omit [Finite ι] in
lemma payment (c) : b.edit c =
    b.letter c • b.token b.j + star (b.letter c) • star (b.token b.j) := by
  rw [← star_smul]
  unfold token
  apply Prod.ext
  · change (0:Sky → MF) = _ • (0:Sky → MF) + star (_ • (0:Sky → MF))
    simp
  · rfl

namespace Ready

variable {b} (h : b.Ready)
include h

lemma letter_price {p c} (hc : Price p c) :
    Price (p - ↑(n-1)*b.L) (b.letter c) :=
  hc.div (h.amp.pow _).low

lemma fits_edit [Axis.Theory] {q c} (hc : Price (q-b.B/2) c) :
    b.hearth.Fits b.stove .full (mon (-(q-30*b.L)) • b.edit c) := by
  let u := h.lit .full
  rw [payment]
  have p := h.letter_price hc
  refine h.fits _ (u.wild_real_smul (u.wild_add (u.wild_smul (h.wild _) _)
    (u.wild_smul (h.wild_star _) _)) _)
    ((Price.mon _).smul ((p.smul (h.discount_token _)).add
      ((show Price _ (star _) from p.conj).smul (h.discount_star _)))) ?_
  unfold discount
  rarith [h.facts, h.base, h.valid.floor_le .full, h.L_pos*h.size_sub]

end Ready

namespace Badge

variable [Axis.Theory] [ButterflyTheory] [ArcTheory] [BoilerTheory]
variable {b} {r} (hr : b.Badge r) (h : b.Ready)
include hr h

variable {k k' : Fuel ι}

/-! ## Comparisons -/

omit [BoilerTheory] in
private lemma gap {l} (hk : b.Paid k) (hk' : b.legit l k')
    {p}
    (g : ∀ d, b.Paid (k + d) → b.legit l (k'+d) →
      Price p (b.tillRead r .full (k+d) - b.tillRead r l (k'+d)))
    (S : Finset (Fin n)) :
    Price (p - S.card*b.M)
      (variation (b.tillRead r .full) k b.token S - variation (b.tillRead r l) k' b.token S) := by
  have w l i := h.fits_small l (h.wild i) (h.discount_token i)
  have f := (hr.lit .full).hol_disc (h.lit .full) hk (w .full)
  have f' := (hr.lit l).hol_disc (h.lit l) hk' (w l)
  rw [variation_eq_mixed, variation_eq_mixed, ← mixed_sub ⟨_, f⟩ ⟨_, f'⟩]
  exact price_mixed (f.sub f') (fun _ hz => g _
    ((h.lit .full).paid_disc hk (w .full) hz) ((h.lit l).paid_disc hk' (w l) hz)) S

private lemma actual_gap (hk : b.Paid k) (hk' : b.Paid k')
    (hp : Price (100*b.L) (k-k')) :
    Price (↑(n-1) * b.L + 5000*b.M)
      (difZ (b.tillRead r .full) k (b.token b.j) - difZ (b.tillRead r .full) k' (b.token b.j)) := by
  rw [← variation_singleton, ← variation_singleton]
  refine (hr.gap h (p := 100*b.L - 10^5*b.oracle.w) hk hk' ?_ _).mono (by
    rw [Finset.card_singleton, Nat.cast_one]
    rarith [h.facts, h.L_pos*h.size_sub])
  intro d hd hd'
  rw [tillRead, tillRead, sub_sub_sub_cancel_right]
  exact hr.price ((h.lit .full).stability hd hd' (by simpa using hp))

private lemma bare_gap (z : b.Clear) (e : b.Stock k) :
    Price (5000*b.M)
      (variation (b.tillRead r .full) k b.token Finset.univ - b.watermark r) := by
  have ew : variation (b.tillRead r .bare) b.till b.token Finset.univ = b.watermark r := by
    have f := (hr.spark .bare).holAt (h.lit .bare) h.bare h.wild
    rw [watermark, variation_eq_mixed, variation_eq_mixed]
    unfold tillRead
    rw [mixed_sub f (.const _), mixed_const ⟨b.j, Finset.mem_univ _⟩, sub_zero]
  rw [← ew]
  refine (hr.gap h (p := 100000*b.M - 10^5*b.oracle.w) e.paid h.bare ?_ _).mono (by
    rw [Finset.card_univ, Fintype.card_fin]
    rarith [h.facts, h.M_pos*h.size_real])
  intro d hd hd'
  rw [tillRead, tillRead, sub_sub_sub_comm]
  have le : 100000*b.M - 10^5*b.oracle.w ≤ 100000*b.M := by rarith [h.valid.pos]
  exact (hr.price (((z _ hd).mono le).trans
    ((h.lit .bare).stability ((h.lit .full).paid_bare hd) hd' (by simpa using e.near)))).sub
    ((hr.price (z _ h.paid)).mono le)

/-! ## Marker derivative at the buyer -/

variable [GenericTheory]

lemma marker (z : b.Clear) (hk : b.Buyer b.w b.j k) :
    Price (↑(n-1) * b.L + 5000*b.M)
      (difZ (b.tillRead r .full) k (b.token b.j) - b.amp^(n-1)*b.watermark r) := by
  obtain ⟨_, e, gap⟩ := h.buyer hk
  refine (hr.actual_gap h hk.paid (h.paid_cart e.paid) gap).sub_trans
    ((hr.clean h e).sub_trans ?_)
  rw [← mul_sub]
  exact (h.amp.price.pow _).mul (hr.bare_gap h z e)

/-- Actual full-loan change. -/
def change (b : Batch ι n) (r : Output ι → KC) (k) (c) :=
  r (b.stove.solve .full (k+b.edit c)) - r (b.stove.solve .full k)

lemma expansion (z : b.Clear) (hk : b.Buyer b.w b.j k) {q} (hq : 1000*b.L ≤ q) :
    ∃ d : KC, ∀ c, Price (q-b.B/2) c →
      Price (q + 1000*b.M) (change b r k c - (c*b.watermark r + star c*d)) := by
  let η := difZ (b.tillRead r .full) k (star (b.token b.j))
  refine ⟨(star (b.amp^(n-1)))⁻¹ * η, fun c hc => ?_⟩
  let f := b.tillRead r .full
  have err : Price (q + 1000*b.M) (change b r k c - difZ f k (b.edit c)) := by
    have e : change b r k c = f (k+b.edit c) - f k :=
      (sub_sub_sub_cancel_right ..).symm
    have t := (hr.lit _).taylor_one (h.lit .full) hk.paid
      (by rarith [hq, h.L_pos]) (h.fits_edit hc) (hr.price_full h) 2
    simp [Finset.sum_range_succ] at t
    rw [e, sub_sub]
    exact t.mono (by rarith [hq, h.facts])
  refine err.sub_trans ?_
  have lit := h.lit .full
  have s := hr.lit .full
  have a := h.wild b.j
  have a' := h.wild_star b.j
  have e : star c * ((star (b.amp^(n-1)))⁻¹ * η) =
      star (b.letter c) * difZ f k (star (b.token b.j)) := by
    rw [← mul_assoc, letter, star_div₀, div_eq_mul_inv]
  dsimp only [f] at *
  rw [payment, difZ_add lit hk.paid s (lit.wild_smul a _) (lit.wild_smul a' _),
    difZ_mul lit hk.paid s a, difZ_mul lit hk.paid s a', e, add_sub_add_right_eq_sub]
  have v := (h.letter_price hc).mul (hr.marker h z hk)
  have cp : b.letter c * b.amp^(n-1) = c :=
    div_mul_cancel₀ _ (pow_ne_zero _ h.amp.ne_zero)
  rw [mul_sub, ← mul_assoc, cp] at v
  exact v.mono (by rarith [h.facts])

def facing (x y : KC) := 2⁻¹ * (x - KC.I*y)

lemma orient_change (z : b.Clear) (hk : b.Buyer b.w b.j k) {q} (hq : 1000*b.L ≤ q)
    {c} (hc : Price (q-b.B/2) c) :
    Price (q + 1000*b.M) (facing (change b r k c) (change b r k (KC.I*c)) -
      c*b.watermark r) := by
  obtain ⟨d, e⟩ := hr.expansion h z hk hq
  have ei := e (KC.I*c) (by simpa using Price.I.mul hc)
  have p := (e c hc).sub ((Price.I.mul ei).mono (zero_add _).ge)
  have half : Price 0 ((2 : KC)⁻¹) := by
    simpa [map_ofNat] using (Price.real (2⁻¹)).ofK
  refine (congrArg (Price _) ?_).mp ((half.mul p).mono (zero_add _).ge)
  have I : star KC.I = -KC.I := by simp
  rw [facing, star_mul, I]
  linear_combination (c*b.watermark r - star c*d)/2 * KC.I_sq

/-- Rule if the conjugate site is real as well (perhaps a transposed
site, as in eff). -/
lemma cash {s} (hs : b.Badge s) (z : b.Clear)
    (hk : b.Buyer b.w b.j k) {q} (hq : 1000*b.L ≤ q)
    {c} (hc : Price (q-b.B/2) c)
    (t : ∀ k', b.Sale k' → star (s (b.stove.solve .full k')) = r (b.stove.solve .full k'))
    (h₀ : b.Sale k)
    (h₁ : b.Sale (k+b.edit c)) (h₂ : b.Sale (k+b.edit (KC.I*c))) :
    Price (q + 1000*b.M)
      (change b r k c - (c*b.watermark r + star (c*b.watermark s))) := by
  have a (c) (e : b.Sale (k+b.edit c)) :
      star (change b s k c) = change b r k c := by
    rw [change, change, star_sub, t _ e, t _ h₀]
  have p := (hr.orient_change h z hk hq hc).add
    (show Price _ (star _) from (hs.orient_change h z hk hq hc).conj)
  rw [star_sub, ← add_sub_add_comm] at p
  have d : facing (change b r k c) (change b r k (KC.I*c)) +
      star (facing (change b s k c) (change b s k (KC.I*c))) = change b r k c := by
    have I : star KC.I = -KC.I := by simp
    unfold facing
    rw [star_mul, star_sub, star_mul, a _ h₁, a _ h₂, I, star_inv₀, star_ofNat]
    ring
  rwa [d] at p

end Badge

/-! ## Honoring the invoice -/

def Turns : Prop :=
  ∀ θ k k', b.Paid k → b.Paid k' → wind θ k = k' →
    (b.stove.solve .full k).eff = (b.stove.solve .full k').eff ∧
    ∀ σ x, x ∈ b.Ω → (b.stove.solve .full k).J σ x = (b.stove.solve .full k').J σ x

namespace Ready

variable [ButterflyTheory] {b} (h : b.Ready) (ht : b.Turns)
include h ht

theorem e_badge (σ x a v) : b.Badge (fun o => o.eff σ x a v) where
  spark l := h.eff_spark l ..
  price p := p.eff σ x a v
  shift θ _ _ p q e := by rw [(ht θ _ _ p q e).1]

theorem j_badge (σ) {x} (hx : x ∈ b.Ω) : b.Badge (fun o => o.J σ x) where
  spark l := h.J_spark l σ hx
  price p := p.J σ x hx
  shift θ _ _ p q e := (ht θ _ _ p q e).2 σ x hx

variable [Axis.Theory] [ArcTheory] [BoilerTheory] [GenericTheory]

theorem honors (z : b.Clear) : b.Honors b.w b.j b.invoice where
  met := (h.burn _).graded.eff
  symm := h.symm _
  ties σ x τ y f a t := h.ties σ x τ y f a t _
  cost := h.cost
  fresh k c q hq hc hk h₀ h₁ h₂ := by
    constructor
    · intro σ x a v
      have u := (h.e_badge ht σ x a v).cash h (h.e_badge ht σ x v a)
        z hk hq hc (fun _ hk => congrArg (fun f => f σ x a v) hk.2.eff) h₀ h₁ h₂
      unfold watermark at u
      rw [← (h.burn _).eff, ← (h.burn _).eff] at u
      exact u
    · intro σ x hx
      exact (h.j_badge ht σ hx).cash h (h.j_badge ht σ hx) z hk hq hc
        (fun _ hk => hk.2.ray σ x hx) h₀ h₁ h₂

end Ready
end Batch

end

/-!
## Withholding the total metric coefficient

From the bare squarefree receipt we take the exact Einstein series
and discard the metric at full degree. This does not affect the
*mean* of the density or of the Hamiltonian there. The resulting
series will be used for the views of single sleeves.

The discarded coefficient need not vanish! Nor do we assume it to be
a single harmonic.
-/

section

variable {ι : Type} {n : ℕ}

namespace Batch

variable [Finite ι]

variable (b : Batch ι n)

open Finset

omit [Finite ι] in
lemma nonempty (b : Batch ι n) : (univ : Finset (Fin n)).Nonempty := ⟨b.j, mem_univ _⟩

def whole σ θ := fullSeries b.till b.token b.slip σ θ

def tab (I : Finset (Fin n)) (σ : Sky) : MP ι :=
  if I = ∅ then inert (b.nominal σ)
  else if I = univ then 0
  else (b.slip I).y σ

def book (σ : Sky) (θ : Clock ι) : Series (Fin n) MF :=
  Series.squarefree fun I => freeze (b.tab I σ) θ

def vol σ := Raw.vol (b.nominal σ)

open Solo (Coffer Rod)

def safe σ θ := Coffer.form b.oracle.Λ (b.vol σ) (b.book σ θ)

/-- Withheld density and Hamiltonian at any degree. -/
def net (I : Finset (Fin n)) (σ : Sky) : MP ι :=
  fun (θ, x) => (b.safe σ θ x).density I

def gleam (I : Finset (Fin n)) (σ : Sky) : OP ι :=
  fun (θ, x, p) => Score.form ((b.safe σ θ x).upper I) p

def full σ θ := Coffer.form b.oracle.Λ (b.vol σ) (b.whole σ θ)

lemma tab_empty (σ) : b.tab ∅ σ = inert (b.nominal σ) := ite_eq_left rfl

lemma tab_univ (σ) : b.tab univ σ = 0 := by
  rw [tab, ite_eq_right b.nonempty.ne_empty, ite_eq_left rfl]

lemma tab_proper {I} (p : Solo.Proper I) (σ) :
    b.tab I σ = (b.slip I).y σ := by
  rw [tab, ite_eq_right (card_pos.mp p.1).ne_empty]
  exact ite_eq_right (fun e : I = univ => p.2.ne (e ▸ card_univ))

lemma book_mark (σ θ I) :
    b.book σ θ (MI.mark I) = freeze (b.tab I σ) θ := Series.squarefree_mark ..

lemma book_zero (σ θ) : b.book σ θ 0 = b.nominal σ := by
  rw [← MI.mark_empty, book_mark, tab_empty]
  rfl

lemma whole_pos (σ θ) {I} (p : I ≠ ∅) :
    b.whole σ θ (MI.mark I) = freeze ((b.slip I).y σ) θ := by
  have e : (slot b.till b.token I).1 = 0 := by
    rw [slot, dite_eq_left (nonempty_iff_ne_empty.mpr p)]
    split <;> rfl
  rw [whole, fullSeries, Series.squarefree_mark, e, Pi.zero_apply, zero_add]

namespace Ready
variable {b} (h : b.Ready)
include h

section

variable [BoilerTheory]

lemma y_empty : (b.slip ∅).y = 0 := by
  rw [slip, Furnace.response_empty]
  exact (h.lit .bare).zero_y h.bare rfl

lemma whole_zero (σ θ) : b.whole σ θ 0 = b.nominal σ := by
  rw [whole, fullSeries, ← MI.mark_empty, Series.squarefree_mark, slot_empty, h.y_empty]
  exact add_zero _

lemma jet (σ θ x) {I} (p : I ≠ univ) :
    (b.full σ θ x).jet I = (b.safe σ θ x).jet I := by
  rw [full, safe, Coffer.form_jet, Coffer.form_jet]
  by_cases z : I = ∅
  · rw [z, MI.mark_empty, h.whole_zero, book_zero]
  rw [whole_pos _ _ _ z, book_mark, tab, ite_eq_right z, ite_eq_right p]

lemma root (σ θ x) : (b.full σ θ x).root = b.nominal σ x := by
  rw [← Coffer.jet_empty_g, full, Coffer.form_jet, MI.mark_empty, h.whole_zero]
  rfl

variable [ButterflyTheory]

omit [BoilerTheory] in
lemma glass : Glass b.oracle.Λ b.till b.token b.slip :=
  (h.lit .bare).glass h.bare h.wild

lemma density (I σ θ x) :
    (b.slip I).F σ (θ, x) = (b.full σ θ x).density I := by
  have g := h.glass.F I σ θ
  dsimp only at g
  unfold full
  rw [Coffer.form_density, vol, ← h.whole_zero σ θ]
  unfold whole
  rw [← g]; rfl

omit [BoilerTheory] in
lemma ray (I σ θ x p) :
    (b.slip I).H σ (θ, x, p) = Score.form ((b.full σ θ x).upper I) p := by
  rw [full, Coffer.form_upper]
  exact h.glass.H ..

end

section

lemma ready (σ) : b.oracle.Ready .bare σ (b.nominal σ) :=
  h.bare.metric.2 σ

variable [RawTheory]

lemma patch (σ x) : Raw.Patch b.oracle.w (b.nominal σ) x := by
  have old := h.valid.patch σ x
  have u := h.ready σ
  have e := RawTheory.patch_add (Y := b.nominal σ - _) old ((u.width.hol x).sub old.hol)
    (fun y hy => (u.symm y).sub (old.symm y hy))
    (fun y _ => u.price y)
    (by rarith [h.valid.floor_large .bare, h.valid.pos])
  simpa using e

lemma det_ne (σ x) : (b.nominal σ x).det ≠ 0 := by
  intro e
  simpa [e] using (h.patch σ x).pos

lemma metric (σ x) : EE.IsMetric (b.nominal σ x) :=
  ⟨(h.ready σ).symm x, isUnit_iff_ne_zero.mpr (h.det_ne σ x)⟩

lemma vol_ne (σ x) : b.vol σ x ≠ 0 := by
  have e : b.vol σ x ^ 2 = -(b.nominal σ x).det := KC.sq_sqrt (h.patch σ x).pos
  intro z
  exact h.det_ne σ x (by simpa [z] using e.symm)

lemma width {y} (hy : b.hearth.Has y) (σ) :
    UniformZ b.oracle.w (y σ) :=
  RawTheory.freeze (RawTheory.uniform_matrix.mpr
    (fun a c => (h.lit .bare).full.width (hy a c))) σ

variable [ButterflyTheory]

omit [RawTheory] in
lemma graded (I) : b.hearth.Graded b.stove (b.slip I) :=
  (h.burn I).graded

lemma y_width (I σ) : UniformZ b.oracle.w ((b.slip I).y σ) :=
  h.width (h.burn I).graded.y.has σ

lemma tab_width (I σ) : UniformZ b.oracle.w (b.tab I σ) := by
  unfold tab
  split
  · exact RawTheory.inert (h.ready σ).width
  split
  · exact RawTheory.of_const _
  · exact h.y_width I σ

variable [Axis.Theory]

omit [RawTheory] in
lemma y_symm (I σ z) : ((b.slip I).y σ z).IsSymm := by
  have u := (h.burn I).graded.y
  have lit := h.lit .bare
  have w := lit.fine u.has σ
  rw [Clock.osc_of_mean_zero (u.mean σ)] at w
  exact lit.symm σ (Axis.Theory.fineM_basic w) (u.sliced σ) z

omit [RawTheory] in
lemma tab_symm (I σ z) : (b.tab I σ z).IsSymm := by
  unfold tab
  split
  · exact (h.ready σ).symm z.2
  split
  · exact Matrix.isSymm_zero
  · exact h.y_symm ..

lemma book_metric (σ θ x) : EE.Formal.IsMetricAt (b.book σ θ) x := by
  refine ⟨?_, by rw [book_zero]; exact h.det_ne σ x⟩
  intro d
  simp only [book, Series.squarefree]
  split
  · exact ⟨fun a c => ⟨_, fun _ hg hm =>
      (RawTheory.freeze (h.tab_width _ σ) θ).hol x hg hm a c⟩,
      Filter.Eventually.of_forall fun _ => h.tab_symm ..⟩
  · exact ⟨fun _ _ => HolAt.const 0, Filter.Eventually.of_forall fun _ => Matrix.isSymm_zero⟩

end

section
variable [BoilerTheory] [Solo.FolioTheory]

omit [Solo.FolioTheory] in
lemma turn_below {I} (hi : I ≠ univ) (σ θ x) :
    (b.full σ θ x).Rotation (b.safe σ θ x) I 1 1 (fun _ => 1) where
  Λ := by rw [one_pow, one_mul]; rfl
  μ := by rw [one_mul]; rfl
  jet J hj := by
    have hj : J ≠ univ := by rintro rfl; exact hi (Subset.antisymm (subset_univ _) hj)
    rw [h.jet _ _ _ hj, prod_const_one, Rod.scale_one, one_smul]

lemma net_below [ButterflyTheory] {I} (hi : I ≠ univ) (σ) :
    b.net I σ = (b.slip I).F σ := by
  funext ⟨θ, x⟩
  rw [h.density]
  simpa [net] using (h.turn_below hi σ θ x).facts.density

lemma gleam_below [ButterflyTheory] {I} (hi : I ≠ univ) (σ) :
    b.gleam I σ = (b.slip I).H σ := by
  funext ⟨θ, x, p⟩
  rw [h.ray]
  simp [gleam, (h.turn_below hi σ θ x).facts.upper]

omit [Solo.FolioTheory] in
private lemma through (σ θ x) :
    ∀ I, I ⊂ univ → (b.full σ θ x).jet I = (b.safe σ θ x).jet I :=
  fun _ hi => h.jet σ θ x hi.ne

end

end Ready

/-! ## Withheld terms -/

def toll (σ : Sky) : MP ι :=
  Raw.lin b.oracle.Λ (b.nominal σ) ((b.slip univ).y σ)

def form (p : K4) : KM →ₗ[KC] KC where
  toFun m := Score.form m p
  map_add' _ _ := by simp [Score.form, add_mul, sum_add_distrib]
  map_smul' _ _ := by simp [Score.form, mul_assoc, mul_sum]

def loss (σ : Sky) (x p : K4) : KM →ₗ[K] KC :=
  ((form p).comp (EE.linInv_linear (b.nominal σ x)⁻¹).mk').restrictScalars K

lemma jet_top (σ θ x) :
    (b.full σ θ x).jet univ = Rod.spot (freeze ((b.slip univ).y σ) θ) x := by
  rw [full, Coffer.form_jet, whole_pos _ _ _ b.nonempty.ne_empty]

lemma jet_zero [Cal.ZoomTheory] (σ θ x) : (b.safe σ θ x).jet univ = 0 := by
  rw [safe, Coffer.form_jet, book_mark, tab_univ]
  exact Rod.spot_zero x

namespace Ready

variable {b} (h : b.Ready)
include h
variable [ButterflyTheory] [BoilerTheory] [Solo.FolioTheory] [RawTheory] [Cal.ZoomTheory]

lemma net (σ) : b.net univ σ = (b.slip univ).F σ - b.toll σ := by
  funext ⟨θ, x⟩
  rw [Pi.sub_apply, h.density]
  rw [eq_sub_iff_add_eq, eq_comm, ← sub_eq_iff_eq_add']
  have v := (b.full σ θ x).facts.density_top (d := b.safe σ θ x) b.nonempty rfl rfl (h.through σ θ x)
    (by rw [h.root]; exact h.metric σ x) (h.vol_ne σ x)
  have e : (b.full σ θ x).jet ∅ = Rod.spot (b.nominal σ) x := by
    rw [full, Coffer.form_jet, MI.mark_empty, h.whole_zero]
  rw [e, h.root, jet_top, jet_zero] at v
  change _ = EE.linDensity _ _ _ _ _ _ (_ - 0) (_ - 0) (_ - 0) at v
  rw [sub_zero, sub_zero, sub_zero] at v
  exact v

lemma net_mean (σ) :
    Clock.mean (b.net univ σ) = b.invoice.1 σ := by
  rw [h.net, Clock.mean_sub, toll,
    RawTheory.clockMean_lin (h.y_width univ σ),
    (h.graded univ).y.mean σ, RawTheory.L_zero, sub_zero]
  rfl

lemma gleam (σ θ x p) :
    b.gleam univ σ (θ, x, p) =
      (b.slip univ).H σ (θ, x, p) - b.loss σ x p ((b.slip univ).y σ (θ, x)) := by
  rw [eq_sub_iff_add_eq, eq_comm, ← sub_eq_iff_eq_add', h.ray]
  have v := (b.full σ θ x).facts.upper_top b.nonempty (h.through σ θ x)
    (by rw [h.root]; exact h.metric σ x)
  rw [h.root, jet_top, jet_zero] at v
  change _ = EE.linInv _ (_ - 0) at v
  rw [sub_zero] at v
  have e := congrArg (form p) v
  rw [map_sub] at e
  exact e

lemma gleam_mean (σ) :
    Clock.mean (b.gleam univ σ) = Clock.mean ((b.slip univ).H σ) := by
  funext ⟨x, p⟩
  let f := fun z : Clock ι × K4 => (b.slip univ).H σ (z.1, z.2, p)
  calc
    _ = Clock.mean (f - fun z => b.loss σ x p ((b.slip univ).y σ z)) x :=
      Clock.mean_congr (fun _ => h.gleam ..)
    _ = _ := by
      rw [Clock.mean_sub, Pi.sub_apply, Clock.mean_map (fun _ => b.loss σ x p),
        (h.graded univ).y.mean σ, Pi.zero_apply, map_zero, sub_zero]
      exact Clock.mean_congr (fun _ => rfl)

lemma net_lifts (σ x) : Lifts (fun θ => b.net univ σ (θ, x)) := by
  rw [h.net]
  have map : Lifts (fun θ : Clock ι => (θ, x)) := .pair .id (.const x)
  refine (map.post (h.width (h.graded univ).F σ).lifts).sub ?_
  let g := Rod.spot (b.nominal σ) x
  let L := (EE.linDensity_linear b.oracle.Λ (b.vol σ x)
    g.g g.g⁻¹ g.dg g.ddg).toLinearMap.restrictScalars K
  let P (z : Clock ι × K4) := Rod.spot (freeze ((b.slip univ).y σ) z.1) z.2
  change Lifts (fun θ => L (P (θ, x)))
  refine (map.post (show Lifts P from ?_)).linear L
  have w := RawTheory.uniform_matrix.mp (h.y_width univ σ)
  refine .pair (h.y_width univ σ).lifts (.pair ?_ ?_)
  · exact .pi (fun i => .matrix fun a c => (RawTheory.dx (w a c) i).lifts)
  · exact .pi (fun i => .pi fun j => .matrix fun a c =>
      (RawTheory.dx (RawTheory.dx (w a c) j) i).lifts)

end Ready

/-! ## Withholding detects outsideness

If all proper y terms vanish near x, the withheld metric is purely
nominal nearby. Thus the withheld density and Hamiltonian vanish at
full degree. We phrase this by invariance of the safe under setting
every leaf to zero. -/

lemma outside [Cal.ZoomTheory] [Solo.FolioTheory] (σ θ x)
    (hy : ∀ I, Solo.Proper I → freeze ((b.slip I).y σ) θ =ᶠ[nhdsZ x] 0) :
    b.net univ σ (θ, x) = 0 ∧ ∀ p, b.gleam univ σ (θ, x, p) = 0 := by
  let c := b.safe σ θ x
  have turn : c.Rotation c univ 1 1 (fun _ => 0) := by
    refine ⟨by simp, by simp, fun I _ => ?_⟩
    rw [Rod.scale_one]
    by_cases e : I = ∅
    · simp [e]
    have v : c.jet I = 0 := by
      by_cases iu : I = univ
      · subst I; exact b.jet_zero σ θ x
      have p : Solo.Proper I :=
        ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr e),
          lt_of_le_of_ne (card_le_univ _) (fun q => iu (eq_univ_of_card _ q))⟩
      unfold c safe
      rw [Coffer.form_jet, book_mark, tab_proper _ p]
      exact (Rod.spot_congr (fun _ _ => HolAt.const 0) (hy I p).symm).symm.trans (Rod.spot_zero x)
    rw [v, smul_zero]
  have z := prod_eq_zero (f := fun _ => (0:KC)) (mem_univ b.j) rfl
  have d := turn.facts.density
  have g := turn.facts.upper
  rw [z, mul_zero, zero_smul] at d
  rw [z, zero_smul] at g
  refine ⟨d, fun p => ?_⟩
  change form p (c.upper univ) = 0
  rw [g, map_zero]

end Batch

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Hero
