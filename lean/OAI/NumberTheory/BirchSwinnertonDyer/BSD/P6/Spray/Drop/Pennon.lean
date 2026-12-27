module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Billow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Return
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Turn the Zephyr action into an action on complex points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

section
open Plate
variable (Φ : Sea p ≃+* ℂ)

/-- Compatibility of a complex identification with the fixed
prolongations and archimedean place. -/
def Aligned : Prop :=
  ∀ x : AlgebraicClosure ℚ, Φ (algebraMap (Cp p) (Sea p)
    (algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong x))) = qbarComplex x

lemma exists_aligned (p : Nat.Primes) : ∃ Φ : Sea p ≃+* ℂ, Aligned Φ :=
  have := Modular.Geo.qbar_countable
  Sea.exists_phi
    ((algebraMap (Cp p) (Sea p)).comp
      ((algebraMap (PadicAlgCl p) (Cp p)).comp (ratPlace p).prolong.toRingHom))
    qbarComplex.toRingHom

/-- Via the overfield identification, any lifting gives a turn.
Thus it acts on *all* complex points and fibers. -/
@[no_expose]
def whirl : Zephyr p →* Vista.qq.Turn where
  toFun g := ⟨Φ.symm.trans ((MulSemiringAction.toRingEquiv _ (Sea p) g).trans Φ), by
    let s := Φ.symm.trans ((MulSemiringAction.toRingEquiv _ (Sea p) g).trans Φ)
    exact fun x => DFunLike.congr_fun (Subsingleton.elim
      (s.toRingHom.comp Vista.qq.emb) Vista.qq.emb) x⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun x => by
    change Φ ((1 : Zephyr p) • Φ.symm x) = x
    simp
  map_mul' g h := Subtype.ext <| RingEquiv.ext fun x => by
    change Φ ((g*h) • Φ.symm x) = Φ (g • Φ.symm (Φ (h • Φ.symm x)))
    rw [mul_smul, RingEquiv.symm_apply_apply]

lemma whirl_apply (g : Zephyr p) (x : Sea p) : (whirl Φ g).ring (Φ x) = Φ (g • x) := by
  change Φ (g • Φ.symm (Φ x)) = _
  rw [RingEquiv.symm_apply_apply]

lemma smul_whirl (g : Zephyr p) (x : ℂ) : g • Φ.symm x = Φ.symm ((whirl Φ g).ring x) :=
  (Φ.symm_apply_apply _).symm

lemma Aligned.res {Φ : Sea p ≃+* ℂ} (h : Aligned Φ) (g : Zephyr p) :
    (whirl Φ g).res = (ratPlace p).loc g.res := by
  ext x
  apply Vista.qq.inc.injective
  rw [Vista.Turn.inc_res]
  change (whirl Φ g).ring (qbarComplex x) = qbarComplex _
  rw [← h, whirl_apply, Zephyr.smul_cp, Cp.smul_algebraMap, ← h]

  exact congrArg (fun z : PadicAlgCl p =>
    Φ (algebraMap (Cp p) (Sea p) (algebraMap (PadicAlgCl p) _ z)))
      ((Place.finite (ratPlace p)).loc_apply g.res x).symm

/-- If a point has finite orbit, it is fixed near the geometric identity. -/
lemma mist_whirl {Y : QP ℚ} (y : Vista.qq.pt Y) (J : Subgroup (Zephyr p))
    (h : (Set.range fun g : J => (whirl Φ g).on Y y).Finite) :
    ∀ᶠ g : J in mist J, (whirl Φ g).on Y y = y := by
  obtain ⟨I,_,j,_⟩ := Y.qp
  let z : PS.Point I ℂ := j.app _ y
  obtain ⟨i,hi⟩ := z.exists_inChart

  classical
  have hh (k : I) : ∀ᶠ g : J in mist J,
      (whirl Φ g).ring (hi.normed k) = hi.normed k := by
    let f : PS.Point I ℂ → Sea p :=
      fun z => if hz : z.InChart i then Φ.symm (hz.normed k) else 0
    have bound : ∀ᶠ g : J in mist J, g • Φ.symm (hi.normed k) = Φ.symm (hi.normed k) := by
      apply mist_fixed (h.image (fun x => f (j.app _ x)))
      refine Eventually.of_forall fun g => ⟨_, ⟨g,rfl⟩, ?_⟩
      beta_reduce
      rw [Vista.Turn.«on», j.naturality]
      change f (z.map (whirl Φ g).ring) = g.val • Φ.symm _
      unfold f
      rw [_root_.dite_eq_left (hi.map _), hi.map_normed, smul_whirl]
    filter_upwards [bound] with g hg
    exact Φ.symm.injective ((smul_whirl Φ g _).symm.trans hg)
  filter_upwards [eventually_all.mpr hh] with g hg
  apply j.app_injective_of_mono Vista.qq.emb
  rw [Vista.Turn.«on», j.naturality]
  apply (hi.coords.map (whirl Φ g).ring).unique
  simp_rw [hg]
  exact hi.coords

/-- Laurent expansion criterion. Every coefficient of a log
decomposition of H has predicted value w. Only needed near 1 in
the arithmetic direction; allows clearing an invariant denominator. -/
def Predicts (H : Gp p → Rift p) (w : Rift p) : Prop :=
  ∀ r T b : Rift p, (∀ᶠ g : Gp p in nhds 1,
    g • r = r ∧ g • T = T ∧
    r * H g = T * algebraMap (Cp p) _ (algebraMap ℚ_[p] _ (ell g)) + (g • b - b)) →
  T = r * w

open scoped _root_.Topology

lemma predicts_of_open {H : Gp p → Rift p} {w : Rift p} {U : Set (Gp p)}
    (hu : U ∈ 𝓝 1)
    (h : ∀ J : Subgroup (Gp p), IsOpen (J : Set (Gp p)) → (J : Set (Gp p)) ⊆ U →
      ∀ r T b : Rift p, ‖r‖ ≤ 1 → ‖T‖ ≤ 1 → ‖b‖ ≤ 1 →
        (∀ g ∈ J, g • r = r) → (∀ g ∈ J, g • T = T) →
        (∀ g ∈ J, r * H g = T * algebraMap (Cp p) _
          (algebraMap ℚ_[p] _ (ell g)) + (g • b - b)) →
        T = r * w) :
    Predicts H w := by
  intro r T b hrt

  obtain ⟨E,hfin,hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp (inter_mem hu hrt)
  have hp : ‖(p : Rift p)‖ < 1 := by
    rw [← Sea.norm_rift, map_natCast, ← map_natCast (algebraMap ℚ_[p] (Sea p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have bound (x : Rift p) : ∀ᶠ n in atTop, ‖(p : Rift p)^n * x‖ ≤ 1 := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const x).norm
    rw [zero_mul,norm_zero] at ht
    exact ht.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨n,hr,hT,hb⟩ := ((bound r).and ((bound T).and (bound b))).exists
  have hn : (p : Rift p)^n ≠ 0 := by
    intro h
    have := congrArg (algebraMap (Rift p) (Sea p)) h
    rw [map_pow,map_natCast,map_zero] at this
    exact pow_ne_zero _ (NeZero.ne _) this
  have fixed (g : Gp p) : g • (p : Rift p)^n = (p : Rift p)^n := by
    rw [smul_pow']
    congr 1
    exact map_natCast (MulSemiringAction.toRingHom _ (Rift p) g) _
  apply mul_left_cancel₀ hn
  rw [← mul_assoc]
  refine h _ E.fixingSubgroup_isOpen (fun _ hg => (hE hg).1) _ _ _ hr hT hb ?_ ?_ ?_
  · intro g hg; rw [smul_mul', fixed, (hE hg).2.1]
  · intro g hg; rw [smul_mul', fixed, (hE hg).2.2.1]
  · intro g hg; rw [smul_mul', fixed, mul_assoc, (hE hg).2.2.2]; ring

end

/-!
## Data for reading both sides of the Laurent restriction formula
-/

open Modular.Geo

open Plate Vista CategoryTheory
open scoped _root_.Topology

variable (Φ : Sea p ≃+* ℂ)
variable {Y : QP ℚ} {n : ℕ}

/--
The Betti class e restricts geometrically at x by Kummer of a unit
v of the punctured disk; H approximates its logarithmic derivative.
For this predicate we only read the class as a monodromy test via
nibbles.
-/
def Whispers (x : qq.pt Y) (e : Y.B qq.emb (ZMod (p.val ^ n))) (H : Rift p) : Prop :=
  ‖H‖ ≤ 1 ∧
  ∃ v : (Rift p)ˣ,
    ‖H - algebraMap (Disk p) _ (Rift.dlog v)‖ ≤ ‖(p : Rift p)^n‖ ∧
    ∀ (P : Canopy qq Y) (u : Nibble qq P.p (ZMod (p.val ^ n))), P.Hears u e →
    ∀ (t : Billow p) (a b : Vet P x),
      (whirl Φ t).on _ a.v = b.v →
      a.echo b u = tag Φ n (algebraMap _ (Sea p) v.val) t

variable {Φ} {D l l' : ℕ} {m : Sea p} {J : Subgroup (Gp p)}
variable {A : Loom (Gust J) D m}

/--
One layer: a Galois cochain z on Betti is an edge of the weighted
Kummer cup with trace; and over our point x we have identified the
fiber of the covering map and the unit values with the inputs of
the ordered cup calculation.
-/
structure Pennon (W : Shuttle Φ A n l l') (x : qq.pt Y)
    (z : GalAbs ℚ → Y.B qq.emb (ZMod (p.val ^ n))) where
  X : QP ℚ
  f : X ⟶ Y
  hf : f.IsEtCover
  a : X ⟶ QP.gm ℚ
  b : X ⟶ QP.gm ℚ
  d : Scint qq X (ZMod (p.val ^ n))
  twist : cycTw ℚ (p.val ^ n) * d.tw = 1
  dye : qq.pt X → ZMod (p.val ^ n)
  ink : d.Ink dye
  sends : ((Scint.kum qq _ a * Scint.kum qq _ b * d).tr hf).Sends z
  y : A.I n → qq.pt X
  labels : Vet.Labels qq f x y
  smul_y (g : Gust J) (i) : (whirl Φ g).on _ (y i) = y (g • i)
  first (i) : Φ (W.P.u i) = gmVal qq.emb (qq.map a (y i))
  second (i) : Φ (W.Q.u i) = gmVal qq.emb (qq.map b (y i))
  dye_y (i) : dye (y i) = W.low i

variable (Φ)

/-- At x and towers giving the Galois cochain z: the expected
coefficient w, a form relative to dlog S. Thus D·w is the product
of the vertical derivatives, after canceling any ℓ factors.
In this predicate there is no assumption yet on the geometric
Whispers. We allow shrinking once to an arithmetic neighborhood
and then working with any sufficiently small subgroup. -/
def Trims (x : qq.pt Y)
    (z : ∀ n : ℕ, GalAbs ℚ → Y.B qq.emb (ZMod (p.val ^ n))) (w : Rift p) : Prop :=
  ∃ U ∈ 𝓝 (1 : Gp p), ∀ J : Subgroup (Gp p), (J : Set (Gp p)) ⊆ U →
    (∀ g : Gust J, (whirl Φ g).on Y x = x) ∧
    ∃ (D l l' : ℕ) (m : Sea p) (A : Loom (Gust J) D m),
      l ≠ 0 ∧ l' ≠ 0 ∧
      m = (D : Sea p) * l * l' * algebraMap _ (Sea p) w ∧
      ∀ n, ∃ W : Shuttle Φ A n l l', Nonempty (Pennon W x (z n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
