module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Hull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Compass.LawLocal

/-!
# Local label cocycles and character tests

We have an integral global cocycle on one branch. After restriction
and evaluation at a finite character, twice its value has the expansion
in labels of the folded cocycle (`T.cut_fold`, hence the two).
We apply the critical interpolation law on this presentation to
compute the character specialization of the labels' Kummer pairings.

Part of the comparison with the analytic element: later PT computes
these very Kummer pairings (after summation, shifting points by Deck).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef

open Common _root_.CategoryTheory CategoryTheory _root_.Matrix Matrix P6 Length Brand
open Comparator.Kato (Split tower_ψ_induction)
open BSDSpec.Kato (Deck)
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
variable {E : EC ℚ} {p : Primes} {S : Finset Primes}
  (hs : E.Eligible p S) (T : Split p)

namespace Hull

open Comparator.Kato (Rig)
open Comparator.Kato.Compass (tide index_res)
open scoped LocalNorm

variable {hs T} {n : ℕ}

local notation "K" => tide p n

def label (z : (Hull hs T).Z1) (a : Deck p n) :
    (E.cof.over p (K).emb).toCRep.Z1 :=
  .mk (fun g => weight hs T a (z (GalS.proj ℚ S ((K).res g))))
    ((weight_cont hs T a).comp
      (z.continuous.comp ((GalS.proj ℚ S).continuous.comp (K).res.continuous)))
    (by
      intro g h
      rw [map_mul, map_mul, z.mul, map_add]
      exact congrArg (_ + ·) (weight_gal hs T ((K).res g) (index_res ..) a _))

def tap (z : (Hull hs T).Z1) (a : Deck p n) (x : E.pts K) : ℤ_[p] :=
  E.keelZ p (K).emb (CRep.H1.mk (label z a)) x

variable (T) {τ : Branch p} (z : (Crew hs τ).Z1)
  {χ : Deck p n →* ℂ} {j : Warp p} {f : Λ p →+* ℂ}

local notation "Z" => CRep.Hom.Z1 (hoist hs T τ) z

lemma chart (h : T.Paired τ j f χ) (g : GalAbs K) (i : E.cofShape) :
    f (z (GalS.proj ℚ S ((K).res g)) i + z (GalS.proj ℚ S ((K).res g)) i) =
      ∑ a, χ a * j.base (label Z a g i) := by
  rw [← two_mul, ← T.cut_fold, h]
  rfl

private lemma chart_tap (h : T.Paired τ j f χ) (x : E.pts K) :
    E.keelC j K x (fun g i => f (z (GalS.proj ℚ S ((K).res g)) i +
      z (GalS.proj ℚ S ((K).res g)) i)) = ∑ a, χ a * j.base (tap Z a x) := by
  have e : (fun g i => f (z (GalS.proj ℚ S ((K).res g)) i +
      z (GalS.proj ℚ S ((K).res g)) i)) =
      ∑ a, χ a • (fun g i => j.base (label Z a g i)) := by
    ext
    rw [chart T z h, Finset.sum_apply, Finset.sum_apply]
    rfl
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [map_smul]
    exact congrArg (χ a * ·) (E.keelC_Z j K x (label Z a))

variable {W : WeierstrassCurve ℤ}

abbrev twistChar (χ : Deck p n →* ℂ) : GalAbs ℚ →* ℂ :=
  χ.comp (Comparator.Kato.Compass.index p n)

lemma sound (h : T.Paired τ j f χ) (ht : EC.Test p (Patch.wind τ) j f)
    (R : Rig E W p) {v : E.cofShape → ℤ} {b : ℤ_[p]}
    (crit : E.Crit v p (Patch.wind τ) {p} b (fun g => z (GalS.proj ℚ S g)))
    (x : E.boundedOver K) :
    R.F.period v * ∑ a, χ a * j.base (tap Z a x) =
      j.base ((2 * b : ℤ_[p])) * R.F.L n χ * E.readingTrace j (twistChar χ) K x := by
  rw [← chart_tap T z h, R.period]
  let t (g : GalAbs ℚ) i := f (z (GalS.proj ℚ S g) i + z (GalS.proj ℚ S g) i)
  let w (a : Deck p n) : E.wire K := (E.cof.over p (K).emb).inc.Z1 (label Z a)
  have eqn (g i) : t ((K).res g) i = ∑ a, χ a * j.base (w a g i) := chart T z h g i
  have split : (K).Sees (twistChar χ) := Port.sees_of_res (twistChar χ) fun g => by
    rw [twistChar, MonoidHom.comp_apply, index_res, map_one]
  refine (EC.read_iff eqn split _ _).mpr ((EC.pass_bk_iff eqn v split _).mp ?_) x
  have e (g) : f (Patch.wind τ g) = twistChar χ g := h.wind g
  have e' := crit.add crit j f ht
  simp_rw [e] at e'
  rw [two_mul, R.L]
  exact e'

end Hull

/-! ### Moving points between fields -/

section
variable {F G H I : Type}
  [Field F] [CharZero F] [Field G] [CharZero G]
  [Field H] [CharZero H] [Field I] [CharZero I]

def send (f : F →+* G) : E.pts F →+ E.pts G :=
  E.mapPts f.toRatAlgHom

lemma send_inj (f : F →+* G) : Function.Injective (send (E := E) f) :=
  E.mapPts_injective _

lemma send_id (x : E.pts F) : send (.id F) x = x := E.mapPts_id x

lemma send_triangle {f : F →+* G} {g : G →+* H} {h : F →+* H}
    (e : ∀ x, g (f x) = h x) (x : E.pts F) : send g (send f x) = send h x :=
  (E.mapPts_mapPts ..).trans (congrArg (E.mapPts · x) (AlgHom.ext e))

lemma send_square {f : F →+* G} {g : G →+* I} {h : F →+* H} {i : H →+* I}
    (e : ∀ x, g (f x) = i (h x)) (x : E.pts F) :
    send g (send f x) = send i (send h x) :=
  (send_triangle (h := i.comp h) e x).trans (send_triangle (fun _ => rfl) x).symm

end

abbrev Pond (p : Primes) := AlgebraicClosure ℚ_[p]

abbrev plunge {p : Primes} : AlgebraicClosure ℚ →+* Pond p :=
  (ratPlace p).prolong.toRingHom

abbrev oar (E : EC ℚ) (p : Primes) : GalAbs ℚ_[p] →* AddMonoid.End (E.pts (Pond p)) where
  toFun g := send g.toAlgHom.toRingHom
  map_one' := AddMonoidHom.ext send_id
  map_mul' _ _ := AddMonoidHom.ext fun x => (send_triangle (fun _ => rfl) x).symm

namespace Hull

open scoped LocalNorm

/-! ### Finite Kummer reading of taps -/

variable {hs T}

/-- Choose a single level of division matching a Kummer cocycle,
moved into the ambient local algebraic closure. -/
lemma division {K : Port p} (x : E.pts K) {w}
    (h : E.kummerCofZ p K.emb x = CRep.H1.mk w) (r : ℕ) :
    ∃ u : E.pts (Pond p), p.val^r • u = send (algebraMap K _) x ∧
      ∀ g, send plunge (tv E p r (w g)) = oar E p (GalAbs.restrict K.enter g) u - u := by
  obtain ⟨y₀, hy, hδ⟩ := ((E.kummerCofZ_eq_mk_iff ..).mp h).proj r
  let y : E.pts (AlgebraicClosure K) := y₀
  change p.val^r • y = send (algebraMap K _) x at hy
  let f := K.prolong.toAlgHom.toRingHom
  refine ⟨send f y, ?_, fun g => ?_⟩
  · rw [← map_nsmul, hy]; exact send_triangle K.prolong.commutes x
  · have e : send K.emb (tv E p r (w g)) = send g.toAlgHom.toRingHom y - y := hδ g
    rw [← send_triangle (f := K.emb) (g := f) K.prolong_emb, e, map_sub]
    congr 1
    apply send_square
    intro z
    apply K.enter.injective
    have i (a) : K.enter (f a) = a := K.prolong.symm_apply_apply a
    change K.enter (f (g z)) = K.enter (GalAbs.restrict K.enter g (f z))
    rw [GalAbs.restrict_apply, i, i]

open Comparator.Kato.Compass (tide index_res)
variable {n : ℕ}
local notation "K" => tide p n

/-- A sum of taps as an invariant of a cupping. This is an abstract
calculation at one finite level, even before specifying local Kummer
cocycles in the mirror module. The last field states that, given an
appropriate such mirror value at g (in terms of slots), the cupping
can be used to compute the invariant of a Poitou–Tate pairing between
the mirror and compact modules. -/
lemma float (m : Mirror (cyclone hs) (Hull hs T)) (z : (Hull hs T).Z1)
    (x : Deck p n → E.pts K) (r : ℕ) :
    ∃ (u : Deck p n → E.pts (Pond p))
      (k : GalAbs K → GalAbs K → ZMod (p.val^r)),
      (∀ a, p.val^r • u a = send (algebraMap K _) (x a)) ∧
      QModZ.padicStep r (∑ a, tap z a (x a)) = Br.talk (K).emb _ k ∧
      ∀ g h (d : m.D),
        (∀ b, send plunge (slot m b d) =
          oar E p (GalAbs.restrict (K).enter g) (u (BSDSpec.Kato.reduce p n b)) -
          u (BSDSpec.Kato.reduce p n b)) →
        QModZ.ofZMod _ (k g h) =
          m.pair d ((Hull hs T).absGal.ρ ((K).res g)
            (z (GalS.proj ℚ S ((K).res h)))) := by
  choose w hw using fun a => CRep.H1.mk_surjective (E.kummerCofZ p (K).emb (x a))
  choose u hu δ using fun a => division (x a) (hw a).symm r
  let k (a) (g h) := PadicInt.toZModPow r (E.brace (w a g) (E.cof.act p ((K).res g) *ᵥ label z a h))
  refine ⟨u, ∑ a, k a, hu, ?_, fun g h d hd => ?_⟩
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tap, E.keelZ_apply, ← hw, tateZ.padicStep_inv_cup]
    rfl
  · have slot (b) : slot m b d = tv E p r (w (BSDSpec.Kato.reduce p n b) g) :=
      send_inj plunge ((hd b).trans (δ _ _).symm)
    rw [reading m r (fun a => w a g) d slot, map_sum,
      Finset.sum_apply, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [weight_gal hs T _ (index_res ..), QModZ.padicStep_apply]
      rfl

end Hull

/-! ### Global and local slot dictionaries -/

def absOar (E : EC ℚ) : GalAbs ℚ →* AddMonoid.End (Pts E) where
  toFun g := send g.toAlgHom.toRingHom
  map_one' := AddMonoidHom.ext send_id
  map_mul' _ _ := AddMonoidHom.ext fun x => (send_triangle (fun _ => rfl) x).symm

abbrev hereκ (p : Primes) : GalAbs ℚ_[p] →ₜ* ℤ_[p]ˣ :=
  (kappa p).comp (ratPlace p).loc

variable {hs T}

namespace Hull

variable (m : Mirror (cyclone hs) (Hull hs T))

lemma kappa_onto (p : Primes) : Function.Surjective (kappa p) := by
  intro a; obtain ⟨g, -, h⟩ := cyc_full p a; exact ⟨g, h⟩

lemma here_onto (p : Primes) : Function.Surjective (hereκ p) := by
  intro a; obtain ⟨_, ⟨g, -, rfl⟩, h⟩ := cyc_full p a; exact ⟨g, h⟩

lemma orbit {F : Type} [Field F] (Y : GS F) [Y.LocallyFiniteType]
    (x : Y.pts (AlgebraicClosure F)) : IsLocallyConstant fun g : GalAbs F => g • x := by
  change IsLocallyConstant (fun g => Y.galPts.ρ g x)
  exact (IsLocallyConstant.iff_continuous _).mpr
    (CRep.continuous_ρ continuous_id continuous_const)

def globalSlots : Slots p (kappa p) (absOar E) m.D.absGal where
  slot := slot m
  smooth := orbit (F := ℚ) E
  act a g d := slot_gal m g a d
  tiny a d := (imprinted m a d).tiny
  lc := slot_lc m
  ext := slot_ext m
  lift := slot_lift m

lemma pond_lift {x : E.pts (Pond p)} (h : Tiny p x) :
    ∃ y, Tiny p y ∧ send plunge y = x := by
  obtain ⟨r, hr⟩ := h
  have sur : Function.Surjective (ntors.map (p.val^r)
      (send (E := E) (plunge (p := p)))) :=
    (E.bijective_ntors_map _ _ _).2
  obtain ⟨y, hy⟩ := sur ⟨x, hr⟩
  exact ⟨y, ⟨r, y.property⟩, congrArg Subtype.val hy⟩

def localSlots : Slots p (hereκ p) (oar E p)
    (m.D.absGal.res (ratPlace p).loc) where
  slot a := (send plunge).comp (slot m a)
  smooth := orbit (F := ℚ_[p]) (E.bc (algebraMap ℚ ℚ_[p]))
  act a g d := by
    change send plunge (slot m a (m.D.absGal.ρ ((ratPlace p).loc g) d)) = _
    rw [slot_gal]
    exact E.mapPts_galRestrict (ratPlace p).prolong g _
  tiny a d := ((globalSlots m).tiny a d).map (send plunge)
  lc d := (slot_lc m d).comp (send plunge)
  ext h := slot_ext m (fun a => send_inj _ (h a))
  lift f lc tiny := by
    choose u hu he using fun a => pond_lift (tiny a)
    obtain ⟨d, hd⟩ := slot_lift m u (by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro a; filter_upwards [lc.eventually_eq a] with b h
      exact send_inj plunge (by rw [he, he, h])) hu
    exact ⟨d, fun a => (congrArg _ (hd a)).trans (he a)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Hull
