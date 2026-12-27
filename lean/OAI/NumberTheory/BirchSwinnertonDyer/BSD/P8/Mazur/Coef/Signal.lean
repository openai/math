module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Global.Vanish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Moor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Crest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Punt.API

/-!
# Selmer presentation through absolute cocycles

Starting from the PT setup of Moor (especially the `sel_iff`
criterion), we want to verify the exact external Selmer-group
specification. `signal` goes from absolute cocycles with values
in the discrete module, to 1-slot on the cyclotomic kernel,
typed as in the specification via the point identifications
from `Survey`. Here we verify detection (`cobdy`), local
conditions (`away`, `atP`), lifting (`lift_signal`),
and deck compatibility (`signal_transport` then `move`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Mazur.Coef

open Common P6 BSDSpec.Kato BSDSpec.Mazur _root_.CategoryTheory CategoryTheory CRep
open Hull
open Comparator.Kato (placesQ)
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
variable {p : Primes} {E : EC ℚ} {W : WeierstrassCurve ℤ} {S : Finset Primes}
  {hs : E.Eligible p S}
  (s : Survey E W p) (m : Mirror (cyclone hs) (Hull hs (split p)))

open scoped Classical

local notation "Line" => BSDSpec.Mazur.Cochain (W.baseChange ℚ) p

def signal : m.D.absGal.Z1 →+ Line where
  toFun z g := (s.π Qbar).symm (slot m 1 (z g))
  map_zero' := funext fun g => by simp
  map_add' z w := funext fun g => by simp

lemma signal_π (z : m.D.absGal.Z1) (g) :
    s.π Qbar (signal s m z g) = slot m 1 (z g) :=
  (s.π Qbar).apply_symm_apply _

lemma act_π (g : BSDSpec.Kato.Γ) (x) :
    s.π Qbar (act g x) = absOar E g (s.π Qbar x) :=
  s.natural g.toAlgHom x

lemma primary (x) : Primary p x ↔ Tiny p (s.π Qbar x) := by
  simp only [Primary, Tiny, ← map_nsmul, map_eq_zero_iff _ (s.π Qbar).injective]

variable (z : m.D.absGal.Z1)

lemma delta (x) (g : N p) : signal s m z g = act g x - x ↔
    slot m 1 (z g) = absOar E g (s.π Qbar x) - s.π Qbar x := by
  rw [← (s.π Qbar).injective.eq_iff, signal_π, map_sub, act_π]

lemma cobdy : Cobdy (signal s m z) ↔ H1.mk z = 0 := by
  simp only [Cobdy, primary s, delta]
  rw [(globalSlots m).detect_one (kappa_onto p)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, hx, fun g hg => e ⟨g, hg⟩⟩
  · rintro ⟨x, hx, e⟩
    obtain ⟨u, rfl⟩ := (s.π Qbar).surjective x
    exact ⟨u, hx, fun g => e g g.property⟩

lemma away : Away placesQ (signal s m z) ↔ Off m z := by
  simp only [Away, primary s, delta]
  refine forall_congr' fun q => forall_congr' fun _ => ?_
  refine Iff.trans ?_ ((globalSlots m).detect_local (kappa_onto p) (ratPlace q).loc z).symm
  constructor
  · intro h g
    obtain ⟨x, hx, e⟩ := h g⁻¹
    rw [inv_inv] at e
    exact ⟨_, hx, fun n hn => e ⟨n, hn⟩⟩
  · intro h g
    obtain ⟨x, hx, e⟩ := h g⁻¹
    rw [inv_inv] at e
    obtain ⟨u, rfl⟩ := (s.π Qbar).surjective x
    exact ⟨u, hx, fun n => e n n.property⟩

lemma map_π {L L' : Type} [Field L] [CharZero L] [DecidableEq L]
    [Field L'] [CharZero L'] [DecidableEq L'] (f : L →+* L') (x) :
    s.π L' (mapPoint f x) = send f (s.π L x) :=
  s.natural f.toRatAlgHom x

lemma atPlunge (x) (r : ℕ) (u) :
    (p.val^r • u = mapPoint (algebraMap (Sky p) (Closure p)) x) ↔
    p.val^r • s.π _ u = (dock s).inc (s.π _ x) := by
  rw [← (s.π (Closure p)).injective.eq_iff, map_nsmul, map_π]; rfl

lemma atDelta (u) (g : Galois (K p)) (h : placesQ.loc p g ∈ N p) :
    mapPoint (placesQ.ι p) (signal s m z ⟨_, h⟩) = mapPoint g.toAlgHom.toRingHom u - u ↔
      (pondSlots m).slot 1 ((listen m p z) g) = oar E p g (s.π _ u) - s.π _ u := by
  rw [← (s.π (Closure p)).injective.eq_iff, map_π, signal_π, map_sub, map_π]; rfl

lemma atDiv (x) (r : ℕ) (v) :
    s.logPoints x / p.val^r = v ↔
    p.val^r • v = (dock s).log (s.π _ x) := by
  rw [div_eq_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)), eq_comm,
    nsmul_eq_mul, Nat.cast_pow, mul_comm]; rfl

variable {k : ℕ} (μ : Measure s.t k)

abbrev allowed (v : Sky p) := s.t.ask v ∈ μ.U

lemma atP : AtP placesQ s.logPoints (allowed s μ) (signal s m z) ↔ On s m μ z := by
  simp only [AtP, atPlunge s, atDelta]
  constructor
  · rintro ⟨x, r, u, hu, hx, h⟩
    exact ⟨_, hx, s.π _ u, ⟨r, _, _, hu, (atDiv s x r _).mp rfl, rfl⟩, h⟩
  · rintro ⟨_, hm, u, ⟨r, x, v, hu, hv, rfl⟩, h⟩
    obtain ⟨y, rfl⟩ := (s.π (Closure p)).surjective u
    obtain ⟨w, rfl⟩ := (s.π (Sky p)).surjective x
    exact ⟨w, r, y, hu, by rw [(atDiv s w r _).mpr hv]; exact hm, h⟩

abbrev Good (w : Line) := Conditions placesQ s.logPoints (allowed s μ) w

lemma good : Good s μ (signal s m z) ↔ Off m z ∧ On s m μ z := by
  rw [← away s m, ← atP s m]
  refine ⟨fun h => ⟨h.away, h.atP⟩, fun h => ⟨?_, ?_, ?_, h.1, h.2⟩⟩
  · exact ((IsLocallyConstant.iff_continuous _).mpr
      (z.continuous.comp continuous_subtype_val)).comp (fun d => (s.π _).symm (slot m 1 d))
  · intro g; rw [primary s, signal_π]; exact (globalSlots m).tiny _ _
  · intro g l
    rw [← (s.π Qbar).injective.eq_iff, signal_π, map_add, act_π, signal_π, signal_π,
      Subgroup.coe_mul, z.mul, map_add, slot_gal, show cyc ℚ p g = 1 from g.property, div_one]
    rfl

lemma lift_signal (w : Line) (hw : Good s μ w) :
    ∃ v, signal s m (inflate m v) = w := by
  obtain ⟨u, hu⟩ := (globalSlots m).build_one (kappa_onto p) (fun n => s.π Qbar (w n))
    (hw.lc.comp _) (fun n => (primary s _).mp (hw.primary n))
    (fun (n n' : N p) => by rw [← act_π, ← map_add]; exact congrArg _ (hw.crossed n n'))
  have e : signal s m u = w := by
    funext n; rw [← (s.π Qbar).injective.eq_iff, signal_π]; exact hu n
  obtain ⟨v, rfl⟩ := off_lift m u ((away s m u).mp (by rw [e]; exact hw.away))
  exact ⟨v, e⟩

lemma cobdy_signal (v : m.D.Z1) :
    Cobdy (signal s m (inflate m v)) ↔ H1.mk v = 0 := by
  rw [cobdy]
  exact map_eq_zero_iff (m.D.restH1 (GalS.proj ℚ S))
    (m.D.restH1_injective _ (GalRam.proj_surjective _ _)) (x := H1.mk v)

lemma signal_transport (g : BSDSpec.Kato.Γ) (h h' : N p)
    (e : g * h'.val = h.val * g) :
    s.π Qbar (act g (signal s m z h')) =
    slot m 1 ((Hull.spin m (κ p g)).hom (z h) +
      m.D.absGal.coboundary ((Hull.spin m (κ p g)).hom (z g)) h) := by
  rw [act_π, signal_π, map_add, coboundary_apply, map_sub, slot_gal,
    show cyc ℚ p h = 1 from h.property, div_one, slot_spin, slot_spin]
  exact (globalSlots m).transport z g e h.property 1

lemma move (g : BSDSpec.Kato.Γ) (v : m.D.Z1) (w : Line)
    (h : ∀ n n' : N p, g * n'.val = n.val * g →
      w n = act g (signal s m (inflate m v) n')) :
    ∃ t : m.D.Z1,
      H1.mk t = (Hom.H1 (Hull.spin m (κ p g))) (H1.mk v) ∧
      signal s m (inflate m t) = w := by
  let f := Hull.spin m (κ p g)
  refine ⟨Hom.Z1 f v + m.D.coboundary (f.hom (inflate m v g)),
    by rw [map_add, H1.mk_coboundary, add_zero]; rfl, ?_⟩
  funext n
  let n' : N p := ⟨g⁻¹ * n.val * g, by
    change kappa p _ = 1
    rw [map_mul, map_mul, show kappa p n = 1 from n.property, mul_one, map_inv, inv_mul_cancel]⟩
  have e : g * n'.val = n.val * g := by dsimp only [n']; group
  rw [h n n' e, ← (s.π Qbar).injective.eq_iff, signal_π, signal_transport s m _ g n n' e]
  rfl

def Reads (x : sel s m μ) (w : Line) : Prop :=
  ∃ v, H1.mk v = x.val ∧ signal s m (inflate m v) = w

lemma exists_reads (w : Line) : (∃ x, Reads s m μ x w) ↔ Good s μ w := by
  constructor
  · rintro ⟨x, v, e, rfl⟩
    rw [good, ← sel_iff, e]
    exact x.property
  · intro h
    obtain ⟨v, rfl⟩ := lift_signal s m μ w h
    rw [good, ← sel_iff] at h
    exact ⟨⟨_, h⟩, v, rfl, rfl⟩

theorem presents : Presents placesQ s.logPoints (allowed s μ) ((vessel s m k).records μ) := by
  refine ⟨fine s m μ, Reads s m μ, exists_reads s m μ, ?_, ?_, ?_⟩
  · intro (x : sel s m μ)
    obtain ⟨v, e⟩ := H1.mk_surjective x.val
    exact ⟨_, v, e, rfl⟩
  · rintro (x y : sel s m μ) _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨⟨v + w, by rw [map_add, hv, hw]; rfl, by rw [map_add, map_add]⟩, ?_⟩
    rw [← map_sub, ← map_sub, cobdy_signal, map_sub, sub_eq_zero, hv, hw]
    exact Subtype.val_injective.eq_iff.symm
  · rintro g (x : sel s m μ) _ w ⟨v, hv, rfl⟩ h
    obtain ⟨t, e, he⟩ := move s m g v w h
    rw [hv] at e
    exact ⟨t, e, he⟩

end BSD.P8.Mazur.Coef

/-!
# PT reading, then Challenge

The character formula in Crest reduced the interpolation identity
of Challenge to the Wash equation. We prove that using a specific
local representative of the Kummer class, whose slots over a
finite level correspond to Kummer cocycles as in Tack.
-/

namespace BSD.P8.Mazur.Coef

open Common P6 BSDSpec.Kato BSDSpec.Mazur _root_.CategoryTheory CategoryTheory CRep
open Hull Length
open Comparator.Kato (placesQ)
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
variable {p : Primes} {E : EC ℚ} {W : WeierstrassCurve ℤ} {S : Finset Primes}
  {hs : E.Eligible p S}
  (s : Survey E W p) (m : Mirror (cyclone hs) (Hull hs (split p)))

open Comparator.Kato.Compass (tide index_res)
open scoped LocalNorm

variable {k n : ℕ}

local notation "L" => tide p n

lemma wheel_cyc (x : E.pts L) (g : Galois (K p)) :
    oar E p g (send (algebraMap L _) x) =
      send (algebraMap L _) (wheel (reduce p n (hereκ p g)) x) := by
  rw [here_cyc, wheel, gal_reduce]
  exact send_square (fun _ => (g.restrictNormal_commutes (L) _).symm) x

lemma representative (x : E.pts L) (r : ℕ) {u : Deck p n → E.pts (Pond p)}
    (hu : ∀ a, p.val^r • u a = send (algebraMap L _) (wheel a x)) :
    ∃ w, Hit s m (s.t.ask (brim s x / p.val^r)) w ∧
    ∀ (g : GalAbs L) (b : A p),
      let h := GalAbs.restrict (L).enter g
      send plunge (slot m b (w h)) =
        oar E p h (u (reduce p n b)) - u (reduce p n b) := by
  have lc : IsLocallyConstant (reduce p n) :=
    (IsLocallyConstant.iff_continuous _).mpr (Brand.continuous_ρ p n)
  obtain ⟨w, hw⟩ := (pondSlots m).build_twist _ (lc.comp u) r (fun g b => by
    rw [Function.comp_apply, Function.comp_apply, hu, hu, wheel_cyc,
      ← wheel_mul, map_div, mul_div_cancel])
  refine ⟨w, ⟨u 1, ⟨r, send (emb p n).toRingHom x, _, ?_, ?_, rfl⟩, ?_⟩, ?_⟩
  · rw [hu, wheel_one]; exact (send_triangle (fun _ => rfl) x).symm
  · change _ = brim s x
    rw [nsmul_eq_mul, Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero))]
  · intro g hg
    rw [hw, hg, div_one, Function.comp_apply, map_one]
  · intro g b h
    have he : reduce p n (hereκ p h) = 1 := by
      have := index_res _ _ g
      rw [Port.res_eq] at this
      exact this
    exact (hw h b).trans (by rw [Function.comp_apply, map_div, he, div_one]; rfl)

open Filter

private lemma recover (chip : s.t.Ch) (y : Sky p) (d : ℕ) (v : Z p)
    (h : ∀ r, d • chip (s.t.ask (y / p.val^r)) = QModZ.padicStep r v) :
    d • s.t.read chip y = v := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg (p.val : K p)) Padic.norm_p_lt_one) (Eventually.of_forall fun r => ?_)
  have eqn : s.t.read chip (y / p.val^r) = s.t.read chip y / p.val^r := by
    have pnz := p.prop.ne_zero
    rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr pnz)), mul_comm, ← Nat.cast_pow,
      ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr pnz))]
  have nz : (0 : ℝ) < ‖(p.val : K p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  have := h r
  rw [← s.t.read_val, eqn, ← map_nsmul, nsmul_eq_mul, ← mul_div_assoc,
    ← QModZ.ofPadic_step, QModZ.ofPadic_eq_iff, ← sub_div, norm_div, norm_pow,
    div_le_one (pow_pos nz _)] at this
  rwa [nsmul_eq_mul]

lemma wash (z : (Crew hs k).Z1) (chip : s.t.Ch)
    (h : (vessel s m k).Agrees chip z) :
    Wash s z chip := by
  intro n x
  refine recover s chip _ _ _ fun r => ?_
  obtain ⟨u, a, hu, eqn, ha⟩ := float m (liftZ z) (fun b => wheel b x) r
  obtain ⟨w, hw, hb⟩ := representative s m x r hu
  rw [eqn]
  exact h (tide p n) w _ ((join_hit s m k _ _).mpr hw).symm r a
    (fun g g' => ha g g' (w _) (hb g))

theorem complete : Challenge s.r.F s.logPoints s.t := by
  obtain ⟨S, hs⟩ := E.exists_eligible p
  obtain ⟨m⟩ := Mirror.exists_mirror (cyclone hs) (Hull hs (split p))
  refine ⟨s.floor_points, high s.r, fun k =>
    (vessel s m k).canPlay _ _ (s.r.vane _ (neg_one_pow_eq_or ℤ k))
      (fun h => ⟨Global.residual (s.orbit h), Global.no_invariants (s.orbit h) (pondSlots m)⟩)
      (presents s m) (fun _ z chip hc h =>
        identity s z hc (wash s m z chip h))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef
