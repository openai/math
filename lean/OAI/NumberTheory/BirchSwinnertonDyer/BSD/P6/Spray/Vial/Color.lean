module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial.Unwind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial.Steep

/-!
# Division trays
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSD.P6.Spray.Vial

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)

open _root_.CategoryTheory CategoryTheory
open scoped Analytic
open Modular.Geo
variable {A B : Type} [CommRing A] [CommRing B]

abbrev G (g : Gp p) : Cp p →+* Cp p := MulSemiringAction.toRingHom (Gp p) (Cp p) g

abbrev q (p : Nat.Primes) := algebraMap ℚ_[p] (Cp p)

lemma G_q (g : Gp p) : (G g).comp (q p) = q p := by
  ext x : 1
  change g • algebraMap ℚ_[p] (Cp p) x = _
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one, ← Algebra.algebraMap_eq_smul_one]

abbrev Ω (p : Nat.Primes) := AlgebraicClosure ℚ_[p]

abbrev dial (u : Stem E p) : (Q E p).Tp p :=
  (E.tpCofIsoOver p (ratPlace p).prolong).hom u

def dropIn := (Q E p).extend (Ω p) (Cp p)

lemma dropIn_gal (g : Gp p) (x) :
    (Q E p).map (G g) (G_q g) (dropIn E x) = dropIn E (g • x) := by
  let e : Ω p →+* Ω p := g.toAlgHom.toRingHom
  have a : (algebraMap (Ω p) (Cp p)).comp (algebraMap ℚ_[p] _) = q p :=
    (IsScalarTower.algebraMap_eq ..).symm
  have h : (G g).comp (algebraMap (Ω p) (Cp p)) =
      (algebraMap _ _).comp e := RingHom.ext (Cp.smul_algebraMap g)
  exact ((Q E p).map_map_eq (hi := a) (hj := G_q g) h x).trans
    ((Q E p).map_map e (RingHom.ext (g.commutes)) _ a _).symm

def bead (n : ℕ) (u : Stem E p) : (Q E p).pts (Cp p) :=
  dropIn E (dial E u n)

lemma bead_tor (n : ℕ) (u : Stem E p) : p.val ^ n • bead E n u = 0 := by
  rw [bead, ← map_nsmul, show p.val ^ n • dial E u n = 0 from
    (Tate.proj n (dial E u)).prop, map_zero]

lemma bead_step (n : ℕ) (u : Stem E p) : p.val • bead E (n+1) u = bead E n u := by
  rw [bead, ← map_nsmul, Tate.step]; rfl

lemma bead_gal (g : Gp p) (n : ℕ) (u : Stem E p) :
    (Q E p).map (G g) (G_q g) (bead E n u) = bead E n (spray E g u) := by
  have d : dial E (spray E g u) = (Q E p).ρT p g (dial E u) :=
    (E.tpCofIsoOver p (ratPlace p).prolong).hom.comm g u
  rw [bead, bead, dropIn_gal, d]; rfl

variable {E}
namespace Bur

@[ext]
structure Tray (w : Bur E p) (n : ℕ) (i : ℚ_[p] →+* A) where
  r : Disk p →+* A
  compat : r.comp (root p) = i
  y : (Q E p).pt i
  on : p.val ^ n • y = (Q E p).map r compat w.spiral

namespace Tray
variable {w : Bur E p} {n : ℕ} {i : ℚ_[p] →+* A} {j : ℚ_[p] →+* B}

def map (t : Tray w n i) (f : A →+* B) (h : f.comp i = j) : Tray w n j :=
  ⟨f.comp t.r, by rw [RingHom.comp_assoc, t.compat, h],
    (Q E p).map f h t.y, by rw [← map_nsmul, t.on, GS.map_map]⟩

def prev (t : Tray w (n+1) i) : Tray w n i :=
  ⟨t.r, t.compat, p.val • t.y, by rw [← mul_smul, ← pow_succ, t.on]⟩

lemma prev_map (t : Tray w (n+1) i) (f : A →+* B) (h : f.comp i = j) :
    (t.map f h).prev = t.prev.map f h :=
  Tray.ext rfl (map_nsmul ..).symm

def turn (t : Tray w n i) (g : Gp p) : Tray w n i :=
  ⟨t.r.comp (swirl g), by rw [RingHom.comp_assoc, swirl_root, t.compat],
    t.y, by rw [t.on, ← (Q E p).map_map (swirl g) (swirl_root g) _ t.compat,
      swirl_spiral]⟩

abbrev c (t : Tray w n i) := t.r.comp (algebraMap (Cp p) _)

lemma c_q (t : Tray w n i) : t.c.comp (q p) = i := t.compat

def slide (t : Tray w n i) (u : Stem E p) : Tray w n i :=
  ⟨t.r, t.compat, t.y + (Q E p).map t.c t.c_q (bead E n u),
    by rw [smul_add, t.on, ← map_nsmul, bead_tor, map_zero, add_zero]⟩

lemma slide_map (t : Tray w n i) (u) (f : A →+* B) (h : f.comp i = j) :
    (t.map f h).slide u = (t.slide u).map f h := by
  refine Tray.ext rfl ?_
  simp only [map, slide, map_add, GS.map_map]
  rfl

lemma slide_prev (t : Tray w (n+1) i) (u) :
    (t.slide u).prev = t.prev.slide u := by
  refine Tray.ext rfl ?_
  simp only [prev, slide, smul_add, ← map_nsmul, bead_step]

lemma c_turn (t : Tray w n i) (g) :
    (t.turn g).c = t.c.comp (G g) :=
  RingHom.ext fun x => congrArg t.r (Disk.gq_algebraMap g x)

lemma slide_turn (t : Tray w n i) (g) (u) :
    (t.slide (spray E g u)).turn g = (t.turn g).slide u := by
  refine Tray.ext rfl (congrArg (t.y + ·) ?_)
  rw [← bead_gal]
  exact (Q E p).map_map_eq (t.c_turn g).symm _

end Tray

abbrev app (z : Cp p) (hz : ‖z‖ < 1) : Disk p →+* Cp p := (Disk.eval z hz).toRingHom

lemma app_swirl (z : Cp p) (hz : ‖z‖ < 1) (g : Gp p) (h : G g z = z) :
    (G g).comp (app z hz) = (app z hz).comp (swirl g) := by
  refine RingHom.ext fun x => ?_
  change G g (Disk.eval z hz x) = Disk.eval z hz (g • x)
  have h1 := (Disk.hasSum_eval z hz x).map (G g) (continuous_const_smul g)
  have h2 := Disk.hasSum_eval z hz (g • x)
  simp only [map_mul, map_pow, h, Algebra.algebraMap_self_apply,
    Disk.coeff_gq, Function.comp_def] at h1 h2
  exact h1.unique h2

def dawn (w : Bur E p) (n : ℕ) : Tray w n (q p) :=
  ⟨app 0 (by simp), eval_root _, 0, by rw [eval_zero_spiral, smul_zero]⟩

lemma prev_dawn (w : Bur E p) (n : ℕ) : (w.dawn (n+1)).prev = w.dawn n :=
  Tray.ext rfl (smul_zero _)

lemma turn_dawn (w : Bur E p) (n : ℕ) (g) :
    (w.dawn n).turn g = (w.dawn n).map (G g) (G_q g) :=
  Tray.ext (app_swirl _ _ _ (map_zero _)).symm (map_zero _).symm

abbrev time (p : Nat.Primes) (m : ℕ) := (p : Cp p)^(m+1)

lemma time_le (p : Nat.Primes) (m : ℕ) : ‖time p m‖ ≤ ‖(p : Cp p)‖ := by
  rw [time, norm_pow, pow_succ]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (small p).le)

lemma time_lt (p : Nat.Primes) (m : ℕ) : ‖time p m‖ < 1 :=
  (time_le ..).trans_lt (small p)

abbrev thenAt (p : Nat.Primes) (m : ℕ) := app _ (time_lt p m)

structure Stage (w : Bur E p) (m : ℕ) where
  t (n) : Tray w n (q p)
  atTime (n) : (t n).r = thenAt p m
  z : Gp p → Stem E p
  prev (n) : (t (n+1)).prev = t n
  turn (g : Gp p) (n) :
    (t n).map (G g) (G_q g) = ((t n).slide (z g)).turn g
  x : E.boundedOver ℚ_[p]
  log : E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x) = (p : ℚ_[p])^(m+1) * w.size
  kum : E.IsKummerLoc p (L := ℚ_[p]) (ratPlace p).prolong x.val
    (fun σ => E.tateCofEquiv p (z σ))

lemma Stage.c_time {w : Bur E p} {m} (s : Stage w m) (n) :
    (s.t n).c = RingHom.id _ := by
  rw [Tray.c, s.atTime]
  exact RingHom.ext (Disk.eval _ _).commutes

lemma stage (w : Bur E p) (m) : Nonempty (Stage w m) := by
  let t : O p := (p : O p)^(m+1)
  obtain ⟨x, hx, lg⟩ := w.fires t
  have h : t.val = (p : ℚ_[p])^(m+1) := by simp [t]
  rw [h] at lg
  have e : algebraMap ℚ_[p] (Cp p) t.val = time p m := by
    rw [h, map_pow, map_natCast]
  have es := w.eval_spiral (time_lt p m) e
  rw [← hx] at es
  obtain ⟨z, hz⟩ := CRep.H1.mk_surjective (E.kummerCofZ p (base p).orientation x.val)
  have hk := (E.kummerCofZ_eq_mk_iff ..).mp hz.symm
  have hk' : (Q E p).IsKummer p x.val (fun g => dial E (z g)) := hk
  obtain ⟨y, h0, hs, hg⟩ := hk'
  have eq (n) : p.val ^ n • dropIn E (y n) =
      (Q E p).map _ (eval_root (time_lt p m)) w.spiral := by
    induction n with
    | zero =>
      rw [pow_zero, one_smul, h0, es]
      exact GS.extend_extend ..
    | succ n ih => rw [pow_succ, mul_smul, ← map_nsmul, hs, ih]
  let s (n) : Tray w n (q p) :=
    ⟨thenAt p m, eval_root _, dropIn E (y n), eq n⟩
  refine ⟨⟨s, fun _ => rfl, z, fun n => Tray.ext rfl ?_, fun g n => ?_, x, lg, hk⟩⟩

  · change p.val • dropIn E _ = dropIn E _
    rw [← map_nsmul, hs]
  · refine Tray.ext (app_swirl _ _ _ (by rw [time, map_pow, map_natCast])) ?_
    change (Q E p).map (G g) (G_q g) (dropIn E _) = dropIn E _ +
      (Q E p).map _ (s n).c_q (bead E n _)
    have c : (s n).c = RingHom.id _ := RingHom.ext (Disk.eval _ _).commutes
    erw [dropIn_gal, (Q E p).map_congr (hj := rfl) c, GS.map_id, bead, hg, map_sub]
    abel

end Bur
end BSD.P6.Spray.Vial
end

/-!
# Comparing root functions
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace BSD.P6.Spray.Vial

open Common Hodge

variable {p : Nat.Primes} (E : EC ℚ)

open _root_.CategoryTheory CategoryTheory
open scoped Analytic
open Modular.Geo

variable {E}
namespace Bur

abbrev send {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Aˣ →* Bˣ :=
  Units.map f.toMonoidHom

structure Color (w : Bur E p) (n : ℕ) where
  get {A : Type} [CommRing A] {i : ℚ_[p] →+* A} : Tray w n i → Aˣ
  nat {A B : Type} [CommRing A] [CommRing B] {i j}
    (t : Tray w n i) (f : A →+* B) (h : f.comp i = j) :
    get (t.map f h) = send f (get t)

namespace Color
variable {w : Bur E p} {n : ℕ} (F H : w.Color n)

def mul : w.Color n :=
  ⟨fun t => F.get t * H.get t, fun _ _ _ => by rw [map_mul, nat, nat]⟩

def div : w.Color n :=
  ⟨fun t => F.get t / H.get t, fun _ _ _ => by rw [map_div, nat, nat]⟩

def pow (m : ℕ) : w.Color n :=
  ⟨fun t => F.get t ^ m, fun _ _ _ => by rw [map_pow, nat]⟩

def up : w.Color (n+1) :=
  ⟨fun t => F.get t.prev, fun _ _ _ => by rw [Tray.prev_map, nat]⟩

def roll (g : Gp p) : w.Color n :=
  ⟨fun t => F.get (t.turn g), fun t f h => F.nat (t.turn g) f h⟩

def slid (u : Stem E p) : w.Color n :=
  ⟨fun t => F.get (t.slide u), fun _ _ _ => by rw [Tray.slide_map, nat]⟩

def ratio (u : Stem E p) : w.Color n := (F.slid u).div F

def clean : Prop := F.get (w.dawn n) = 1

def scalar (x : (Cp p)ˣ) : w.Color n :=
  ⟨fun t => send t.c x, fun _ _ _ => rfl⟩

def washed := F.div (scalar (F.get (w.dawn n)))

lemma washed_clean : F.washed.clean := by
  change _ / send (w.dawn n).c _ = 1
  rw [div_eq_one]
  have e : (w.dawn n).c = RingHom.id _ := RingHom.ext (Disk.eval _ _).commutes
  rw [e]; rfl

variable {A : Type} [CommRing A] {i : ℚ_[p] →+* A}

lemma ratio_mul (t : Tray w n i) (u) :
    ((F.mul H).ratio u).get t = (F.ratio u).get t * (H.ratio u).get t :=
  (div_mul_div_comm ..).symm

lemma ratio_div (t : Tray w n i) (u) :
    ((F.div H).ratio u).get t = (F.ratio u).get t / (H.ratio u).get t :=
  div_div_div_comm ..

lemma ratio_washed (t : Tray w n i) (u) :
    (F.washed.ratio u).get t = (F.ratio u).get t :=
  div_div_div_cancel_right ..

lemma ratio_pow (t : Tray w n i) (m : ℕ) (u) :
    ((F.pow m).ratio u).get t = (F.ratio u).get t ^ m :=
  (div_pow ..).symm

lemma ratio_up (t : Tray w (n+1) i) (u) :
    (F.up.ratio u).get t = (F.ratio u).get t.prev := by
  change F.get (t.slide u).prev / _ = _
  rw [Tray.slide_prev]; rfl

lemma ratio_roll (t : Tray w n i) (g) (u) :
    ((F.roll g).ratio (spray E g u)).get t = (F.ratio u).get (t.turn g) := by
  change F.get ((t.slide _).turn _) / _ = _
  rw [Tray.slide_turn]; rfl

def Tune (a : Stem E p) : Prop :=
  ∀ {A : Type} [CommRing A] {i : ℚ_[p] →+* A} (t : Tray w n i) u,
    ((F.ratio u).get t).val = t.c (twist (bracket E u a) n)

variable {F H} {a b : Stem E p}

lemma Tune.washed (h : F.Tune a) : F.washed.Tune a :=
  fun t u => by rw [ratio_washed, h]

lemma Tune.mul (h : F.Tune a) (h' : H.Tune b) : (F.mul H).Tune (a+b) :=
  fun t u => by
    rw [ratio_mul, Units.val_mul, h, h', ← map_mul, map_add,
      twist, twist, ← map_mul, ← zetaPow_add]

lemma spray_surj (g : Gp p) (u : Stem E p) : ∃ v, spray E g v = u :=
  ⟨spray E g⁻¹ u, by
    rw [spray, spray, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]⟩

lemma Tune.roll (g : Gp p) (h : F.Tune a) : (F.roll g).Tune (spray E g a) :=
  fun t u => by
    obtain ⟨v, rfl⟩ := spray_surj g u
    rw [ratio_roll, h, Tray.c_turn, RingHom.comp_apply, bracket_gal]
    change t.c (g • algebraMap _ (Cp p) _) = _
    rw [Cp.smul_algebraMap, apply_zetaPow]

lemma clean.mul (h : F.clean) (h' : H.clean) : (F.mul H).clean :=
  by change F.get _ * H.get _ = _; rw [h, h', one_mul]

lemma clean.div (h : F.clean) (h' : H.clean) : (F.div H).clean :=
  div_eq_one.mpr (h.trans h'.symm)

lemma clean.pow (m : ℕ) (h : F.clean) : (F.pow m).clean := by
  change F.get _ ^ _ = _
  rw [h, one_pow]

lemma clean.up (h : F.clean) : F.up.clean := by
  change F.get ((w.dawn _).prev) = _
  rw [prev_dawn, h]

lemma clean.roll (g : Gp p) (h : F.clean) : (F.roll g).clean := by
  change F.get ((w.dawn _).turn _) = _
  rw [turn_dawn, nat, h, map_one]

variable (F H)

def Poured (v : (Disk p)ˣ) : Prop :=
  ∀ {A : Type} [CommRing A] {i : ℚ_[p] →+* A} (t : Tray w n i),
    F.get t = send t.r v

def Matched : Prop :=
  ∀ {A : Type} [CommRing A] {i : ℚ_[p] →+* A} (t : Tray w n i) u,
    (F.ratio u).get t = (H.ratio u).get t

variable {F H}

lemma Tune.matched (h : F.Tune a) (h' : H.Tune a) : F.Matched H :=
  fun t u => Units.ext ((h t u).trans (h' t u).symm)

lemma Tune.matched_step {F : w.Color (n+1)}
    (h : F.Tune a) (h' : H.Tune a) : (F.pow p.val).Matched H.up :=
  fun t u => Units.ext (by
    rw [ratio_pow, ratio_up, Units.val_pow_eq_pow_val, h, h', ← map_pow,
      twist, ← map_pow, zetaPow_succ_pow]
    rfl)

lemma Poured.evalZero {v} (h : F.Poured v) (h' : F.clean) :
    v.val.coeff 0 = 1 := by
  have e : Disk.eval (0 : Cp p) (by simp) v.val = 1 :=
    congrArg Units.val ((h (w.dawn n)).symm.trans h')
  rwa [Disk.eval_zero, Algebra.algebraMap_self_apply] at e

def Flat (F : w.Color n) : Prop :=
  ∀ {A : Type} [CommRing A] {i : ℚ_[p] →+* A} (t : Tray w n i) u,
    (F.ratio u).get t = 1

lemma Matched.flat (h : F.Matched H) : (F.div H).Flat :=
  fun t u => by rw [ratio_div, h, div_self']

end Color

def Flows (w : Bur E p) : Prop :=
  ∀ n (F : w.Color n), F.Flat → ∃ v, F.Poured v

variable {w : Bur E p} {n : ℕ}

/-- Generic detection on a division cover. -/
structure Faucet (w : Bur E p) (σ : Disk p →+* ℂ) : Prop where
  plenty (n : ℕ) (i) (t s : Tray w n i) : t.r = σ → s.r = σ → ∃ u, t.slide u = s
  falls (n : ℕ) (F : w.Color n) :
    (∀ i (t s : Tray w n i), t.r = σ → s.r = σ → F.get t = F.get s) →
    ∃ v, F.Poured v
  tray (n : ℕ) : ∃ i, ∃ t : Tray w n i, t.r = σ
  injective : Function.Injective σ

variable {σ : Disk p →+* ℂ}

lemma Faucet.flows (h : w.Faucet σ) : Flows w := by
  intro n F hF
  refine h.falls n F fun i t s ht hs => ?_
  obtain ⟨u, rfl⟩ := h.plenty n i t s ht hs
  exact (div_eq_one.mp (hF t u)).symm

lemma Faucet.pours (h : w.Faucet σ) {F : w.Color n} (x : Disk p)
    (hf : ∀ i (t : Tray w n i), t.r = σ → (F.get t).val = σ x)
    {A : Type} [CommRing A] {i} (t : Tray w n (A := A) i) :
    (F.get t).val = t.r x := by
  obtain ⟨v, hv⟩ := h.falls n F fun i t s ht hs =>
    Units.ext ((hf i t ht).trans (hf i s hs).symm)
  obtain ⟨j, s, hs⟩ := h.tray n
  have e := hf j s hs
  rw [hv, hs] at e
  rw [hv, ← h.injective (show σ v.val = σ x from e)]
  rfl

lemma Faucet.tune (h : w.Faucet σ) {F : w.Color n} {a : Stem E p}
    (hf : ∀ i (t : Tray w n i), t.r = σ → ∀ u,
      ((F.ratio u).get t).val = σ (algebraMap _ _ (twist (bracket E u a) n))) :
    F.Tune a :=
  fun t u => h.pours _ (fun i s hs => hf i s hs u) t

structure Palette (w : Bur E p) where
  flow : Flows w
  f (a : Stem E p) (n : ℕ) : w.Color n
  v (a : Stem E p) (n : ℕ) : (Disk p)ˣ
  clean (a : Stem E p) (n : ℕ) : (f a n).clean
  tune (a : Stem E p) (n : ℕ) : (f a n).Tune a
  vat (a : Stem E p) (n : ℕ) : ((f a n).pow (p.val ^ n)).Poured (v a n)

end Bur
end BSD.P6.Spray.Vial

end
end OAI.NumberTheory.BirchSwinnertonDyer
