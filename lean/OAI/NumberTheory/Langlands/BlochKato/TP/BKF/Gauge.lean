module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.BuildKit

/-!
## Disk gauges

Drilled periods expressed in the BKF basis give polynomial gauges
with coefficients in the shore. We use them via disk realization,
with leg identities valid under any compatible test specialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open Polynomial (C)
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Surface
variable (S : Surface p)

abbrev oo := S.shore.subtype

lemma oo_inj : Function.Injective S.oo := Subtype.val_injective

lemma safe_lift (A : Sq ι (Polynomial S.C)) (hu : IsUnit A)
    (h : ∀ f : ℤ, f < 1 → Based (rise S.embed) (A.map (rise (S.j f)))) :
    Based (rise S.oo) A := by
  have h0 (B : Sq ι (Polynomial S.C))
      (hb : ∀ f : ℤ, f < 1 → Based (rise S.embed) (B.map (rise (S.j f)))) :
      ∃ X : Sq ι (Polynomial S.shore), X.map (rise S.oo) = B := by
    refine mmap_lift _ fun i j => rise_lift _ fun n => ⟨⟨_, ?_⟩, rfl⟩
    intro f hf
    obtain ⟨X, _, e⟩ := hb f hf
    change S.j f ((B i j).coeff n) ∈ S.O
    rw [← coeff_rise]
    change ((B.map (rise (S.j f))) i j).coeff n ∈ S.O
    rw [← e, Matrix.map_apply, coeff_rise]
    exact Subtype.property _
  exact Based.of_lifts (rise_inj _ S.oo_inj) hu (h0 _ h)
    (h0 _ (fun f hf => by rw [mmap_back _ hu]; exact (h f hf).inv))
end Surface

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

def entry := back (S.ac (μ p) ^ s.n) • (F.inlet start).map S.ac

lemma entry_unit : IsUnit F.entry := by
  refine unit_smul (back_unit ((S.δ_unit _).pow _))
    (unit_pair (B := (F.outlet start).map S.ac) ?_ ((S.δ_unit start).pow s.w))
  rw [← Matrix.map_mul, in_out, mmap_smul, mmap_one, map_pow]
  rfl

lemma entry_eq (hf : f < 1) :
    (F.read f start).map S.embed * F.entry.map (S.j f) = V.N := by
  have hf' := WithBot.coe_lt_coe.mpr hf
  have e (x) : S.j f (S.ac x) = S.embed (S.leg f x) := S.j_ca ..
  rw [entry, mmap_smul, Matrix.mul_smul, mmap_exchange e, ← Matrix.map_mul,
    F.read_inlet hf', s.M_spec hf', ← mul_smul]
  rw [show S.embed (S.d start f) = S.j f (S.ac (μ p)) from (e _).symm, ← map_pow (S.j f), ← map_mul,
    back_mul (show IsUnit (S.ac (μ p) ^ s.n) from (S.δ_unit start).pow s.n), map_one, one_smul]

def want (g) := F.entry.map C * V.P g

lemma want_law (hf : f < 1) (g) :
    (((F.read f start).map C).map (rise S.embed)) * (F.want g).map (rise (S.j f))=
      ((V.L f).map (cv (S.change g) (-S.center f))).map (rise S.embed) := by
  rw [want, Matrix.map_mul, mmap_exchange (rise_C S.embed), mmap_exchange (rise_C (S.j f)),
    ← mul_assoc, ← Matrix.map_mul, F.entry_eq hf, V.compare]

lemma can (g) : Based (rise S.oo) (F.want g) := by
  refine S.safe_lift _ ((mmap_unit C F.entry_unit).mul (V.unit_P g)) (fun f hf => ?_)
  refine (Based.image (mmap_unit C (F.read_unit (WithBot.coe_lt_coe.mpr hf)))).of_mul ?_
  rw [F.want_law hf]
  exact Based.image (mmap_unit _ (V.unit_L f))

def gauge (g) := (F.can g).choose

lemma gauge_unit (g) : IsUnit (F.gauge g) := (F.can g).choose_spec.1
lemma gauge_want (g) : (F.gauge g).map (rise S.oo) = F.want g := (F.can g).choose_spec.2

lemma gauge_congr {g g'} (e : V.P g = V.P g') : F.gauge g = F.gauge g' :=
  mmap_inj (rise_inj _ S.oo_inj) (by rw [gauge_want, gauge_want, want, want, e])

lemma gauge_law (hf : f < 1) (g) :
    (F.read f start).map C * (F.gauge g).map (rise (S.inlet hf))=
      (V.L f).map (cv (S.change g) (-S.center f)) := by
  have e (x) : rise S.embed (rise (S.inlet hf) x) = rise (S.j f) (rise S.oo x) :=
    Polynomial.ext fun n => by rw [coeff_rise, coeff_rise, coeff_rise, coeff_rise];rfl
  apply mmap_inj (rise_inj _ S.embed_inj)
  rw [Matrix.map_mul, mmap_exchange e, F.gauge_want, F.want_law hf]

lemma gauge_eval (hf : f < 1) (g) {T : Type*} [CommRing T] (a : S.shore→+*T) (b : S.O→+*T)
    (e : ∀ x, b (S.inlet hf x) = a x) (t : T) :
    (F.read f start).map b * (F.gauge g).map (ev a t)=
      (V.L f).map (ev (b.comp (S.change g)) (t - b (S.center f))) := by
  have h := congrArg (fun A => Matrix.map A (ev b t)) (F.gauge_law hf g)
  have ea (x) : ev b t (rise (S.inlet hf) x) = ev a t x :=
    poly_single (fun _ => by rw [rise_C, ev_C, e, ev_C]) (by rw [rise_X, ev_X, ev_X]) _
  have eb (x) : ev b t (cv (S.change g) (-S.center f) x)=
      ev (b.comp (S.change g)) (t - b (S.center f)) x :=
    ev_cv (fun _ => rfl) (by rw [map_neg, sub_eq_add_neg]) _
  simpa only [Matrix.map_mul, mmap_flat ea, mmap_flat eb, mmap_flat (ev_C b t)] using h

lemma gauge_clear (h : V.Clear) : ∃ A : Sq ι S.shore, ∀ g, F.gauge g = A.map C := by
  obtain ⟨W, w⟩ := h
  let A := (F.gauge 1).map Polynomial.constantCoeff
  have e : A.map S.oo = F.entry * W := by
    have t (x) : S.oo (Polynomial.constantCoeff x) = Polynomial.constantCoeff (rise S.oo x) :=
      (coeff_rise _ x 0).symm
    rw [show A=_ from rfl, mmap_exchange t, F.gauge_want, want, w, ← Matrix.map_mul]
    exact Matrix.ext fun _ _ => by rw [Matrix.map_apply, Matrix.map_apply]; simp
  refine ⟨A, fun g => mmap_inj (rise_inj _ S.oo_inj) ?_⟩
  rw [F.gauge_want, mmap_exchange (rise_C _), e, want, w, Matrix.map_mul]

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
