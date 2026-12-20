module

public import OAI.NumberTheory.BSD.C07.Profile.Generic
public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C03.Place.Prefix
public import OAI.NumberTheory.BSD.C03.Slope.Conv

/-!
# Mask API: actual kernels, interpolation and birth

See Generic for the generic kernel API.

* `[Masks.ActualAPI]` gives `h.actual p`, for `h : M.Special V` (and
  inherited). Local kernel results at a good prime.
* `[Masks.InterpolationAPI]` gives `h.haar`, `h.len_tapeKer`, for
  `h : M.Good R` (law identification when positive multiplier;
  interpolation).
* `[Masks.TrivialAPI]` gives `hx.exists_masks` for `hx : x.Pre V`
  (existence of good masks for the trivial group).
-/

@[expose] public section
noncomputable section

open MeasureTheory OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Masks
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr} {G : PhaseGroup}
variable (M : Masks x G)

structure ActualResults (p : pr) (v : A.Place) : Prop where
  /- Local slot kernels -/
  specKer_anti (d : ℝ) (B : Box) (w : ℝ) :
    Antitone (M.specKer v d B w)
  specKer_sup (d : ℝ) (B : Box) (w : ℝ) (P Q : Profile G) :
    M.specKer v d B w (P ⊔ Q) = M.specKer v d B w P ⊓ M.specKer v d B w Q
  specKer_inf (d : ℝ) (B : Box) (w : ℝ) (P Q : Profile G) :
    M.specKer v d B w (P ⊓ Q) = M.specKer v d B w P ⊔ M.specKer v d B w Q
  split_specKer (d : ℝ) (B : Box) (w : ℝ) (P : Profile G) (F : Set (Z G)) :
    (M.specKer v d B w P ⊓ M.specPart v d B w F) ⊔
      (M.specKer v d B w P ⊓ M.specMask v d B w F) = M.specKer v d B w P
  comap_res {B C : Box} (h : C ≤ B) (d w : ℝ) (P : Profile G) :
    ((x.res h w).red v d).comap (M.specKer v d C w P) = M.specKer v d B w (P ⊓ C.profile G)
  map_res {B C : Box} (h : C ≤ B) (d w : ℝ) (P : Profile G) :
    ((x.res h w).red v d).map (M.specKer v d B w P) = M.specKer v d C w P
  comap_srad (B : Box) {q : pr} (hne : q ≠ p) {a b : ℝ} (h : a ≤ b) (d : ℝ) (P : Profile G) :
    ((x.srad B q h).red v d).comap (M.specKer v d B b P) = M.specKer v d B a P
  /- Actual tape kernels -/
  le_actualKer (d w : ℝ) (P : Profile G) (X : (v.R d (x.tape w)).Cut) :
    X ≤ M.actualKer v d w P ↔ M.IsActual v d w P X
  map_eval_le (d w : ℝ) (P : Profile G) (B : Box) :
    ((x.eval B w).red v d).map (M.actualKer v d w P) ≤ M.specKer v d B w P
  spec_le_actualKer (d w : ℝ) (P : Profile G) :
    v.spec d (x.tape w) (M.tapeKer w P) ≤ M.actualKer v d w P
  actualKer_zero (d w : ℝ) : M.actualKer v d w 0 = ⊤
  actualKer_sup (d w : ℝ) (P Q : Profile G) :
    M.actualKer v d w (P ⊔ Q) = M.actualKer v d w P ⊓ M.actualKer v d w Q
  actualKer_anti (d w : ℝ) : Antitone (M.actualKer v d w)
  actualKer_one_box (d w : ℝ) {B : Box} {P : Profile G} (hP : P ≤ B.profile G) :
    M.actualKer v d w P = ((x.eval B w).red v d).comap (M.specKer v d B w P)
  actualKer_mask (d w : ℝ) (B : Box) {F : Set (Z G)} (hF : MeasurableSet F) :
    M.actualKer v d w ((B.profile G).cut F) =
      ((x.eval B w).red v d).comap (M.specMask v d B w F)
  actualKer_box (d w : ℝ) (B : Box) :
    M.actualKer v d w (B.profile G) = ((x.eval B w).red v d).ker
  comap_trad {q : pr} (hne : q ≠ p) {a b : ℝ} (h : a ≤ b) (d : ℝ) (P : Profile G) :
    ((x.trad q h).red v d).comap (M.actualKer v d b P) = M.actualKer v d a P
  map_shorter_le {a b : ℝ} (h : a ≤ b) (w : ℝ) (P : Profile G) :
    (v.shorter h (x.tape w).obj).map (M.actualKer v b w P) ≤ M.actualKer v a w P
  comap_earlier {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (ht : t = s + r) (w : ℝ) (P : Profile G) :
    (v.earlier hs hr ht (x.tape w).obj).comap (M.actualKer v t w P) =
      (v.SH (-s)).cut (M.actualKer v r w P)
  incr_actualKer_le (e : v.Eval) (d w : ℝ) {P Q : Profile G} (h : P ≤ Q) :
    e.slice.len (M.actualKer v d w P) - e.slice.len (M.actualKer v d w Q) ≤
      max d 0 * (x.rho * (M.law.mass Q - M.law.mass P))
  d1_actualKer_le (e : v.Eval) (d w : ℝ) (P Q : Profile G) :
    e.slice.d1 (M.actualKer v d w P) (M.actualKer v d w Q) ≤
      max d 0 * (x.rho * (M.law.mass (P ⊔ Q) - M.law.mass (P ⊓ Q)))
  /- Actual at wide width -/
  colen_actualKer (e : v.Eval) (d : ℝ) {B : Box} {w : ℝ} (hw : B.h * logp p ≤ w)
      {P : Profile G} (hP : P ≤ B.profile G) :
    e.slice.wt (v.R d (x.tape w)) - e.slice.len (M.actualKer v d w P) =
      max d 0 * (x.rho * M.law.mass P)
  map_shorter {a b : ℝ} (h : a ≤ b) {B : Box} {w : ℝ} (hw : B.h * logp p ≤ w)
      {P : Profile G} (hP : P ≤ B.profile G) :
    (v.shorter h (x.tape w).obj).map (M.actualKer v b w P) = M.actualKer v a w P

class ActualAPI : Prop where
  actual {A : AC} [A.Tensor] [A.TorsionComplete]
    {pr : Set Nat.Primes} {x : RDiag A pr} {V : PlaceEnv A pr}
    {G : PhaseGroup} {M : Masks x G}
    (h : M.Special V) (p : pr) : M.ActualResults p (V.place p)

class InterpolationAPI : Prop where
  haar {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} {x : RDiag A pr} {V : PlaceEnv A pr}
    {G : PhaseGroup} {M : Masks x G} {R : Rot V G}
    (h : M.Good R) (hr : 0 < x.rho) :
    M.law = LayerLaw.haar G
  len_tapeKer {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} {x : RDiag A pr} {V : PlaceEnv A pr}
    {G : PhaseGroup} {M : Masks x G} {R : Rot V G}
    (h : M.Good R) (w : ℝ) (P : Profile G) :
    len (M.tapeKer w P) = x.rho * max (w - P.mass) 0

class TrivialAPI : Prop where
  exists_masks {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} {x : RDiag A pr} {V : PlaceEnv A pr}
    (hx : x.Pre V) :
    ∃ M : Masks x ⊥, M.Good (Rot.trivial V)

namespace Special
export ActualAPI (actual)
end Special

namespace Good
export InterpolationAPI (haar len_tapeKer)

variable {M} [A.Ambient] [InterpolationAPI] {V : PlaceEnv A pr} {R : Rot V G}
    (h : M.Good R)
include h

theorem rho_mul_mass (P : Profile G) :
    x.rho * M.law.mass P = x.rho * P.mass := by
  rcases x.rho_nonneg.eq_or_lt with he | hr
  · rw [← he, zero_mul, zero_mul]
  · rw [h.haar hr, LayerLaw.mass_haar]

theorem rho_mul_comass (P : Profile G) :
    x.rho * M.law.comass P = x.rho * P.comass := by
  rcases x.rho_nonneg.eq_or_lt with he | hr
  · rw [← he, zero_mul, zero_mul]
  · rw [h.haar hr, LayerLaw.comass_haar]

theorem tapeKer_eq_bot {P : Profile G} {w : ℝ} (hw : w ≤ P.mass) : M.tapeKer w P = ⊥ := by
  rw [← HeckeWeil.AR.len_eq_zero, h.len_tapeKer, max_eq_right (sub_nonpos.mpr hw), mul_zero]

theorem dist_tapeKer_le [GenericAPI] (w : ℝ) (P Q : Profile G) :
    dist (M.tapeKer w P) (M.tapeKer w Q) ≤ x.rho * dist P Q := by
  refine (h.tape.dist_tapeKer_le w P Q).trans_eq ?_
  rw [Profile.dist_eq_mass, mul_sub, h.rho_mul_mass, h.rho_mul_mass, ← mul_sub]

theorem d1_actualKer_le [ActualAPI] (p : pr) (e : (V.place p).Eval) (d w : ℝ) (P Q : Profile G) :
    e.slice.d1 (M.actualKer (V.place p) d w P) (M.actualKer (V.place p) d w Q) ≤
      max d 0 * (x.rho * dist P Q) := by
  refine ((h.actual p).d1_actualKer_le e d w P Q).trans_eq ?_
  rw [Profile.dist_eq_mass, mul_sub x.rho, h.rho_mul_mass, h.rho_mul_mass, ← mul_sub]

end Good
end OAI.NumberTheory.BSD.Masks

namespace OAI.NumberTheory.BSD.BDiag.Pre
export Masks.TrivialAPI (exists_masks)
end OAI.NumberTheory.BSD.BDiag.Pre
