module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Rating
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Octave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Trove.Depot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff

/-!
# Existence and archimedean reading of the modular class

For a normalized prescription and adequate visibility of
the cup's markings, we construct an extension class (`grant`)
and derive the signed period formula and local conditions.
Includes both square and more general levels, in particular
the additive construction for first twist.
For the explicit trace of these classes in K, see
[traced_proffer](../Window.lean).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem

open Common Esis Param Spray P4
open Nat (Primes)

variable {E : EC ℚ} {y : ℤ → E.cofShape → ℤ}

open Garden Octave Polar _root_.Matrix Matrix
open scoped Real

variable {t M D : ℕ}

lemma tall [NeZero D] (hd : E.conductor ∣ D) : Tall D :=
  ⟨(by decide : 4 ≤ 5).trans ((five E).trans (Nat.le_of_dvd (NeZero.pos D) hd))⟩

/-- Soundness from visibility at the right level. -/
lemma sound (h : Bright M t) (hm : 1 < M) {hd : M ∣ D}
    {P : Tile D} {j : Fin 2} (hj : redTile hd P j = 1) : Sound t P := by
  constructor
  · rintro rfl
    have : Fact (1 < M) := ⟨hm⟩
    rw [map_zero, Pi.zero_apply] at hj
    exact zero_ne_one hj
  · rintro rfl
    obtain ⟨p,q,ne,hp,hq⟩ := h.resolve_left (lt_irrefl 0)
    have r {p : Primes} (hp : p.val ∣ M) : redTile (hp.trans hd) P ≠ 0 := by
      rw [← redTile_redTile hp hd]
      intro h
      have z : trim hp (redTile hd P j) = 0 := congrFun h j
      rw [hj,map_one] at z
      exact one_ne_zero z
    exact Color.of_red p.prop q.prop (Subtype.val_injective.ne ne) (r hp) (r hq)

namespace Tally.Ready

variable {u : Tally E} [Tall D] (hu : u.Ready M D)

def voice (i : u.ι) : PoseD D E :=
  (u.pin.swan (u.s i) (hu i).band).pose

def offer (t : ℕ) (i : u.ι) : E.BridgeExt (t+1) :=
  proffer (hu.voice i) t (hu i).seed ![0,1]

/-- Actual level zeta class, via proffered cups. -/
def grant (t : ℕ) : E.BridgeExt (t+1) :=
  (u.b : ℚ)⁻¹ • ∑ i, (u.w i : ℚ) • hu.offer t i

abbrev Recital (c : Comb E) (t : ℕ) (i : u.ι) :=
  Concert (hu.voice i) t c.y (hu i).seed ![0,1]
    (fun z => knots u.B * c.tip (u.s i) 1 1 * E.capXi (omitAt M) z)

omit [Tall D] in
lemma sound_left (hb : Bright M t) (i j) : Sound t ((hu i).seed j) :=
  sound hb (hu i).large (j := 0) (hd := (hu i).right) (by rw [Split.seed_right]; rfl)

include hu in
omit [Tall D] in
lemma sound_right (hb : Bright M t) (i : u.ι) : Sound t (![0,1] : Tile D) :=
  sound hb (hu i).large (j := 1) (hd := (hu i).right)
    (by rw [redTile_pair,map_zero,map_one]; rfl)

open Tame.Trove in
theorem wholesome (hb : Bright M 0) : hu.grant 0 ∈ wholesome E :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (wholesome_proffer _ (fun j => (hu.sound_left hb i j).2 rfl)
      ((hu.sound_right hb i).2 rfl))))

variable {c : Comb E} (h : u.Plays c) (he : (-1)^(t+1) = c.e)
include h he

theorem recital (hb : Bright M t) (i) : Nonempty (hu.Recital c t i) := by
  rw [Recital,voice,← h.1]
  exact play _ _ ((hu i).high c t he) (hu.sound_left hb i) (hu.sound_right hb i)

omit h he in
lemma align_offer {i} (C : hu.Recital c t i) (L : C.T.Link) :
    E.Align (t+1) (hu.offer t i) (hushSign t • C.mark L) := by
  rw [offer, C.proffer_eq]
  exact ((E.coordinates (t+1)).aligned_mark L.chip).smul _

omit h he in
private lemma tuned (S : Finset Primes) (t : ℕ) (v w : ℤ) :
    (hushSign t : ℂ) * tune t (fun z => v*w*E.capXi S z) =
      -v*w*(deriv (E.patchL S) (1-↑(t+1 : ℕ)) / (2*π)) := by
  have r : rear (fun z => v*w*E.capXi S z) t =
      v*w*deriv (E.patchL S) (1-↑(t+1 : ℕ)) := by rw [rear,E.patchL_deriv]; ring
  rw [tune,r,mul_assoc (v:ℂ)]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero, Complex.ofReal_mul, Complex.ofReal_intCast, E.patchL_deriv_real]
  rw [hushSign]
  push_cast
  rw [mul_neg, ← mul_div_assoc, ← mul_assoc, ← pow_two, pow_right_comm]
  simp
  ring

theorem pitch (hb : Bright M t) (i) :
    E.Presents c.y (t+1) (omitAt M) (hu.offer t i) (u.hit c i) := by
  obtain ⟨C⟩ := hu.recital h he hb i
  obtain ⟨L⟩ := C.link_exists
  refine ⟨?_, _, hu.align_offer C L, ?_⟩
  · rw [offer,C.proffer_eq]
    exact Submodule.smul_mem _ _ C.backlot
  rw [Symbol.arch_smul, ← Rat.cast_smul_eq_qsmul ℂ, EC.brace_smul_right,
      C.arch L (by rw [he,c.law]), mul_left_comm, tuned, hit]
  push_cast
  ring

theorem presents (hb : Bright M t) :
    E.Presents c.y (t+1) (omitAt M) (hu.grant t) 1 := by
  have e : (u.b:ℚ)⁻¹ * ∑ i, (u.w i:ℚ) * (u.hit c i:ℚ) = 1 := by
    have e := congrArg (Int.cast (R := ℚ)) h.2
    push_cast at e
    rw [e, inv_mul_cancel₀ u.b_rat]
  rw [grant, ← e]
  exact (EC.Presents.sum (by omega) (fun i => (hu.pitch h he hb i).smul (u.w i)) _).smul _

theorem delivers (hb : Bright M t) (hy : E.Vane ((-1)^(t+1)) c.y) :
    E.Delivered c.y (t+1) (omitAt M) (hu.grant t) := by
  have hp := hu.presents h he hb
  refine ⟨by omega, hy, hp, fun {x} hx => ?_⟩
  rcases eq_or_ne t 0 with rfl|ht
  · exact Tame.Trove.wholesome_bk (hu.wholesome hb) hx
  · exact (SampleSeed.ell E).bk (t+1) (show 2 ≤ _ by omega)
      (hp.read (by omega) hy hx).backed

end Tally.Ready

namespace Song

variable (A : Song E y) [Tall D] (hd : E.conductor ∣ D)

def zeta (t : ℕ) : E.BridgeExt (t+1) :=
  (A.ready hd).grant t

theorem delivers (ht : 0 < t) :
    E.Delivered (y ((-1)^(t+1))) (t+1) (omitAt D) (A.zeta hd t) :=
  (A.ready hd).delivers (A.plays _ (neg_one_pow_eq_or _ _)) rfl (.inl ht) (A.axes.vane _)

end Song

/-! ### Nonzero prices in every positive twist -/

theorem delivered (E : EC ℚ) (n : ℕ) (hn : 0 < n) :
    ∃ v S ξ, E.dues S (-(n:ℤ)) ≠ 0 ∧ E.Delivered v n S ξ := by
  obtain ⟨y,hy⟩ := axes_exist E
  obtain _ | t := n
  · omega
  rcases eq_or_ne t 0 with rfl|ht
  · obtain ⟨p,hp⟩ := E.degree_eventually.exists
    obtain ⟨P⟩ := Pin.nonempty E
    obtain ⟨u,M,D,hM,hD,hd,hc,hu,hb,h,-,hne⟩ :=
      additive (comb P (hy.vane 1)) p
    have : NeZero M := ⟨hM⟩
    have : NeZero D := ⟨hD⟩
    have := tall hd
    refine ⟨_, _, _, ?_, hu.delivers hc rfl hb (hy.vane _)⟩
    rw [EC.dues, ← Finset.mul_prod_erase _ _ (mem_omitAt.2 h)]
    exact mul_ne_zero (E.pFactor_ne_zero hp _) hne
  · have : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
    have hd := dvd_refl E.conductor
    have := tall hd
    obtain ⟨A⟩ := Song.nonempty hy
    exact ⟨_,_,_, E.dues_ne _ (by omega), A.delivers hd (Nat.pos_of_ne_zero ht)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem
