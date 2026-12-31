module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glass.HalfBilinearEngine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity

/-!
# Moving a linear operator onto a slot; concluding the bilinear estimate

* Local formulas on the torus by matching.
* Price control for first-order errors.
* Truncation to soft base coefficient frequencies.
* Verify Feed and Return hypotheses of the trilinear symbol rules.
* `exprQ`, `Kit.eval`: quadratic expressions and translation of the tested
  principal symbol into their clipped high-order terms.
* `Frame.rough` prices the low-order terms and the errors of releasing
  the input clips.
* `Setting.gain`: apply division and assemble.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glass

open scoped Accelerate FastAdditive
attribute [local instance] StableAttractors.First.finite_mat4

@[expose] public section
noncomputable section
set_option autoImplicit false

-- Throughout these internals assume a Run; parameter and label types nonempty.

set_option linter.unusedSectionVars false

open scoped Dominance StableAttractors.Price Sat.Tactic

open Stat Filter DSS
open scoped Topology
open Tay hiding plane
open Tay.Component (unit dot_unit)
open Torus Division
open Semi hiding patch

variable [Run]
attribute [local instance] Run.curr

variable {a b p e r : ℝ} {m o : Mode}
variable {P A B : ℋ Type} [∀ [Cur], Nonempty P]
  [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
  [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable {c : ℋ Cell} {k : ℋ ℕ} {ρ : ℋ (ZMod per)}

/-! ## Constant-coefficient differentiations -/

/-- Iterated differential with linear extension (allows algebra without regularity checks). -/
def derive : List (Fin 4) → Field →ₗ[ℝ] Field
  | [] => LinearMap.id
  | i :: w => Hamel.pd i ∘ₗ derive w

lemma derive_eq (w : List (Fin 4)) {f : Field} (hf : ContDiff ℝ w.length f) :
    derive w f = pds w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hf
    rw [derive, LinearMap.comp_apply, pds_cons, ih (hf.of_le le_self_add)]
    funext x
    have h : CAt (w.length + 1) f x := by simpa [CAt] using hf.contDiffAt
    exact Hamel.pd_eq (h.pds w (l := 1) (by rw [add_comm])).diff1 i

lemma derive_note {f : ℋ Field} (hf : N.RegT f) (w : List (Fin 4)) :
    Ev (Continuous (derive w f) ∧
        ∀ k, note k (derive w f) = pdsSymbol w (lat k) * note k f) := by
  evt [hf.per, hf.contDiff w.length, (hf.pds w).contDiff 0] with hp hc h
  rw [derive_eq w hc]
  refine ⟨h.continuous, fun k => ?_⟩
  rw [note_eq k h.continuous, note_eq k hc.continuous, fc_pds hp w hc]
  rw [pdsSymbol_lat, dps_apply]

lemma derive_plane (k : Lattice) (z : ℂ) (w : List (Fin 4)) :
    derive w (plane k z) = plane k (pdsSymbol w (lat k) * z) := by
  rw [derive_eq]
  · exact funext (pds_wave_mul w (lat k) z)
  · exact (contDiff_wave contDiff_const contDiff_id).mul contDiff_const

lemma derive_bank (W : Finset Lattice) (b : Lattice → ℂ) (w : List (Fin 4)) (u : Field) :
    derive w (bank W b u) = bank W (fun k => pdsSymbol w (lat k) * b k) u := by
  have h (α : Lattice → ℂ) :
      bank W α u = ∑ k ∈ W, plane k (α k * note k u) := by
    funext x; simp [bank_apply]
  simp [h, derive_plane, mul_assoc]

/-- Cost of soft coefficients. -/
abbrev Spent (e : ℝ) (f : ℋ Field) :=
  PriceT N 0 0 .sup e (fun (_ _ _ : Unit) => f)

namespace Spent
variable {f : ℋ Field}

lemma bandT (hf : Spent e f) : N.BandT 0 0 f :=
  hf.band () () ()

lemma bd (hf : Spent e f) (x : ℋ (X 4)) : N.Bd e (f x) := by
  have h := (PriceT.sup_iff.mp hf).2 () x
  have one (v : ℂ) : rss (fun _ : Unit × Unit => v) = ‖v‖ := by simp [rss]
  simp only [one] at h
  dominance only [h]

lemma ribbon (hf : Spent e f) : Ribbon e f :=
  ⟨hf.bandT.reg.per, fun x => by simpa [Breeze] using! hf.bandT.sym hf.bd x⟩

lemma cont (hf : Spent e f) : Ev (Continuous f) :=
  (hf.bandT.reg.contDiff 0).mono fun h => h.continuous

end Spent

section
variable {c' : ℋ Field} {f : ℋ (Family P A B Field)}

lemma tap (hc : Spent a c') (hf : PriceT N p p m e f) :
    PriceT N p p m (a+e) (fun z i j => c' * f z i j) :=
  hf.clmField (hc.clm (ContinuousLinearMap.mul ℝ ℂ))

variable (hA : Few N A) (hB : Few N B)
include hA hB

lemma ham_price (hf : PriceT N p p m e f) (d : Fin 4) :
    PriceT N p p m (e+p) (fun z i j => Hamel.pd d (f z i j)) :=
  (hf.pd hA hB d).congr (array_ext fun z i j =>
    ((hf.band z i j).reg.contDiff [d].length).mono fun h => (derive_eq [d] h).symm)

lemma derive_price (hf : PriceT N p p m e f) (w : List (Fin 4)) :
    PriceT N p p m (e+w.length*p) (fun z i j => derive w (f z i j)) := by
  induction w with
  | nil => simpa [derive] using hf
  | cons d w ih =>
    simpa only [derive, LinearMap.comp_apply, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, ← add_assoc] using ham_price hA hB ih d

omit hA hB in
private lemma ham_comm (hc : Spent 0 c') (hf : PriceT N p p m e f) (d : Fin 4) :
    PriceT N p p m e (fun z i j => Hamel.pd d (c' * f z i j) - c' * Hamel.pd d (f z i j)) := by
  refine ((tap (hc.pd (.const _) (.const _) d) hf).up (by price only)).congr ?_
  refine array_ext fun z i j => ?_
  evt [hc.bandT.reg.contDiff 1, (hf.band z i j).reg.contDiff 1] with hd hg
  funext x
  have hd := hd.differentiable one_ne_zero x
  have hg := hg.differentiable one_ne_zero x
  rw [Pi.sub_apply, Pi.mul_apply, Hamel.pd_eq (hd.mul hg), Pi.mul_apply, Hamel.pd_eq hg]
  exact eq_sub_iff_add_eq.mpr (pd_mul d hd hg).symm

lemma derive_comm (hc : Spent 0 c') (hf : PriceT N p p m e f) (w : List (Fin 4)) :
    PriceT N p p m (e + (w.length - 1 : ℝ) * p)
      (fun z i j => derive w (c' * f z i j) - c' * derive w (f z i j)) := by
  induction w with
  | nil => simpa [derive] using! PriceT.zero
  | cons d w ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    apply (((ham_price hA hB ih d).up ?_).add
      (ham_comm hc (derive_price hA hB hf w) d)).congr
    · evt []
      funext z i j x
      simp only [map_sub, derive, LinearMap.comp_apply, Pi.sub_apply]
      abel
    · rw [sub_mul, one_mul]; price only

end

/-! ## Matching jets -/

open Beam (torCell)

lemma look {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : X 4 → ℝ} (hw : Window φ) (i : ℤ) (f : X 4 → G) (x : X 4) :
    loc φ i f x = φ (torCell x) • patch i f (torCell x) :=
  Tile.loc_rep hw _ _ _

/-- The background in one page's coordinates. -/
def leaf [Trial] (ρ : ZMod per) (c : Cell) : Cell :=
  Roll.patch (page ρ) c

lemma leaf_bg (hc : Roll.Background c) :
    Roll.Background (leaf ρ c) := hc.patch _

/-- Pass from global to a page, matching across `χBig` (wide localization). -/
def onPage [Trial] (ρ : ZMod per) (f : Met) : CField :=
  embed ∘ loc wide (page ρ) f

def album [Trial] {P A B : Type} (ρ : ZMod per) (u : Family P A B Met) :
    Family P A B CField :=
  fun z i j => onPage ρ (u z i j)

lemma page_price {f : ℋ (Family P A B Met)} (hf : Price a b m e f) :
    PriceT N a b m e (album ρ f) :=
  (hf.loc wide_window _).clm embed

/-- Pass from page to global, matching the real part. -/
def backPage [Trial] (ρ : ZMod per) (u : CField) : Met :=
  post wide_window ρ (takeReal ∘ u)

lemma cut_atx (i : ℤ) (g : Met) (x : X 4) :
    atx (patch i g) x = atx g ((2^i : ℝ) • x) := atx_dilate' (by positivity)

private lemma touch [Trial] {ρ : ZMod per} {f v : Met}
    (h : Match ρ f v) {x : X 4} (hx : χBig x ≠ 0) (w : List (Fin 4)) :
    pds w v x = pds w (patch (page ρ) f) x :=
  pds_congr w ((window_χBig.smooth.continuous.continuousAt.eventually_ne hx).mono h)

private lemma deriv_clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : ℋ (X 4 → G)} (hu : N.RegT u)
    (L : G →L[ℝ] ℂ) (w : List (Fin 4)) :
    Ev (∀ x, derive w (L ∘ u) x = L (pds w u (torCell x))) := by
  evt [hu.per, hu.contDiff w.length] with hp hc
  intro x
  rw [derive_eq w (L.contDiff.comp hc), torCell, hp.pds w x _]
  exact pds_clm L w (by simpa [CAt] using hc.contDiffAt)

lemma derive_on {f : ℋ Met} (hf : Packet a b f) :
    Ev (∀ (d : Dr) (j : Key) (x : X 4), χBig (torCell x) ≠ 0 →
      derive d.word (atKey (onPage ρ f) j) x =
        ↑(pds d.word (patch (page ρ) f) (torCell x) j.1 j.2)) := by
  refine Ev.forall_finite.mpr fun d => Ev.forall_finite.mpr fun j => ?_
  let L : Mat 4 →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp embed
  evt [deriv_clm (hf.loc wide_window (page ρ)).reg L d.word] with h
  intro x hx
  rw [← touch (match_loc ρ f) hx]
  exact h x

lemma derive_back {u : ℋ CField} (hu : N.RegT u) :
    Ev (∀ (d : Dr) (j : Key) (x : X 4), χBig (torCell x) ≠ 0 →
      (derive d.word (atKey u j) x).re =
        pds d.word (patch (page ρ) (backPage ρ u)) (torCell x) j.1 j.2) := by
  refine Ev.forall_finite.mpr fun d => Ev.forall_finite.mpr fun j => ?_
  evt [deriv_clm hu (.proj j) d.word, hu.contDiff d.word.length,
    match_post (E := Mat 4)] with h hc hm
  intro x hx
  rw [backPage, ← touch (hm ρ (takeReal ∘ u)) hx,
    show pds d.word (takeReal ∘ u) _ = _ from
      pds_clm takeReal d.word (by simpa [CAt] using hc.contDiffAt)]
  exact congrArg Complex.re (h x)

/-! ## Local coefficients -/

lemma weight_window {φ : X 4 → ℝ} (hw : Window φ) (n : ℕ) :
    Window (fun x => φ x * len x ^ n) :=
  hw.mul_right fun _ hx => (contDiffAt_len hx).pow n

lemma window_spent {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    {φ : X 4 → ℝ} (hw : Window φ) {f : ℋ (X 4 → G)}
    (hf : Cost 0 0 .sup 0 (offty f)) (L : G →L[ℝ] ℝ) :
    Spent 0 (fun x => Complex.ofReal (φ (torCell x) * L (f (torCell x)))) := by
  apply ((Price.loc hf hw 0).clm (Complex.ofRealCLM.comp L)).congr
  evt []
  funext _ _ _ x
  rw [look hw, patch_zero_index]
  by_cases h : torCell x = 0
  · simp [h, hw.zero]
  · simp [offty, h]

/-- Full linear differential operator coefficients, in unit coordinates. -/
abbrev Paint := Dr → Key → Key → Field

/-- Coefficients of `L` with the wider cutoff (`χBig`). -/
def ink (g : Met) : Paint :=
  fun d i j x =>
    let y := torCell x
    (χBig y * len y ^ d.word.length *
      l (atx g y) (atx g y) (d, j) i.1 i.2 : ℝ)

lemma ink_soft (hc : Roll.Background c) (d : Dr) (i j : Key) :
    Spent 0 (ink c.g d i j) :=
  window_spent (weight_window window_χBig d.word.length) hc.cost_l
    ((pickKey i).comp (.proj (d, j)))

/-! ## Local formula for L -/

section
omit [Run]

def byKey (f : Key → Field) : CField := fun x i => f i x

lemma key_ext {u v : CField} (h : ∀ i, atKey u i = atKey v i) : u = v :=
  funext fun x => funext fun i => congrFun (h i) x

lemma key_mk (f : Key → Field) (i : Key) : atKey (byKey f) i = f i := rfl
lemma key_add (u v : CField) (i : Key) : atKey (u+v) i = atKey u i + atKey v i := rfl
lemma key_sub (u v : CField) (i : Key) : atKey (u-v) i = atKey u i - atKey v i := rfl
lemma key_smul (a : ℝ) (u : CField) (i : Key) : atKey (a • u) i = a • atKey u i := rfl

end

/-- Coefficient times differentiated input. -/
def forward (c : Paint) (u : CField) : CField :=
  byKey fun i => ∑ d, ∑ j, c d i j * derive d.word (atKey u j)

/-- Differentiate on the outside. -/
def reverse (c : Paint) : CField →ₗ[ℝ] CField where
  toFun u := byKey fun i => ∑ d, ∑ j, derive d.word (c d i j * atKey u j)
  map_add' u v := by
    refine key_ext fun i => ?_
    simp only [key_add, key_mk, mul_add, map_add, Finset.sum_add_distrib]
  map_smul' a u := by
    refine key_ext fun i => ?_
    simp only [key_smul, key_mk, mul_smul_comm, map_smul, Finset.smul_sum, RingHom.id_apply]

lemma key_reverse (c : Paint) (u : CField) (i : Key) :
    atKey (reverse c u) i = ∑ d, ∑ j, derive d.word (c d i j * atKey u j) := rfl

lemma patch_L (g f : Met) (i : ℤ) :
    patch i (L g g f) = L (patch i g) (patch i g) (patch i f) := by
  funext x; simp only [L, cut_atx]; rfl

lemma embed_apply (m : Mat 4) (i : Key) : embed m i = ↑(m i.1 i.2) := rfl

lemma atx_key (f : Met) (d : Dr) (j : Key) (x : X 4) :
    atx f x (d, j) = len x ^ d.word.length * pds d.word f x j.1 j.2 := rfl

/-- Local formula after applying `P` (identity on the input side; real part on the output
side). Need the jets to match only modulo `P`. -/
lemma forward_local {G : Type} [AddCommMonoid G] [Module ℝ G] (P : ℂ →ₗ[ℝ] G)
    (g f : Met) (u : CField) (s : ℤ)
    (hd : ∀ (d : Dr) (j : Key) (x : X 4), χBig (torCell x) ≠ 0 →
      P (derive d.word (atKey u j) x) =
        P (pds d.word (patch s f) (torCell x) j.1 j.2))
    (x : X 4) (i : Key) :
    P (forward (ink (patch s g)) u x i) = P (loc χBig s (L g g f) x i.1 i.2) := by
  rw [look window_χBig, patch_L, L, lin, Fintype.sum_prod_type]
  simp only [forward, byKey, ink, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Finset.mul_sum, Complex.ofReal_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hx : χBig (torCell x) = 0
  · simp [hx]
  rw [← Complex.real_smul, map_smul, hd _ _ _ hx, ← map_smul, Complex.real_smul,
    ← Complex.ofReal_mul]
  congr 2
  rw [atx_key, cx_real]
  ring

lemma forward_on (g : ℋ Met) {f : ℋ Met} (hf : Packet a b f) :
    Ev (forward (ink (patch (page ρ) g)) (onPage ρ f) =
      embed ∘ loc χBig (page ρ) (Lop g g f)) := by
  evt [derive_on (ρ := ρ) hf, hf.Lop_eq g g] with hd hl
  funext x i
  rw [hl]
  exact forward_local .id _ _ _ _ hd x i

lemma forward_back (g : ℋ Met) {u : ℋ CField} (hu : N.BandT a b u) :
    Ev (takeReal ∘ forward (ink (patch (page ρ) g)) u =
      loc χBig (page ρ) (Lop g g (backPage ρ u))) := by
  have hf : Packet a b (backPage ρ u) := packet_post wide_window (hu.clm takeReal)
  evt [derive_back (ρ := ρ) hu.reg, hf.Lop_eq g g] with hd hl
  funext x i i'
  rw [hl]
  exact forward_local Complex.reLm _ _ _ _ hd x (i, i')

/-! ## Price with first-order perturbations -/

/-- A modification of `ink` soft in all orders, tiny change on the second-order part.
On an input (`Alter.fwd`) the modified operator still costs only one derivative
thanks to the equation bound and `forward_on`. On a potential output (`Alter.rev`),
the same after commuting all derivatives to the outside, in the sense of payment
(use `payT_L` with `forward_back`). -/
structure Alter (c : ℋ Cell) (C : ℋ Paint) : Prop where
  bg : Roll.Background c
  soft (d : Dr) (i j : Key) : Spent 0 (C d i j)
  tiny (d : Dr) (hd : d.word.length = 2) (i j : Key) (e : ℝ) :
    Spent e (C d i j - ink c.g d i j)

variable {C : ℋ Paint} {u : ℋ (Family P A B CField)}

namespace Alter

lemma diff (h : Alter c C) (hp : 0 ≤ p) (d : Dr) (i j : Key) :
    Spent (p - d.word.length * p) (C d i j - ink c.g d i j) := by
  by_cases hd : d.word.length = 2
  · exact h.tiny d hd i j _
  apply ((h.soft d i j).sub (ink_soft h.bg d i j)).up
  price only [hd, hp, order_bound d]

lemma fwd_diff (h : Alter c C) (hA : Few N A) (hB : Few N B) (hp : 0 ≤ p)
    (hu : PriceT N p p m e u) :
    PriceT N p p m (e+p) (fun z i j =>
      forward C (u z i j) - forward (ink c.g) (u z i j)) := by
  refine keys.mpr fun i => ?_
  simp only [key_sub, forward, key_mk, ← Finset.sum_sub_distrib, ← sub_mul]
  exact static _ fun d _ => static _ fun j _ =>
    (tap (h.diff hp d i j) (derive_price hA hB (keys.mp hu j) d.word)).up (by price only)

lemma rev_fwd (h : Alter c C) (hA : Few N A) (hB : Few N B) (hp : 0 ≤ p)
    (hu : PriceT N p p m e u) :
    PriceT N p p m (e+p) (fun z i j => reverse C (u z i j) - forward C (u z i j)) := by
  have hb (d : Dr) : e + (d.word.length - 1 : ℝ) * p ≤ e+p := by
    price only [hp, order_bound d]
  refine keys.mpr fun i => ?_
  simp only [key_sub, key_reverse, forward, key_mk, ← Finset.sum_sub_distrib]
  exact static _ fun d _ => static _ fun j _ =>
    (derive_comm hA hB (h.soft d i j) (keys.mp hu j) d.word).up (hb d)

lemma fwd (h : Alter (leaf ρ c) C) (hA : Few N A) (hB : Few N B)
    (hp : 0 ≤ p) {f : ℋ (Family P A B Met)}
    (hf : Price p p m e f) (hl : Price p p m (e+p) (fun z i j => Lop c.g c.g (f z i j))) :
    PriceT N p p m (e+p) (fun z i j => forward C (onPage ρ (f z i j))) := by
  apply ((h.fwd_diff hA hB hp (page_price (ρ := ρ) hf)).add
    ((hl.loc window_χBig (page ρ)).clm embed)).congr
  refine array_ext fun z i j => ?_
  evt [forward_on (ρ := ρ) c.g (hf.packet z i j)] with he
  funext x
  have aux {a b c : CM} (h : b = c) : a - b + c = a := by rw [h, sub_add_cancel]
  exact aux (congrFun he x)

lemma rev (h : Alter (leaf ρ c) C) (ht : Target c k r o A B)
    (hu : PriceT N r r (trace o) e u) :
    PayT c k r o (e+r) ρ (fun z i j => reverse C (u z i j)) := by
  have hp : Price r r (trace o) e (fun z i j => backPage ρ (u z i j)) :=
    price_post wide_window (hu.clm takeReal)
  apply ht.payT_L (a := r) (b := r) hp
  apply (weakenT (((h.rev_fwd ht.few ht.few' ht.pos.le hu).add
    (h.fwd_diff ht.few ht.few' ht.pos.le hu)).clm takeReal)).congr
  refine array_ext fun z i j => ?_
  evt [forward_back (ρ := ρ) c.g (hu.band z i j)] with he
  rw [← he]
  funext x
  simp only [Pi.sub_apply, sub_add_sub_cancel, map_sub]
  rfl

end Alter

/-! ## Truncating soft coefficients -/

variable {S : ℋ (Finset Lattice)}

def chop (S : Finset Lattice) (f : Field) : Field :=
  fun x => ∑ k ∈ S, plane k (fc f k) x

structure Small (S : ℋ (Finset Lattice)) : Prop where
  card : N.Bd 0 (Nat.cast (R := ℝ) S.card)
  low (k : ℋ Lattice) : Ev (k ∈ S) → Soft (lat k)

lemma Small.tiny (hs : Small S) {f : ℋ Field} (hf : N.BandT 0 0 f)
    (h : ∀ x : ℋ (X 4), N.Negl ((chop S f - f) x)) (e : ℝ) :
    Spent e (chop S f - f) := by
  have hc : N.BandT 0 0 (chop S f) := by
    apply Scale.BandT.finsetSum hs.card.modt
    intro k hk
    apply plane_band _ (hf.reg.modt_fc k)
    have hw : Ev (wt k ≤ ((4:ℕ) + 1 : ℝ) * (1 + ‖lat k‖)) := Ev.all (br_le_norm _)
    have hl : Ev (1 ≤ wt k) := Ev.all (one_le_wt _)
    have hb := hs.low k hk; unfold Soft at hb
    dominance only [hb, hw, hl]
  exact PriceT.negl (.const _) (.const _) (fun _ _ _ => hc.sub hf) fun _ _ _ => h

lemma chop_choose {J : Type} [Finite J] (f : ℋ (J → Field))
    (hf : ∀ j, Spent 0 (f j)) :
    ∃ S : ℋ (Finset Lattice), Small S ∧ ∀ j e, Spent e (chop S (f j) - f j) := by
  have hb j := (hf j).bandT
  obtain ⟨R, hR, ht⟩ := width_choice
    (fun R => ∀ (j : J) (x : ℋ (X 4)), N.Negl ((chop (grid R) (f j) - f j) x))
    (by sati)
    (by
      intro a ha j x
      refine (hb j).partial_sum (fun k _ hk => ?_) x
      simp only [grid_mem]
      have hw : Ev (‖lat k‖ ≤ wt k) := Ev.all (norm_le_br _)
      dominance only [hw, hk, ha])
  have hs : Small (grid R) := by
    refine ⟨grid_small hR.one hR.soft, fun k hk => ?_⟩
    simp only [grid_mem] at hk
    have hm := hR.soft
    unfold Soft at *
    dominance only [hm, hk]
  exact ⟨(fun [Cur] => grid R), hs, fun j => hs.tiny (hb j) (ht j)⟩

def topInk (g : Met) : Paint :=
  fun d i j => if d.word.length = 2 then ink g d i j else 0

/-- Modified coefficients: remove lower order, then truncate in base frequencies. -/
def pen (g : Met) (S : Finset Lattice) : Paint :=
  fun d i j => chop S (topInk g d i j)

lemma top_spent (hc : Roll.Background c) (d : Dr) (i j : Key) :
    Spent 0 (topInk c.g d i j) := by
  unfold topInk
  split
  · exact ink_soft hc d i j
  · exact PriceT.zero

/-- A good choice for this truncation. Exists by saturation. -/
structure GoodPen (c : ℋ Cell) (S : ℋ (Finset Lattice)) : Prop where
  bg : Roll.Background c
  small : Small S
  err (d : Dr) (i j : Key) (e : ℝ) : Spent e (pen c.g S d i j - topInk c.g d i j)

lemma pen_exists (hc : Roll.Background c) : ∃ S : ℋ (Finset Lattice), GoodPen c S := by
  obtain ⟨S, hs, ht⟩ := chop_choose
    (fun r : Dr × Key × Key => topInk c.g r.1 r.2.1 r.2.2)
    (fun r => top_spent hc _ _ _)
  exact ⟨S, hc, hs, fun d i j => ht (d, i, j)⟩

lemma GoodPen.alter (h : GoodPen c S) : Alter c (pen c.g S) where
  bg := h.bg
  soft d i j := by
    simpa using! (h.err d i j 0).add (top_spent h.bg d i j)
  tiny d hd i j e := by simpa [topInk, hd] using h.err d i j e

/-! ## Principal symbol -/

def GoodMet (g : Met) := ∀ x, x ≠ 0 → (g x).IsMetric

lemma metric (hc : Roll.Background c) : Ev (GoodMet c.g) :=
  hc.climate.temporal.mono fun h x hx => (h x hx).1.isMetric

lemma expo_unit (ξ : X 4) (d : Dr) (i j : Key) :
    expo ξ (unit j) (d, i) = if i = j then (d.word.map ξ).prod else 0 := by
  simp [expo, unit]

lemma slot_sum {G : Type} [AddCommMonoid G] (f : Slot → G) :
    ∑ s, f s = ∑ d, ∑ i, f (d, i) := Fintype.sum_prod_type _

lemma lsym_sum (g : Mat 4) (ξ : X 4) (i j : Key) :
    lsym g ξ (unit j) i.1 i.2 =
      -∑ d : Dr, (d.word.map ξ).prod * l 0 (base g) (d, j) i.1 i.2 := by
  simp [lsym, lin, slot_sum, expo_unit, cx]

lemma symbol_sum {g : Met} (hg : GoodMet g) (x ξ : X 4) (i j : Key) :
    symbol g (x, ξ) i j = ∑ d : Dr, pdsSymbol d.word ξ * topInk g d i j x := by
  simp only [symbol, lsym_sum, ← Finset.sum_neg_distrib,
    Finset.mul_sum, Complex.ofReal_sum, topInk]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hx : torCell x = 0
  · split <;> simp [ink, hx, window_χBig.zero]
  have hm := hg _ hx
  split
  next hd =>
    simp only [ink, pdsSymbol_eq]
    rw [l_top (atx_nondeg hm) _ (i := (d, j)) hd, atx_met hm.symm, hd, Complex.I_sq]
    push_cast
    ring
  next hd => simp [l_base_zero hm (i := (d, j)) hd]

lemma symbol_flip {g : Met} (hg : GoodMet g) (x ξ : X 4) (i j : Key) :
    symbol g (x, ξ) i j = symbol g (x, ξ) j i := by
  simp only [symbol]
  by_cases hx : torCell x = 0
  · simp [hx, window_χBig.zero]
  have h := dot_lsym (hg _ hx) ξ (unit i) (unit j)
  rw [dot_unit, dot_unit] at h
  rw [h]

/-- Fourier mode of the principal symbol. -/
def points (g : Met) (k : Lattice) (ξ : X 4) : Op :=
  fun i j => ∑ d : Dr, pdsSymbol d.word ξ * fc (topInk g d i j) k

lemma pts_scale (g : Met) (k : Lattice) (t : ℝ) (ξ : X 4) (i j : Key) :
    points g k (t • ξ) i j = (t : ℂ)^2 * points g k ξ i j := by
  unfold points
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : d.word.length = 2
  · rw [pdsSymbol_smul, h, Complex.real_smul, Complex.ofReal_pow, mul_assoc]
  · simp [topInk, h, fc]

lemma pts_flip (hc : Roll.Background c) :
    Ev (∀ k ξ i j, points c.g k ξ i j = points c.g k ξ j i) := by
  have ht : Ev (∀ d i j, Continuous (topInk c.g d i j)) :=
    Ev.forall_finite.mpr fun d => Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j =>
      (top_spent hc d i j).cont
  evt [metric hc, ht] with hg ht
  intro k ξ i j
  have h i j : points c.g k ξ i j = note k (fun x => symbol c.g (x, ξ) i j) := by
    simp_rw [symbol_sum hg, note_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [note_const_mul k (ht ..), note_eq k (ht ..)]
  rw [h, h j]
  congr 1; funext x; exact symbol_flip hg _ _ _ _

lemma mono_slow (w : List (Fin 4)) : Semi.Slow 0 (fun z => pdsSymbol w z.2) := by
  induction w with
  | nil => simpa using Slow.fixed (1 : ℂ)
  | cons i w ih =>
    simp only [pdsSymbol_cons]
    exact ((Slow.fixed Complex.I).smul
      (Slow.snd.clm (Complex.ofRealCLM.comp (.proj i))) (by price only : (0:ℝ)+0 ≤ 0)).smul ih
        (by price only)

lemma slow_poly {a : ℋ Paint} (ha : ∀ d i j, Ribbon e (a d i j)) :
    Semi.Slow e (fun z i j => ∑ d : Dr, pdsSymbol d.word z.2 * a d i j z.1) where
  per := by
    have hp : Ev (∀ d i j, Torus.Per (a d i j)) :=
      Ev.forall_finite.mpr fun d => Ev.forall_finite.mpr fun i =>
        Ev.forall_finite.mpr fun j => (ha d i j).per
    evt [hp] with h
    intro y x k
    funext i j
    simp_rw [h _ _ _ x k]
  jet z hz := by
    refine Gauge.Sym.pi fun i => Gauge.Sym.pi fun j => Gauge.Sym.sum _ fun d _ => ?_
    exact ((mono_slow d.word).smul (ha d i j).slow
      (by price only : 0+e ≤ e)).jet z hz

lemma fc_ribbon {f : ℋ Field} (hf : Spent e f) (k : ℋ Lattice) :
    Ribbon e (fun _ => fc f k) where
  per := Ev.all fun _ _ => rfl
  calm _ := by
    apply Gauge.Sym.const
    dominance only [hf.bandT.reg.bd_fc hf.bd k]

lemma restore_sum (g : Met) (S : Finset Lattice) (z : Stage) (i j : Key) :
    restore S (points g) z i j =
      ∑ d : Dr, pdsSymbol d.word z.2 * pen g S d i j z.1 := by
  simp only [restore, points, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    pen, chop, plane, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_left_comm]

lemma GoodPen.restore (h : GoodPen c S) : Restore c.g S (points c.g) where
  card := h.small.card
  low := h.small.low
  coeff k _ := slow_poly fun d i j => fc_ribbon (top_spent h.bg d i j) k
  err e := by
    apply (slow_poly fun d i j => (h.err d i j e).ribbon).congr
    evt [metric h.bg] with hg
    funext ⟨x, ξ⟩ i j
    simp [restore_sum, symbol_sum hg, mul_sub, Finset.sum_sub_distrib]

/-! ## Feed identity -/

lemma factor_pts (g : Met) (τ : ℝ) (n k : Lattice) (i j : Key) :
    factor (points g) τ n k i j = (↑(τ⁻¹) : ℂ) * points g n (lat k) i j := by
  rw [factor, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, pts_scale,
    ← mul_assoc, Complex.ofReal_inv]
  congr 1
  rw [sq, ← mul_assoc, mul_comm (↑τ : ℂ)]
  simpa using mul_inv_mul_cancel (↑τ : ℂ)⁻¹

lemma chop_note {u : Field} (hu : Continuous u) (S : Finset Lattice) (f : Field) (k : Lattice) :
    note k (chop S f * u) = ∑ n ∈ S, fc f n * note (k-n) u := by
  change note k (fun x => chop S f x * u x) = _
  simp only [chop, plane, Finset.sum_mul, mul_assoc, note_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [note_wave_mul _ _ (continuous_const.fun_mul hu), note_const_mul _ hu]

lemma pen_feed (g : ℋ Met) (S : ℋ (Finset Lattice)) (τ : ℋ ℝ) {u : ℋ CField}
    (hu : N.RegT u) :
    Ev (Feed S (points g) τ u (τ⁻¹ • forward (pen g S) u)) := by
  have hd : Ev (∀ (j : Key) (d : Dr), Continuous (derive d.word (atKey u j)) ∧
      ∀ k, note k (derive d.word (atKey u j)) = pdsSymbol d.word (lat k) * note k (atKey u j)) :=
    Ev.forall_finite.mpr fun j => Ev.forall_finite.mpr fun d =>
      derive_note (hu.clm (.proj j)) d.word
  evt [hd] with h
  intro k i
  rw [key_smul, map_smul, Complex.real_smul]
  simp only [forward, key_mk, map_sum, pen, chop_note (h _ _).1, (h _ _).2,
    factor_pts, points, Finset.mul_sum, Finset.sum_mul]

  rw [Finset.sum_comm, Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The input operation realizing `Feed` is `forward` using `pen`, divided by slot scale. -/
lemma GoodPen.fed (h : GoodPen (leaf ρ c) S)
    (hA : Few N A) (hB : Few N B) (hp : 0 ≤ p)
    {τ : ℋ ℝ} (ht : N.Mag p τ) {f : ℋ (Family P A B Met)}
    (hf : Price p p m e f) (hl : Price p p m (e+p) (fun z i j => Lop c.g c.g (f z i j))) :
    Fed p m e S (points (leaf ρ c).g) τ (album ρ f) := by
  have hb : N.Bd (-p) τ⁻¹ := by dominance only [ht]
  refine ⟨fun z i j => τ⁻¹ • forward (pen (leaf ρ c).g S) (onPage ρ (f z i j)),
    ((h.alter.fwd hA hB hp hf hl).smul hb).up (by price only), ?_⟩
  exact array_all fun z i j =>
    pen_feed _ _ _ ((page_price hf).band z i j).reg

/-! ## Return identity -/

lemma chop_plane (S : Finset Lattice) (f : Field) (k : Lattice) (z : ℂ) :
    chop S f * plane k z = ∑ n ∈ S, plane (n+k) (fc f n * z) := by
  funext x
  simp only [chop, plane, Pi.mul_apply, Finset.sum_mul, Finset.sum_apply,
    lat_add, wave_add_left]
  apply Finset.sum_congr rfl
  intros
  ring

lemma reverse_plane (g : Met) (S : Finset Lattice)
    (k : Lattice) (z : CM) (x : X 4) (i : Key) :
    reverse (pen g S) (fun x j => plane k (z j) x) x i =
      ∑ n ∈ S, ∑ j, plane (n+k) (points g n (lat (n+k)) i j * z j) x := by
  have hk (j : Key) : atKey (fun x j => plane k (z j) x) j = plane k (z j) := rfl
  change atKey _ i x = _
  simp only [key_reverse, hk, pen, chop_plane, map_sum, derive_plane, Finset.sum_apply]
  rw [Finset.sum_comm, Finset.sum_comm_cycle]
  simp only [points, plane, Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- Similarly for the output, using `reverse`: gives `Return` thanks to symmetry and
quadratic homogeneity of `points`. -/
def collect (g : Met) (S : Finset Lattice) (τ : ℝ) : CField →ₗ[ℝ] CField :=
  τ⁻¹ • reverse (pen g S)

lemma pts_even (g : Met) (k : Lattice) (ξ : X 4) (i j : Key) :
    points g k (-ξ) i j = points g k ξ i j := by
  simpa using pts_scale g k (-1) ξ i j

lemma collect_return (hc : Roll.Background c) (S : ℋ (Finset Lattice)) (τ : ℋ ℝ) :
    Ev (Return S (points c.g) τ (collect c.g S τ)) := by
  evt [pts_flip hc] with h
  intro k z x i
  rw [collect, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, reverse_plane]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show n + -k = -(k-n) by abel, lat_neg, pts_even, h, Complex.real_smul, factor_pts]
  unfold plane
  ring

lemma GoodPen.pay (h : GoodPen (leaf ρ c) S)
    (ht : Target c k r o A B)
    {τ : ℋ ℝ} (hm : N.Mag r τ) (hu : PriceT N r r (trace o) e u) :
    PayT c k r o e ρ
      (fun z i j => collect (leaf ρ c).g S τ (u z i j)) :=
  have hb : N.Bd (-r) τ⁻¹ := by dominance only [hm]
  (h.alter.rev ht hu).smul hb (by price only)

/-! ## Local quadratic expression -/

abbrev Part := Dr × Dr

def order (d : Part) := d.1.word.length + d.2.word.length

def low : Finset Part := Finset.univ.filter (fun d => order d < 2)
def high : Finset Part := Finset.univ.filter (fun d => order d = 2)

/-- Coefficients of `Q` with cutoff `χ`. -/
def paintQ (g : Met) (s i j : Key) (d : Part) : Field :=
  fun x =>
    let y := torCell x
    (χ y * len y ^ order d * q (atx g y) (d.1, i) (d.2, j) s.1 s.2 : ℝ)

lemma paint_soft (hc : Roll.Background c) (s i j : Key) (d : Part) :
    Spent 0 (paintQ c.g s i j d) :=
  window_spent (weight_window window_χ (order d)) hc.cost_q
    (((pickKey s).comp (.proj (d.2, j) : (Slot → Mat 4) →L[ℝ] Mat 4)).comp (.proj (d.1, i)))

def bit (g : Met) (s i j : Key) (d : Part) (u v : CField) : Field :=
  paintQ g s i j d * derive d.1.word (atKey u i) * derive d.2.word (atKey v j)

/-- Local quadratic operator, sum restricted to `H` (`low` or `high`). -/
def exprQ (g : Met) (H : Finset Part) (u v : CField) : CField :=
  byKey fun s => ∑ i, ∑ j, ∑ d ∈ H, bit g s i j d u v

lemma patch_Q (g f h : Met) (i : ℤ) :
    patch i (Q g f h) = Q (patch i g) (patch i f) (patch i h) := by
  funext x; simp only [Q, cut_atx]; rfl

lemma ring_χ {x : X 4} (hx : χ x ≠ 0) : len x ∈ Set.Icc (1/2) 2 :=
  Set.Ioo_subset_Icc_self (tsupport_χ (subset_tsupport _ hx))

lemma big_χ {x : X 4} (hx : χ x ≠ 0) : χBig x ≠ 0 := by
  rw [Tile.Inner.one (tsupport_χ (subset_tsupport _ hx))]
  exact one_ne_zero

lemma pairs_sum {G : Type} [AddCommMonoid G] (f : Slot → Slot → G) :
    ∑ s, ∑ t', f s t' = ∑ i, ∑ j, ∑ d : Part, f (d.1, i) (d.2, j) := by
  simp only [slot_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]

lemma paint_zero {g : Met} (hg : GoodMet g) (s i j : Key) (d : Part)
    (hd : 2 < order d) :
    paintQ g s i j d = 0 := by
  funext x
  by_cases hx : torCell x = 0
  · simp [paintQ, hx, window_χ.zero]
  simp [paintQ, q_zero (atx_nondeg (hg _ hx)) (i := (d.1, i)) (j := (d.2, j)) hd]

lemma split_expr {g : Met} (hg : GoodMet g) (u v : CField) :
    exprQ g low u v + exprQ g high u v = exprQ g Finset.univ u v := by
  refine key_ext fun s => ?_
  simp only [key_add, exprQ, key_mk, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [low, high, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rcases lt_trichotomy (order d) 2 with h|h|h
  · simp [h, h.ne]
  · simp [h]
  · simp [bit, paint_zero hg s i j d h]

lemma onPage_Q {f h : ℋ Met} (hc : Roll.Background c)
    (hf : Packet p p f) (hh : Packet r r h) :
    Ev (exprQ (leaf ρ c).g low (onPage ρ f) (onPage ρ h) +
        exprQ (leaf ρ c).g high (onPage ρ f) (onPage ρ h) =
      embed ∘ loc χ (page ρ) (Qop c.g f h)) := by
  evt [metric (leaf_bg (ρ := ρ) hc), derive_on (ρ := ρ) hf,
    derive_on (ρ := ρ) hh, hf.Qop_eq hh c.g] with hm hd hd' he
  funext x s
  rw [split_expr hm, he, Function.comp_apply, look window_χ, patch_Q,
    show patch (page ρ) c.g = (leaf ρ c).g from rfl]
  rw [embed_apply, Q, quad, pairs_sum]
  simp only [exprQ, byKey, bit, paintQ, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    Finset.sum_apply, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro d _
  by_cases hx : χ (torCell x) = 0
  · simp [hx]
  rw [hd _ _ _ (big_χ hx), hd' _ _ _ (big_χ hx), ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [atx_key, atx_key, cx_real, order, pow_add]
  ring

/-! ## Quadratic symbol -/

lemma qsym_sum (g : Mat 4) (ξ η : X 4) (s i j : Key) :
    qsym g ξ (unit i) η (unit j) s.1 s.2 =
      -∑ d : Part, (d.1.word.map ξ).prod * (d.2.word.map η).prod *
        q (base g) (d.1, i) (d.2, j) s.1 s.2 := by
  rw [qsym, quad, pairs_sum, Finset.sum_comm_cycle]
  simp [expo_unit, cx]

lemma mono_pair (ξ η : X 4) {d : Part} (hd : order d = 2) :
    pdsSymbol d.1.word ξ * pdsSymbol d.2.word η =
      -↑((d.1.word.map ξ).prod * (d.2.word.map η).prod) := by
  unfold order at hd
  rw [pdsSymbol_eq, pdsSymbol_eq, mul_mul_mul_comm, ← pow_add, hd, Complex.I_sq]
  simp

lemma symbolQ {g : Met} (hg : GoodMet g) (x ξ η : X 4) (s i j : Key) :
    Complex.ofReal (χ (torCell x) * (len (torCell x) ^ 2 *
      qsym (g (torCell x)) ξ (unit i) η (unit j) s.1 s.2)) =
      ∑ d ∈ high, pdsSymbol d.1.word ξ * pdsSymbol d.2.word η * paintQ g s i j d x := by
  by_cases hx : torCell x = 0
  · simp [paintQ, hx, window_χ.zero]
  have hm := hg _ hx
  rw [qsym_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum,
    Complex.ofReal_sum, high, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split
  next hd =>
    simp only [mono_pair _ _ hd, paintQ, q_top (atx_nondeg hm)
      (i := (d.1, i)) (j := (d.2, j)) hd, atx_met hm.symm, hd]
    push_cast
    ring
  next hd => simp [q_base_zero hm (i := (d.1, i)) (j := (d.2, j)) hd]

/-! ## The test amplitude -/

def test (R : Port → ℝ) (z : Desk) : ℂ :=
  shell (R 0) (freqAt 0 z.2) * shell (R 1) (freqAt 1 z.2) *
    shell (R 2) (freqAt 2 z.2) * χ (torCell z.1)

lemma shell_breeze {R : ℋ ℝ} (h : Width R) (i : Port) (z : ℋ Desk) :
    N.g.Sym ⊤ (fun z : Desk => shell R (freqAt i z.2)) z 1 1 := by
  let F : Desk →L[ℝ] Stage := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.pi fun n => .proj (i, n)).comp (.snd ℝ _ _))
  have hw := h.wrapped (ε := 1) (Ev.all zero_lt_one)
  have hc := (breeze_zero _ _).mp (h.slow.calm hw (F z))
  exact hc.comp (fixed_fits F z)

lemma χ_breeze (z : ℋ Desk) :
    N.g.Sym ⊤ (fun z => (χ (torCell z.1) : ℂ)) z 1 1 := by
  have ht : N.g.Sym ⊤ (Beam.tile χ) z.1 1 1 :=
    Beam.sym_tile (Ev.all fun x hx => (window_χ.supp hx).1)
      (Tile.sym_cut window_χ _)
  exact (ht.comp (fixed_fits (.fst ℝ _ _) z)).clm Complex.ofRealCLM

lemma test_ok {R : ℋ (Port → ℝ)} (h : ∀ i, Width (R i)) : Division.Test (test R) where
  calm z := by
    refine (breeze_zero _ _).mpr ?_
    simpa only [mul_one] using!
      (((shell_breeze (h 0) 0 z).mul (shell_breeze (h 1) 1 z)).mul
        (shell_breeze (h 2) 2 z)).mul (χ_breeze z)
  per := by
    evt []
    intro ξ x k
    simp [test, Beam.torCell_per x k]
  ann := by
    evt []
    intro z hz
    apply ring_χ
    exact fun he => hz (by simp [test, he])
  belt z hz i := by
    apply (h i).shell_mag
    evt [hz]
    intro he
    apply hz
    simp only [test, mul_eq_zero]
    fin_cases i
    · exact .inl (.inl (.inl he))
    · exact .inl (.inl (.inr he))
    · exact .inl (.inr he)

/-! ## Evaluating the tested symbol -/

section Evaluation
variable {g : Met} {t : Port → ℝ} {T : ℝ} {R : Port → ℝ}

/-- Symbol to which division will be applied (here rescaled back up). -/
def tested (g : Met) (t : Port → ℝ) (T : ℝ) (R : Port → ℝ) : Tri :=
  T^2 • source g t T (test R)

def shellAt (t R : Port → ℝ) (i : Port) (k : Lattice) : ℂ :=
  shell (R i) ((t i)⁻¹ • lat k)

lemma tested_eq (hg : GoodMet g) (ht : ∀ i, 0 < t i) (hT : 0 < T)
    (s i j : Key) (k l n : Lattice) (x : X 4) :
    tested g t T R (x, coords t k l n) (ticket i j s) =
      shellAt t R 0 k * shellAt t R 1 l * shellAt t R 2 (-n) *
        Complex.ofReal (χ (torCell x) * (len (torCell x)^2 *
          qsym (g (torCell x)) (lat k) (unit i) (lat l) (unit j) s.1 s.2)) := by
  rw [show shellAt t R 2 (-n) = shellAt t R 2 n by simp [shellAt, lat_neg, shell_neg]]
  let A := shellAt t R 0 k * shellAt t R 1 l * shellAt t R 2 n
  change T^2 • (A * χ (torCell x) * Complex.ofReal (len (torCell x)^2 *
    qsym (g (torCell x))
      ((t 0 / T) • (t 0)⁻¹ • lat k) (unit i)
      ((t 1 / T) • (t 1)⁻¹ • lat l) (unit j) s.1 s.2)) = A * _

  by_cases hx : torCell x = 0
  · simp [hx, window_χ.zero]
  have hc i : t i / T * (t i)⁻¹ = T⁻¹ := by price +ideal only [ht i]
  rw [smul_smul, smul_smul, hc, hc, qsym_smul (hg _ hx), Pi.smul_apply, Pi.smul_apply]
  rw [mul_assoc, ← Complex.ofReal_mul, ← mul_smul_comm, Complex.real_smul,
    ← Complex.ofReal_mul, smul_eq_mul]
  congr 2
  price +ideal only [hT]

def channel (t R : Port → ℝ) (i : Port) (d : Dr) (k : Lattice) : ℂ :=
  pdsSymbol d.word (lat k) * shellAt t R i k

/-- One term of the evaluation kernel; note the minus in output frequency. -/
def cellQ (g : Met) (t R : Port → ℝ) (s i j : Key) (d : Part) : Table :=
  fun k l n => note (-(k+l+n)) (paintQ g s i j d) *
    channel t R 0 d.1 k * channel t R 1 d.2 l * shellAt t R 2 (-n)

/-- Finite-level hypotheses for evaluating the tested symbol. -/
structure Kit (g : Met) (t : Port → ℝ) (T : ℝ) (R : Port → ℝ)
    (W : Finset Lattice) : Prop where
  metric : GoodMet g
  pos (i : Port) : 0 < t i
  main : 0 < T
  cont (s i j : Key) (d : Part) : Continuous (paintQ g s i j d)
  sym (k : Lattice) : k ∈ W → -k ∈ W
  pass (i : Port) : clip₁ (t i)⁻¹ (R i) = bank W (shellAt t R i)

variable {W : Finset Lattice}

lemma Kit.table (h : Kit g t T R W) (i j s : Key) (k l n : Lattice) :
    kernel t (tested g t T R) i j s k l n =
      ∑ d ∈ high, cellQ g t R s i j d k l n := by
  unfold kernel tab
  simp only [tested_eq h.metric h.pos h.main, symbolQ h.metric, Finset.mul_sum, note_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [← mul_assoc]
  rw [note_const_mul _ (h.cont ..)]
  unfold cellQ channel
  ring

lemma key_clip (t R : ℝ) (u : CField) (i : Key) :
    atKey (clip t R u) i = clip₁ t R (atKey u i) := rfl

lemma Kit.rows_bit (h : Kit g t T R W) (i j s : Key) (d : Part) (u v : CField) :
    rows W (cellQ g t R s i j d) (atKey u i) (atKey v j) =
      clip₁ (t 2)⁻¹ (R 2) (bit g s i j d
        (clip (t 0)⁻¹ (R 0) u) (clip (t 1)⁻¹ (R 1) v)) := by
  rw [bit, key_clip, key_clip, h.pass, h.pass, h.pass, derive_bank, derive_bank]
  exact rows_separated h.sym (h.cont ..) (fun _ _ _ => rfl) _ _

lemma Kit.eval (h : Kit g t T R W) (u v : CField) :
    tensor W t (tested g t T R) u v =
      clip (t 2)⁻¹ (R 2) (exprQ g high
        (clip (t 0)⁻¹ (R 0) u) (clip (t 1)⁻¹ (R 1) v)) := by
  funext x s
  change _ = atKey _ s x
  rw [key_clip, exprQ, key_mk]
  simp only [tensor, rows_sum (h.table _ _ _), h.rows_bit, map_sum, Finset.sum_apply]

end Evaluation

variable {q fee : ℝ} {n : Mode} {t : ℋ (Port → ℝ)} {W : ℋ (Finset Lattice)}

lemma Horizon.kit (h : Horizon p q r t W) (hc : Roll.Background c)
    {T : ℋ ℝ} (hT : Ev (0 < T)) {R : ℋ (Port → ℝ)} (hw : ∀ i, Width (R i)) :
    Ev (Kit c.g t T R W) := by
  have ha : Ev (∀ s i j d, Continuous (paintQ c.g s i j d)) :=
    Ev.forall_finite.mpr fun s => Ev.forall_finite.mpr fun i =>
      Ev.forall_finite.mpr fun j => Ev.forall_finite.mpr fun d =>
        (paint_soft hc s i j d).cont
  have hb : Ev (∀ i, clip₁ (t i)⁻¹ (R i) = bank W (shellAt t R i)) := by
    apply Ev.forall_finite.mpr; intro i
    evt [h.pos, (hw i).one, h.open_shell i (hw i)] with hp hr hw
    exact clip₁_bank (inv_pos.mpr (hp _)) hr hw
  evt [metric hc, h.pos, hT, ha, h.symmetry, hb]
  exact ⟨by assumption, by assumption, by assumption, ha, by assumption, hb⟩

/-! ## Quadratic tensor estimates -/

section Projection
variable {A B I P : Type} [Fintype I]

/-- Now also contracting in label indices, projected with output clip. -/
def project (g : Met) (H : Finset Part) (τ R : ℝ)
    (u : Family P I B CField) (v : Family P A I CField) :
    Family P A B CField :=
  fun z i j => clip τ⁻¹ R (∑ l, exprQ g H (u z l j) (v z i l))

def clipped (τ R : ℝ) (u : Family P A B CField) : Family P A B CField :=
  fun z i j => clip τ⁻¹ R (u z i j)

variable (g : Met) (H : Finset Part) (τ R : ℝ)

lemma atKey_sum (f : I → CField) (s : Key) :
    atKey (∑ i, f i) s = ∑ i, atKey (f i) s := by funext; simp [atKey]

lemma project_key (u : Family P I B CField) (v : Family P A I CField)
    (z : P) (i : A) (j : B) (s : Key) :
    atKey (project g H τ R u v z i j) s =
      ∑ k, ∑ m, ∑ d ∈ H,
        clip₁ τ⁻¹ R (∑ l, bit g s k m d (u z l j) (v z i l)) := by
  rw [project, key_clip, atKey_sum]
  simp_rw [exprQ, key_mk, map_sum]
  rw [pull4 (s := Finset.univ (α := Key))]

lemma expr_residual (u u' v v' : CField) :
    exprQ g H u' v' + exprQ g H (u-u') v + exprQ g H u' (v-v') = exprQ g H u v := by
  refine key_ext fun s => ?_
  simp only [key_add, exprQ, key_mk, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro d _
  rw [bit, bit, key_sub, map_sub, bit, key_sub, map_sub, bit]
  ring

lemma project_residual (u u' : Family P I B CField) (v v' : Family P A I CField) :
    project g H τ R u' v' + project g H τ R (u-u') v + project g H τ R u' (v-v') =
      project g H τ R u v := by
  funext z i j
  simp only [project, Pi.add_apply, Pi.sub_apply, ← map_add,
    ← Finset.sum_add_distrib, expr_residual]

lemma Kit.projection {g : Met} {t : Port → ℝ} {T : ℝ} {R : Port → ℝ}
    {W : Finset Lattice} (h : Kit g t T R W)
    (u : Family P I B CField) (v : Family P A I CField) :
    utter W t u v (tested g t T R) =
      project g high (t 2) (R 2) (clipped (t 0) (R 0) u) (clipped (t 1) (R 1) v) := by
  funext z i j
  simp [utter, project, clipped, h.eval]

end Projection

variable {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]

lemma Frame.rough (h : Frame p q r t W m n o fee A B I)
    (hc : Roll.Background c)
    {U : ℋ (Family P I B CField)} {V : ℋ (Family P A I CField)}
    (hu : PriceT N p p m a U) (hv : PriceT N q q n b V)
    {H : Finset Part} {R : ℋ ℝ} (hw : Width R)
    {D : ℕ} (hD : ∀ d ∈ H, order d ≤ D) (he : a + b + fee + D * max p q ≤ e) :
    PriceT N r r o e (project c.g H (t 2) R U V) := by
  refine keys.mpr fun s => ?_
  simp_rw [project_key]
  refine static _ fun i _ => static _ fun j _ => static _ fun d hd => ?_
  apply (h.clip_vertex hw
    (tap (paint_soft hc s i j d)
      (derive_price h.fewI h.fewB (keys.mp hu i) d.1.word))
    (derive_price h.fewA h.fewI (keys.mp hv j) d.2.word)).up
  refine le_trans ?_ he
  have hd' : d.1.word.length + d.2.word.length ≤ D := hD d hd
  price only [hd', h.hz.left.exponent]

lemma Frame.releaseHigh (h : Frame p q r t W m n o fee A B I)
    (ht : Target c k r o A B) (hp : 0 < p) (hq : 0 < q)
    {U : ℋ (Family P I B CField)} {V : ℋ (Family P A I CField)}
    (hu : PriceT N p p m a U) (hv : PriceT N q q n b V)
    {R : ℋ ℝ} (hw : Width R)
    (hc : ∀ R₁ R₂ : ℋ ℝ, Width R₁ → Width R₂ →
      PayT c k r o e ρ (project (leaf ρ c).g high (t 2) R
        (clipped (t 0) R₁ U) (clipped (t 1) R₂ V))) :
    PayT c k r o e ρ (project (leaf ρ c).g high (t 2) R U V) := by
  obtain ⟨R₁, h₁, hu'⟩ := clip_inputs h.fewI h.fewB h.hz.left hp hu
  obtain ⟨R₂, h₂, hv'⟩ := clip_inputs h.fewA h.fewI h.hz.right hq hv
  let U' : ℋ (Family P I B CField) := clipped (t 0) R₁ U
  let V' : ℋ (Family P A I CField) := clipped (t 1) R₂ V
  have two (d) (hd : d ∈ high) : order d ≤ 2 := ((Finset.mem_filter.mp hd).2).le

  have hz : PriceT N p p m a U' := clip_price h.fewI h.fewB h₁ h.hz.left hu
  have h₃ : PayT c k r o e ρ (project (leaf ρ c).g high (t 2) R (U-U') V) :=
    ht.payT (h.rough (leaf_bg ht.bg) (hu' (e-b-fee-2*max p q)) hv hw two (by price only))
  have h₄ : PayT c k r o e ρ (project (leaf ρ c).g high (t 2) R U' (V-V')) :=
    ht.payT (h.rough (leaf_bg ht.bg) hz (hv' (e-a-fee-2*max p q)) hw two (by price only))
  exact (((hc R₁ R₂ h₁ h₂).add h₃).add h₄).congr (Ev.all (project_residual ..))

/-! ## Division and conclusion -/

def beta (p q r : ℝ) := 2 * (max p q - p) - min p (min q r)

def expense (p q r a b fee : ℝ) :=
  2 * max p q + (a+b+fee+beta p q r)

def Triangle (p q r : ℝ) := p ≤ max q r ∧ q ≤ max p r ∧ r ≤ max p q

/-- Putting together the data of the estimate. -/
structure Setting (c : ℋ Cell) (k : ℋ ℕ)
    (p q r a b : ℝ) (m n o : Mode) (fee : ℝ)
    (t : ℋ (Port → ℝ)) (W : ℋ (Finset Lattice))
    (u : ℋ (Family P I B Met)) (v : ℋ (Family P A I Met)) : Prop where
  aim : Target c k r o A B
  frame : Frame p q r t W m n o fee A B I
  p_pos : 0 < p
  q_pos : 0 < q
  left : Price p p m a u
  left_eqn : Price p p m (a+p) (fun z i j => Lop c.g c.g (u z i j))
  right : Price q q (trace n) b v
  right_eqn : Price q q n (b+q) (fun z i j => Lop c.g c.g (v z i j))

def objective {P A B I : Type} [Fintype I] (c : Cell) (u : Family P I B Met)
    (v : Family P A I Met) : Family P A B Met :=
  fun z i j => ∑ l, Qop c.g (u z l j) (v z i l)

namespace Setting

variable {u : ℋ (Family P I B Met)} {v : ℋ (Family P A I Met)}
variable (h : Setting c k p q r a b m n o fee t W u v)
include h

lemma division (ht : Triangle p q r)
    {T : ℋ ℝ} (hT : N.Mag (max p q) T) {φ : ℋ (Desk → ℂ)} (hp : Division.Test φ) :
    PayT c k r o (a+b+fee+beta p q r) ρ
      (utter W t (album ρ u) (album ρ v)
        (source (leaf ρ c).g t T φ)) := by
  have bg := leaf_bg (ρ := ρ) h.aim.bg
  obtain ⟨S, hs⟩ := pen_exists bg
  have hf := h.frame
  have hrules := hf.rules (ρ := ρ) (e := beta p q r) h.aim
    (page_price h.left) (page_price h.right) hs.small.low
    (hs.fed hf.fewI hf.fewB h.p_pos.le (hf.hz.mag 0) h.left h.left_eqn)
    (hs.fed hf.fewA hf.fewI h.q_pos.le (hf.hz.mag 1) (weaken h.right) h.right_eqn)
    (collect_return bg S (t 2))
    (fun _ => hs.pay h.aim (hf.hz.mag 2))
  have hpos (i) : 0 < ![p, q, r] i := by
    fin_cases i
    · exact h.p_pos
    · exact h.q_pos
    · exact h.aim.pos
  exact Division.divide bg.climate hpos ht hf.hz.mag hT hp hs.restore hrules

/-- Using division, we can pay `high` with clips in all slots… -/
lemma sliced (ht : Triangle p q r)
    {R : ℋ (Port → ℝ)} (hw : ∀ i, Width (R i)) :
    PayT c k r o (expense p q r a b fee) ρ
      (project (leaf ρ c).g high (t 2) (R 2)
        (clipped (t 0) (R 0) (album ρ u)) (clipped (t 1) (R 1) (album ρ v))) := by
  let T : ℋ ℝ := N.val ^ max p q
  have hm : N.Mag (max p q) T := by unfold T; dominance only
  have hp : Ev (0 < T) := by unfold T; dominance only
  have hb : N.Bd (2 * max p q) (T^2) := by dominance only [hm]
  have hkit := h.frame.hz.kit (leaf_bg (ρ := ρ) h.aim.bg) hp hw
  apply ((h.division ht hm (test_ok hw)).smul hb le_rfl).congr
  evt [hkit]
  rw [← map_smul]
  exact hkit.projection _ _

variable {R : ℋ ℝ}

lemma high_cost (ht : Triangle p q r) (hw : Width R) :
    PayT c k r o (expense p q r a b fee) ρ
      (project (leaf ρ c).g high (t 2) R (album ρ u) (album ρ v)) := by
  apply h.frame.releaseHigh h.aim h.p_pos h.q_pos
    (page_price h.left) (page_price (weaken h.right)) hw
  intro R₁ R₂ h₁ h₂
  refine h.sliced ht (R := ![R₁, R₂, R]) ?_
  intro i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact hw

lemma low_cost (hw : Width R) :
    PayT c k r o (expense p q r a b fee) ρ
      (project (leaf ρ c).g low (t 2) R (album ρ u) (album ρ v)) := by
  apply h.aim.payT
  have one (d) (hd : d ∈ low) : order d ≤ 1 :=
    Nat.lt_succ_iff.mp (Finset.mem_filter.mp hd).2
  refine h.frame.rough (leaf_bg h.aim.bg)
    (page_price h.left) (page_price (weaken h.right)) hw one ?_
  unfold expense beta
  price only

/-- …hence also the whole expression with output-only clip. -/
lemma leaf_pay (ht : Triangle p q r) (hw : Width R) :
    PayT c k r o (expense p q r a b fee) ρ
      (fun z i j => clip (t 2)⁻¹ R (embed ∘ loc χ (page ρ) (objective c u v z i j))) := by
  apply ((h.low_cost hw).add (h.high_cost ht hw)).fields
  intro z i j
  have he : Ev (∀ l,
      exprQ (leaf ρ c).g low (onPage ρ (u z l j)) (onPage ρ (v z i l)) +
        exprQ (leaf ρ c).g high (onPage ρ (u z l j)) (onPage ρ (v z i l)) =
      embed ∘ loc χ (page ρ) (Qop c.g (u z l j) (v z i l))) :=
    Ev.forall_dep.mpr fun l =>
      onPage_Q h.aim.bg (h.left.packet z l j) (h.right.packet z i l)
  evt [he]
  simp only [Pi.add_apply, project, album, ← map_add,
    ← Finset.sum_add_distrib, he]
  congr 1
  funext x
  simp [objective, loc_sum window_χ]

lemma band {lo : ℝ} (hl : Lower lo p p q q)
    (z : ℋ P) (i : ℋ A) (j : ℋ B) :
    Packet lo (max p q) (objective c u v z i j) :=
  Packet.finsetSum h.frame.fewI fun l _ =>
    (h.left.packet z l j).Qop (h.right.packet z i l) h.aim.bg h.p_pos.le h.q_pos.le hl

/-- Release the output clip and stitch the pages together. For exponents not in
a triangle, simply use frequency separation. -/
lemma gain : Pay c k r o (expense p q r a b fee) (objective c u v) := by
  have hb := h.band (.inl le_rfl)
  by_cases hr : r ≤ max p q
  · by_cases hp : p ≤ max q r
    · by_cases hq : q ≤ max p r
      · have ht : Triangle p q r := ⟨hp, hq, hr⟩
        apply Target.of_pages hb
        intro ρ
        exact h.aim.via_clip h.frame.hz.out
          (fun z i j => ((hb z i j).loc window_χ _).clm embed)
          (fun _ => h.leaf_pay ht)
      · obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge hq)
        apply h.aim.pay_void (h.band (.inr (.inl ⟨h₁, le_rfl⟩)))
        exact min_lt_of_right_lt (h₂.trans_le (le_max_left ..))
    · obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge hp)
      apply h.aim.pay_void (h.band (.inr (.inr ⟨h₁, le_rfl⟩)))
      exact min_lt_of_right_lt (h₂.trans_le (le_max_left ..))
  · exact h.aim.pay_void hb
      (min_lt_of_left_lt ((lt_of_not_ge hr).trans_le (le_max_right ..)))

end Setting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glass
