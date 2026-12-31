module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfFilter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatVertAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfDivision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamFT
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid
import Mathlib.MeasureTheory.Integral.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Framework for the bilinear estimate

* `Filtered.comm`: commute the linearized operator with scalar PDOs.
* `Match` and annular gluing: separate one page at a time.
* `Pay`, `PayT`: closure criterion for the bilinear estimate on global and
  torus fields, in particular controlling terms in the image of
  the linearization.
* `clip` torus frequency shell filter; `Target.via_clip`: enough to pay
  all soft-width clips.
* `rows`, `tensor`, `utter`: trilinear symbol evaluation. Exact shift relations
  with no edge contributions in the frequency sums.
* `rows_separated`: product formula for separated symbols.
* `Frame.rules`: proof of the Rules via pricing mixed symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glass

open scoped Accelerate FastAdditive
attribute [local instance] StableAttractors.First.finite_mat4

@[expose] public section
noncomputable section
open scoped Dominance StableAttractors.Price Sat.Tactic
set_option autoImplicit false

-- Throughout: finite-dimensional codomains; nonempty parameters and labels.

set_option linter.unusedSectionVars false

section

open Stat hiding op
open Filter
open scoped Topology

variable [Run]
attribute [local instance] Run.curr

variable {a b p e : ℝ} {m : Mode}
variable {P A B : ℋ Type} [∀ [Cur], Nonempty P]
  [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
  [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable {c : ℋ Cell}
variable {f : ℋ Met}
variable {u : ℋ (P → A → B → Met)}

/-! ## Commutators with the linearization -/

open DSS

private lemma sound_word (w : List (Fin 4)) :
    SoundOp w.length (fun z => Torus.pdsSymbol w z.2) :=
  ⟨(standard N.g).s_pds w,
    Ev.all fun _ _ ξ => (Torus.conj_pdsSymbol w ξ).symm,
    Ev.all fun _ _ => rfl⟩

open Tay hiding plane

open Division (Key)

def pickKey (k : Key) : Mat 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k.2 : X 4 →L[ℝ] ℝ).comp (.proj k.1)

/-- Projection followed by placement. -/
private def perm (s : Slot) (k : Key) : Mat 4 →L[ℝ] Mat 4 :=
  (pickKey s.2).smulRight (fun i j => if k = (i, j) then 1 else 0)

private def weight (g : Met) (s : Slot) (k : Key) : X 4 → ℝ :=
  fun x => offty (fun x => l (atx g x) (atx g x)) x s k.1 k.2

private def term (g : Met) (s : Slot) (k : Key) : PDO.Symb 4 :=
  (fun z => (weight g s k z.1 : ℂ)) * (fun z => Torus.pdsSymbol s.1.word z.2)

omit [Run] in
lemma order_bound (d : Dr) : d.word.length ≤ 2 := by cases d <;> simp [Dr.word]

private lemma term_spec (hc : Roll.Background c) (s : Slot) (k : Key) :
    SoundOp 2 (term c.g s k) :=
  have hw : Cost 0 0 .sup 0 (weight c.g s k) :=
    hc.cost_l.clm ((pickKey k).comp (.proj s))
  ((SoundOp.space hw).mul (sound_word _)).mono (by rw [zero_add]; exact_mod_cast order_bound s.1)

private lemma L_sum (g : ℋ Met) (hf : Packet a b f) :
    Ev (Lop g g f = ∑ i : Slot × Key, (perm i.1 i.2) ∘ op (term g i.1 i.2) f) := by
  evt [hf.has 12, hf.Lop_eq g g] with hf he
  funext x
  by_cases hx : x = 0
  · subst x
    simp only [Lop_zero, Finset.sum_apply, Function.comp_apply, DSS.op_zero, map_zero,
      Finset.sum_const_zero]
  have h (s : Slot) (k : Key) : op (term g s k) f x =
      l (atx g x) (atx g x) s k.1 k.2 • len x ^ s.1.word.length • pds s.1.word f x := by
    simpa using! op_diffpoly (a := term g s k) (fun _ : Unit => s.1.word)
      (fun _ => l (atx g x) (atx g x) s k.1 k.2)
      (fun _ => by have : (s.1.word.length : ℝ) ≤ 2 := by exact_mod_cast order_bound s.1
                   unfold Ready; push_cast; price) hf hx
      (by intro; simp [term, weight, offty, hx, Torus.pdsSymbol_eq])
  rw [he, Fintype.sum_prod_type, L, lin, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  funext i j
  simp only [Finset.sum_apply, Function.comp_apply, h, perm, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact mul_comm ..

/-- Scalar PDO of order zero, with a global linear extension. -/
structure Filtered (F : ℋ (Met →ₗ[ℝ] Met)) : Prop where
  via : ∃ β : ℋ (PDO.Symb 4), SoundOp 0 β ∧
    ∀ {a b} {f : ℋ Met}, Packet a b f → Ev (F f = op β f)

variable {F : ℋ (Met →ₗ[ℝ] Met)}

private lemma bracket_formula {β : ℋ (PDO.Symb 4)} (hc : Roll.Background c)
    (hβ : SoundOp 0 β)
    (he : ∀ {a b} {f : ℋ Met}, Packet a b f → Ev (F f = op β f))
    (hf : Packet a b f) :
    Ev ((∑ i : Slot × Key, (perm i.1 i.2) ∘
        (op (term c.g i.1 i.2) (op β f) - op β (op (term c.g i.1 i.2) f))) =
      Lop c.g c.g (F f) - F (Lop c.g c.g f)) := by
  obtain ⟨_, _, ht⟩ := hβ.sym.temper
  have h : Ev (∀ s k, F ((perm s k) ∘ op (term c.g s k) f)
      = (perm s k) ∘ op β (op (term c.g s k) f)) := by
    refine Ev.forall_finite.mpr fun s => Ev.forall_finite.mpr fun k => ?_
    have hp := (term_spec hc s k).packet hf
    evt [ht, he (hp.clm (perm s k)), hp.has 12] with ht he hp
    exact he.trans (ht.op_clm (by norm_num [Ready]) hp _)
  evt [h, he hf, L_sum c.g hf, L_sum c.g (hβ.packet hf)] with h he hL hF
  rw [he, hF, hL, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; ext; simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma Filtered.comm (hF : Filtered F) (hc : Roll.Background c)
    (hA : Few N A) (hB : Few N B) (hu : Price a b m e u) :
    Price a b m (e+b)
      (fun p i j => Lop c.g c.g (F (u p i j)) - F (Lop c.g c.g (u p i j))) := by
  obtain ⟨β, hβ, he⟩ := hF.via
  refine Price.congr (f := fun p i j =>
      ∑ k : Slot × Key, (perm k.1 k.2) ∘
        (op (term c.g k.1 k.2) (op β (u p i j)) - op β (op (term c.g k.1 k.2) (u p i j))))
    (Price.sum (by dominance only) ?_)
    (array_ext fun p i j => bracket_formula hc hβ he (hu.packet p i j))
  intro z _
  obtain ⟨⟨s, k⟩, hz⟩ := Ev.exists_const z
  have t := term_spec hc s k
  have h := (hu.comm (s := 0) (s' := 0) hA hB t.sym (by dominance only)
    t.re t.echo hβ.sym (by dominance only) hβ.re hβ.echo).clm (perm s k)
  rcases le_or_gt a b with hab | hab
  · exact (h.up (by price)).congr (hz.mono fun h => by rw [h]; rfl)
  · exact (h.void hA hB hab).congr (hz.mono fun h => by rw [h]; rfl)

lemma filteredLo {t : ℋ ℝ} (ht : Ev (1 ≤ t)) : Filtered (loPass t) :=
  ⟨lowSym t, SoundOp.low ht, fun hf => hf.loPass_eq ht⟩

lemma filteredDy (k : ℋ ℕ) : Filtered (dyPass k) :=
  ⟨dySym k, SoundOp.dy k, fun hf => hf.dyPass_eq k⟩

lemma Filtered.symm (hF : Filtered F) (hf : Packet a b f)
    (hs : Ev (∀ x, (f x).Symm)) : Ev (∀ x, (F f x).Symm) := by
  obtain ⟨β, hβ, he⟩ := hF.via
  obtain ⟨_, _, ht⟩ := hβ.sym.temper
  evt [he hf, hs, ht, hf.has 12] with he hs ht hf
  intro x i j
  have hr : Ready 4 0 12 := by norm_num [Ready]
  change pickKey (i, j) (F f x) = pickKey (j, i) (F f x)
  rw [he]
  change (pickKey (i, j) ∘ op β f) x = (pickKey (j, i) ∘ op β f) x
  rw [← ht.op_clm hr hf, ← ht.op_clm hr hf,
    show pickKey (i, j) ∘ f = pickKey (j, i) ∘ f from funext fun x => hs x i j]

def maskOp (w : X 4 → ℝ) : Met →ₗ[ℝ] Met where
  toFun f x := w x • f x
  map_add' := by intros; funext; simp [mul_add]
  map_smul' := by intros; funext; simp [mul_left_comm]

lemma filteredMask {w : ℋ (X 4 → ℝ)} (hw : Cost 0 0 .sup 0 w) :
    Filtered (maskOp w) := by
  refine ⟨_, SoundOp.space hw, ?_⟩
  intro a b f hf
  evt [hf.zero, hf.has 12] with hz hf
  funext x
  change w x • f x = _
  by_cases hx : x = 0
  · subst x
    rw [DSS.op_zero, hz, smul_zero]
  have hr : Ready 4 0 12 := by norm_num [Ready]
  simpa using! (op_diffpoly (a := fun z => (w z.1 : ℂ)) (fun _ : Unit => [])
    (fun _ => w x) (fun _ => by simpa) hf hx (by intro; simp)).symm

/-! ## Annular residues

Gluing a torus field at one residue modulo the echo period allows estimating
each annulus separately. Distinct copies of one patch are separated as the
period →∞. A field can be returned through a gluing mask, or through a larger
mask followed by pointwise multiplication. This avoids differentiating
the return cutoff.
-/

variable {φ : X 4 → ℝ}
variable {ρ : ℋ (ZMod per)}

section
omit [Run] [FiniteDimensional ℝ E]

/-- Annulus index chosen to represent this residue. -/
def page [Trial] (i : ZMod per) : ℤ := i.val

lemma periodic_page [Trial] {α : Type} {t : ℤ → α} (ht : Function.Periodic t per) (k : ℤ) :
    t (page k) = t k := by
  rw [page, ZMod.val_intCast, Int.emod_def, mul_comm]
  simpa only [Int.cast_id] using ht.sub_int_mul_eq (x := k) (k / per)

def series [Trial] (i : ZMod per) (f : X 4 → E) (k : ℤ) :=
  if (k : ZMod per) = i then f else 0

lemma periodic_series [Trial] (i : ZMod per) (f : X 4 → E) :
    Function.Periodic (series i f) per := fun k => by simp [series]

def sew (hw : Window φ) : (ℤ → X 4 → E) →ₗ[ℝ] (X 4 → E) :=
  ⟨⟨glue φ, hw.glue_add⟩, hw.glue_smul⟩

/-- Post (return) a torus field, through the given mask, echoing via this page. -/
def post [Trial] (hw : Window φ) (i : ZMod per) : (X 4 → E) →ₗ[ℝ] (X 4 → E) :=
  sew hw ∘ₗ ⟨⟨series i,
    by intros; ext k; by_cases (k : ZMod per) = i <;> simp [series, *]⟩,
    by intros; ext k; by_cases (k : ZMod per) = i <;> simp [series, *]⟩

lemma reconstruct [Trial] {f : X 4 → E} (hf : Per per f) (hz : f 0 = 0) :
    ∑ i, post window_χ i (loc χ (page i) f) = f := by
  change ∑ i, sew window_χ (series i (loc χ (page i) f)) = f
  rw [← map_sum]
  have he : (∑ i, series i (loc χ (page i) f)) = fun k => loc χ k f := by
    funext k
    simp only [Finset.sum_apply, series, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact periodic_page (hf.loc_periodic _) k
  rw [he]
  funext x
  by_cases hx : x = 0
  · subst x
    rw [hz]
    exact window_χ.glue_zero _
  exact glue_loc f hx

end

lemma residue_small : N.Bd 0 (Nat.cast (R := ℝ) (Finset.univ (α := ZMod per)).card) := by
  simpa only [Finset.card_univ, ZMod.card] using N_per.bd

lemma packet_post (hw : Window φ) {z : ℋ (X 4 → E)} (hz : N.BandT a b z) :
    Packet a b (post hw ρ z) := by
  refine ⟨?_, Ev.all (per_glue φ (periodic_series ρ z)), Ev.all (hw.glue_zero (series ρ z))⟩
  have hs (k : ℋ ℤ) : N.BandT a b (series ρ z k) := by
    by_cases h : Ev ((k : ZMod per) = ρ)
    · exact hz.congr (h.mono fun h => (ite_eq_left h).symm)
    · exact Scale.BandT.zero.congr ((Ev.not_iff.mpr h).mono fun h => (ite_eq_right h).symm)
  exact fun i => Tile.band_glue window_χ hw hs i

lemma price_post (hw : Window φ) {z : ℋ (P → A → B → X 4 → E)}
    (hz : PriceT N a b m e z) :
    Price a b m e (fun p i j => post hw ρ (z p i j)) := by
  refine ⟨fun p i j => packet_post hw (hz.band p i j), fun k =>
    Tile.tone_glue window_χ hw (u := fun p i j => series ρ (z p i j)) ?_ k⟩
  intro k
  by_cases h : Ev ((k : ZMod per) = ρ)
  · exact hz.tone.congr (h.mono fun h => by simp [series, h])
  · exact ToneT.zero.congr ((Ev.not_iff.mpr h).mono fun h => by funext p i j x; simp [series, h])

def cover [Trial] (i : ZMod per) : X 4 → ℝ :=
  post window_χ i (fun _ => 1)

lemma cover_cost : Cost 0 0 .sup 0 (cover ρ) := by
  have h : PriceT N 0 0 .sup 0 (fun (_ _ _ : Unit) (_ : X 4) => (1:ℝ)) :=
    PriceT.sup_iff.mpr ⟨fun _ _ _ => .const (by dominance only), fun _ _ => by dominance only⟩
  exact price_post window_χ h

lemma long_period (r : ℝ) (hr : 0 ≤ r) : Ev (r < (per : ℝ)) := by
  evt [log_freq_big (fun _ => r + 2)] with h
  have hp := period_eq
  have h1 : period ≤ (per : ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    unfold period
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h2 : Real.log freq ≤ period := by
    rw [hp]
    exact le_self_pow₀ (by linarith) (by decide)
  linarith

lemma read_post (hw : Window φ) {K : Set (X 4)} (hc : IsCompact K) (hz : 0 ∉ K) :
    Ev (∀ (i : ZMod per) (f : X 4 → E) (x : X 4), x ∈ K →
      patch (page i) (post hw i f) x = φ x • f x) := by
  let s := {k | ∃ x ∈ K, patch k φ x ≠ 0}
  have h : Ev (∀ k ∈ s, (k : ZMod per) = 0 → k = 0) := by
    apply (eventually_all_finite (hw.finite_on hc hz)).mpr
    intro k _
    change Ev _
    evt [long_period k.natAbs (by positivity)] with hp
    intro hk
    by_contra hn
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd k per).mp hk
    have : per ≤ k.natAbs := by simpa using Int.natAbs_le_of_dvd_ne_zero hd hn
    exact hp.not_ge (by exact_mod_cast this)
  evt [h] with h
  intro i f x hx
  change patch (page i) (glue φ (series i f)) x = _
  rw [patch_glue, glue, tsum_eq_single 0]
  · simp [patch, series, page]
  intro k hk
  by_cases hn : patch (-k) φ x = 0
  · rw [hn, zero_smul]
  have hj : (k : ZMod per) ≠ 0 := fun he => by
    have hh := h (-k) ⟨x, hx, hn⟩ (by simp [he])
    simp [hk] at hh
  simp [series, page, hj, patch]

section
omit [Run] [FiniteDimensional ℝ E]

lemma glue_summable (hw : Window φ) (f : ℤ → X 4 → E) (x : X 4) :
    Summable (fun k => patch (-k) φ x • patch (-k) (f k) x) :=
  summable_of_hasFiniteSupport (((hw.finite x).preimage neg_injective.injOn).subset
    (fun k hn he => hn (by dsimp only; rw [he, zero_smul])))

lemma to_cover [Trial] (i : ZMod per) {f z : X 4 → E} (hf : Per per f)
    (he : ∀ x, χ x ≠ 0 → z x = patch (page i) f x) (x : X 4) :
    post window_χ i z x = cover i x • f x := by
  change glue χ (series i z) x = glue χ (series i (fun _ => (1:ℝ))) x • _
  rw [glue, glue,
    ← (glue_summable window_χ (series i (fun _ => (1:ℝ))) x).tsum_smul_const (f x)]
  refine tsum_congr fun k => ?_
  by_cases hk : (k : ZMod per) = i
  swap
  · simp [series, hk, patch]
  subst i
  by_cases hn : patch (-k) χ x = 0
  · rw [hn]; simp
  have he : patch (-k) z x = patch (-k) (patch (page k) f) x := he _ hn
  rw [periodic_page hf.patch_periodic, patch_patch] at he
  simp only [series, ↓reduceIte, he]
  simp [patch]

lemma exists_wide : ∃ φ : X 4 → ℝ, Window φ ∧ ∀ x, χBig x ≠ 0 → φ x = 1 := by
  obtain ⟨φ, hφ, _, hs, h⟩ := exists_window_bump (window_χBig (d := 4)).compact
    ((isOpen_lt continuous_norm continuous_const).inter isClosed_singleton.isOpen_compl)
    window_χBig.supp
  exact ⟨φ, ⟨hφ, hs⟩, fun x hx => (h x (subset_tsupport _ hx)).self_of_nhds⟩

/-- A window larger than χBig. -/
def wide := exists_wide.choose

lemma wide_window : Window wide := exists_wide.choose_spec.1

lemma wide_one {x : X 4} (hx : χBig x ≠ 0) : wide x = 1 :=
  exists_wide.choose_spec.2 _ hx

/-- Exact agreement with the torus page on the larger window. -/
def Match [Trial] (i : ZMod per) (f z : X 4 → E) : Prop :=
  ∀ x, χBig x ≠ 0 → z x = patch (page i) f x

lemma match_loc [Trial] (i : ZMod per) (f : X 4 → E) :
    Match i f (loc wide (page i) f) := by
  intro x hx
  rw [wide_window.loc_apply _ _ (window_χBig.in_cube (subset_tsupport _ hx)),
    wide_one hx, one_smul]

end

lemma match_post : Ev (∀ i (z : X 4 → E), Match i (post wide_window i z) z) := by
  evt [read_post (E := E) wide_window window_χBig.compact
    (fun h => (window_χBig.supp h).2 rfl)] with he
  intro i z x hx
  rw [he _ _ _ (subset_tsupport _ hx), wide_one hx, one_smul]

/-! ## The closure criterion -/

open Division

abbrev CM := Key → ℂ
abbrev CField := X 4 → CM
abbrev Family (P A B W : Type) := P → A → B → W

def takeReal : CM →L[ℝ] Mat 4 :=
  .pi fun m => .pi fun n => Complex.reCLM.comp (.proj (m, n))

def embed : Mat 4 →L[ℝ] CM :=
  .pi fun k => Complex.ofRealCLM.comp (pickKey k)

omit [Run] in
@[simp] lemma takeReal_embed (z : Mat 4) : takeReal (embed z) = z := rfl

def takePage [Trial] (ρ : ZMod per) : CField →ₗ[ℝ] Met :=
  post window_χ ρ ∘ₗ
    ⟨⟨fun f x => takeReal (f x), by intros; funext x; simp⟩, by intros; funext x; simp⟩

def trace (o : Mode) := if o = .slab then .slice else o

variable {k : ℋ ℕ} {r : ℝ} {o : Mode}
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- Paying a field means having the desired price after the dyadic part
and the right solution. The map `t` allows treating the torus case in
the same framework, by posting that field. -/
def Bill (c : ℋ Cell) (k : ℋ ℕ) (r : ℝ) (o : Mode) (e : ℝ)
    (t : ℋ (Y →ₗ[ℝ] Met)) (w : ℋ (Family P A B Y)) :=
  Price r r (trace o) (e - r) (fun p i j => raySolve c.g (dyPass k (t (w p i j))))

abbrev Pay (c : ℋ Cell) (k : ℋ ℕ) (r : ℝ) (o : Mode) (e : ℝ)
    (w : ℋ (Family P A B Met)) :=
  Bill c k r o e .id w

abbrev PayT (c : ℋ Cell) (k : ℋ ℕ) (r : ℝ) (o : Mode) (e : ℝ)
    (ρ : ℋ (ZMod per)) (w : ℋ (Family P A B CField)) :=
  Bill c k r o e (takePage ρ) w

namespace Bill

variable {t : ℋ (Y →ₗ[ℝ] Met)} {v w : ℋ (Family P A B Y)}

lemma congr (hv : Bill c k r o e t v) (he : Ev (v = w)) : Bill c k r o e t w :=
  Price.congr hv (he.mono fun h => by simp only [h])

lemma fields (hv : Bill c k r o e t v)
    (he : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Ev (v p i j = w p i j)) :
    Bill c k r o e t w :=
  hv.congr (array_ext he)

lemma zero : Bill (P := P) (A := A) (B := B) c k r o e t 0 := by
  unfold Bill
  simp only [Pi.zero_apply, map_zero]
  exact Price.zero

lemma add (hv : Bill c k r o e t v) (hw : Bill c k r o e t w) :
    Bill c k r o e t (v + w) := by
  unfold Bill; simp only [Pi.add_apply, map_add]
  exact Price.add hv hw

lemma neg (hv : Bill c k r o e t v) : Bill c k r o e t (-v) := by
  unfold Bill; simp only [Pi.neg_apply, map_neg]
  exact Price.neg hv

lemma sum {J : ℋ Type} [∀ [Cur], Nonempty J] {s : ℋ (Finset J)}
    {w : ℋ (J → Family P A B Y)} (hs : N.Bd 0 (Nat.cast (R := ℝ) s.card))
    (h : ∀ j : ℋ J, Ev (j ∈ s) → Bill c k r o e t (w j)) :
    Bill c k r o e t (fun p i j => ∑ l ∈ s, w l p i j) := by
  unfold Bill
  simp only [map_sum]
  exact Price.sum hs h

lemma smul {z : ℋ ℝ} {e' e'' : ℝ} (hv : Bill c k r o e t v)
    (hz : N.Bd e' z) (he : e'+e ≤ e'') : Bill c k r o e'' t (z • v) := by
  unfold Bill; simp only [Pi.smul_apply, map_smul]
  exact (Price.smul hv hz).up (by price)

end Bill

/-- Context at the output (dyadic exponent, desired mode, label sets). -/
structure Target (c : ℋ Cell) (k : ℋ ℕ) (r : ℝ) (o : Mode) (A B : ℋ Type)
    [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] : Prop where
  bg : Roll.Background c
  pos : 0 < r
  le : r ≤ 2
  mag : N.Mag r (level k)
  mode : o ≠ .sup
  few : Few N A
  few' : Few N B

lemma weaken {f : ℋ (Family P A B (X 4 → E))} (hf : Price a b (trace o) e f) :
    Price a b o e f := by
  unfold trace at hf
  split at hf
  · subst o; exact hf.toSlab
  · exact hf

lemma weakenT {f : ℋ (Family P A B (X 4 → E))} (hf : PriceT N a b (trace o) e f) :
    PriceT N a b o e f := by
  unfold trace at hf
  split at hf
  · subst o; exact hf.toSlab
  · exact hf

namespace Target

variable (h : Target c k r o A B)
variable {w : ℋ (Family P A B CField)}
include h

private lemma solve (hu : Price r r o e u) :
    Price r r (trace o) (e-r) (fun p i j => raySolve c.g (u p i j)) := by
  unfold trace
  split
  · subst o; exact hu.raySolve_trace h.bg h.few h.few' h.pos h.le
  · exact hu.raySolve h.bg h.few h.few' h.mode h.pos h.le

private lemma dy (hu : Price a b m e u) :
    Price r r m e (fun p i j => dyPass k (u p i j)) :=
  (hu.dyPass h.few h.few' h.mag).band_mono (le_max_right ..) (min_le_right ..)

lemma pay (hu : Price a b o e u) : Pay c k r o e u :=
  h.solve (h.dy hu)

lemma payT (hw : PriceT N a b o e w) : PayT c k r o e ρ w :=
  h.pay (price_post window_χ (ρ := ρ) (hw.clm takeReal))

lemma pay_L (hu : Price r r (trace o) e u) :
    Pay c k r o (e+r) (fun p i j => Lop c.g c.g (u p i j)) := by
  have hm : trace o ≠ .sup := by unfold trace; split; simp; exact h.mode
  have h₁ := (h.dy hu).raySolve_L h.bg h.few h.few' hm h.pos h.le
  have h₂ := h.solve ((filteredDy k).comm h.bg h.few h.few' (weaken hu))
  apply Price.congr ((h₁.up (by price : e ≤ e+r-r)).sub h₂)
  exact Ev.all (by simp [map_sub])

lemma pay_mask_L (hu : Price r r (trace o) e u)
    {w : ℋ (X 4 → ℝ)} (hw : Cost 0 0 .sup 0 w) :
    Pay c k r o (e+r) (fun p i j => maskOp w (Lop c.g c.g (u p i j))) := by
  have hz : Price r r (trace o) e (fun p i j => maskOp w (u p i j)) :=
    (hu.clmField (hw.clm (ContinuousLinearMap.lsmul ℝ ℝ))).up (by price)
  have h₂ := h.pay ((filteredMask hw).comm h.bg h.few h.few' (weaken hu))
  refine ((h.pay_L hz).add h₂.neg).congr ?_
  exact Ev.all (by intro; funext p i j; simp)

/-- Pay if (the real part agrees modulo affordable with) a `χBig`
localization of a linearization output; saving one derivative. -/
lemma payT_L (hu : Price r r (trace o) e u)
    (hd : PriceT N a b o (e+r) (fun p i j =>
      takeReal ∘ w p i j - loc χBig (page ρ) (Lop c.g c.g (u p i j)))) :
    PayT c k r o (e+r) ρ w := by
  suffices Pay c k r o (e+r) (fun p i j => post window_χ ρ (takeReal ∘ w p i j)) from this
  refine ((h.pay (price_post window_χ (ρ := ρ) hd)).add
    (h.pay_mask_L hu (cover_cost (ρ := ρ)))).fields ?_
  intro p i j
  evt [((hu.packet p i j).Lop h.bg).echo] with he
  simp only [Pi.add_apply, map_sub]
  have ht : post window_χ ρ (loc χBig (page ρ) (Lop c.g c.g (u p i j))) =
      maskOp (cover ρ) (Lop c.g c.g (u p i j)) :=
    funext (to_cover _ he (fun _ hn =>
      Tile.Inner.read (tsupport_χ (subset_tsupport _ hn)) _ _))
  rw [ht, sub_add_cancel]

omit h in
lemma of_pages
    (hu : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Packet a b (u p i j))
    (hp : ∀ ρ : ℋ (ZMod per), PayT c k r o e ρ
      (fun p i j => embed ∘ loc χ (page ρ) (u p i j))) :
    Pay c k r o e u := by
  have hp (ρ : ℋ (ZMod per)) : Pay c k r o e
      (fun p i j => post window_χ ρ (loc χ (page ρ) (u p i j))) := hp ρ
  refine (Bill.sum (w := fun ρ p i j => post window_χ ρ (loc χ (page ρ) (u p i j)))
    residue_small (fun ρ _ => hp ρ)).fields ?_
  intro p i j
  evt [(hu p i j).echo, (hu p i j).zero] with he hz
  exact reconstruct he hz

lemma pay_drop (hu : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Packet a b (u p i j))
    (hn : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B) (x : ℋ (X 4)),
      N.Negl (dyPass k (u p i j) x)) :
    Pay c k r o e u :=
  h.solve (Price.negl h.few h.few' (fun p i j =>
    ((hu p i j).dyPass h.mag).mono (le_max_right ..) (min_le_right ..)) hn)

lemma pay_void (hu : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), Packet a b (u p i j))
    (hm : min b r < max a r) : Pay c k r o e u :=
  h.pay_drop hu (fun p i j => ((hu p i j).dyPass h.mag).negl_of_lt hm)

end Target

/-! ## Saturating shell filters

The filters with soft width are ordinary semiclassical symbols. To see that
we can take these sufficiently broad, we also consider filters of width a
positive power; their tails split into two packets away from the frequency
of interest. Thus singleton-band inputs are reproduced up to negligible,
and we can recover affordability from affordability of the filtered
outputs (the tails are killed after posting to the page).
-/

open Torus hiding Slow
open Semi Gauge
local notation "ν" => N.val

def shell (R : ℝ) (y : X 4) : ℂ :=
  cloth R y - cloth R⁻¹ y

omit [Run] in
lemma shell_neg (R : ℝ) (y : X 4) : shell R (-y) = shell R y := by
  simp [shell, cloth, dome_neg]

variable {ε R : ℋ ℝ}

structure Width (R : ℋ ℝ) : Prop where
  one : Ev (1 ≤ R)
  soft : Soft R

lemma width_choice (p : (ℋ ℝ) → Prop) (hs : Sat p) (hp : ∀ c : ℝ, 0 < c → p (ν ^ c)) :
    ∃ R, Width R ∧ p R :=
  let ⟨R, h, k, hp⟩ := soft_choice p hs hp
  ⟨R, ⟨h, k⟩, hp⟩

section

omit [Run]

variable {R : ℝ}

lemma cloth_one (hr : 0 < R) {y : X 4} (hy : ‖y‖ ≤ R) : cloth R y = 1 := by
  rw [cloth, dome_one, Complex.ofReal_one]
  simpa [norm_smul, abs_of_pos hr, inv_mul_le_iff₀ hr] using hy

lemma shell_one (hr : 0 < R) {y : X 4} (hl : 2 * R⁻¹ ≤ ‖y‖) (hu : ‖y‖ ≤ R) :
    shell R y = 1 := by
  rw [shell, cloth_one hr hu, cloth_zero (by positivity) hl, sub_zero]

lemma shell_zero (h : 1 ≤ R) {y : X 4} (hy : 2 * R ≤ ‖y‖) : shell R y = 0 := by
  have hr : 0 < R := by linarith
  rw [shell, cloth_zero hr hy, cloth_zero (by positivity), sub_self]
  linarith [inv_le_one_of_one_le₀ h]

lemma shell_ring (h : 1 ≤ R) {y : X 4} (hn : shell R y ≠ 0) :
    R⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R := by
  refine ⟨le_of_not_ge (fun hl => hn ?_), le_of_not_ge fun hu => hn (shell_zero h hu)⟩
  have hr : 0 < R := by linarith
  rw [shell, cloth_one hr (hl.trans ((inv_le_one_of_one_le₀ h).trans h)),
    cloth_one (by positivity) hl, sub_self]

lemma shell_open (h : 1 ≤ R) {ε : ℝ} (he : 0 < ε) :
    Open ε (hoop ε R) (fun z => shell R z.2) :=
  open_grid he (fun _ hy _ => shell_zero h hy.le)

end

lemma Width.shell_mag (h : Width R) {y : ℋ (X 4)} (hy : Ev (shell R y ≠ 0)) :
    N.Mag 0 y := by
  have hh : Ev (R⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * R) := by
    evt [h.one, hy] with h hy
    exact shell_ring h hy
  have hr := h.soft
  unfold Soft at hr
  dominance only [hr, h.one, hh.mono And.left, hh.mono And.right]

lemma Width.slow (h : Width R) : Semi.Slow 0 (fun z => shell R z.2) :=
  (cloth_slow h.one).sub (cloth_slow' (by simpa using h.soft))

lemma Width.wrapped (h : Width R) (he : Ev (0 < ε)) :
    Wrapped ε (hoop ε R) (fun z => shell R z.2) := by
  refine wrapped_grid he ?_ (h.one.mono fun hr _ hy _ => shell_zero hr hy.le)
  have hr := h.soft
  unfold Soft at *
  dominance only [hr]

lemma Width.boxed (h : Width R) (he : WaveLen ε p) :
    Boxed ε (hoop ε R) (fun z => shell R z.2) := by
  refine ⟨h.slow, h.wrapped he.pos, ?_, grid_card_modt ?_ ?_⟩
  · intro y hy
    have hz : Ev (shell R y = 0) := by
      by_contra hn
      exact hy (h.shell_mag (Ev.not_iff.mpr hn))
    exact hz.mono fun h _ => h
  · evt [he.pos, h.one] with he h
    positivity
  · have hr := h.soft
    unfold Soft at hr
    dominance only [hr, he.mag]

def clip₁ (ε R : ℝ) : (X 4 → ℂ) →ₗ[ℝ] (X 4 → ℂ) :=
  Semi.op ε (hoop ε R) (fun z => shell R z.2)

lemma clip₁_price {f : ℋ (Family P A B (X 4 → ℂ))}
    (hA : Few N A) (hB : Few N B) (h : Width R) (he : WaveLen ε p)
    (hf : PriceT N a b m e f) :
    PriceT N p p m e (fun p i j => clip₁ ε R (f p i j)) :=
  (op_box (s := {P := P, A := A, B := B, few := hA, few' := hB}) he (h.boxed he) hf).1

def atKey (w : CField) (s : Key) : X 4 → ℂ := fun x => w x s

def clip (ε R : ℝ) : CField →ₗ[ℝ] CField where
  toFun w x s := clip₁ ε R (atKey w s) x
  map_add' w v := by
    funext x s
    exact congrFun (map_add (clip₁ ε R) (atKey w s) (atKey v s)) x
  map_smul' c w := by
    funext x s
    exact congrFun (map_smul (clip₁ ε R) c (atKey w s)) x

lemma static {J : Type} (S : Finset J) {f : ℋ (J → Family P A B (X 4 → E))}
    (hf : ∀ s ∈ S, PriceT N a b m e (f s)) :
    PriceT N a b m e (fun p i j => ∑ s ∈ S, f s p i j) := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction _ _ (fun _ _ => PriceT.add) PriceT.zero hf

variable {z : ℋ (Family P A B CField)}

lemma keys : PriceT N a b m e z ↔
    ∀ s : Key, PriceT N a b m e (fun p i j => atKey (z p i j) s) := by
  refine ⟨fun hz s => hz.clm (.proj s), fun hk => ?_⟩
  refine (static Finset.univ (f := fun s p i j x => (Pi.single s (z p i j x s) : CM))
    (fun s _ => (hk s).clm (.single ℝ (fun _ => ℂ) s))).congr ?_
  exact Ev.all (by intro; funext p i j x s; simp [Pi.single_apply])

lemma clip_price (hA : Few N A) (hB : Few N B)
    (h : Width R) (he : WaveLen ε p) (hz : PriceT N a b m e z) :
    PriceT N p p m e (fun p i j => clip ε R (z p i j)) :=
  keys.mpr fun s => clip₁_price hA hB h he (keys.mp hz s)

section

variable {y : ℋ (X 4 → ℂ)}

private lemma mult (hy : N.BandT a b y) {m : ℋ (Torus.D 4)} {z : ℋ (X 4 → ℂ)}
    (hm : ∀ k : ℋ (Z 4), Soft (m k)) (hz : Ev (z = syn (m * fc y))) :
    N.BandT a b z ∧ Ev (fc z = m * fc y) := by
  have h (k : ℋ (Z 4)) : N.Modt (‖m k‖ / wt k ^ (0 : ℝ)) := by
    simp only [Real.rpow_zero, div_one]
    have hh := hm k
    unfold Soft at hh
    dominance only [hh]
  refine ⟨(hy.multiplier m 0 h).congr (hz.mono Eq.symm), ?_⟩
  evt [(hy.reg.multiplier m 0 h).2, hz] with hm hz
  exact hz ▸ hm.2

lemma clip₁_band (he : Ev (0 < ε)) (h : Ev (1 ≤ R)) (hy : N.BandT a b y) :
    N.BandT a b (clip₁ ε R y) ∧ Ev (fc (clip₁ ε R y) =
      (fun k => shell R (ε • lat k)) * fc y) := by
  refine mult hy (fun k => ?_) ?_
  · unfold shell
    have h₁ := cloth_soft R (ε • lat k)
    have h₂ := cloth_soft R⁻¹ (ε • lat k)
    unfold Soft at *
    dominance only [h₁, h₂]
  · evt [he, h, hy.reg.contDiff 0] with he h hy
    exact op_multiplier (shell_open h he) hy.continuous

def tailLow (ε R : ℝ) (y : X 4 → ℂ) : X 4 → ℂ :=
  syn ((fun k => cloth R⁻¹ (ε • lat k)) * fc y)

private lemma fc_sub_band {z : ℋ (X 4 → ℂ)}
    (hy : N.BandT a b y) (hz : N.BandT a b z) :
    Ev (fc (y - z) = fc y - fc z) := by
  evt [hy.reg.contDiff 0, hz.reg.contDiff 0] with hy hz
  exact fc_sub (integrable_μ hy.continuous) (integrable_μ hz.continuous)

lemma clip_split₁ (he : WaveLen ε p) {t : ℝ} (ht : 0 < t) (hy : N.BandT a b y) :
    N.BandT a (max 0 (p-t)) (tailLow ε (ν ^ t) y) ∧
      N.BandT (p+t) b (y - clip₁ ε (ν ^ t) y - tailLow ε (ν ^ t) y) := by
  let R : ℋ ℝ := ν ^ t
  have hm : N.Mag t R := by unfold R; dominance only
  have hr : Ev (1 ≤ R) := Ev.all (Real.one_le_rpow N.one_lt.le ht.le)
  let yl : ℋ (X 4 → ℂ) := tailLow ε R y
  obtain ⟨hl, hlf⟩ := mult (z := yl) hy
    (m := fun k => cloth R⁻¹ (ε • lat k)) (fun _ => cloth_soft _ _) (Ev.all rfl)
  obtain ⟨hc, hcf⟩ := clip₁_band he.pos hr hy
  let yh : ℋ (X 4 → ℂ) := y - clip₁ ε R y - yl
  have hsub : N.BandT a b (y - clip₁ ε R y) := hy.sub hc
  have hh : N.BandT a b yh := hsub.sub hl
  change N.BandT _ _ yl ∧ N.BandT _ _ yh
  constructor
  · refine .of_freq hl.reg (fun k hn => ⟨(hl.freq hn).1, ?_⟩)
    have h : Ev (‖ε • lat k‖ ≤ 2 * R⁻¹) := by
      have hz : Ev (fc yl k ≠ 0) := by dominance only [hn]
      evt [hz, hr, hlf] with hz hr hf
      refine le_of_not_ge fun h => hz ?_
      rw [hf, Pi.mul_apply, cloth_zero (by positivity) h, zero_mul]
    have hw : Ev (wt k ≤ ((4:ℕ) + 1 : ℝ) * (1 + ‖lat k‖)) := Ev.all (br_le_norm _)
    dominance only [h, hw, he.mag, hm, Ev.all (wt_pos k)]
  · refine .of_freq hh.reg (fun k hn => ⟨?_, (hh.freq hn).2⟩)
    have h : Ev (R ≤ ‖ε • lat k‖) := by
      have hz : Ev (fc yh k ≠ 0) := by dominance only [hn]
      evt [hz, hr, hlf, hcf, fc_sub_band hy hc, fc_sub_band hsub hl]
        with hz hr hlf hcf e₁ e₂
      refine le_of_not_ge fun h => hz ?_
      rw [show fc yh = _ from e₂, e₁, hcf, hlf]
      simp only [Pi.sub_apply, Pi.mul_apply, shell, cloth_one (by positivity) h]
      ring
    have hw : Ev (‖lat k‖ ≤ wt k) := Ev.all (norm_le_br _)
    dominance only [h, hr, hw, he.mag, hm]

end

variable {w : ℋ CField}

lemma clip_band (he : Ev (0 < ε)) (h : Ev (1 ≤ R)) (hw : N.BandT a b w) :
    N.BandT a b (clip ε R w) :=
  Scale.BandT.pi_iff.mpr fun s => (clip₁_band he h (Scale.BandT.pi_iff.mp hw s)).1

lemma clip_split (he : WaveLen ε p) {t : ℝ} (ht : 0 < t) (hw : N.BandT a b w) :
    ∃ wl wh : ℋ CField, N.BandT a (max 0 (p-t)) wl ∧ N.BandT (p+t) b wh ∧
      Ev (w - clip ε (ν ^ t) w = wl + wh) := by
  have hs (s : Key) := clip_split₁ he ht (Scale.BandT.pi_iff.mp hw s)
  let wl : ℋ CField := fun x s => tailLow ε (ν ^ t) (atKey w s) x
  refine ⟨wl, w - clip ε (ν ^ t) w - wl,
    Scale.BandT.pi_iff.mpr (fun s => (hs s).1), Scale.BandT.pi_iff.mpr (fun s => (hs s).2),
    Ev.all (by simp)⟩

lemma clip_rec (he : WaveLen ε p) (hp : 0 < p) {t : ℝ} (ht : 0 < t)
    (hw : N.BandT p p w) (x : ℋ (X 4)) :
    N.Negl ((w - clip ε (ν ^ t) w) x) := by
  obtain ⟨wl, wh, hl, hh, eq⟩ := clip_split he ht hw
  refine ((hl.negl_of_lt (by price) x).add (hh.negl_of_lt (by price) x)).congr
    (eq.mono fun h => by rw [h]; rfl)

lemma clip_inputs (hA : Few N A) (hB : Few N B)
    (he : WaveLen ε p) (hp : 0 < p)
    (hz : PriceT N p p m e z) :
    ∃ R : ℋ ℝ, Width R ∧ ∀ e', PriceT N p p m e'
      (fun p i j => z p i j - clip ε R (z p i j)) := by
  obtain ⟨R, hr, hn⟩ := width_choice
    (fun R => ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B) (x : ℋ (X 4)),
      N.Negl ((z p i j - clip ε R (z p i j)) x))
    (by sati) (fun _ ht p i j x => clip_rec he hp ht (hz.band p i j) x)
  exact ⟨R, hr, fun _ => .negl hA hB (fun p i j =>
    (hz.band p i j).sub (clip_band he.pos hr.one (hz.band p i j))) hn⟩

lemma packet_takePage (hw : N.BandT a b w) : Packet a b (takePage ρ w) :=
  packet_post window_χ (hw.clm takeReal)

lemma clip_drop (he : WaveLen ε r) (hr : 0 < r) (hk : N.Mag r (level k))
    {t : ℝ} (ht : 0 < t) (hw : N.BandT a b w) (x : ℋ (X 4)) :
    N.Negl (dyPass k (takePage ρ (w - clip ε (ν ^ t) w)) x) := by
  obtain ⟨wl, wh, hl, hh, eq⟩ := clip_split he ht hw
  have hl := (packet_takePage (ρ := ρ) hl).dyPass hk
  have hh := (packet_takePage (ρ := ρ) hh).dyPass hk
  exact ((hl.negl_of_lt (by price) x).add (hh.negl_of_lt (by price) x)).congr
    (eq.mono fun h => by simp [h])

lemma Target.via_clip (h : Target c k r o A B) (he : WaveLen ε r)
    (hz : ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B), N.BandT a b (z p i j))
    (hpay : ∀ R : ℋ ℝ, Width R →
      PayT c k r o e ρ (fun p i j => clip ε R (z p i j))) :
    PayT c k r o e ρ z := by
  obtain ⟨R, hr, hn⟩ := width_choice
    (fun R => ∀ (p : ℋ P) (i : ℋ A) (j : ℋ B) (x : ℋ (X 4)),
      N.Negl (dyPass k (takePage ρ (z p i j - clip ε R (z p i j))) x))
    (by sati) (fun _ ht p i j x => clip_drop he h.pos h.mag ht (hz p i j) x)
  let d : ℋ (Family P A B CField) := fun p i j => z p i j - clip ε R (z p i j)
  have hd : PayT c k r o e ρ d :=
    h.pay_drop (u := fun p i j => takePage ρ (d p i j)) (fun p i j =>
      packet_takePage ((hz p i j).sub (clip_band he.pos hr.one (hz p i j)))) hn
  exact (hd.add (hpay R hr)).congr
    (Ev.all (by intro; funext p i j; simp [d]))

/-! ## Trilinear symbol evaluation

Finite sums throughout. `rows` scalar coefficient table applied to fields;
`tensor` symbol applied to fields including keys; `utter` also includes
the vertex contraction. -/

abbrev Lattice := Z 4
abbrev Field := X 4 → ℂ
abbrev Table := Lattice → Lattice → Lattice → ℂ

def rows (W : Finset Lattice) (d : Table) (u v : Field) : Field :=
  fun x => ∑ n ∈ W, ∑ k ∈ W, ∑ l ∈ W, plane (-n) (d k l n * note k u * note l v) x

def ticket (i j s : Key) : Ticket := ![i, j, s]

def coords (t : Port → ℝ) (k l n : Lattice) : Freq :=
  fun w => ((t w.1)⁻¹ • lat (![k, l, n] w.1)) w.2

/-- Base Fourier coefficient at the required frequency. -/
def tab (t : Port → ℝ) (a : Desk → ℂ) : Table :=
  fun k l n => note (-(k+l+n)) (fun x => a (x, coords t k l n))

def kernel (t : Port → ℝ) (a : Tri) (i j s : Key) : Table :=
  tab t (fun z => a z (ticket i j s))

def tensor (W : Finset Lattice) (t : Port → ℝ) (a : Tri) (u v : CField) : CField :=
  fun x s => ∑ i, ∑ j, rows W (kernel t a i j s) (atKey u i) (atKey v j) x

section

variable {P A B I : Type} [Fintype I]

def utter (W : Finset Lattice) (t : Port → ℝ)
    (u : Family P I B CField) (v : Family P A I CField) :
    Tri →ₗ[ℝ] Family P A B CField where
  toFun a p i j := ∑ l, tensor W t a (u p l j) (v p i l)
  map_add' a b := by
    have h (i j s : Key) (k l n : Lattice) : kernel t (a+b) i j s k l n =
        kernel t a i j s k l n + kernel t b i j s k l n :=
      map_add (note _) (fun x => a (x, coords t k l n) (ticket i j s)) _
    funext p i j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => funext fun x => funext fun s => ?_
    simp only [tensor, rows, h, plane, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' z a := by
    have h (i j s : Key) (k l n : Lattice) : kernel t (z • a) i j s k l n =
        z • kernel t a i j s k l n :=
      map_smul (note _) z (fun x => a (x, coords t k l n) (ticket i j s))
    funext p i j
    simp only [Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun _ _ => funext fun x => funext fun s => ?_
    simp only [tensor, rows, h, plane, Pi.smul_apply, smul_mul_assoc, mul_smul_comm,
      ← Finset.smul_sum]

end

section

omit [Run]

-- Pull the last of n nested sums to the front.

variable {G : Type} [AddCommMonoid G]
variable {JI JJ JK JL : Type}
variable {s : Finset JI} {t : Finset JJ} {u : Finset JK} {v : Finset JL}

lemma pull4 {f : JI → JJ → JK → JL → G} :
    ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, ∑ l ∈ v, f i j k l =
    ∑ l ∈ v, ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, f i j k l := by
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle.symm

-- Congruence at the second or third sum.

private lemma secondSum {f g : JI → JJ → G}
    (h : ∀ j ∈ t, ∑ i ∈ s, f i j = ∑ i ∈ s, g i j) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ i ∈ s, ∑ j ∈ t, g i j :=
  Finset.sum_comm.trans ((Finset.sum_congr rfl h).trans Finset.sum_comm)

private lemma thirdSum {f g : JI → JJ → JK → G}
    (h : ∀ k ∈ u, ∑ i ∈ s, ∑ j ∈ t, f i j k = ∑ i ∈ s, ∑ j ∈ t, g i j k) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, f i j k = ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, g i j k :=
  Finset.sum_comm_cycle.trans ((Finset.sum_congr rfl h).trans Finset.sum_comm_cycle.symm)

end

/-! ## Exact slot moves

A hypothesis on the two fields (`Feed`) or on an operator on
the output field (`Return`) is expressed by Fourier shift formulas.
These will be verified later for the differential symbol. -/

section

omit [Run]

variable {W S : Finset Lattice} {t : Port → ℝ} {a : Tri}
variable {M : Lattice → X 4 → Op}

def factor (M : Lattice → X 4 → Op) (τ : ℝ) (d k : Lattice) : Op :=
  τ • M d (τ⁻¹ • lat k)

/-- Relation when feeding a shifted symbol in the input slot. -/
def Feed (S : Finset Lattice) (M : Lattice → X 4 → Op) (τ : ℝ) (u u' : CField) :=
  ∀ k i, note k (atKey u' i) =
    ∑ d ∈ S, ∑ r, factor M τ d (k-d) i r * note (k-d) (atKey u r)

/-- Relation in the output slot; the symbol transposed. -/
def Return (S : Finset Lattice) (M : Lattice → X 4 → Op) (τ : ℝ)
    (D : CField →ₗ[ℝ] CField) :=
  ∀ n (c : CM) x s, D (fun x r => plane (-n) (c r) x) x s =
    ∑ d ∈ S, ∑ r, plane (-(n-d)) (factor M τ d (n-d) r s * c r) x

/-- Space for shifts (and continuity in base for Fourier identities). -/
structure Margin (W S : Finset Lattice) (t : Port → ℝ) (a : Tri) : Prop where
  cts (ξ : Freq) (r : Ticket) : Continuous (fun x => a (x, ξ) r)
  inside {i j s k l n} (hn : kernel t a i j s k l n ≠ 0)
    (d : Lattice) (hd : d ∈ S) :
    (k ∈ W ∧ k-d ∈ W) ∧ (l ∈ W ∧ l-d ∈ W) ∧ (n ∈ W ∧ n-d ∈ W)

private lemma margin_change (d : Lattice) {f g : Lattice → ℂ}
    (hs : ∀ k, g k ≠ 0 → k ∈ W ∧ k-d ∈ W) (he : ∀ k, f k = g (k+d)) :
    ∑ k ∈ W, f k = ∑ k ∈ W, g k := by
  refine Finset.sum_bij_ne_zero (fun k _ _ => k+d) (fun k _ hn => (hs _ (he k ▸ hn)).1)
    (fun _ _ _ _ _ _ => add_right_cancel) ?_ (fun k _ _ => he k)
  intro k _ hn
  exact ⟨k-d, (hs k hn).2, by simpa [he], sub_add_cancel k d⟩

lemma note_sum {J : Type} (s : Finset J) (k : Lattice) (f : J → Field) :
    note k (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, note k (f j) := by
  simp only [← map_sum]
  congr; funext; rw [Finset.sum_apply]

lemma note_const_mul (k : Lattice) {f : Field} (hf : Continuous f) (z : ℂ) :
    note k (fun x => z * f x) = z * note k f := by
  rw [note_eq k, note_eq k hf, fc_const_mul]
  swap; exact continuous_const.mul hf
  rfl

lemma note_wave_mul (k d : Lattice) {f : Field} (hf : Continuous f) :
    note k (fun x => wave (lat d) x * f x) = note (k-d) f := by
  rw [note_eq k, note_eq _ hf, fc_wave_mul]
  exact (continuous_wave_right _).mul hf

lemma coord_at (t : Port → ℝ) (k l n : Lattice) (b : Port) :
    freqAt b (coords t k l n) = (t b)⁻¹ • lat (![k, l, n] b) := rfl

private lemma kernel_move (h : Margin W S t a) (M : Lattice → X 4 → Op) (b : Port)
    (i j s : Key) (k l n : Lattice) :
    kernel t (shift S M b (t b) a) i j s k l n =
      ∑ d ∈ S, ∑ r,
        let J := Function.update (ticket i j s) b r
        let K := Function.update ![k, l, n] b (![k, l, n] b + d)
        factor M (t b) d (![k, l, n] b) r (ticket i j s b) *
          kernel t a (J 0) (J 1) (J 2) (K 0) (K 1) (K 2) := by
  simp only [kernel, tab, shift, Division.put, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Finset.smul_sum, Finset.mul_sum, coord_at, note_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ => ?_
  let K := Function.update ![k, l, n] b (![k, l, n] b + d)
  have eta {α : Type} (f : Port → α) : ![f 0, f 1, f 2] = f := by
    funext i; fin_cases i <;> rfl
  have he : coords t k l n + move b ((t b)⁻¹ • lat d) = coords t (K 0) (K 1) (K 2) := by
    ext ⟨c, p⟩
    simp only [coords, eta, Pi.add_apply]
    by_cases hc : c = b
    · subst c; simp [K, move, lat_add, mul_add]
    · simp [K, hc, move]
  have hk : -(K 0 + K 1 + K 2) = -(k+l+n)-d := by
    unfold K
    fin_cases b
    · change -(k+d+l+n) = _; abel
    · change -(k+(l+d)+n) = _; abel
    · change -(k+l+(n+d)) = _; abel
  rw [hk, he, ← note_wave_mul _ _ (h.cts _ _), ← note_const_mul]
  · congr 1
    funext x
    simp only [factor, ticket, eta, Pi.smul_apply, Complex.real_smul]
    ring
  · exact (continuous_wave_right _).mul (h.cts _ _)

-- Reorder the input move sums to leave just the shifted lattice variable.

private lemma feed_swap {f g : Key → Lattice → Lattice → Key → ℂ}
    (h : ∀ d ∈ S, ∀ r i, ∑ k ∈ W, f i k d r = ∑ k ∈ W, g r k d i) :
    ∑ i, ∑ k ∈ W, ∑ d ∈ S, ∑ r, f i k d r = ∑ r, ∑ k ∈ W, ∑ d ∈ S, ∑ i, g r k d i := by
  refine thirdSum fun d hd => Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun r _ => ?_)
  exact (Finset.sum_congr rfl fun i _ => h d hd r i).trans Finset.sum_comm

variable {u u' v v' : CField}

lemma Margin.left (h : Margin W S t a)
    (hu : Feed S M (t 0) u u') :
    tensor W t (shift S M 0 (t 0) a) u v = tensor W t a u' v := by
  funext x s
  unfold tensor rows
  refine secondSum fun j _ => secondSum fun n _ => thirdSum fun l _ => ?_
  have hK (i k) : kernel t (shift S M 0 (t 0) a) i j s k l n =
      ∑ d ∈ S, ∑ r, factor M (t 0) d k r i * kernel t a r j s (k+d) l n :=
    kernel_move h M 0 ..
  simp only [plane, hK, hu _ _, Finset.mul_sum, Finset.sum_mul]
  refine feed_swap fun d hd r i => margin_change d ?_ ?_
  · intro k hn
    exact (h.inside (show kernel t a r j s k l n ≠ 0 from fun he => hn (by simp [he])) d hd).1
  · intro k; rw [add_sub_cancel_right]; ring

lemma Margin.right (h : Margin W S t a)
    (hv : Feed S M (t 1) v v') :
    tensor W t (shift S M 1 (t 1) a) u v = tensor W t a u v' := by
  funext x s
  unfold tensor rows
  refine Finset.sum_congr rfl fun i _ => secondSum fun n _ => secondSum fun k _ => ?_
  have hK (j l) : kernel t (shift S M 1 (t 1) a) i j s k l n =
      ∑ d ∈ S, ∑ r, factor M (t 1) d l r j * kernel t a i r s k (l+d) n :=
    kernel_move h M 1 ..
  simp only [plane, hK, hv _ _, Finset.mul_sum, Finset.sum_mul]
  refine feed_swap fun d hd r j => margin_change d ?_ ?_
  · intro l hn
    exact (h.inside (show kernel t a i r s k l n ≠ 0 from fun he => hn (by simp [he])) d hd).2.1
  · intro l; rw [add_sub_cancel_right]; ring

private lemma through_sum (D : CField →ₗ[ℝ] CField) {J : Type} (S : Finset J) (f : J → CField)
    (x : X 4) (s : Key) :
    D (fun x s => ∑ j ∈ S, f j x s) x s = ∑ j ∈ S, D (f j) x s := by
  have : (fun x s => ∑ j ∈ S, f j x s) = ∑ j ∈ S, f j := by
    simp [← Finset.sum_apply]
  rw [this, map_sum, Finset.sum_apply, Finset.sum_apply]

lemma Margin.out (h : Margin W S t a) {D : CField →ₗ[ℝ] CField}
    (hd : Return S M (t 2) D) :
    tensor W t (shift S M 2 (t 2) a) u v = D (tensor W t a u v) := by
  funext x s
  unfold tensor rows
  simp only [through_sum D]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    secondSum fun k _ => secondSum fun l _ => ?_
  have hK (n) : kernel t (shift S M 2 (t 2) a) i j s k l n =
      ∑ d ∈ S, ∑ r, factor M (t 2) d n r s * kernel t a i j r k l (n+d) :=
    kernel_move h M 2 ..
  simp only [hd _ _ _ _, hK]
  simp only [plane, Finset.mul_sum, Finset.sum_mul]
  refine secondSum fun d hd => secondSum fun r _ => margin_change d ?_ ?_
  · intro n hn
    exact (h.inside (show kernel t a i j r k l n ≠ 0 from fun he => hn (by simp [he])) d hd).2.2
  · intro n; rw [add_sub_cancel_right]; ring

end

/-- Setting the box for the sums. -/
structure Horizon (p q r : ℝ) (t : ℋ (Port → ℝ)) (W : ℋ (Finset Lattice)) : Prop where
  left : WaveLen (t 0)⁻¹ p
  right : WaveLen (t 1)⁻¹ q
  out : WaveLen (t 2)⁻¹ r
  card : N.Modt (Nat.cast (R := ℝ) W.card)
  symmetry : Ev (∀ k ∈ W, -k ∈ W)
  covers (b : Port) {k : ℋ Lattice} : Soft ((t b)⁻¹ • lat k) → Ev (k ∈ W)

variable {q : ℝ} {t : ℋ (Port → ℝ)} {W S : ℋ (Finset Lattice)}

namespace Horizon

variable (h : Horizon p q r t W)
include h

lemma length (b : Port) : WaveLen (t b)⁻¹ (![p, q, r] b) := by
  fin_cases b
  · exact h.left
  · exact h.right
  · exact h.out

lemma pos : Ev (∀ b, 0 < t b) :=
  Ev.forall_finite.mpr fun b => (h.length b).pos.mono fun hb => inv_pos.mp hb

lemma mag (b : Port) : N.Mag (![p, q, r] b) (t b) := by
  dominance only [(h.length b).mag]

lemma inside (b : Port) {k d : ℋ Lattice}
    (hk : N.Mag 0 ((t b)⁻¹ • lat k)) (hd : Soft (lat d)) :
    Ev (k ∈ W ∧ k-d ∈ W) := by
  refine Ev.and (h.covers b ?_) (h.covers b ?_)
  · unfold Soft
    dominance only [hk]
  · have he := (h.length b).soft
    simp only [lat_sub, smul_sub]
    unfold Soft at *
    dominance only [hk, hd, he]

lemma open_shell (b : Port) (hr : Width R) :
    Ev (Open (t b)⁻¹ W (fun z => shell R z.2)) := by
  apply Ev.forall_dep.mpr
  intro k
  by_cases hn : Ev (shell R ((t b)⁻¹ • lat k) = 0)
  · exact hn.mono fun hn _ _ => hn
  have hm := hr.shell_mag (Ev.not_iff.mpr hn)
  have hs : Soft ((t b)⁻¹ • lat k) := by unfold Soft; dominance only [hm]
  exact (h.covers b hs).mono fun hk hn => (hn hk).elim

omit h in
lemma exists_setup (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    ∃ t : ℋ (Port → ℝ), ∃ W : ℋ (Finset Lattice), Horizon p q r t W := by
  let t : ℋ (Port → ℝ) := fun b => ν ^ (![p, q, r] b)
  let R : ℋ ℝ := ν ^ (p+q+r)
  have ht (b : Port) : WaveLen (t b)⁻¹ (![p, q, r] b) :=
    ⟨Ev.all (inv_pos.mpr (Real.rpow_pos_of_pos N.pos _)),
      by unfold t; dominance only, by fin_cases b <;> simp [hp.le, hq.le, hr.le]⟩
  have hm : N.Mag (p+q+r) R := by unfold R; dominance only
  have hp' : Ev (0 ≤ R) := Ev.all (Real.rpow_nonneg N.pos.le _)
  refine ⟨t, grid R, ht 0, ht 1, ht 2, grid_card_modt hp' (by dominance only [hm]),
    Ev.all (fun k hk => ?_), ?_⟩
  · simpa [grid_mem, lat_neg] using hk
  · intro b k hs
    have hh : ![p, q, r] b < p+q+r := by
      fin_cases b
      · change p < _; price
      · change q < _; price
      · change r < _; price
    simp only [grid_mem]
    unfold Soft at hs
    dominance only [hs, (ht b).mag, hh, hm, hp']

end Horizon

lemma smooth {F J : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F J]
    {f : ℋ (F → E)} (hf : Calm e f) (n : ℕ) : Ev (ContDiff ℝ n f) := by
  have h : Ev (∀ x, ContDiffAt ℝ n f x) :=
    Ev.forall_dep.mpr fun x => (hf x).uc n le_top
  exact h.mono fun h => contDiff_iff_contDiffAt.mpr h

/-! ## Separated rows

Multiplier expressions with arbitrary mode weights. The identity for a
product-form table is used both to price rows and to identify the
differential rows. -/

section

omit [Run]

def bank (W : Finset Lattice) (α : Lattice → ℂ) : Field →ₗ[ℝ] Field where
  toFun u x := ∑ k ∈ W, plane k (α k * note k u) x
  map_add' := by
    intros; funext x; simp [plane, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intros; funext x
    simp only [map_smul, plane, mul_smul_comm, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

variable {W : Finset Lattice} {α β γ : Lattice → ℂ}

lemma bank_apply (u : Field) (x : X 4) :
    bank W α u x = ∑ k ∈ W, plane k (α k * note k u) x := rfl

lemma clip₁_bank {ε R : ℝ} (he : 0 < ε) (hr : 1 ≤ R)
    (hw : Open ε W (fun z => shell R z.2)) :
    clip₁ ε R = bank W (fun k => shell R (ε • lat k)) := by
  refine LinearMap.ext fun u => funext fun x => ?_
  rw [clip₁, Semi.op_apply, bank_apply]
  apply Finset.sum_congr_of_eq_on_inter
  · intro k _ hk; simp [hw k hk 0]
  · intro k _ hk; simp [shell_open hr he k hk 0, plane]
  · intro k _ _
    simp only [plane, smul_eq_mul]
    ring

lemma note_planes {f : Field} (hf : Continuous f) (k l n : Lattice) (z w : ℂ) :
    note (-n) (fun x => f x * plane k z x * plane l w x) =
      note (-(k+l+n)) f * z * w := by
  have he : (fun x => f x * plane k z x * plane l w x) =
      fun x => (z*w) * (wave (lat (k+l)) x * f x) := by
    funext x; rw [plane, plane, lat_add, wave_add_left]; ring
  rw [he, note_const_mul, note_wave_mul _ _ hf, show -n - (k+l) = -(k+l+n) by abel]
  · ring
  · exact (continuous_wave_right _).mul hf

lemma rows_separated (hw : ∀ k ∈ W, -k ∈ W)
    {f : Field} (hf : Continuous f) {d : Table}
    (hd : ∀ k l n, d k l n = note (-(k+l+n)) f * α k * β l * γ (-n))
    (u v : Field) :
    rows W d u v =
      bank W γ (fun x => f x * bank W α u x * bank W β v x) := by
  funext x
  rw [rows, bank_apply]
  refine Finset.sum_bij' (fun n _ => -n) (fun n _ => -n) hw hw
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun n _ => ?_)
  simp only [bank_apply, Finset.mul_sum]
  -- reorder the expansion
  simp only [Finset.sum_mul, note_sum, note_planes hf]
  simp only [plane, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hd]
  ring

lemma rows_sum {J : Type} {s : Finset J} {d : Table} {e : J → Table}
    (hd : ∀ k l n, d k l n = ∑ i ∈ s, e i k l n)
    (u v : Field) :
    rows W d u v = ∑ i ∈ s, rows W (e i) u v := by
  funext
  simp only [rows, hd, Finset.sum_apply, Finset.sum_mul, plane, Finset.mul_sum]
  exact pull4

end

end

/-!
# Pricing mixed symbols

The lifted amplitude is smooth jointly. Fourier inversion in all variables
except the base expresses it via separated factors. Besides smooth shell
filters and a soft base amplitude, these factors amount to translations
and angular Fourier multipliers in the spatial variables.
-/

open Torus hiding Slow
open Stat Division Semi Gauge
open Filter Topology MeasureTheory
local notation "ν" => N.val

/-! ## Separated factors -/

open PriceT (spanF)

def tonePhase (ε R : ℝ) (y : X 4) (k : Lattice) :=
  shell R (ε • lat k) * wave (lat k) y

def colorPhase (ε R : ℝ) (y : X 4) (b : Z 3 → ℂ) (k : Lattice) :=
  tonePhase ε R y k * b (Fin.tail k)

/-- Spatial lattice needed to see the shell. -/
def palette (ε R : ℝ) : Finset (Z 3) := grid (2*R / ε)

lemma mem_palette {ε R : ℝ} (he : 0 < ε) (hr : 1 ≤ R) {k : Lattice}
    (hk : shell R (ε • lat k) ≠ 0) : Fin.tail k ∈ palette ε R := by
  have hh := (shell_ring hr hk).2
  rw [norm_smul, Real.norm_of_nonneg he.le] at hh
  rw [palette, grid_mem]
  exact (X.norm_tail_le (lat k)).trans ((le_div_iff₀' he).mpr hh)

variable [Run]
attribute [local instance] Run.curr
variable {P A B I : ℋ Type} [∀ [Cur], Nonempty P]
variable [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B] [∀ [Cur], Nonempty I]
variable [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] [∀ [Cur], Fintype I]
variable {p q r e : ℝ} {m n o : Mode} {ε R : ℋ ℝ} {W : ℋ (Finset Lattice)}

lemma palette_card (he : WaveLen ε p) (hr : Width R) :
    N.Bd (3*p) (Nat.cast (R := ℝ) (palette ε R).card) := by
  have hs : Ev (0 ≤ 2*R / ε) := by evt [hr.one, he.pos] with h k; positivity
  have h := hr.soft
  unfold Soft at h
  have hb : N.Bd (3*p) ((2*(2*R/ε)+1)^3) := by dominance only [he.mag, he.exponent, h]
  exact .of_dom ((grid_card_dom hs).trans hb.dom)

/-- Insert a spatial multiplier before a bank evaluation
(if the palette sees the shell). -/
lemma bank_spanF {b c : ℋ (Z 3 → ℂ)} {f : ℋ Field} {y : ℋ (X 4)}
    (he : WaveLen ε p) (hr : Width R)
    (hf : N.RegT f) (hg : N.RegT (spanF (palette ε R) b f)) :
    Ev (bank W (colorPhase ε R y c) (spanF (palette ε R) b f) =
      bank W (colorPhase ε R y (c * b)) f) := by
  evt [he.pos, hr.one, hf.syn_fc, hf.contDiff 0, hg.contDiff 0] with he hr hs hf hg
  funext x
  rw [bank_apply, bank_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hn : shell R (ε • lat k) = 0
  · simp [colorPhase, tonePhase, hn]
  rw [note_eq _ hg.continuous, note_eq _ hf.continuous]
  unfold spanF
  rw [(fc_spatial hs _ _).2, Pi.mul_apply, ite_eq_left (mem_palette he hr hn)]
  simp only [colorPhase, Pi.mul_apply, mul_assoc]

section

variable {a b : ℝ} {f : ℋ (Family P A B Field)}

lemma tonePhase_price (hA : Few N A) (hB : Few N B)
    (he : WaveLen ε p) (hr : Width R)
    (hw : Ev (Open ε W (fun z => shell R z.2))) (y : ℋ (X 4))
    (hf : PriceT N a b m e f) :
    PriceT N p p m e (fun z i j => bank W (tonePhase ε R y) (f z i j)) := by
  refine ((clip₁_price hA hB hr he hf).translate y).congr ?_
  evt [he.pos, hr.one, hw] with he hr hw
  funext z i j x
  rw [clip₁_bank he hr hw, bank_apply, bank_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tonePhase, plane, plane, wave_add]
  ring

lemma colorPhase_price (hA : Few N A) (hB : Few N B)
    (he : WaveLen ε p) (hr : Width R)
    (hw : Ev (Open ε W (fun z => shell R z.2))) (y : ℋ (X 4))
    {g : ℋ (Z 3 → ℂ)} (hg : ∀ k : ℋ (Z 3), N.Bd 0 (g k))
    (hm : m ≠ .sup) (hf : PriceT N a b m e f) :
    PriceT N p p m e (fun z i j => bank W (colorPhase ε R y g) (f z i j)) := by
  have hx : PriceT N a b m e (fun z i j => spanF (palette ε R) g (f z i j)) :=
    (hf.spatial_mul hm _ (fun k _ => hg k)).up (by price)
  refine (tonePhase_price hA hB he hr hw y hx).congr ?_
  have heq [Cur] : colorPhase ε R y 1 = tonePhase ε R y := by funext; simp [colorPhase]
  refine array_ext fun z i j => ?_
  simpa only [heq, one_mul] using bank_spanF (y := y) (c := 1) (W := W) he hr
    (hf.band z i j).reg (hx.band z i j).reg

end

variable {a b fee : ℝ} {t : ℋ (Port → ℝ)}
variable {u : ℋ (Family P I B Field)} {v : ℋ (Family P A I Field)}

/-- Context of a vertex in a given frequency box. -/
structure Frame (p q r : ℝ) (t : ℋ (Port → ℝ)) (W : ℋ (Finset Lattice))
    (m n o : Mode) (fee : ℝ) (A B I : ℋ Type)
    [∀ [Cur], Fintype A] [∀ [Cur], Fintype B] [∀ [Cur], Fintype I] : Prop where
  hz : Horizon p q r t W
  vx : Vertex p q r m n o fee
  fewA : Few N A
  fewB : Few N B
  fewI : Few N I

namespace Frame

variable (h : Frame p q r t W m n o fee A B I)
include h

lemma second : n ≠ .sup := by cases h.vx <;> simp

lemma out : o ≠ .sup := by cases h.vx <;> simp

lemma bank_vertex (hr : Width R) (y : ℋ (X 4))
    {g : ℋ (Z 3 → ℂ)} (hg : ∀ k : ℋ (Z 3), N.Bd 0 (g k))
    (hu : PriceT N p p m a u) (hv : PriceT N q q n b v) :
    PriceT N r r o (a+b+fee) (fun z i j =>
      bank W (colorPhase (t 2)⁻¹ R y g) (∑ l, u z l j * v z i l)) := by
  have he := h.hz.out
  obtain ⟨hf, hx⟩ := PriceT.vertex_proj h.vx (.inl le_rfl)
    h.fewA h.fewB h.fewI hu hv (palette_card he hr)
  refine (colorPhase_price h.fewA h.fewB he hr
    (h.hz.open_shell 2 hr) y hg h.out hx).congr (array_ext fun z i j => ?_)
  simpa only [mul_one] using
    bank_spanF (y := y) (c := g) (W := W) he hr (hf z i j).reg (hx.band z i j).reg

lemma clip_vertex (hr : Width R) (hu : PriceT N p p m a u) (hv : PriceT N q q n b v) :
    PriceT N r r o (a+b+fee) (fun z i j =>
      clip₁ (t 2)⁻¹ R (∑ l, u z l j * v z i l)) := by
  refine (h.bank_vertex hr 0 (g := fun _ => 1) (fun _ => by dominance only) hu hv).congr ?_
  evt [h.hz.out.pos, hr.one, h.hz.open_shell 2 hr] with he hr hw
  rw [clip₁_bank he hr hw]
  unfold colorPhase tonePhase
  simp [wave_zero]

lemma separated (hu : PriceT N p p m a u) (hv : PriceT N q q n b v)
    (hr : Width R) {d : ℋ Table} {f : ℋ Field} (hf : Ribbon e f)
    (y₁ y₂ y₃ : ℋ (X 4)) (g₂ g₃ : ℋ (Z 3 → ℂ))
    (h₂ : ∀ k : ℋ (Z 3), N.Bd 0 (g₂ k)) (h₃ : ∀ k : ℋ (Z 3), N.Bd 0 (g₃ k))
    (hd : Ev (∀ k l n, d k l n = note (-(k+l+n)) f *
      tonePhase (t 0)⁻¹ R y₁ k * colorPhase (t 1)⁻¹ R y₂ g₂ l *
      colorPhase (t 2)⁻¹ R y₃ g₃ (-n))) :
    PriceT N r r o (a+b+fee+e) (fun z i j =>
      ∑ l, rows W d (u z l j) (v z i l)) := by
  have h₁ := tonePhase_price h.fewI h.fewB h.hz.left hr (h.hz.open_shell 0 hr) y₁ hu
  have h₂' := colorPhase_price h.fewA h.fewI h.hz.right hr (h.hz.open_shell 1 hr)
    y₂ h₂ h.second hv
  have h₁' := hf.tap (s := { P := P, A := I, B := B, few := h.fewI, few' := h.fewB }) h₁
  refine ((h.bank_vertex hr y₃ h₃ h₁' h₂').up (by price)).congr ?_
  evt [h.hz.symmetry, hd, smooth hf.calm 0] with hw hd hf
  funext z i j
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (rows_separated hw hf.continuous hd _ _).symm

end Frame

/-! ## Integrating coefficient tables -/

section
variable {Y : Type} [MeasureSpace Y]

structure Blend (w : Y → ℝ) (f : Y → ℂ) (z : ℂ) : Prop where
  integrable : Integrable (fun y => w y • f y)
  value : (∫ y, w y • f y) = z

namespace Blend

omit [Run]

variable {w : Y → ℝ} {f : Y → ℂ} {z : ℂ}

lemma mul (h : Blend w f z) (c : ℂ) :
    Blend w (fun y => f y * c) (z * c) := by
  constructor
  · simp only [← smul_mul_assoc]; exact h.integrable.mul_const _
  · simp only [← smul_mul_assoc, integral_mul_const, h.value]

lemma left (h : Blend w f z) (c : ℂ) :
    Blend w (fun y => c * f y) (c * z) := by simpa only [mul_comm c] using h.mul c

lemma sum {J : Type} {s : Finset J} {f : J → Y → ℂ} {z : J → ℂ}
    (h : ∀ i, Blend w (f i) (z i)) :
    Blend w (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, z i) := by
  constructor
  · simp only [Finset.smul_sum]
    exact integrable_finsetSum _ fun i _ => (h i).integrable
  · simp only [Finset.smul_sum]
    rw [integral_finsetSum _ (fun i _ => (h i).integrable)]
    exact Finset.sum_congr rfl fun i _ => (h i).value

end Blend

lemma bounded {J : Type} {f : ℋ (J → ℂ)}
    (hf : ∀ i : ℋ J, N.Modt (f i)) :
    Ev (∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) := by
  obtain ⟨b, hb⟩ := Tile.uniform hf
  have h : Ev (∀ i, ‖f i‖ ≤ ν ^ (b+1)) :=
    Ev.forall_iff.mpr fun i => by dominance only [hb i]
  exact h.mono fun h => ⟨_, h⟩

/-- Integrating rows (via entrywise identities on the scalar kernel
table). Packet estimates on integrands give the technical domination
hypothesis of `ToneT.integral`. -/
lemma tone_blend [Nonempty Y] {w : Y → ℝ} (hw : Integrable w)
    {d : ℋ Table} {g : ℋ (Y → Table)}
    (hp : ∀ y : ℋ Y, PriceT N r r o e
      (fun z i j => ∑ l, rows W (g y) (u z l j) (v z i l)))
    (hd : Ev (∀ k l n, Blend w (fun y => g y k l n) (d k l n))) :
    ToneT N o e (fun z i j => ∑ l, rows W d (u z l j) (v z i l)) := by
  let f : ℋ (Y → Family P A B Field) :=
    fun y z i j => ∑ l, rows W (g y) (u z l j) (v z i l)
  have hb : Ev (∀ z i j x, Blend w (fun y => f y z i j x)
      ((∑ l, rows W d (u z l j) (v z i l)) x)) := by
    evt [hd] with hd
    intro z i j x
    simp only [f, Finset.sum_apply, rows]
    exact .sum fun _ => .sum fun n => .sum fun k => .sum fun l =>
      (((hd k l n).mul _).mul _).left _
  rw [← zero_add e]
  refine (ToneT.integral (s := Set.univ) (u := f)
    (Ev.all (.of_forall fun _ => trivial)) (Ev.all hw) (by dominance only)
    (hb.mono fun h z i j x => (h z i j x).integrable.aestronglyMeasurable) ?_
    (fun y _ => (hp y).tone)).congr ?_
  swap
  · exact hb.mono fun h => by funext z i j x; exact (h z i j x).value
  · refine array_all fun z i j => ?_
    have h := bounded (f := fun k : Y × X 4 => f k.1 z i j k.2)
      (fun k => ((hp k.1).band z i j).reg.val k.2)
    evt [h] with h
    obtain ⟨C, hC⟩ := h
    refine ⟨fun y => ‖w y‖ * C, hw.norm.mul_const C, .of_forall fun y x => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (y, x)) (norm_nonneg _)

end

lemma note_modt {f : ℋ Field} (hf : N.RegT f) (k : ℋ Lattice) : N.Modt (note k f) :=
  (hf.modt_fc k).congr ((hf.contDiff 0).mono fun h => (note_eq k h.continuous).symm)

lemma rows_band (hw : N.Modt (Nat.cast (R := ℝ) W.card))
    {d : ℋ Table} (hd : ∀ k l n : ℋ Lattice, Ev (d k l n ≠ 0) →
      N.Modt (d k l n) ∧ N.Mag r (wt n))
    {f g : ℋ Field} (hf : N.RegT f) (hg : N.RegT g) :
    N.BandT r r (rows W d f g) := by
  refine .finsetSum hw (fun n _ => .finsetSum hw (fun k _ => .finsetSum hw (fun l _ => ?_)))
  by_cases hz : Ev (d k l n = 0)
  · exact Scale.BandT.zero.congr (hz.mono fun h => by ext; simp [h, plane])
  obtain ⟨hb, hm⟩ := hd k l n (Ev.not_iff.mpr hz)
  exact plane_band (by simpa only [wt_neg]) (by dominance only [hb, note_modt hf k, note_modt hg l])

/-! ## Fourier separation with the base as parameter -/

namespace Transform

variable {d : ℕ}

def weight (y : X d) := (br y ^ (d+1))⁻¹

omit [Run] in
lemma weight_int : Integrable (weight (d := d)) := by
  have h := integrable_br (d := d) (s := -↑(d+1 : ℕ)) (by push_cast; linarith)
  simpa only [Real.rpow_neg (br_nonneg _), Real.rpow_natCast] using! h

def baseFT (F : X 4 × X d → ℂ) (z : X 4 × X d) :=
  ft (fun v => F (z.1, v)) z.2

def amp (F : X 4 × X d → ℂ) (z : X 4 × X d) :=
  (cvol d * br z.2 ^ (d+1)) • baseFT F z

/-- Hypotheses for Fourier inversion: base-periodic, jointly smooth,
compact support in non-base variables; with estimates at scale. -/
structure Room (e : ℝ) (F : ℋ (X 4 × X d → ℂ)) : Prop where
  calm : Calm e F
  per : Ev (Repeats F)
  box : ∃ R : ℋ ℝ, Width R ∧ Ev (∀ x v, F (x, v) ≠ 0 → ‖v‖ ≤ R)

variable {F : ℋ (X 4 × X d → ℂ)}

private lemma estimate (h : Room e F) (x : ℋ (X 4)) (y : ℋ (X d)) :
    N.g.Sym ⊤ (fun x => amp F (x, y)) x 1 (ν^e) ∧
    Ev (ContinuousAt (amp F) (x, y)) := by
  obtain ⟨R, hr, hb⟩ := h.box
  let w : ℋ (X d) := fun _ => R
  have hs := sym_param_ft (f := F) (p := x) (G := N.g) (a := ν^e)
    (m := ⊤) (cap := 1) w 1
    (hr.one.mono fun h _ => zero_lt_one.trans_le h)
    (Ev.all (fun _ => one_pos))
    (fun _ => by simp only [w, Pi.one_apply, mul_one]; dominance only [hr.one])
    (hb.mono fun hb => .of_forall fun x v hn i =>
      (show |v i| ≤ ‖v‖ by simpa using norm_le_pi_norm v i).trans (hb x v hn))
    (fun _ => by
      have he : Sum.elim (1 : Fin 4 → ℝ) (1 : Fin d → ℝ) = 1 := by funext j; cases j <;> rfl
      rw [he]
      exact h.calm _) y (d+1)
  simp only [div_one, Mask.top_via] at hs
  constructor
  · have hslice := hs.comp (f := fun x => (x, y)) (x := x) (m := ⊤)
      (Fits.id.prodMk (Fits.const y))
    have hm : N.g.Dom (cvol d * br y ^ (d+1)) (br y ^ (d+1)) := by dominance only
    refine ((Sym.const hm).smul hslice).mono ?_
    simp only [w, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hr := hr.soft
    unfold Soft at hr
    dominance only [hr]
  · evt [hs.uc 0 le_top] with hs
    exact (continuousAt_const.mul ((continuous_br.comp continuous_snd).continuousAt.pow _)).smul
      hs.continuousAt

lemma ribbon (h : Room e F) (y : ℋ (X d)) :
    Ribbon e (fun x => amp F (x, y)) := by
  refine ⟨?_, fun x => (estimate h x y).1⟩
  evt [h.per] with hp
  intro x k
  have he : (fun v => F (x + step k, v)) = fun v => F (x, v) :=
    funext fun v => hp v x k
  simp only [amp, baseFT, he]

omit [Run] in
private lemma blend_note {w : X d → ℝ} {A : X 4 × X d → ℂ} {f : Field}
    (hw : Integrable w) (hc : Continuous w)
    (ha : Continuous A) (hf : Continuous f) {C : ℝ} (hb : ∀ z, ‖A z‖ ≤ C)
    (he : ∀ x, (∫ y, w y • A (x, y)) = f x) (k : Lattice) :
    Blend w (fun y => note k (fun x => A (x, y))) (note k f) := by
  have hn (y) : note k (fun x => A (x, y)) = fc (fun x => A (x, y)) k :=
    note_eq k (ha.comp (continuous_id.prodMk continuous_const))
  have hi : Integrable (fun z : X 4 × X d =>
      w z.2 • (wave (-lat k) z.1 * A z)) ((μ 4).prod volume) := by
    refine ((hw.norm.mul_const C).comp_snd (μ 4)).mono' ?_ (.of_forall fun z => ?_)
    · exact ((hc.comp continuous_snd).smul
        (((continuous_wave_right _).comp continuous_fst).mul ha)).aestronglyMeasurable
    simp only [norm_smul, norm_mul, norm_wave, one_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  simp only [hn, note_eq k hf, fc]
  constructor
  · simp only [← integral_smul]
    exact hi.integral_prod_right
  · simp only [← integral_smul]
    rw [← integral_integral_swap hi]
    simp only [← mul_smul_comm, integral_const_mul, he]

/-- Fourier inversion in non-base variables, followed by taking a base
Fourier coefficient. `amp` pulled out decay `weight`. -/
lemma inversion (h : Room e F) :
    Ev (∀ v k, Blend weight
      (fun y => note k (fun x => amp F (x, y)) * wave y v)
      (note k (fun x => F (x, v)))) := by
  have hg : Ev (Continuous (amp F)) := by
    simp only [continuous_iff_continuousAt]
    exact Ev.forall_iff.mpr fun z => (estimate h z.1 z.2).2
  have hm (z : ℋ (X 4 × X d)) : N.Modt (amp F z) :=
    by dominance! only [(estimate h z.1 z.2).1.val]
  obtain ⟨R, _, hb⟩ := h.box
  evt [hg, bounded hm, hb, smooth h.calm (d+1)] with hg hm hb hf
  obtain ⟨C, hC⟩ := hm
  intro v k
  have hn (y) : note k (fun x => amp F (x, y)) * wave y v =
      note k (fun x => wave y v * amp F (x, y)) :=
    (mul_comm ..).trans (note_const_mul _ (hg.comp (continuous_id.prodMk continuous_const)) _).symm
  simp only [hn]
  refine blend_note (A := fun z => wave z.2 v * amp F z) weight_int
    ((continuous_br.pow _).inv₀ (fun z => pow_ne_zero _ (br_pos z).ne'))
    ((continuous_wave continuous_snd continuous_const).mul hg)
    (hf.continuous.comp (continuous_id.prodMk continuous_const))
    (C := C) (fun z => by simpa using hC z) ?_ k
  intro x
  have hc : HasCompactSupport (fun v => F (x, v)) :=
    .of_support_subset_isCompact (isCompact_closedBall 0 R) (fun y hy =>
      by simpa using hb x y hy)
  refine Eq.trans ?_ (congrFun (ift_ft_compact
    (hf.comp (contDiff_const.prodMk contDiff_id)) hc) v)
  rw [ift, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [weight, amp, baseFT, id, Function.comp]
  rw [mul_smul_comm, smul_smul]
  congr 1
  field_simp [(br_pos y).ne']

end Transform

/-! ## The lifted amplitude of a mixed symbol -/

abbrev Lift := Freq × X 3
abbrev Angle := X 3 → X 3
abbrev LiftAmp := X 4 × Lift → ℂ

def place (t : Port → ℝ) (b c : Angle) (k l n : Lattice) : Lift :=
  let ξ := coords t k l n
  (ξ, b (freqAt 1 ξ).tail + c (freqAt 2 ξ).tail)

structure Backdrop (e : ℝ) (H : ℋ LiftAmp) : Prop where
  calm : Calm e H
  per : Ev (Repeats H)
  supp (x : ℋ (X 4)) (v : ℋ Lift) : Ev (H (x, v) ≠ 0) → Belt v.1 ∧ Soft v.2

/-- Class of kernel tables that we can price: from a scalar lifted
amplitude of type `Mix`. -/
def Drawn (e : ℝ) (t : ℋ (Port → ℝ)) (d : ℋ Table) :=
  ∃ b c : ℋ Angle, ∃ H : ℋ LiftAmp, Backdrop e H ∧
    Ev (∀ k l n, d k l n = note (-(k+l+n)) (fun x => H (x, place t b c k l n)))

variable {H : ℋ LiftAmp} {d : ℕ}

lemma Backdrop.ribbon (h : Backdrop e H) (v : ℋ Lift) :
    Ribbon e (fun x => H (x, v)) := by
  refine ⟨h.per.mono (fun hp => hp v), fun x => ?_⟩
  have hf := Fits.id.prodMk (P := N.g) (k := ⊤) (x := x) (m := ⊤) (c := 1)
    (Fits.const (d := 1) v)
  have hm {I J : Type} : Sum.elim (1 : I → ℝ) (1 : J → ℝ) = 1 := by funext z; cases z <;> rfl
  simp only [hm] at hf
  exact (h.calm (x, v)).comp (f := fun x => (x, v)) (x := x) hf

lemma Backdrop.room (h : Backdrop e H) (L : Lift ≃L[ℝ] X d) :
    Transform.Room e (fun z => H (z.1, L.symm z.2)) := by
  let M := (ContinuousLinearMap.id ℝ (X 4)).prodMap L.symm.toContinuousLinearMap
  refine ⟨fun z => (h.calm (M z)).comp (x := z) (c := 1) (Fits.of_linear M (fun _ _ => .const _)),
    h.per.mono (fun hp y => hp (L.symm y)), ?_⟩
  let P (R : ℋ ℝ) := Ev (∀ x y, H (x, L.symm y) ≠ 0 → ‖y‖ ≤ R)
  refine width_choice P (by unfold P; sati) (fun c hc =>
    Ev.forall_iff.mpr fun x => Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hn => ?_)
  obtain ⟨hb, hs⟩ := h.supp x (L.symm y) hn
  have hh : Soft (L.symm y).1 := by
    apply Dom.pi
    rintro ⟨i, j⟩
    have hi : Soft (freqAt i (L.symm y).1) := by unfold Soft; dominance only [hb i]
    exact hi.clm (.proj j)
  have hz : Soft y := by
    simpa using! (hh.prodMk hs).clm L.toContinuousLinearMap
  unfold Soft at hz
  dominance only [hz, hc]

lemma Drawn.bounds {D : ℋ Table} (hd : Drawn e t D) (k l n : ℋ Lattice)
    (hn : Ev (D k l n ≠ 0)) : N.Modt (D k l n) ∧ Belt (coords t k l n) := by
  obtain ⟨B, C, H, hH, hd⟩ := hd
  let v : ℋ Lift := place t B C k l n
  constructor
  · have hf := (hH.ribbon v).price.band () () ()
    exact (note_modt hf.reg (-(k+l+n))).congr (hd.mono fun hd => (hd k l n).symm)
  have hx : Ev (∃ x, H (x, v) ≠ 0) := by
    evt [hd, hn] with hd hn
    by_contra! hx
    apply hn
    rw [hd, show (fun x => H (x, place t B C k l n)) = 0 from funext hx, map_zero]
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp hx
  exact (hH.supp x v hx).1

/-! ## Phase splitting -/

section
omit [Run]

def slotVec (i : Port) : X 4 →ₗ[ℝ] Lift where
  toFun v := (move i v, 0)
  map_add' := by intros; ext <;> simp [move, ite_add_ite]
  map_smul' := by intros; ext; simp [move]; simp

variable (L : Lift ≃L[ℝ] X d) (y : X d)

/-- Spatial shift (in spacetime) corresponding to the plane at one port. -/
def slide (i : Port) (ε : ℝ) : X 4 :=
  fun r => y ⬝ᵥ L (slotVec i (ε • Pi.single r 1))

lemma wave_slide (i : Port) (ε : ℝ) (k : Lattice) :
    wave y (L (slotVec i (ε • lat k))) = wave (lat k) (slide L y i ε) := by
  have he (v : X 4) : ε • v = ∑ r, v r • (ε • (Pi.single r (1:ℝ) : X 4)) := by
    ext; simp [Pi.single_apply, mul_comm]
  have hd : y ⬝ᵥ L (slotVec i (ε • lat k)) = lat k ⬝ᵥ slide L y i ε := by
    rw [he, map_sum, map_sum, dotProduct_sum]
    change _ = ∑ r, lat k r * slide L y i ε r
    simp only [slide, map_smul, dotProduct_smul]
    rfl
  rw [wave, wave, hd]

def tint (b : Angle) (ε : ℝ) (j : Z 3) :=
  wave y (L (0, b (ε • lat j)))

def shade (R : ℝ) (t : Port → ℝ) (k l n : Lattice) :=
  shell R ((t 0)⁻¹ • lat k) * shell R ((t 1)⁻¹ • lat l) * shell R ((t 2)⁻¹ • lat n)

lemma split_phase (R : ℝ) (t : Port → ℝ) (b c : Angle) (k l n : Lattice) :
    wave y (L (place t b c k l n)) * shade R t k l n =
      tonePhase (t 0)⁻¹ R (slide L y 0 (t 0)⁻¹) k *
      colorPhase (t 1)⁻¹ R (slide L y 1 (t 1)⁻¹) (tint L y b (t 1)⁻¹) l *
      colorPhase (t 2)⁻¹ R (-(slide L y 2 (t 2)⁻¹)) (fun j => tint L y c (t 2)⁻¹ (-j)) (-n) := by
  have he : place t b c k l n =
      slotVec 0 ((t 0)⁻¹ • lat k) + slotVec 1 ((t 1)⁻¹ • lat l) + slotVec 2 ((t 2)⁻¹ • lat n) +
      (0, b ((t 1)⁻¹ • lat (Fin.tail l))) + (0, c ((t 2)⁻¹ • lat (Fin.tail n))) := by
    refine Prod.ext ?_ ?_
    · funext ⟨i, j⟩
      fin_cases i <;> simp [place, coords, slotVec, move]
    · change _ = 0 + 0 + 0 + _ + _
      simp only [zero_add]; rfl
  simp only [he, map_add, wave_add, wave_slide, shade, colorPhase, tonePhase, tint,
    lat_neg, smul_neg, shell_neg,
    show Fin.tail (-n) = -Fin.tail n by rfl, wave_neg, neg_neg]
  ring

end

lemma tint_cost (L : Lift ≃L[ℝ] X d) (y : ℋ (X d)) (b : ℋ Angle)
    (ε : ℋ ℝ) (j : ℋ (Z 3)) : N.Bd 0 (tint L y b ε j) :=
  .of_le (Ev.all (by simp [tint]))

lemma Drawn.plateau {D : ℋ Table} (hd : Drawn e t D) :
    ∃ R : ℋ ℝ, Width R ∧ Ev (∀ k l n, D k l n * shade R t k l n = D k l n) := by
  refine width_choice (fun R => Ev (∀ k l n, D k l n * shade R t k l n = D k l n))
    (by sati) (fun c hc =>
      Ev.forall_iff.mpr fun k => Ev.forall_iff.mpr fun l => Ev.forall_iff.mpr fun n => ?_)
  by_cases hn : Ev (D k l n = 0)
  · exact hn.mono fun hn => by rw [hn, zero_mul]
  have he (i : Port) : Ev (shell (ν ^ c) (freqAt i (coords t k l n)) = 1) := by
    have hm := (hd.bounds k l n (Ev.not_iff.mpr hn)).2 i
    let r : ℋ ℝ := ‖freqAt i (coords t k l n)‖
    have hl : Ev (2 * (ν ^ c)⁻¹ ≤ r) := by unfold r; dominance only [hm, hc]
    have hu : Ev (r ≤ ν ^ c) := by unfold r; dominance only [hm, hc]
    exact (hl.and hu).mono fun h => shell_one (Real.rpow_pos_of_pos N.pos c) h.1 h.2
  evt [he 0, he 1, he 2] with h i j
  have hs : shade (ν ^ c) t k l n = 1 :=
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) h i) j).trans (by simp)
  rw [hs, mul_one]

/-- Estimate a row (including label contraction) for a lifted amplitude.
By `tone_blend`, `Transform.inversion` and `Frame.separated`. -/
lemma Frame.drawn_tone (h : Frame p q r t W m n o fee A B I)
    (L : Lift ≃L[ℝ] X d)
    (hu : PriceT N p p m a u) (hv : PriceT N q q n b v)
    {D : ℋ Table} (hd : Drawn e t D) :
    ToneT N o (a+b+fee+e) (fun z i j =>
      ∑ l, rows W D (u z l j) (v z i l)) := by
  obtain ⟨R, hr, hp⟩ := hd.plateau
  obtain ⟨B, C, H, hH, hd⟩ := hd
  let F : ℋ (X 4 × X d → ℂ) := fun z => H (z.1, L.symm z.2)
  have hf : Transform.Room e F := hH.room L
  let g : ℋ (X d → Table) := fun y k l n =>
    note (-(k+l+n)) (fun x => Transform.amp F (x, y)) *
      wave y (L (place t B C k l n)) * shade R t k l n
  refine tone_blend (r := r) (g := g) Transform.weight_int ?_ ?_
  · intro y
    refine h.separated hu hv hr (Transform.ribbon hf y)
      (slide L y 0 (t 0)⁻¹) (slide L y 1 (t 1)⁻¹) (-slide L y 2 (t 2)⁻¹)
      (tint L y B (t 1)⁻¹) (fun j => tint L y C (t 2)⁻¹ (-j))
      (tint_cost L y B _) (fun _ => tint_cost L y C _ _) ?_
    apply Ev.all; intro _ k l n
    unfold g
    rw [mul_assoc, split_phase]
    simp only [mul_assoc]
  · evt [Transform.inversion hf, hd, hp] with hi hd hp
    intro k l n
    have hs : D k l n = note (-(k+l+n)) (fun x => F (x, L (place t B C k l n))) *
        shade R t k l n := by
      simpa only [F, ContinuousLinearEquiv.symm_apply_apply, ← hd] using (hp k l n).symm
    rw [hs]
    exact (hi _ _).mul _

lemma Frame.drawn (h : Frame p q r t W m n o fee A B I)
    (hu : PriceT N p p m a u) (hv : PriceT N q q n b v)
    {D : ℋ Table} (hd : Drawn e t D) :
    PriceT N r r o (a+b+fee+e) (fun z i j =>
      ∑ l, rows W D (u z l j) (v z i l)) := by
  refine ⟨fun z i j => ?_,
    h.drawn_tone (Module.finBasis ℝ Lift).equivFun.toContinuousLinearEquiv hu hv hd⟩
  have hs : N.Modt (Nat.cast (R := ℝ) (Finset.univ (α := I)).card) := by
    simpa using! h.fewI
  have hc : ∀ k l n : ℋ Lattice, Ev (D k l n ≠ 0) →
      N.Modt (D k l n) ∧ N.Mag r (wt n) := by
    intro k l n hn
    obtain ⟨hm, hb⟩ := hd.bounds k l n hn
    exact ⟨hm, h.hz.out.hard (hb 2)⟩
  refine Scale.BandT.congr (.finsetSum' (f := fun l => rows W D (u z l j) (v z i l))
    hs (fun l _ => rows_band h.hz.card hc (hu.band _ _ _).reg (hv.band _ _ _).reg)) ?_
  exact Ev.all (by intro; funext x; rw [Finset.sum_apply])

/-! ## Total frequency as a base derivative -/

def turn (i : Fin 4) (H : LiftAmp) : LiftAmp :=
  fun z => Complex.I * pd i (fun x => H (x, z.2)) z.1

lemma Backdrop.turn_ok (h : Backdrop e H) (i : Fin 4) : Backdrop e (turn i H) := by
  constructor
  · intro z
    have hs : Breeze z e (fun z => pd (Sum.inl i) H z) := by
      unfold Breeze
      simpa only [Pi.one_apply, mul_one] using! (h.calm z).pd (l := ⊤) (.inl i) le_top
    let L := ContinuousLinearMap.mul ℝ ℂ Complex.I
    refine (hs.clm L).congr ?_
    evt [smooth h.calm 1] with hc
    refine .of_forall ?_
    rintro ⟨x, v⟩
    dsimp only
    rw [pd_inl i ((hc.differentiable (by simp)) _)]
    rfl
  · exact h.per.mono fun hp v x k =>
      congrArg (Complex.I * ·) ((hp v).pd i x k)
  · intro x v hn
    have hx : Ev (∃ x', H (x', v) ≠ 0) := by
      evt [hn] with hn
      by_contra! hh
      apply hn
      unfold turn
      simp only [hh]
      simp
    obtain ⟨x', hx⟩ := Ev.exists_iff.mp hx
    exact h.supp x' v hx

lemma Drawn.total_freq {D D' : ℋ Table} (hD : Drawn e t D) (i : Fin 4)
    (h : Ev (∀ k l n, D' k l n = (lat (k+l+n) i : ℂ) * D k l n)) :
    Drawn e t D' := by
  obtain ⟨B, C, H, hH, hd⟩ := hD
  have ht := hH.turn_ok i
  refine ⟨B, C, turn i H, ht, ?_⟩
  evt [smooth hH.calm 1, smooth ht.calm 0, hH.per, hd, h] with hc ht hp hd h
  intro k l n
  let v := place t B C k l n
  have hf : ContDiff ℝ 1 (fun x => H (x, v)) := hc.comp (contDiff_id.prodMk contDiff_const)
  have hg : Continuous (fun x => turn i H (x, v)) :=
    ht.continuous.comp (continuous_id.prodMk continuous_const)
  rw [h, hd, note_eq _ hf.continuous, note_eq _ hg]
  unfold turn
  rw [fc_const_mul, fc_pd (hp v) hf]
  generalize k+l+n = j
  simp [dp, lat, ←mul_assoc]

lemma drawn_kernel {a : ℋ Tri} (ha : Mix e a) (i j s : Key) :
    Drawn e t (kernel t a i j s) := by
  obtain ⟨b, c, A, hc, hp, hz, he⟩ := ha
  let r := ticket i j s
  refine ⟨b, c, fun z => A z r,
    ⟨fun z => (hc z).clm (.proj r),
      hp.mono (fun hp v x k => congrFun (hp v x k) r),
      fun x v hn => hz (x, v) (hn.mono (fun hn h => hn (congrFun h r)))⟩, ?_⟩
  evt [he] with he
  intro k l n
  simp only [kernel, tab, he]
  rfl

lemma Horizon.drawn_total (h : Horizon p q r t W)
    {a : ℋ Tri} (ha : Mix e a) (i j s : Key) (ν' : Fin 4) :
    Drawn e t (kernel t (total t ν' a) i j s) := by
  refine (drawn_kernel ha i j s).total_freq ν' ?_
  evt [h.pos] with hp
  intro k l n
  have he : (∑ i : Port, t i * freqAt i (coords t k l n) ν') = lat (k+l+n) ν' := by
    have hj (i : Port) := mul_inv_cancel₀ (hp i).ne'
    simp [coord_at, Fin.sum_univ_succ, ← mul_assoc, hj, add_assoc]
  simp only [kernel, tab, total, he, Pi.smul_apply]
  exact map_smul (note _) (lat (k+l+n) ν') _

/-! ## Applying the rules -/

lemma Horizon.margin (h : Horizon p q r t W) {a : ℋ Tri} (ha : Mix e a)
    {S : ℋ (Finset Lattice)}
    (hs : ∀ d : ℋ Lattice, Ev (d ∈ S) → Soft (lat d)) :
    Ev (Margin W S t a) := by
  have hw : Ev (∀ i j s k l n, kernel t a i j s k l n ≠ 0 →
      ∀ d ∈ S, (k ∈ W ∧ k-d ∈ W) ∧ (l ∈ W ∧ l-d ∈ W) ∧ (n ∈ W ∧ n-d ∈ W)) := by
    refine Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j =>
      Ev.forall_finite.mpr fun s => Ev.forall_dep.mpr fun k =>
        Ev.forall_dep.mpr fun l => Ev.forall_dep.mpr fun n =>
          Ev.imp_iff.mpr fun hn => Ev.forall_dep.mpr fun d => Ev.imp_iff.mpr fun hd => ?_
    have hb := ((drawn_kernel ha i j s).bounds k l n hn).2
    have hd := hs d hd
    exact Ev.and (h.inside 0 (k := k) (hb 0) hd)
      (Ev.and (h.inside 1 (k := l) (hb 1) hd) (h.inside 2 (k := n) (hb 2) hd))
  obtain ⟨_, _, _, hc, _, _, he⟩ := ha
  evt [smooth hc 0, he, hw] with hc he hw
  refine ⟨fun ξ r => ?_, fun hn d hd => hw _ _ _ _ _ _ hn d hd⟩
  simp only [he]
  exact (continuous_apply r).comp (hc.continuous.comp (continuous_id.prodMk continuous_const))

variable {U : ℋ (Family P I B CField)} {V : ℋ (Family P A I CField)}

lemma Frame.utter_price (h : Frame p q r t W m n o fee A B I)
    (hu : PriceT N p p m a U) (hv : PriceT N q q n b V)
    {D : ℋ Tri} (hd : ∀ i j s, Drawn e t (kernel t D i j s)) :
    PriceT N r r o (a+b+fee+e) (utter W t U V D) := by
  refine keys.mpr fun s => ?_
  let f : ℋ (Key → Key → Family P A B Field) :=
    fun i j z h k => ∑ l, rows W (kernel t D i j s) (atKey (U z l k) i) (atKey (V z h l) j)
  refine (static Finset.univ (f := fun i z h k => ∑ j, f i j z h k) (fun i _ =>
    static Finset.univ (f := f i) (fun j _ =>
      h.drawn (keys.mp hu i) (keys.mp hv j) (hd i j s)))).congr ?_
  refine Ev.all ?_
  intro
  funext z h' k x
  simp only [f, Finset.sum_apply, atKey, utter, LinearMap.coe_mk, AddHom.coe_mk, tensor]
  exact Finset.sum_comm_cycle

lemma Frame.traced (h : Frame p q r t W m n o fee A B I) :
    Frame p q r t W m (trace n) (trace o) fee A B I :=
  ⟨h.hz, by cases h.vx <;> simp [trace] <;> constructor, h.fewA, h.fewB, h.fewI⟩

variable {c : ℋ Cell} {k : ℋ ℕ} {ρ : ℋ (ZMod per)}
variable {S : ℋ (Finset Lattice)} {M : ℋ (Lattice → X 4 → Op)}

def Fed (p : ℝ) (m : Mode) (a : ℝ)
    (S : ℋ (Finset Lattice)) (M : ℋ (Lattice → X 4 → Op))
    (τ : ℋ ℝ) (w : ℋ (Family P A B CField)) :=
  ∃ w' : ℋ (Family P A B CField), PriceT N p p m a w' ∧
    Ev (∀ z i j, Feed S M τ (w z i j) (w' z i j))

/-- Assemble the rules. In the output shift we use the traced
(stronger slice) price on input 1 and utterance so we can afford
the return operator. In other cases the untraced prices suffice. -/
theorem Frame.rules (h : Frame p q r t W m n o fee A B I)
    (ht : Target c k r o A B)
    (hu : PriceT N p p m a U) (hv : PriceT N q q (trace n) b V)
    (hs : ∀ d : ℋ Lattice, Ev (d ∈ S) → Soft (lat d))
    (hU : Fed p m a S M (t 0) U)
    (hV : Fed q n b S M (t 1) V)
    {R : ℋ (CField →ₗ[ℝ] CField)}
    (hr : Ev (Return S M (t 2) R))
    (hp : ∀ Y : ℋ (Family P A B CField), PriceT N r r (trace o) (a+b+fee+e) Y →
      PayT c k r o (a+b+fee+e) ρ (fun z i j => R (Y z i j))) :
    Rules (fun D => PayT c k r o (a+b+fee+e) ρ (utter W t U V D)) t e S M where
  zero := by simp only [map_zero]; exact Bill.zero
  congr h₁ h₂ := h₁.congr (h₂.mono fun he => by simp only [he])
  add h₁ h₂ := by simp only [map_add]; exact h₁.add h₂
  neg h₁ := by simp only [map_neg]; exact h₁.neg
  sum {J} _ {s} {a} hs ha := by
    refine (Bill.sum (w := fun j => utter W t U V (a j)) hs ha).congr ?_
    refine Ev.all ?_
    intro
    funext z i j
    simp only [map_sum, Finset.sum_apply]
  mix hD := ht.payT (h.utter_price hu (weakenT hv) (drawn_kernel hD))
  total ν' hD := ht.payT (h.utter_price hu (weakenT hv)
    (fun i j s => h.hz.drawn_total hD i j s ν'))
  shift {D} i hD := by
    have hm := h.hz.margin hD hs
    fin_cases i
    · obtain ⟨U', hu', hf⟩ := hU
      refine (ht.payT (h.utter_price hu' (weakenT hv) (drawn_kernel hD))).congr ?_
      evt [hm, hf] with hm hf
      funext z i j
      exact Finset.sum_congr rfl fun l _ => (hm.left (hf z l j)).symm
    · obtain ⟨V', hv', hf⟩ := hV
      refine (ht.payT (h.utter_price hu hv' (drawn_kernel hD))).congr ?_
      evt [hm, hf] with hm hf
      funext z i j
      exact Finset.sum_congr rfl fun l _ => (hm.right (hf z i l)).symm
    · refine (hp _ (h.traced.utter_price hu hv (drawn_kernel hD))).congr ?_
      evt [hm, hr] with hm hr
      funext z i j
      simp only [utter, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      exact Finset.sum_congr rfl fun l _ => (hm.out hr).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glass
