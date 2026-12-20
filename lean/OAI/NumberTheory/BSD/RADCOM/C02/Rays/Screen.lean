module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Refraction
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Composite
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Capture
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Ask

/-!
# Screen piece for a digit box shear

We start with the same place-independent tent lamp for every box. It
defines a branch ledger and also, through any adequate digit precision, a
ledger on the digit tape. Here we present the latter as a piece on one
dial, for tracing the Witt lattice. This is exact on ledgers (the approximate
tracing and length-pricing errors therefore have no role in proving the
shear).
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Witt Fan Dusk Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil
open Dusk.Down

variable {p : Nat.Primes} {G : Type} [AddCommGroup G]

namespace Piece
variable (l : Piece p G) (J : Type) [Fintype J]

def copies : Piece p (J → G) :=
  bindAll Finset.univ fun j => l.comp (Pi.evalAddMonoidHom _ j)

variable {l}

lemma Good.copies {C} (h : Good C l) : Good C (l.copies J) :=
  .bindAll (fun _ _ => h.comp _)

lemma trace_copies [RowAPI] {r x e} (h : Trace (l.eval r) x e) :
    Trace ((l.copies J).eval r) (product (fun _ => x)) e := by
  unfold product copies
  have g (j : J) (_ : j ∈ Finset.univ) := h.comp (Pi.evalAddMonoidHom (fun _ => G) j)
  simp only [← Folio.eval_comp] at g
  simpa using trace_bindAll g

private lemma absorb {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    (x : A) [Token x] (f g : J → A) [∀ j, Token (g j)] (le : x ≤ ∑ j, g j)
    (eq : ∀ j, f j = x + g j) :
    x + ∑ j, f j = ∑ j, g j := by
  simp only [eq]
  apply le_antisymm
  · exact add_le_token le (sum_le_token (fun j _ => add_le_token le (le_token_total g j)))
  · exact (Finset.sum_le_sum (fun _ _ => le_add_of_nonneg_left (token_nn x))).trans
      (le_add_of_nonneg_left (token_nn x))

lemma Good.ask_copies [Finite G] [Density] [Dusk.DigitAPI] {C} (h : Good C l)
    (D : TPM.Deck E) (ι : Tilt) (q : Base) :
    ask D.frm q id ((l.copies J).raise ι) = repeatBy J (ask D.frm q id (l.raise ι)) := by
  have s := OrderHomClass.mono (repeatBy J) (stamp_le_ask D.frm q id (l.raise ι))
  rw [repeatBy_stamp] at s
  rw [repeatBy_apply] at s ⊢
  rw [Piece.copies, ask_bindAll]
  refine absorb J _ _ _ s ?_
  intro j
  rw [raise_comp, ask_comp D.frm, pre_ask D.frm q _ id (h.ok ι)]
  rfl

end Piece

namespace Lamp
variable {I : Band} (L : Lamp I)

def screen (rs : List (Row p G)) (t : ℝ) (n : ℕ) : Piece p G :=
  Piece.bindAll (shifts p I) fun j =>
    Folio.uniform (rs.map fun r => r.phi (-j)) (L.image p j t n)

lemma screen_good (rs : List (Row p G)) {t} (ht : 0 ≤ t) (n) :
    Piece.Good (Tape.n n * (t * p.val)) (L.screen rs t n) :=
  .bindAll (fun _ _ => .uniform _ (L.ctl_image _ _ ht n))

private lemma raise_uniform (ι : Tilt) (rs : List (Row p G)) (h : ℝ → ℝ) :
    Piece.raise (Folio.uniform rs h) ι = Folio.uniform rs (up ι h) := by
  simp only [Piece.raise,Folio.pull,Folio.uniform,List.map_map]
  rfl

lemma ask_screen [Finite G] [Density] [Dusk.DigitAPI]
    (D : TPM.Deck E) (ι : Tilt) (q : Base)
    (rs : List (Row p G)) {t} (ht : 0 ≤ t) (n) :
    ask D.frm q id ((L.screen rs t n).raise ι) =
      roll D.frm q id rs (up ι (L.depth t n)) := by
  rw [screen, Piece.ask_bindAll]
  have i (j) := (L.radial_slice p j ht n).licit ι
  rw [← roll_cover D.frm q id rs ((L.radial ht n).licit ι)
    (shifts p I) _ i]
  · congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [raise_uniform, ← L.swing_slice]
    exact roll_frob _ _ _ _ (i j) (-j)
  · intro j q
    change L.slice p j t n _ ≤ (L.depth t n _)⁺
    unfold slice
    by_cases h : radius ι q ∈ panel p j
    · rw [Set.indicator_of_mem h]; exact le_sup_left
    · rw [Set.indicator_of_notMem h]; exact posPart_nonneg _
  · intro q h
    have hr : radius ι q ∈ beam I := by
      by_contra k
      exact h.ne' (L.depth_out _ _ k)
    obtain ⟨j,hj,panel⟩ := covers_panel p hr
    refine ⟨j,hj,?_⟩
    exact (Set.indicator_of_mem panel _).ge

end Lamp

namespace Lamp
variable {K : Type} [Field K] [NumberField K]
  {σ : K →+* Cp p} {B : Box} (L : Lamp B.band)
  {t : ℝ} {n w : ℕ} {rs : List (Row p (Tile.Box K w))}

abbrev cap (p : Nat.Primes) (B : Box) (t : ℝ) (n : ℕ) :=
  max (nominal p t n) (Tape.n n * t) / B.nuLo

lemma cap_nn (p : Nat.Primes) (B : Box) (t : ℝ) (n : ℕ) :
    0 ≤ cap p B t n := by
  have := nominal_nonneg p t n
  unfold cap
  positivity

abbrev Ready (σ : K →+* Cp p) (B : Box) (t : ℝ) (n : ℕ)
    (rs : List (Row p (Tile.Box K w))) :=
  Converts σ (layers B n) (cap p B t n) rs

lemma ready_exists [JetRowAPI] [IsGalois ℚ K] (σ : K →+* Cp p)
    (ht : 0 ≤ t) {u} (hu : Precise p u B t) :
    ∀ᶠ i in Tape.limFilter, ∃ rs : List (Row p (Tile.Box K ((Tape.radix p u).val i))),
      Ready σ B t i rs := by
  filter_upwards [hu.eventually ht] with i hi
  obtain ⟨rs,c⟩ := JetRowAPI.conversion σ hi.1 (Tape.radix_val p u i)
  refine ⟨rs, fun j a h => c j a (le_trans (le_trans h hi.2) ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Tape.lg_pos p).le

lemma depth_cap' (ht : 0 ≤ t) (r) :
    L.depth t n r ≤ cap p B t n :=
  (L.depth_cap ht n r).trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))

abbrev kernel (σ : K →+* Cp p) (B : Box) (t : ℝ) (w : ℕ) (m : Mesh p n) :=
  (boxCoord σ B t m).map (ambMap p (Tile.code K w))

private abbrev spot (I : Band) (rs : List (Row p (Tile.Box K w))) (t : ℝ)
    (m : Mesh p n) (j : ℤ) :=
  (Witt.Rows.uniform (rs.map fun r => r.phi (-j)) (dot p j I t m)).ker

variable [RowAPI]

private lemma dark (u : List (Row p G)) : (Witt.Rows.uniform u 0).ker = ⊤ := by
  apply Witt.Rows.ker_of_nonpos
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact le_rfl

private lemma kernel_eq (h : Ready σ B t n rs) (m : Mesh p n) :
    kernel σ B t w m = ⨅ j ∈ shifts p B.band, spot B.band rs t m j := by
  have active (j) (a : Active p B.band m.r j) :
      spot B.band rs t m j = kernel σ B t w m := by
    rw [spot,dot, ite_eq_left a, kernel, boxCoord_active σ t a]
    exact (h j _ ((a.depth_le t).trans
      (div_le_div_of_nonneg_right (le_max_left ..) (by positivity)))).2
  apply le_antisymm
  · refine le_iInf₂ (fun j _ => ?_)
    by_cases a : Active p B.band m.r j
    · exact (active j a).ge
    rw [spot,dot,ite_eq_right a,dark]
    exact le_top
  · by_cases e : ∃ j, Active p B.band m.r j
    · obtain ⟨j,a⟩ := e
      rw [← active j a]
      exact iInf₂_le j (a.mem_shifts (Set.Ico_subset_Icc_self m.r_mem))
    rw [kernel, boxCoord_inactive σ t e]
    have c := (h 0 0 (by rw [mul_zero]; exact cap_nn ..)).2
    rw [dark] at c
    exact le_top.trans (c.le.trans (Submodule.map_mono le_top))

lemma trace_screen (h : Ready σ B t n rs) (ht : 0 ≤ t) {r} (hr : r ∈ dial p) :
    Trace ((L.screen rs t n).eval r) (kernel σ B t w (Mesh.snap p n r)) (L.fog p t n r) := by
  rw [kernel_eq h]
  apply Piece.trace_bindAll
  intro j hj
  rw [Folio.eval_uniform]
  exact .uniform (L.image_error p j ht n hj hr) rfl

end Lamp
end OAI.NumberTheory.BSD.RADCOM.Rays
