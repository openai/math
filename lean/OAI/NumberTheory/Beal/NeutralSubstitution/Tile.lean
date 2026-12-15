module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Periods
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
public import OAI.NumberTheory.Beal.WindowPrice.LocalLaws
import OAI.NumberTheory.Beal.NeutralSubstitution.RowRealization
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
import OAI.NumberTheory.Beal.SectorTap.Tile

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

private lemma refocus {W : World L.series} {c : Cut} {g : ℝ → ℝ}
    {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  refine ⟨ht, hx.floor, ?_⟩
  rw [ScaledModel.view_full, ← L.view_res (c := c)]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩

private abbrev play {n : ℕ} : ModO K n → 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K)

variable {ι : Type} [Fintype ι]

private def tile (I : Sector) (t : ℝ) (D : ι → Band) (n : ℕ) :
    Test K (Env.atom I (ModO K n)) :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D i) t

variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]

private lemma sees_tile {W : World L.series} {x : W.Val (fun _ => ModO K n)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO K n)) x) :
    W.Sees ((tile I t D n).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • (fun j ω => play (x j ω))) := by
  simp only [tile, Test.read_sum, World.sees_finset_sup, ha, true_and, Finset.mem_univ,
    forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker _ _ _) rfl, Band.lid_zero]
  rfl

private lemma tile_lower [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : System K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (hc : Covers v.resPrime D)
    [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * log v.resPrime.val ≤
      P.C.cost (tile I t D v.resPrime.val) := by
  obtain ⟨κ, hk, low⟩ : ∃ κ > 0, ∀ i, t * (D i).hi ≤ κ * log v.resPrime.val := by
    obtain ⟨M, hM⟩ := (Set.finite_range (fun i => t * (D i).hi / log v.resPrime.val)).bddAbove
    exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun i =>
      (div_le_iff₀ (prime_log_pos _)).mp ((hM (Set.mem_range_self i)).trans (le_max_right ..))⟩
  apply le_trans _ (P.dom v hk (by simp [tile, Test.Pure, Win.marker]))
  transfer_price P.W_transfer v hk
  intro L
  have he : I.mass * t * Module.finrank ℚ K * log v.resPrime.val =
      I.mass * t * log (Nat.card (ModO K v.resPrime.val)) := by
    rw [ModO.card, Nat.cast_pow, log_pow]
    ring
  rw [← Asymptotic.const_le (u := L.U), he, L.const_testPrice, ← Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  have got := JetAPI.covers hk hu ht hc low ((sees_tile hx.assigns).mp hx)
  simpa [play] using got

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}

/-- Coverage of a signal through windows by a test, in one lab. -/
@[expose] def HasWindows (L : ScaledModel v κ) (D : ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile W c ((D i).up 0 t) (σ • (fun j ω => f (x j ω)))

omit [Finite X] [Nonempty X] in
private lemma sum_typed (hf : A.Typed c.I f) (n : ℕ) :
    (A.prod (Env.atom c.J (ModO K n))).Typed c.I (fun x => f x.1 + play x.2) := by
  intro x y h
  simp only [hf h.1, h.2 c.le]

private lemma decouple [L.WindowLaws] (hf : A.Typed c.I f) (hw : HasWindows c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tile c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO K n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + play x.2)).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 play) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_left, World.sees_tapMod (sum_typed c hf n), World.sees_right]
    rintro ⟨⟨ha, ht⟩, -, hs⟩
    have hy := (World.assigns_prod.mp ha).2
    refine ⟨ha, (sees_tile hy).mpr fun σ i => ?_⟩
    refine refocus ?_ ((World.assigns_atom.mp hy).1.map fun _ y => σ • play y)
    have hprofile := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D i)
    exact (hprofile.sub (hw W _ ht σ i)).congr (.of_forall fun j => funext fun ω => by simp)
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_left,
      World.sees_tapMod (sum_typed c hf n), World.sees_right,
      World.sees_tapMod (Env.typed_atom.mono c.le), World.sees_left, Test.read_add,
      World.sees_sup, Test.read_tap, Tap.sees_read]
    rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
    exact ⟨ha, ht, (World.assigns_prod.mp ha).1,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩

/-- Adding a tap is cheap under window coverage. -/
lemma increment [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : System K) (hf : A.Typed c.I f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {ι : Type} [Fintype ι] {D : ι → Band}, Covers v.resPrime D →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε)
  refine ⟨N, fun {v} hu hv {ι} _ {D} hc T hw => ?_⟩
  have hp : N ≤ v.resPrime.val := by
    exact_mod_cast hv.trans (log_le_self (prime_pos _).le)
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let cap := c.J.mass * t * Module.finrank ℚ K * log v.resPrime.val
  have lo : cap ≤ P.C.cost (tile c.J t D v.resPrime.val) := tile_lower P ht hu hc
  suffices P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) + P.C.cost (tile c.J t D v.resPrime.val)
      ≤ P.C.cost T + (cap + ε / log v.resPrime.val) by linarith
  transfer_price P.C_transfer
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  refine (decouple c hf (hw L)).trans ?_
  simpa only [sup_bot_eq, Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost

end OAI.NumberTheory.Beal.NeutralSubstitution
