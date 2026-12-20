module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Block
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BoundedGerbeExponent.Letters
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Frobenius
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafMap

/-!
# Pressing carriers

Compression uses the inner push (high absolute Frobenius).
At a common large Frobenius we can acquire both row gap and compressed frames.
Read off letters and invoke blockade.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Scheme Jet Board Panel Carrier Coding Filter

variable [Fact (ringChar k).Prime] {q : ℕ} {B : Board k d q}
variable {r : ℕ}

omit [Fact (ringChar k).Prime] [IsAlgClosed k] in
private lemma periodic (L : B.Level) (z : ℤ) :
    ∃ i : Fin L.N, L.g ^ i.val = L.g ^ z := by
  have : L.N ≠ 0 := by intro e; exact L.nz (by rw [e, Nat.cast_zero])
  have := Int.emod_nonneg z (show (L.N:ℤ) ≠ 0 by omega)
  have := Int.emod_lt_of_pos z (show (0:ℤ) < L.N by omega)
  refine ⟨⟨(z % L.N).toNat, by omega⟩, ?_⟩
  change L.g ^ (z % L.N).toNat = _
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), Int.emod_def, zpow_sub, zpow_mul,
    zpow_natCast, L.g_pow, one_zpow, inv_one,mul_one]

variable [PushLaw]

private abbrev Lens (k : Type) [Field k] (e r : ℕ) := Fin ((ringChar k ^ e)^2) × Fin r

private lemma inner_push (e h : ℕ) {G : B.X.TB (Fin r)}
    (hg : ∀ m, (G.pull (B.ι m)).Neutral) :
    ∃ E : (B.D h).TB (Lens k e r), Pushed (B.frobD e h) (G.pull (B.ι _)) E := by
  have := B.smooth_X
  let T := B.absTilt (ringChar k) e
  have sq : IsPullback (B.ι _) (B.frobD e h) T.hom (B.ι h) :=
    (B.X.thickFrob_sq _ _ _ B.F.reg_x _).flip
  have := T.flat
  have := T.isFinite
  have : IsFinite (B.frobD e h) := MorphismProperty.of_isPullback sq T.isFinite
  have : Flat (B.frobD e h) := MorphismProperty.of_isPullback sq T.flat
  have rn (y) : (B.frobD e h).finrank y = Fintype.card (Fin ((ringChar k ^ e)^2)) := by
    rw [Hom.finrank_of_isPullback _ _ _ _ sq, T.finrank, Fintype.card_fin]
  have := noetherian_D B.toPanel h
  obtain ⟨_,hb⟩ := PushLaw.base _ rn
  obtain ⟨E,he,_⟩ := PushLaw.push _ rn hb (hg _)
  exact ⟨E,he⟩

variable [ExpansionLaw]

private lemma press_one {e h l w N : ℕ} {hh : 0 < h}
    (wl : w + h ≤ l) {G : B.X.TB (Fin r)}
    (hg : ∀ m, (G.pull (B.ι m)).Neutral)
    {C : Catalog k (Letters d h l)} {σ}
    (hit : HitsCarrier B.toPanel hh N C σ e G) :
    ∃ (E : (B.D h).TB (Lens k e r)), ∃ letter,
      Pushed (B.frobD e h) (G.pull (B.ι _)) E ∧
      (∀ j, (transMatrix w letter).col j ∈ horiz B.toPanel 0 w (B.more 6 E)) ∧
      App C (1/N) (ofMatrices (fun a ↦ (letter a).map σ)) := by
  obtain ⟨F,hF,⟨eq⟩⟩ := inner_push e h hg
  obtain ⟨l,fr,app⟩ := hit (by simp [Lens,mul_comm]) F hF eq
  obtain ⟨E,iso,col⟩ := transpose_frame B.toPanel w fr wl
  exact ⟨E,l,⟨iso.neutral hF,⟨(iso.equivSheaf hF).symm.trans eq⟩⟩,col,app⟩

/-- Numerical parameters, including room for letter depth and catalog. -/
structure Room (d m n w R K c : ℕ) : Prop extends Fit d m n R K where
  depth : d * (R*m + 6) ≤ n^50
  width : R*w + R*m ≤ n^50
  catalog : (R*m + n^50 + n^30)^c ≤ n^K

variable {n A T b w R wc K c : ℕ} [NeZero R]
variable {test : Detection.Test (Band k (Mark d) (q*A) w) q} {δ : ℝ} {U : B.Tilt R}

lemma press (h : B.RoundGap n A T b w test δ U wc)
    (room : Room d (q*A) n w R K c)
    (o : U.Over) (pos : 0 < q*A)
    (closed : Closed test δ K n)
    (L : B.Level) (r : ℕ) (hr : 0 < r)
    (G : Fin L.N → B.X.TB (Fin r))
    (hg : ∀ i, (G i).Charge (L.g ^ i.val))
    (cmp : Compressed B.toPanel c G)
    (triv : ∀ m, (B.ι m).gerbMap L.g = 1) : Relief L n := by
  have : NeZero r := ⟨hr.ne'⟩
  choose a ha using periodic L
  have fr : (Set.range (G ∘ a)).Finite :=
    (Set.finite_range G).subset (Set.range_comp_subset_range ..)
  have neut (z : ℤ) (m) : ((G (a z)).pull (B.ι m)).Neutral := by
    have := (hg (a z)).pull (B.ι m)
    rwa [map_pow,triv,one_pow] at this

  have rows := h.eventually_rows L _ fr (fun z ↦ by rw [← ha]; exact hg _)
  have hits := cmp (Nat.mul_pos (NeZero.pos R) pos) room.depth (pow_pos room.pos 30)
  obtain ⟨e,⟨σ,C,hC,hit⟩,row⟩ := (hits.and_eventually rows).exists
  choose E letter pushed col app using fun z ↦ press_one room.width (neut z) (hit (a z))

  exact blockade h room.toFit o pos closed E (fun z ↦ (pushed z).1)
    (row E pushed (Len n) (Fintype.card_fin _)) (fun z ↦ transMatrix _ (letter z))
    col (fun _ ↦ lamp_transMatrix ..) letter
    ⟨_,_,fun z ↦ transMatrix_eq _ (letter z)⟩
    ⟨C,σ,hC.trans room.catalog, fun z ↦ by simpa only [Nat.cast_pow] using app z⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
