module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties

/-!

# Arithmetic lift from rational maps

Almost-everywhere chart agreement gives a denominator. CRT and p-local
density then give exactly the arithmetic endomorphisms sought.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Filter
open scoped ENNReal

variable {r : Realization} {p : Nat.Primes}

lemma fc_zero (a : r.F p)
    (h : r.W.toAdic p ≫ (r.fc p a).coeHom = 0) : a = 0 := by
  obtain ⟨n,hn⟩ := (r.tower p).clear a
  let x : r.Fi p := ⟨_,hn⟩
  have g : x = 0 := by
    apply r.fci_injective
    rw [map_zero]
    apply End.coeHom_injective
    apply (r.W.pc_unit p).complete.separated.hat_ext
    rw [End.coeHom_zero,Limits.comp_zero]
    rw [← cancel_mono (r.W.unitι p),Category.assoc, ← r.unitι_fc, ← r.W.ι_toAdic_assoc]
    dsimp [x]
    rw [map_nsmul]
    change _ ≫ _ ≫ (p.val ^ n • (r.fc p a).coeHom) = _
    rw [Preadditive.comp_nsmul,h]; simp
  have e := congrArg Subtype.val g
  change p.val ^ n • a = 0 at e
  have : (p.val:ℚ) ^ n • a = 0 := by simpa only [← Nat.cast_pow,Nat.cast_smul_eq_nsmul] using e
  exact smul_eq_zero.mp this |>.resolve_left (by have := p.2.pos; positivity)

lemma sends_unique {a b : r.F p} {f}
    (ha : Sends a f) (hb : Sends b f) : a = b :=
  sub_eq_zero.mp (fc_zero _ (by unfold Sends at *; simp [← ha,← hb]))

variable {i j : Type} [Fintype i] [Fintype j]
  {c : Matrix i j (End r.W.arch)} {m : ∀ p, Matrix i j (r.F p)} {f : Q r j ⟶ Q r i}

lemma common_denom (hi : ∀ᶠ p in cofinite, (r.lie p).FI (m p)) :
    ∃ d : ℕ, 0 < d ∧ ∀ p, (r.lie p).FI (d • m p) := by
  choose k hk using fun p => r.clear_finite p (fun ab : i × j => m p ab.1 ab.2)
  let h := mem_cofinite.mp hi
  refine ⟨∏ p ∈ h.toFinset, p.val ^ k p, Finset.prod_pos (fun p _ => pow_pos p.2.pos _),
    fun p a b => ?_⟩
  rw [Matrix.smul_apply]
  by_cases hp : p ∈ h.toFinset
  · obtain ⟨d,e⟩ := Finset.dvd_prod_of_mem (fun p : Nat.Primes => p.val ^ k p) hp
    rw [e,mul_comm,mul_smul]
    exact (r.fi p).nsmul_mem (hk p (a,b)) _
  · rw [h.mem_toFinset,Set.mem_compl_iff,not_not] at hp
    exact (r.fi p).nsmul_mem (hp a b) _

lemma Matches.has_disc (h : Matches c m f)
    {d : ℕ} (hd : ∀ p, (r.lie p).FI (d • m p)) (a b) :
    ∃ g, Lat.HasDisc r.W r.W (d • (c a b).coeHom) g := by
  obtain ⟨G,hG⟩ := lift_mono_exists (into r i) (into r j ≫ (d • f)) fun y => by
    rw [← box_iff]
    refine box_of_local (fun p => ?_)
    rw [← comp_apply,Category.assoc,Preadditive.nsmul_comp,h.fin,
      ← Preadditive.comp_nsmul,← map_nsmul,comp_apply,comp_apply]
    exact vfin_depth (hd p) (box_depth (box_into y))
  have sq : G ≫ vecMap i r.W.incl =
      d • (vecMap j r.W.incl ≫ (Ban.vecMat c).hom) := by
    rw [← ar_into, ← ar_into, ← Category.assoc,hG,Category.assoc,
      Preadditive.nsmul_comp,Preadditive.comp_nsmul,h.arch,Category.assoc]
  refine ⟨basis _ b ≫ G ≫ coord _ a, ?_⟩
  rw [Lat.HasDisc,Category.assoc,Category.assoc,← vecMap_coord, ← Category.assoc G,sq,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.assoc,basis_vecMap_assoc,
    Ban.vecMat_hom,vecMat_ext, ← Preadditive.comp_nsmul]
  rfl

structure Lift (c : Matrix i j (End r.W.arch)) (m : ∀ p, Matrix i j (r.F p))
    (n : Matrix i j r.AQ) : Prop where
  arch : n.map r.W.archAQ = c
  fin (p : Nat.Primes) : n.map (r.af p) = m p

def Gentle (c : Matrix i j (End r.W.arch)) :=
  ∀ a b, Tame (c a b).coeHom

theorem Matches.lift (h : Matches c m f) (ht : Gentle c)
    (hi : ∀ᶠ p in cofinite, (r.lie p).FI (m p)) :
    ∃ n, Lift c m n := by
  obtain ⟨d,dp,hd⟩ := common_denom hi
  let n : Matrix i j r.AQ := Matrix.of fun a b =>
    r.W.mkAQ (c a b).coeHom ⟨ht a b,d,dp,h.has_disc hd a b⟩
  have arch : n.map r.W.archAQ = c := Matrix.ext (fun _ _ => rfl)
  have g : rat n = f := by
    rw [← cancel_mono (ar r i),rat_ar,h.arch,arch]
  refine ⟨n,arch,fun p => Matrix.ext fun a b => ?_⟩
  exact sends_unique (sends_entries (rat_ad p n) a b)
    (by rw [g]; exact sends_entries (h.fin p) a b)

/-- Descent theorem. Assuming:
* local coordinates at all places for the arithmetic projector `E`;
* approximation (`Teams`) and the mobility of digits;
* chart frames at almost all places;
* archimedean tameness;
* the "negative step": if the column matrix lifts, at a single finite place
  the rows return rational values,

both matrices simultaneously lift to arithmetic matrices at all places.
-/
theorem Readings.descend [DecidableEq j] [r.World] (L : Readings r i j)
    (good : ∀ᶠ p in cofinite, L.Good p)
    (rows : Gentle L.rows) (cols : Gentle L.cols)
    (negative : ∀ n, Lift L.cols L.col n → ∃ p, Returns (L.row p)) :
    (∃ m, Lift L.rows L.row m) ∧ (∃ n, Lift L.cols L.col n) := by
  have h := L.agreement.mp (good.mono (fun _ g a => a g))
  obtain ⟨_,hf⟩ := L.matches_column
  obtain ⟨n,hn⟩ := hf.lift cols (h.mono fun _ a => a.2)
  obtain ⟨p,hp⟩ := negative n hn
  obtain ⟨_,hg⟩ := L.matches_row p hp
  exact ⟨hg.lift rows (h.mono fun _ a => a.1), n,hn⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
