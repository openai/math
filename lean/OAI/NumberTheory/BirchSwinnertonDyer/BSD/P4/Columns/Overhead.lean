module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Taper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Wind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.PlaceOverCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Congruences while playing fields

For paid fields on a seat, it suffices to have a congruence of
motions at each sector; there is then also congruence between
the plays, with output in any slot of the given pole.

It is not required that the quotient witnessing the congruence
can be paid for at that pole. Indeed we can test the identity
after arbitrary widening of output, since that's split.

This finishes the general landing recipe here, from files for
columns of local fields. Applied in the arch case.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open _root_.CategoryTheory CategoryTheory Limits
open scoped _root_.Matrix



open SharedCat

variable {v w : Place ℚ} {m : ℕ}

lemma congruent_of_local {A : Type*} [AddCommGroup A] {f g : Local v A}
    (h : ∀ x, Congruent m (f x) (g x)) : Congruent m f g := by
  classical
  let l (a : A) := if h : ∃ b, a = m • b then h.choose else 0
  refine ⟨(f-g).map l, LocallyConstant.ext fun x => ?_⟩
  change f x - g x = m • l (f x - g x)
  have hx : ∃ b, f x - g x = m • b := h x
  dsimp only [l]; rw [_root_.dite_eq_left hx]
  exact hx.choose_spec

variable {D : Type*} [Category* D] {W : Pole ⥤ D}

lemma paid_some (a : Tone W v) : ∃ k, Paid k a := by
  let := PlaceOver.compactSpace v
  obtain ⟨k,hk⟩ := (a.range_finite.image (fun z => (Motion.exists_admits z).choose)).bddAbove
  exact ⟨k,fun x => ((Motion.exists_admits (a x)).choose_spec.mono
    (hk ⟨_,⟨x,rfl⟩,rfl⟩)).atFee _⟩

namespace Seat

variable {s t : ℝ} (S : Seat v s t) {r r' : ℝ} {k : Pole}

lemma source_wider (w) (hr : r' ≤ r) (z) :
    (S.source w r' z).CanMove 0 (S.source w r z) where
  sub := fun _ _ => trivial
  hi x _ := by simp [source_hi]
  lo x _ := by
    rw [source_lo, source_lo, Pole.zero_apply]
    rcases le_total z r with h|h
    · rw [max_eq_left h]; linarith [le_max_left r' z]
    · rw [max_eq_right h,max_eq_right (hr.trans h)]; linarith

variable [Preadditive D] (hW : Rect.Binary 0 W) {a b : Tone W w}

lemma play_wider (hf : S.Funds w r k) (ha : Paid k a) (hr : r' ≤ r) (z) :
    S.play hW r z a ≫ (Pane.band w r z).move (Pane.band w r' z) W =
      S.play hW r' z a := by
  rw [play, Category.assoc, Category.assoc,
    ← Pane.read_move_assoc hW (S.source_wider w hr z) (S.below w r' z),
    Pane.move_transport_assoc hW (S.source_wider w hr z) (ha.allows (S.move hf z)),
    Pane.transport_move hW _ (Pane.canMove_band w hr le_rfl)]
  · rfl
  · apply ha.allows
    simpa using (S.source_wider w hr z).trans (S.move hf z)


lemma play_congruent (hf : S.Funds w r k)
    (ha : Paid k a) (hb : Paid k b) (h : ∀ x, Congruent m (a x) (b x)) (z) :
    Congruent m (S.play hW r z a) (S.play hW r z b) := by
  obtain ⟨c,hc⟩ := congruent_of_local h
  obtain ⟨l,hl⟩ := paid_some c
  obtain ⟨B,hB⟩ := (S.P+l).finite_range.bddAbove
  let r' := min r (-B)
  have hr : r' ≤ r := min_le_left ..
  have hf' : S.Funds w r' l := fun x =>
    (hB (Set.mem_range_self x.lab)).trans (by linarith [show r' ≤ -B from min_le_right ..])
  refine ⟨S.play hW r' z c ≫ Pane.crop w W r' z r z,?_⟩
  rw [← Preadditive.nsmul_comp, ← S.play_nsmul hW hf' z hl, ← hc,
    ← S.play_sub hW hf z ha hb, ← S.play_wider hW hf (ha.sub hb) hr z,
    Category.assoc, move_crop hW w hr z, Category.comp_id]

variable {C : SectorRep} {R : Realization} [R.World] {t' : Trial}

/-- Play a column from a flight at a seat. -/
def column (a : C.ι → Notes R t') (hf : S.Funds arch r k) (ha : ∀ i, Paid k (a i)) :
    Stream C (R.sWire t'.x) ((Pane.band v s t).obj (R.sWire t'.x)) r where
  entry i z := S.play (R.binary_sWire t'.x) r z (a i)
  shorten i _ _ h := S.play_shorten _ hf (ha i) h


/-- Stream landing from Files. -/
lemma column_lift (a : C.ι → Notes R t') (hf : S.Funds arch r k) (ha : ∀ i, Paid k (a i))
    {Y l : Pole} {p : Nat.Primes} {n : ℕ} (hk : k ≤ l)
    (h : Files l (p.val ^ n) (C.G p n) a)
    (hY : High arch r Y) (hl : S.P + l ≤ Y) :
    ∃ w, (S.column (C := C) a hf ha).Lift Y p n w := by
  have hf' : S.Funds arch r l := fun x => (hl _).trans (hY x).le
  obtain ⟨op,hop,g⟩ := h
  have hb (j) : Paid l (fixed arch (op j)) := .fixed _ (hop j)
  have hex j : ∃ w, ∀ z, S.play (R.binary_sWire t'.x) r z (fixed arch (op j)) =
      w ≫ (archBand r z).read (R.sWire t'.x) Y := by
    obtain ⟨f,hf⟩ := hop j
    refine ⟨S.prescribe (R.binary_sWire _) ≫ f.app S.P Y hl, fun z => ?_⟩
    rw [← hf, Category.assoc, S.play_sat _ hf' z f hl (hY.below z).fits]
  choose w eq using hex
  refine ⟨w, fun z U M hM i => ?_⟩
  have hfA := (ha i).mono hk
  let c := scalar (R.sWire t'.x) (flag U)
  let d j := c * (fixed arch (op j))
  have hd j : Paid l (d j) := (hb j).weight _
  have hdx (x : PlaceOver arch) :
      Congruent (p.val ^ n) ((c * a i) x) ((∑ j, M i j • d j) x) := by
    have ev (f : C.ι → Notes R t') : (∑ j, f j) x = ∑ j, f j x :=
      map_sum (LocallyConstant.evalAddMonoidHom x) f _
    rw [ev, ← drip_eq, map_sum]
    change drip _ ((flag U x : ℤ) * a i x) =
        ∑ j, drip _ (M i j • ((flag U x : ℤ) * op j))
    by_cases hx : x ∈ U
    · simp only [flag_in hx, Int.cast_one,one_mul,map_zsmul]
      have hm : C.G p n (sector x) = (M.castInt _).transpose := by
        rw [hM x hx _ (here_sector x), Matrix.transpose_transpose]
      have he := congrFun (g x) i
      rw [hm] at he
      refine he.trans (Finset.sum_congr rfl fun j _ => ?_)
      change drip (p.val^n) (op j) * dye _ (p.val^n) (Int.cast (M i j)) = _
      rw [map_intCast, ← (Int.cast_commute ..).eq, zsmul_eq_mul]
    · simp [flag_out hx]
  have hcol := S.play_congruent (R.binary_sWire _) hf' (hfA.weight _)
    (Paid.sum fun j _ => (hd j).zsmul (M i j)) hdx z
  dsimp only [d,c] at hcol hd
  simp only [S.play_sum (R.binary_sWire _) hf' z (fun j => (hd j).zsmul (M i j)),
    S.play_zsmul (R.binary_sWire _) hf' z (hd _), ← S.play_mask (R.binary_sWire _) hf' z hfA,
    ← S.play_mask (R.binary_sWire _) hf' z (hb _),
    eq, Category.assoc] at hcol
  exact hcol

end Seat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
