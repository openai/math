module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling.Rack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Row

import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! Binomial presentations, width cuts and universal disjointness. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace Radix

open CategoryTheory.Langlands
open Tiling

variable {R : Arith} (r : R.Radix) {s d : ℝ} {V W : R.C}

/- The binomial is generically invertible: use separation against a natural endomorphism
of the generic fiber. -/

lemma generic_a (hs : 0 ≤ s) : (R.η.map (r.a s)).IsIso := by
  rw [a,AF.map_seq]
  exact (R.η.map_isIso (IsoA.inv_isIso _)).seq (r.v.isIso_generic_step hs)

lemma generic_rise (hs : 0 ≤ s) (V : R.C) : (R.η.map (r.rise s V)).IsIso := by
  rw [rise,AF.map_seq]
  refine (R.η.map_isIso (IsoA.inv_isIso _)).seq
    (.of_seq_right ?_ (R.ηT.mul ..).hom_isIso)
  rw [← R.ηT.mul_nat,AF.map_aid]
  exact ((tRight _).map_isIso (r.generic_a hs)).seq (IsoA.hom_isIso _)

lemma generic_bin (hs : 0 ≤ s) {S : Mor V V} (h : Tiles S) :
    (R.η.map (r.bin s S)).IsIso := by
  let e X := (r.generic_rise hs X).iso
  have cancel (X) : (e X).inv ≫ₐ R.η.map (r.rise s X) = aid _ := (e X).inv_hom
  let u X := R.η.map (r.turn s X) ≫ₐ (e X).inv
  have z : (u V - R.η.map S).IsIso := by
    refine h.diff R.η u ?_
    intro X Y f
    apply (r.generic_rise hs Y).monic.cancel.mp
    unfold u
    rw [Mor.seq_assoc,Mor.seq_assoc,cancel,Mor.seq_aid]
    rw [← AF.map_seq,turn_nat,AF.map_seq]
    rw [Mor.seq_assoc,← R.η.map_seq f,rise_nat,AF.map_seq,Mor.seq_assoc,
      ← Mor.seq_assoc (e X).inv,cancel,Mor.aid_seq]
  have g := z.seq (r.generic_rise hs V)
  unfold u at g
  rw [Mor.sub_seq,Mor.seq_assoc,cancel,Mor.seq_aid,← AF.map_seq,← AF.map_sub] at g
  exact g

lemma bin_mono (hs : 0 ≤ s) [IsBundle V] {S : Mor V V} (h : Tiles S) :
    (r.bin s S).Monic :=
  (R.η_monic_iff _).mp (r.generic_bin hs h).monic

lemma present (hs : 0 ≤ s) [IsBundle V] {S : Mor V V} (h : Tiles S) :
    ∃ T : R.C, ∃ q : Mor (r.l s ⊗ₒ V) T, ShortExactA (r.bin s S) q :=
  ⟨_,_,r.bin_mono hs h,Mor.exact_range _,Sb.proj_epic _⟩

variable {r} {S : Mor V V} {t : Mor W W} {T : R.C} {q : Mor (r.l s ⊗ₒ V) T}

lemma tors_bin (e : ShortExactA (r.bin s S) q) : IsTorsion T := by
  have a := R.rk_exact e
  rw [rk_tensor] at a
  simpa [l,R.rk_eq_zero] using a.symm

lemma deg_bin (e : ShortExactA (r.bin s S) q) : R.deg T = s * R.rk V := by
  have a := R.deg_exact e
  rw [deg_tensor] at a
  simpa [l] using a.symm

variable (r) {n : ℕ} (a : Rack n S t)

/-- Digit row for a recut rack. -/
structure Strip (s d : ℝ) where
  page : Mor (r.l s ⊗ₒ V) (r.l d ⊗ₒ W)
  epi : page.Epic
  cell i : r.l s ◁ₐ a.col i ≫ₐ page = r.digit s d (i.val*s) ▷ₐ W

lemma exists_strip (hs : 0 ≤ s) (hd : ((n:ℝ)+1)*s = d) :
    Nonempty (r.Strip a s d) := by
  obtain ⟨f,h⟩ := (a.map (tLeft (r.l s))).desc
    (fun i => r.digit s d (i.val*s) ▷ₐ W)
  refine ⟨⟨f,?_,h⟩⟩
  let F := tRight W
  apply Mor.epic_of_cancel
  intro Z u v e
  apply ((R.rightExact_right W).map_epic (r.short_digits hs n hd).epic).cancel.mp
  apply (F.biproIso _).inv_epic.cancel.mp
  refine bipro.ext_out fun i => ?_
  rw [F.incl_biproIso_inv_seq,F.incl_biproIso_inv_seq,← Mor.seq_assoc,← F.map_seq,
    ← Mor.seq_assoc _ _ v,← F.map_seq,digits,bipro.incl_desc]
  change _ ▷ₐ W ≫ₐ _ = _ ▷ₐ W ≫ₐ _
  rw [← h,Mor.seq_assoc,e,Mor.seq_assoc]

variable {r} {a}

/-- Strip computes the binomial presentation in the new width. -/
lemma Strip.bin_cell (z : r.Strip a s d) (hs : 0 ≤ s) (hd : ((n:ℝ)+1)*s = d)
    (i : Fin (n+1)) :
    a.col i ≫ₐ r.bin s S ≫ₐ z.page =
    if i = Fin.last n then r.bin d t else 0 := by
  rw [bin,Mor.sub_seq,Mor.seq_sub,← Mor.seq_assoc,turn_nat,Mor.seq_assoc,z.cell]
  rw [Mor.seq_assoc S,← Mor.seq_assoc (a.col i)]
  have dig (j : Fin (n+1)) := r.map_digit (s := s) (t := d)
    (mul_nonneg (Nat.cast_nonneg j.val) hs) (by
      rw [← hd,add_mul,one_mul,add_comm]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hs) _)
  induction i using Fin.lastCases with
  | cast j =>
    rw [ite_eq_right (Fin.castSucc_ne_last j), a.advance,← Mor.seq_assoc (a.col _), rise_nat,
      Mor.seq_assoc _ _ z.page,z.cell,sub_eq_zero]
    have h : r.b s ≫ₐ r.digit s d (j.castSucc.val * s) = r.a s ≫ₐ r.digit s d (j.succ.val*s) := by
      apply R.unit.map_injective (r.v.lineBundle d)
      rw [Bundle.map_seq _ (r.v.lineBundle s),Bundle.map_seq _ (r.v.lineBundle s),
        r.map_b hs,r.map_a hs,dig,dig,Mor.aid_seq,← r.add]
      congr 1; simp; ring
    rw [rise,turn,Mor.seq_assoc,Mor.seq_assoc,← wr_seq,
      ← wr_seq,h]
  | last =>
    rw [ite_eq_left rfl,a.wrap,Mor.seq_assoc t,← Mor.seq_assoc (a.col _),rise_nat,
      Mor.seq_assoc _ _ z.page,z.cell,bin]
    have nn : 0 ≤ d := hd ▸ by positivity
    have first : r.a s ≫ₐ r.digit s d ((0 : Fin (n+1)).val * s) = r.a d := by
      apply R.unit.map_injective (r.v.lineBundle d)
      rw [Bundle.map_seq _ (r.v.lineBundle s),r.map_a hs,dig,r.map_a nn]; simp;rfl
    have last : r.b s ≫ₐ r.digit s d ((Fin.last n).val * s) = r.b d := by
      apply R.unit.map_injective (r.v.lineBundle d)
      rw [Bundle.map_seq _ (r.v.lineBundle s),r.map_b hs,dig,r.map_b nn,← r.add]
      congr 1; simp;linarith
    simp only [turn,rise,Mor.seq_assoc,← wr_seq,last,first]

lemma epi_fee {X Y : R.C} [IsTorsion X] {f : Mor X Y} (hf : f.Epic) :
    R.deg Y ≤ R.deg X ∧ (R.deg X = R.deg Y → f.IsIso) := by
  rw [R.deg_exact ⟨f.ker.incl_monic,f.exact_ker,hf⟩]
  have := IsTorsion.of_monic f.ker.incl_monic
  rw [add_eq_right]
  exact ⟨le_add_of_nonneg_left (R.deg_nonneg _), fun e =>
    (f.exact_ker.monic_iff.mpr ((R.deg_eq_zero.mp e).eq_from _)).isIso hf⟩

lemma Strip.cut (z : r.Strip a s d) (hs : 0 ≤ s) (hd : ((n:ℝ)+1)*s = d)
    (h : ShortExactA (r.bin s S) q) [IsBundle W] (tiled : Tiles t) :
    ∃ u : Mor (r.l d ⊗ₒ W) T, z.page ≫ₐ u = q ∧ ShortExactA (r.bin d t) u := by
  obtain ⟨T',u,k⟩ := r.present (s := d) (hd ▸ by positivity) tiled
  obtain ⟨e,g⟩ := h.epic.exists_desc (z.page ≫ₐ u) (by
    rw [← h.exact.range,Mor.range_le_ker_iff]
    refine a.ext_col (fun i => ?_)
    rw [Mor.seq_zero,← Mor.seq_assoc (r.bin _ _),← Mor.seq_assoc,z.bin_cell hs hd]
    split
    · exact k.exact.seq_eq_zero
    · rw [Mor.zero_seq])
  have he : e.Epic := Mor.Epic.of_seq (f := q) (by rw [g]; exact z.epi.seq k.epic)
  have := tors_bin h
  have iso : e.IsIso := by
    refine (epi_fee he).2 ?_
    have rk : R.rk V = (n+1 : ℝ) * R.rk W := (a.map R.η).mass
    rw [deg_bin h,deg_bin k,rk,← hd]; ring
  refine ⟨u ≫ₐ iso.iso.inv,?_,k.of_iso (.refl _) (.refl _) iso.iso.symm
    (by simp) (by simp)⟩
  rw [← Mor.seq_assoc,← g,Mor.seq_assoc]
  exact (congrArg (q ≫ₐ ·) iso.iso.hom_inv).trans (Mor.seq_aid _)

lemma fresh_bin (hs : 0 ≤ s) [IsBundle V] (tiled : Tiles₂ S)
    (h : ShortExactA (r.bin s S) q) : (Map.id R).IsFresh T := by
  have := tors_bin h
  refine ⟨this,?_⟩
  intro X _
  change IsZeroA (T ⊗ₒ X)
  apply R.deg_eq_zero.mp
  refine le_antisymm (all_mul_small (y := R.rk V * R.deg X) ?_) (R.deg_nonneg _)
  intro n
  obtain ⟨W,t,⟨a⟩,tile⟩ := tiled n
  obtain ⟨z⟩ := r.exists_strip a hs rfl
  have m : (a.col 0).Monic := Mor.Monic.of_seq (g := a.row 0) (by
    rw [a.orth,ite_eq_left rfl]; exact (Mor.IsIso.aid _).monic)
  have := IsBundle.of_monic m
  obtain ⟨u,-,k⟩ := z.cut hs rfl h tile
  refine le_trans (mul_le_mul_of_nonneg_left
    (epi_fee (f := u ▷ₐ X) ((R.rightExact_right X).map_epic k.epic)).1 (by positivity)) ?_
  have rk : R.rk V = (n+1 : ℝ) * R.rk W := (a.map R.η).mass
  change (_ * R.deg ((_ ⊗ₒ W) ⊗ₒ X)) ≤ _
  rw [deg_tensor,rk,rk_tensor,IsTorsion.rk_eq X]
  simp [l,mul_assoc]

lemma Tiled.isFresh {r : R.Radix} (h : r.Tiled T) : (Map.id R).IsFresh T := by
  obtain ⟨V,S,p,q,e⟩ := h
  exact fresh_bin zero_le_one (p.map R.nObj) e

lemma slide (f : Mor (tUnit R.C) V) (X Y : R.C) :
    ((tLUnit X).inv ≫ₐ f ▷ₐ X) ▷ₐ Y ≫ₐ (tAssoc V X Y).hom =
      (tLUnit _).inv ≫ₐ f ▷ₐ (X ⊗ₒ Y) := by
  rw [wr_seq,Mor.seq_assoc,tAssoc_nat,tMap_aid,← Mor.seq_assoc]
  congr 1
  apply (tLUnit _).hom_monic.cancel.mp
  rw [Mor.seq_assoc,tAssoc_tLUnit,← wr_seq,IsoA.inv_hom,IsoA.inv_hom,tMap_aid]

lemma rise_slide (r : R.Radix) (s : ℝ) (X Y : R.C) :
    r.rise s X ▷ₐ Y ≫ₐ (tAssoc _ X Y).hom = r.rise s (X ⊗ₒ Y) := slide ..

lemma turn_slide (r : R.Radix) (s : ℝ) (X Y : R.C) :
    r.turn s X ▷ₐ Y ≫ₐ (tAssoc _ X Y).hom = r.turn s (X ⊗ₒ Y) := slide ..

lemma line_turn (r : R.Radix) (s : ℝ) (f : Mor (tUnit R.C) (r.l s)) (X : R.C) :
    (tLUnit _).inv ≫ₐ f ▷ₐ (r.l s ⊗ₒ X) =
      r.l s ◁ₐ ((tLUnit X).inv ≫ₐ f ▷ₐ X) := by
  let L := r.v.lineBundle s
  have e : (tLUnit _).inv ≫ₐ f ▷ₐ r.l s = (tRUnit _).inv ≫ₐ r.l s ◁ₐ f := by
    apply L.map_injective (L.tensor L)
    erw [Bundle.map_seq _ (R.unit.tensor L),Bundle.map_seq _ (L.tensor R.unit),
      Bundle.map_tLUnit_inv,Bundle.map_tRUnit_inv,Bundle.map_tensor,Bundle.map_tensor,Bundle.map_aid]
    let g : Mor (tUnit R.G) (tUnit R.G) := R.unit.map L f
    change (tLUnit (tUnit R.G)).inv ≫ₐ g ▷ₐ _ = (tRUnit (tUnit R.G)).inv ≫ₐ _ ◁ₐ g
    rw [tLUnit_tUnit,← tRUnit_inv_nat,← tLUnit_tUnit,tLUnit_inv_nat]
  rw [← slide,e,wr_seq,Mor.seq_assoc,tAssoc_nat,← Mor.seq_assoc,wl_seq]
  congr 1
  apply ((tLeft (r.l s)).map_isIso (tLUnit X).hom_isIso).monic.cancel.mp
  change _ ≫ₐ r.l s ◁ₐ (tLUnit X).hom = _ ≫ₐ r.l s ◁ₐ (tLUnit X).hom
  rw [Mor.seq_assoc,tTriangle,← wr_seq,← wl_seq,IsoA.inv_hom,IsoA.inv_hom,tMap_aid]

lemma rise_fresh (r : R.Radix) (hs : 0 ≤ s) (h : (Map.id R).IsFresh T) :
    (r.rise s T).IsIso := by
  have := h.toIsTorsion
  have m := (R.η_monic_iff _).mp (r.generic_a hs).monic
  have := (R.torsion_coker_iff m).mpr (by simp [l])
  have z := (h.zero_tensor (r.a s).range.quot)
  have e : (r.rise s T).Epic := (tLUnit _).inv_epic.seq
    ((R.rightExact_right T (r.a s).exact_range
      (r.a s).range.proj_epic).1.epic_iff.mpr (((z.of_iso (tBraid ..))).eq_to _))
  apply (epi_fee e).2
  simp [deg_tensor,l]

/-- Action of the shift on the quotient. -/
lemma bin_phase (hs : 0 ≤ s) (h : (Map.id R).IsFresh T)
    (e : ShortExactA (r.bin s S) q) :
    ∃ c : Mor T T, q ≫ₐ c = r.l s ◁ₐ S ≫ₐ q ∧
      (∀ x : Mor T T, c ≫ₐ x = x ≫ₐ c) ∧ c ≫ₐ r.rise s T = r.turn s T := by
  let i := (r.rise_fresh hs h).iso
  let c := r.turn s T ≫ₐ i.inv
  have m : (r.rise s T).Monic := i.hom_monic
  have b : c ≫ₐ r.rise s T = r.turn s T := by
    change (_ ≫ₐ i.inv) ≫ₐ i.hom = _; simp
  refine ⟨c,m.cancel.mp ?_,fun x => m.cancel.mp ?_,b⟩
  · have zero := e.exact.seq_eq_zero
    rw [bin,Mor.sub_seq,sub_eq_zero] at zero
    rw [Mor.seq_assoc,b,turn_nat,Mor.seq_assoc,rise_nat]
    rw [show r.turn s (r.l s ⊗ₒ V) = _ ◁ₐ r.turn s V from r.line_turn ..,
      show r.rise s (r.l s ⊗ₒ V) = _ ◁ₐ r.rise s V from r.line_turn ..]
    rw [← wl_seq,← wl_seq,← wl_seq,zero,Mor.seq_assoc]
  · rw [Mor.seq_assoc,rise_nat,← Mor.seq_assoc,b,← turn_nat,Mor.seq_assoc,b]
