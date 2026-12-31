module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output
public import OAI.NumberTheory.Langlands.BlochKato.TP.Volume
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output.Motion
import Mathlib.RingTheory.Nilpotent.Basic
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.BandMass

/-!
# Output as measured budget
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]
    {F : Frame ι C} {charge : T → C} {b : T → Plain ι} {eqs : Set (Word T)} {bits : Prop}

theorem Frame.vol_nonneg (F : Frame ι C) (p : C) : 0 ≤ F.vol p :=
  Finset.prod_nonneg fun _ _ => le_max_right ..

theorem Frame.vol_nsmul (F : Frame ι C) (p : C) (n : ℕ) (_hn : 0 < n) :
    F.vol (n • p) = F.vol p * (n : ℝ) ^ Fintype.card ι := by
  simp only [Frame.vol, map_nsmul, nsmul_eq_mul]
  rw [mul_comm, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero]

variable (O : Output F charge eqs bits)

theorem Output.resonates : O.M.B.toSpectrum.Resonates O.E :=
  ⟨O.one,O.mul,O.cut_equivar⟩

theorem Output.isReduced : IsReduced O.X := by
  rw [isReduced_iff_pow_one_lt 2 (by decide)]
  simpa only [sq] using O.valid.reduced

theorem Output.finiteLength (cofinal : ∀ p, ∃ q, p ≤ F.j q) :
    O.M.B.FiniteLength O.E where
  stone := O.stone
  wire_compact I p := by
    have := O.resonates
    have e : (O.M.B.wire I p : Set O.X) = O.M.B.slice I '' O.M.B.box p :=
      Set.ext fun x => ⟨fun h => ⟨x,h.2,h.1⟩, by
        rintro ⟨y,hy,rfl⟩
        exact O.M.B.slice_mem_wire I hy⟩
    rw [e]
    exact (O.compact p).image (O.M.B.equiv_slice O.E I)
  wire_finite h p := by
    obtain ⟨q,hq⟩ := cofinal p
    refine ne_top_of_le_ne_top
      ((O.price_plain _ h q).trans_ne ENNReal.ofReal_ne_top) ?_
    exact O.E.h_mono (fun _ hx => ⟨hx.1,O.M.B.box_mono hq hx.2⟩) Set.Subset.rfl

theorem Output.Motion.volume [Nonempty ι] {O : Output F charge eqs bits} (h : O.Motion) :
    O.M.B.Volume O.E (Fintype.card ι) F.vol where
  nonneg := F.vol_nonneg
  wire_cost hi p := by
    rw [← bandMass_eq hi Fintype.card_pos]
    exact h.price hi p

variable (O : Output (Frame.plain ι) b eqs bits)

theorem Output.finiteLength_plain : O.M.B.FiniteLength O.E :=
  O.finiteLength (fun p => ⟨p,le_rfl⟩)

theorem Output.volume_plain [Nonempty ι] :
    O.M.B.Volume O.E (Fintype.card ι) (Frame.plain ι).vol where
  nonneg := (Frame.plain ι).vol_nonneg
  wire_cost hi p := by
    rw [← bandMass_eq hi Fintype.card_pos]
    exact O.price_plain _ hi p

theorem Output.radial_plain [Nonempty ι] (closed : O.M.B.Closed) :
    O.M.B.Radial O.E :=
  O.volume_plain.radial closed (Frame.plain ι).vol_nsmul

theorem ray_of_cuts {X : Type} [CommRing X] (B : Budget X C) {x : X} {q : C}
    (hx : B.cut 1 x = x)
    (cuts : ∀ b : ℝ, 0 < b → b ≤ 1 → B.cut b x ∈ B.box (b • q)) :
    x ∈ B.ray .unit q := by
  refine B.mem_family.mpr ⟨(B.mem_part_upto 1 one_pos).mpr hx, fun J le p hp => ?_⟩
  rw [← (B.below_slice J x).eq, ← B.slice_cut]
  exact B.box_mono (hp _ J.hi_mem) (B.slice_mem_wire J (cuts _ J.hi_pos le.2)).2

theorem Output.shimmers (O : Output F charge eqs True) (cofinal : ∀ p, ∃ q, p ≤ F.j q) :
    O.M.B.Shimmers := by
  intro d x hx
  obtain ⟨p,hp⟩ := cofinal d
  let q := (2 : ℝ) • (p ⊔ 0)
  have hq : 0 ≤ q := smul_nonneg (by norm_num) le_sup_right
  have hpq : p ≤ (1/2:ℝ) • q := by
    unfold q
    rw [smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul]
    exact le_sup_left
  obtain ⟨e,below,idem,slice,cuts⟩ := O.lift trivial p q hq hpq x
    ⟨hx.1,O.M.B.box_mono hp hx.2⟩
  exact ⟨_,Spectrum.Trunc.mk e below,Spectrum.Trunc.ext idem,ray_of_cuts O.M.B below cuts,slice⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
