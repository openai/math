module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Rate

/-!
# Shifting the reference budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {S : Type} {B : Budget R U}

variable [Module ℝ U] [AddCommGroup S] [Lattice S]

/-- Shift shape from B to B'. Assumes same spectrum, each B' wire amounting
to a B budget shifted by slope a. -/
def slide (X : Shape B S) (B' : Budget R U) (a : U) : Shape B' S where
  level I p t := X.family I (fun r => r • a + p) (fun _ => t)

theorem slide_level (X : Shape B S) (B' : Budget R U) (a : U) (I : Band) (p : U) (t : S) :
    (X.slide B' a).level I p t = X.family I (fun r => r • a + p) (fun _ => t) := rfl

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

abbrev shift (X : Shape B S) (hc : B.Closed) (a : U) : Shape (B.shift hc a) S :=
  X.slide _ a

abbrev backshift {hc : B.Closed} {a : U} (Y : Shape (B.shift hc a) S) : Shape B S :=
  Y.slide B (-a)

namespace Regular

variable [Module ℝ S] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]
variable {B' : Budget R U} {a : U} {X : Shape B S}

theorem slide (h : X.Regular) (hs : B'.toSpectrum = B.toSpectrum)
    (hw : ∀ I p, B'.wire I p = B.ribbon I a p) :
    (X.slide B' a).Regular where
  zero _ _ := (h.family_nonpos (fun _ _ => le_rfl) _).trans (hw ..).symm
  pos _ _ _ :=
    le_antisymm
      (h.family_mono le_rfl (fun _ _ => le_rfl) (fun _ _ => le_posPart _))
      (h.family_mono' le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl))
  mono hi hp ht := h.family_mono hi (fun _ _ => add_le_add le_rfl hp) (fun _ _ => ht)
  slice_mem _ hx := by
    rw [hs]
    exact h.slice_mem_family _ hx
  closed hd he hx := by
    rw [slide_level]
    apply h.family_closed hd he
    intro ε hε
    simpa only [slide_level, add_assoc] using hx ε hε
  mul := by
    intro I J _ _ _ _ _ _ hi hj hx hy
    exact h.mul_mem_family hi hj (I.lip_affine ..) (J.lip_affine ..)
      (I.lip_const _) (J.lip_const _)
      (fun _ _ _ _ => by rw [add_smul, add_add_add_comm])
      (fun _ _ _ _ => add_le_add (le_posPart _) (le_posPart _)) hx hy

theorem slide_family (h : X.Regular) (hs : B'.toSpectrum = B.toSpectrum)
    (a : U) (I : Band) (C : ℝ → U) (v : ℝ → S) :
    (X.slide B' a).family I C v = X.family I (fun r => r • a + C r) v := by
  apply le_antisymm
  · intro x hx
    refine h.of_short (hs ▸ hx.1) (add_nonneg (abs_nonneg a) (abs_nonneg a)) (e := 0) le_rfl ?_
    intro ε hε J hJ hj p t hp ht
    rw [smul_zero, sub_zero, smul_add]
    -- Sample at lower endpoint on short band.
    have hv := J.lipBound_smul a
    let q := p + ε • |a| - J.lo • a
    have hq r (hr : r ∈ J.range) : C r ≤ q := by
      dsimp only [q]
      rw [le_sub_iff_add_le]
      calc
        _ ≤ C r + (r • a + ε • |a|) :=
          add_le_add le_rfl (hv.small hj J.lo_mem hr)
        _ ≤ _ := by
          rw [← add_assoc, add_comm (C r)]
          exact add_le_add (hp r hr) le_rfl
    have := hx.2 J hJ q t hq ht
    rw [hs, slide_level] at this
    exact h.family_le_level (fun r hr => by
      refine (add_le_add (hv.small hj hr J.lo_mem) le_rfl).trans ?_
      dsimp only [q]
      rw [add_comm _ (_ - _), ← add_assoc, sub_add_cancel, add_assoc])
      (fun _ _ => le_posPart _) this
  · intro x hx
    refine ⟨hs.symm ▸ hx.1, fun J _ p t hp ht => ?_⟩
    rw [hs]
    exact h.family_mono' le_rfl (fun r hr => add_le_add le_rfl (hp r hr)) ht
      (h.slice_mem_family J hx)

theorem shift (h : X.Regular) (hc : B.Closed) (a : U) :
    (X.shift hc a).Regular :=
  h.slide rfl (B.shift_wire hc a)

theorem backshift {hc : B.Closed} {Y : Shape (B.shift hc a) S}
    (h : Y.Regular) : Y.backshift.Regular := by
  refine h.slide (B' := B) rfl (fun I p => ?_)
  change _ = (B.shift hc a).family I (fun r => r • -a + p)
  simpa only [smul_neg, add_neg_cancel, ← add_assoc, zero_add, Budget.family_const]
    using (B.shift_family hc a (I.lip_affine (-a) p)).symm

theorem shift_family (h : X.Regular) (hc : B.Closed)
    (a : U) (I : Band) (C : ℝ → U) (v : ℝ → S) :
    (X.shift hc a).family I C v = X.family I (fun r => r • a + C r) v :=
  h.slide_family (B' := B.shift hc a) rfl ..

theorem backshift_family {hc : B.Closed} {Y : Shape (B.shift hc a) S}
    (h : Y.Regular) (I : Band) (C : ℝ → U) (v : ℝ → S) :
    Y.backshift.family I C v = Y.family I (fun r => r • -a + C r) v :=
  h.slide_family (B' := B) rfl ..

theorem backshift_shift {hc : B.Closed} {Y : Shape (B.shift hc a) S}
    (h : Y.Regular) : Y.backshift.shift hc a = Y := by
  refine Shape.ext (funext fun I => funext fun p => funext fun t => ?_)
  rw [Shape.shift, slide_level, h.backshift_family]
  simp only [smul_neg, ← add_assoc, neg_add_cancel, zero_add, h.family_const]

theorem shift_backshift (h : X.Regular) (hc : B.Closed) (a : U) :
    (X.shift hc a).backshift = X := by
  refine Shape.ext (funext fun I => funext fun p => funext fun t => ?_)
  rw [Shape.backshift, slide_level, h.shift_family]
  simp only [smul_neg, ← add_assoc, add_neg_cancel, zero_add, h.family_const]

end Regular
end OAI.NumberTheory.Langlands.BlochKato.TP.Shape
