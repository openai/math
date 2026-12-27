module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom

/-!
# Structural API for realizations of diagrams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

variable {D E : Dia (QP R)} {k : ℤ}

section

namespace Rzn.Hom

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
  {X : Rzn V} {Y : Rzn W} {f : V →ₗ[ℚ] W}

theorem of_seat {b : R →+* Qbar} (h : X.Hom Y f (seat b)) :
    X.Hom Y f := h.mono (nhds_le_seat b)

theorem of_rat {b : ℚ →+* Qbar} (h : X.Hom Y f (seat b)) :
    X.Hom Y f ⊤ := h.mono (by simp)

end Rzn.Hom

end

namespace Dia

variable (D) (b : R →+* Qbar)

theorem realizeN_rationalF (i) : (D.realizeN b i).RationalF :=
  (D.graded_realize b).rationalF (D.realize_rationalF b) i

theorem realizeN_acts_fixer (i) : (D.realizeN b i).Acts (fixer b) :=
  (D.graded_realize b).acts (D.realize_acts_fixer b) i

variable {l : Filter (GalAbs ℚ)}

theorem hom_sliceIn (i) :
    (D.realizeN b i).Hom (D.realize b)
      (((D.pt (arch b)).B ℚ).sliceIn ℚ i) l :=
  (D.graded_realize b).hom_in i

theorem hom_sliceProj (i) :
    (D.realize b).Hom (D.realizeN b i)
      (((D.pt (arch b)).B ℚ).sliceProjLinear ℚ i) l :=
  (D.graded_realize b).hom_proj i

theorem hom_bc_seatN (a : R →+* S) (t : S →+* Qbar) (i) :
    (D.realizeN (t.comp a) i).Hom ((D.bc a).realizeN t i)
      LinearMap.id (seat t) :=
  (D.hom_bc_seat a t).slice_id (D.graded_realize _) ((D.bc a).graded_realize _) i

theorem isRealOp_conjN (hb : (starRingEnd ℂ).comp (arch b) = arch b) (i) :
    (D.realizeN b i).IsRealOp (((D.ptConj hb).hom.B ℚ).sliceQ i) :=
  (D.graded_realize b).isRealOp (D.isRealOp_conj b hb) i

variable {D}

theorem Hom.hom_seat_sliceMap (f : D.Hom E k) (b : R →+* Qbar)
    (i j : ℤ) (h : i+k=j) :
    (E.realizeN b i).Hom (D.realizeN b j)
      (((f.pt (arch b)).B ℚ).sliceMapQ i j h) (seat b) :=
  (f.hom_seat b).sliceMapQ (E.graded_realize _) (D.graded_realize _) _ _ _

theorem Hom.hom_seat_slice (f : D ⟶ᵈ E) (b : R →+* Qbar) (i) :
    (E.realizeN b i).Hom (D.realizeN b i)
      (((f.pt (arch b)).B ℚ).sliceQ i) (seat b) :=
  (f.hom_seat b).sliceQ (E.graded_realize _) (D.graded_realize _) i

variable (D)

theorem bar_realizeN (i) :
    (D.realizeN b i).H.Into (D.realizeN b i).H.swap
      (changeV (starRingEnd ℂ)) := by
  have h := D.hom_sliceIn (l := ⊤) b i
  have inj := ((D.pt (arch b)).B ℚ).sliceIn_injective ℚ i
  have H := D.bar_realize b
  constructor
  · intro j x hx
    exact (h.mem_W inj j _).mp (by
      rw [←changeV_baseChange]; exact H.w j (h.mh.w j hx))
  · intro j x hx
    exact (h.mem_G inj j _).mp (by
      rw [←changeV_baseChange]; exact H.f j (h.mh.f j hx))
  · intro j x hx
    exact (h.mem_F inj j _).mp (by
      rw [←changeV_baseChange]; exact H.g j (h.mh.g j hx))

section

variable (D : Dia (QP ℚ)) (b : ℚ →+* Qbar)

theorem realize_acts : (D.realize b).Acts ⊤ := by
  rw [←fixer_rat b]
  exact D.realize_acts_fixer b

theorem realizeN_acts (i) : (D.realizeN b i).Acts ⊤ :=
  (D.graded_realize b).acts (D.realize_acts b) i

theorem realize_realGood : (D.realize b).RealGood :=
  ⟨_,D.isRealOp_conj b (Subsingleton.elim ..)⟩

theorem realizeN_realGood (i) : (D.realizeN b i).RealGood :=
  (D.graded_realize b).realGood (D.realize_realGood b) i

end

end Dia

namespace QP

variable (X : QP R) (b : R →+* Qbar) {l : Filter (GalAbs ℚ)}

theorem graded_realize : (X.realize b).Graded :=
  (Dia.of X).graded_realize b

theorem realizeN_eq (i) : X.realizeN b i = (X.graded_realize b).slice i := rfl

theorem realize_rationalF : (X.realize b).RationalF :=
  (Dia.of X).realize_rationalF b

theorem realize_acts_fixer : (X.realize b).Acts (fixer b) :=
  (Dia.of X).realize_acts_fixer b

theorem bar_realize :
    (X.realize b).H.Into (X.realize b).H.swap
      (changeV (starRingEnd ℂ)) :=
  (Dia.of X).bar_realize b

theorem hom_bc_seat (a : R →+* S) (t : S →+* Qbar) :
    (X.realize (t.comp a)).Hom ((X.bc a).realize t)
      LinearMap.id (seat t) :=
  (Dia.of X).hom_bc_seat a t

theorem Hom.hom_seat {X Y : QP R} (f : X ⟶ Y) (b : R →+* Qbar) :
    (Y.realize b).Hom (X.realize b)
      (bPull (f.pt (arch b)).hom.continuous ℚ).overQ (seat b) :=
  (Dia.ofHom f).hom_seat b

theorem isRealOp_conj (hb : (starRingEnd ℂ).comp (arch b) = arch b) :
    (X.realize b).IsRealOp
      (bPull ((ptConj hb).hom.app X).hom.continuous ℚ).overQ :=
  (Dia.of X).isRealOp_conj b hb

theorem realizeN_rationalF (i) : (X.realizeN b i).RationalF :=
  (X.graded_realize b).rationalF (X.realize_rationalF b) i

theorem realizeN_acts_fixer (i) : (X.realizeN b i).Acts (fixer b) :=
  (X.graded_realize b).acts (X.realize_acts_fixer b) i

theorem hom_sliceIn (i) :
    (X.realizeN b i).Hom (X.realize b)
      ((Betti (X.pt (arch b)) ℚ).sliceIn ℚ i) l :=
  (X.graded_realize b).hom_in i

theorem hom_sliceProj (i) :
    (X.realize b).Hom (X.realizeN b i)
      ((Betti (X.pt (arch b)) ℚ).sliceProjLinear ℚ i) l :=
  (X.graded_realize b).hom_proj i

theorem hom_bc_seatN (a : R →+* S) (t : S →+* Qbar) (i) :
    (X.realizeN (t.comp a) i).Hom ((X.bc a).realizeN t i)
      LinearMap.id (seat t) :=
  (X.hom_bc_seat a t).slice_id (X.graded_realize _) ((X.bc a).graded_realize _) i

theorem isRealOp_conjN (hb : (starRingEnd ℂ).comp (arch b) = arch b) (i) :
    (X.realizeN b i).IsRealOp ((bPull ((ptConj hb).hom.app X).hom.continuous ℚ).sliceQ i) :=
  (X.graded_realize b).isRealOp (X.isRealOp_conj b hb) i

theorem Hom.hom_seat_slice {X Y : QP R} (f : X ⟶ Y) (b : R →+* Qbar) (i) :
    (Y.realizeN b i).Hom (X.realizeN b i)
      ((bPull (f.pt (arch b)).hom.continuous ℚ).sliceQ i) (seat b) :=
  (f.hom_seat b).sliceQ (Y.graded_realize _) (X.graded_realize _) i

theorem bar_realizeN (i) :
    (X.realizeN b i).H.Into (X.realizeN b i).H.swap
      (changeV (starRingEnd ℂ)) := by
  exact (Dia.of X).bar_realizeN b i

section

variable (X : QP ℚ) (b : ℚ →+* Qbar)

theorem realize_acts : (X.realize b).Acts ⊤ := by
  rw [←fixer_rat b]
  exact X.realize_acts_fixer b

theorem realizeN_acts (i) : (X.realizeN b i).Acts ⊤ :=
  (X.graded_realize b).acts (X.realize_acts b) i

theorem realize_realGood : (X.realize b).RealGood :=
  ⟨_,X.isRealOp_conj b (Subsingleton.elim ..)⟩

theorem realizeN_realGood (i) : (X.realizeN b i).RealGood :=
  (X.graded_realize b).realGood (X.realize_realGood b) i

end


end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
