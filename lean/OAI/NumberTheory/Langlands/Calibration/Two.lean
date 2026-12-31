module

public import OAI.NumberTheory.Langlands.Calibration.Wedge
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.Price.D

/-!
# From two calibrated floors to all floors

Integer shifts are available in either direction, and one can
interpolate by applying the wedge argument after such a shift.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory

variable {C : TriCat.{0}}

private lemma fix_sign {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : C.tri (-f) (-g)) : C.tri f g :=
  let i : Y ≅ Y := ⟨-𝟙 Y, -𝟙 Y, by simp, by simp⟩
  t.of_iso (.refl _) i (.refl _) (by simp [i]) (by simp [i])

public lemma TriShift.exact (s : TriShift C) : TriCat.Exact s.shift.untri := by
  intro _ _ _ f g t
  obtain ⟨_,t⟩ := s.extend (C.packMor f) (C.packMor g) t
  exact fix_sign (s.tri (s.rot (s.rot (s.rot t))))

private def iso {X Y : C} (e : X ≅ Y) : IsoA (C.pack X) (C.pack Y) :=
  ⟨C.packMor e.hom, C.packMor e.inv, congrArg C.packMor e.hom_inv_id,
    congrArg C.packMor e.inv_hom_id⟩

private lemma rafter (s : TriShift C) : s.shift.Rafter := by
  let F := s.shift.untri
  let : F.IsEquivalence := s.equiv
  refine ⟨fun X => ⟨C.pack (F.objPreimage (C.unpack X)), ⟨iso (F.objObjPreimageIso _)⟩⟩, ?_⟩

  intro X Y f
  obtain ⟨g,h⟩ := F.map_surjective (X := C.unpack X) (Y := C.unpack Y) f.untri
  refine ⟨X, aid X, C.packMor g, ?_, ?_⟩
  · rw [AF.map_aid]; exact (IsoA.refl _).hom_isIso
  · rw [AF.map_aid, Mor.aid_seq]; exact congrArg C.packMor h.symm

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Law.Calc]
  {S : ActionA C.ac A} {P : Price C} {p : ℝ}

public lemma periodic (r : Regular S) : Probe S (P.r p) ↔ Probe S (P.r (p+1)) := by
  obtain ⟨s⟩ := r.shift
  let F := s.shift.untri
  let : F.IsEquivalence := s.equiv
  have e : TriCat.Exact F := s.exact
  have m : S.Slide S e.af := ⟨s.move⟩
  constructor
  · intro h
    let E := F.asEquivalence
    let G := E.inverse
    have g : TriCat.Exact G :=
      fun _ _ _ _ _ t => e.reflect_tri (((TriCat.exact_id C).of_iso E.counitIso.symm) t)
    let i : AI (AF.id _) (e.af.seq g.af) := ⟨fun X => iso (E.unitIso.app (C.unpack X)),
      fun f => congrArg C.packMor (E.unit.naturality f.untri)⟩
    have n : S.Slide S g.af :=
      ((ActionA.Slide.refl S).iso i).unpre m (rafter s.toTriShift)
    have eq : P.r (p+1) = P.r p ∘ G.obj :=
      funext fun X => P.r_susp ((s.susp _).of_iso (.refl _) (E.counitIso.app X)) p
    rw [eq]
    exact h.pull g n

  · intro h
    have eq : P.r (p+1) ∘ F.obj = P.r p := funext fun X => P.r_susp (s.susp X) p
    rw [← eq]
    exact h.pull e m

open Real

omit [Law.Calc] in
private lemma trig (p b q : ℝ) (z : ℂ) :
    sin (π*(b-p)) * turnIm q z =
      sin (π*(b-q)) * turnIm p z - sin (π*(p-q)) * turnIm b z := by
  simp only [turnIm, Complex.mul_im, ray_re, ray_im, mul_neg, cos_neg, sin_neg, mul_sub, sin_sub]
  ring

omit [Law.Calc] in
private lemma pos {p b : ℝ} (l : p < b) (u : b < p+1) : 0 < sin (π*(b-p)) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith)) (by nlinarith [pi_pos])

variable [AllLengths A] [WedgeAPI A] {b q : ℝ}

private lemma mix (r : Regular S) (p1 : p < b) (p2 : b < p + 1)
    (q1 : q < p) (q2 : b < q + 1)
    (a : Probe S (P.r p)) (h : Probe S (P.r b)) : Probe S (P.r q) := by
  let k := sin (π*(p-q)) / sin (π*(b-q))
  let c := sin (π*(b-q)) / sin (π*(b-p))
  have h1 := pos p1 p2
  have h2 := pos (q1.trans p1) q2
  have h3 := pos q1 (by linarith)
  refine WedgeAPI.floor (Q := P) (q := q) (c := c) (b := b) r ?_ a
    (h.smul (show 0 ≤ k from (div_pos h3 h2).le))
  refine ⟨p1.le, p2.le, ⟨?_,?_⟩, ?_, fun _ t => P.high_mono t q1.le,
    fun _ t => P.high_mono t q2.le, div_pos h2 h1, ?_⟩

  · intro X t; simp [P.r_low (P.low_mono t p1.le)]
  · intro X t; simp [P.r_ge (P.high_ge t)]
  · intro X t
    simpa [P.r_low t.2] using P.r_nonneg p X
  · intro X
    rw [chi_smul, Pi.smul_apply, smul_eq_mul, h.chi_floor]
    dsimp only [c,k]
    field_simp
    linarith [trig p b q (P.Z X)]

public theorem two (r : Regular S) (l : p < b) (u : b < p+1)
    (hp : Probe S (P.r p)) (hb : Probe S (P.r b)) : Lit S P := by
  intro q
  have eq (n : ℤ) : Probe S (P.r q) ↔ Probe S (P.r (q+n)) :=
    TriCat.shift_ind (p := fun n => Probe S (P.r q) ↔ Probe S (P.r (q+n))) (by simp)
      (fun k => by rw [Int.cast_add, Int.cast_one, ← add_assoc, ← periodic r]) n
  let n := ⌊b-q⌋
  apply (eq n).mpr
  have hi : q + n ≤ b := by linarith [Int.floor_le (b-q)]
  have lo : b < q + n + 1 := by linarith [Int.lt_floor_add_one (b-q)]
  rcases hi.eq_or_lt with e|h
  · rwa [e]
  rcases lt_trichotomy (q+n) p with lt|e|gt
  · exact mix r l u lt lo hp hb
  · rwa [e]
  · exact mix r u (by linarith) h (by linarith) hb ((periodic r).mp hp)

end OAI.NumberTheory.Langlands.Calibration
