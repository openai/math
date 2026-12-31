module

import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel

/-!
# Equation lift criterion for jet matrices

Isolate the fiber-transfer argument (`Existence`) for a
general monic polynomial, to cover the literal manuscript charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel

open Study Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)

/-- Algebraic-coefficient lift within 1/2 of stage N. -/
def EqLift (F : Polynomial K[X]) (N : ℕ) (P : Panel p) : Prop :=
  P.F.natDegree = F.natDegree ∧
    ∀ i j, dist ((P.F.coeff i).coeff j) (((F.coeff i).coeff j).val N) ≤ 1 / 2

/-- The fibers over z and its Nth sharp match up by proximity of
the second coordinates. Upstairs the entire fiber is in the panel. -/
def EqMatch (F : Polynomial K[X]) (N : ℕ) (P : Panel p) (z : K) : Prop :=
  (∀ u, (baseEval F z).eval u = 0 →
    ∃! v, (baseEval P.F (z.val N)).eval v = 0 ∧ dist v (u.val N) ≤ 3/4) ∧
  (∀ v, (baseEval P.F (z.val N)).eval v = 0 →
    (∃! u, (baseEval F z).eval u = 0 ∧ dist v (u.val N) ≤ 3/4) ∧
    ∃ x : P.Pt, x.z = z.val N ∧ x.u = v)

lemma exists_eqLift (F : Polynomial K[X]) (hm : F.Monic)
    (hc : ∀ i j, ‖(F.coeff i).coeff j‖ ≤ 1) (N : ℕ) :
    ∃ P, EqLift F N P := by
  obtain ⟨G,g,h⟩ := Bridge₂.lift N hc
  exact ⟨⟨G,(h hm).1,fun i j => (g.coeff i j).norm',g.alg⟩,
    (h hm).2,fun i j => (g.coeff i j).dist⟩

lemma eventually_eqMatch (F : Polynomial K[X]) (hm : F.Monic)
    (hc : ∀ i j, ‖(F.coeff i).coeff j‖ ≤ 1) (c : ℝ) (pos : 0 < c) :
    ∀ᶠ N in atTop, ∀ P, EqLift F N P → ∀ z, ‖z‖ ≤ 1 →
      (∀ u, (baseEval F z).eval u = 0 →
        c ≤ ‖(derivative (baseEval F z)).eval u‖) → EqMatch F N P z := by
  have : ∀ᶠ N in atTop, 9/10 < sheetScale p N c :=
    (tendsto_sheetScale pos).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [this] with N hn P hp z hz hd
  have norm {u} (hu : (baseEval F z).eval u = 0) : ‖u‖ ≤ 1 :=
    (PolyBound₂.base hc hz).root (hm.map _) hu
  have start {u} (hu : (baseEval F z).eval u = 0) :
      HenselData (baseEval P.F (z.val N)) (u.val N) (9/10) (3/4) := by
    have bz := Bridge.val (N := N) hz
    have bu := Bridge.val (N := N) (norm hu)
    have b : Bridge₂ N F P.F := ⟨fun i j => ⟨hc i j,hp.2 i j⟩,P.alg⟩
    refine ⟨fun i => (b.base bz i).norm',bu.norm',by norm_num,by norm_num,?_,?_⟩
    · have low := hn.le.trans ((scale_le pos.le (norm_nonneg _)).mpr (hd u hu))
      rw [sheetScale_val] at low
      exact low.trans_eq (Ultra.norm_eq
        ((b.deriv bz bu).dist.trans_lt (lt_of_lt_of_le (by norm_num) low))).symm
    · have h := (bu.eval (b.base bz)).dist
      rw [hu] at h
      simpa using h.trans (show (1 : ℝ)/2 ≤ 3/4*(9/10) by norm_num)
  constructor
  · intro u hu
    exact ⟨_,⟨(start hu).equation,(start hu).close⟩,fun _ h => (start hu).unique h.2 h.1⟩
  have uniq {u t} (hu : (baseEval F z).eval u = 0) (ht : (baseEval F z).eval t = 0)
      {v : Cp p} (a : dist v (u.val N) ≤ 3/4) (b : dist v (t.val N) ≤ 3/4) : u = t := by
    by_contra ne
    have sep := (hd _ ht).trans ((PolyBound₂.base hc hz).sep (hm.map _) hu ht ne)
    have h := (hn.le.trans ((scale_le pos.le dist_nonneg).mpr sep)).trans (le_max_left _ (3/4))
    rw [← dist_capped (norm hu) (norm ht) a b,dist_self] at h
    norm_num at h
  intro v hv
  obtain ⟨r,inj,hr⟩ := roots_enum (hm.map _).ne_zero (hm.natDegree_map _)
    (fun u hu => norm_pos_iff.mp (pos.trans_le (hd u hu)))
  have injective : Function.Injective (fun i =>
      hensel (baseEval P.F (z.val N)) ((r i).val N)) := fun i j h => inj
    (uniq (hr i) (hr j) (start (hr i)).close
      (by dsimp only at h; rw [h]; exact (start (hr j)).close))
  obtain ⟨i,rfl⟩ := roots_exhaust (P.monic.map _).ne_zero
    ((P.monic.natDegree_map _).trans hp.1) injective (fun i => (start (hr i)).equation) hv
  have s := start (hr i)
  exact ⟨⟨_,⟨hr i,s.close⟩,fun _ h => uniq h.1 (hr i) h.2 s.close⟩,
    ⟨_,_,val_one.mpr hz,s.norm_le_of_dist s.close,hv,
      s.deriv.trans_eq (s.norm_deriv s.close).symm⟩,rfl,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel
