module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreRect
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Grip
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Tray

/-!
# Pulse lattice laws

Work in the lattice of pebbles (Stone, finite length) to apply the pane/sieve
machinery, in particular to identify the max-scaled and sum tests and
move pullback to all the axes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer

open Studio

open RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {i j : ℕ} {d e : ℕ →₀ Pole K}

variable {D : Cadre K} {U : Coef}

lemma cut_stone (h : (D.rect U).Rect) (f : TimeGroup K → ℝ) :
    D.E.Stone (cut D U i j f d) := by
  let T := Tray.fromPlate _ h
  change D.E.Stone (T.showPlate.J i j (Fits f) d)
  rw [← T.jPlate]
  exact (sieve T.W i j (Fits f) d).stone

lemma crt (h : (D.rect U).Rect) {x y : Pole K} (hxy : x ⊓ y = 0)
    (hw : Pole.width x + Pole.width y ≤ D.b i + Pole.width (d i)) :
    D.X U (d - Finsupp.single i x) ⊔ D.X U (d - Finsupp.single i y) = D.X U d := by
  let T := Tray.fromPlate _ h
  exact congrArg Pebble.sub ((T.rectPlate.mpr h).crt (B := d) (i := i) hxy hw)

private lemma fits_iff {f : TimeGroup K → ℝ} {x y} :
    Fits f x y ↔ ∃ a b : Anchor K, 0 ≤ a ∧ 0 ≤ b ∧ x = Pole.anchor a ∧ y = Pole.anchor b ∧
      SumRect f a b := by
  unfold Fits SumRect
  simp only [TimeGroup.scale, Real.exp_neg, ← div_eq_inv_mul]

variable [HaveEdgeGeometry] {F G : Profile K}

-- As in RR.Rect.sieve_profile, without passing through a seam
lemma sieve_reads (h : (D.rect U).Rect) (ne : i ≠ j) (F : Profile K) :
    (D.rect U).J i j (Reads F) d = cut D U i j F d := by
  let T := Tray.fromPlate _ h
  change T.showPlate.J i j (Reads F) d = T.showPlate.J i j (Fits F) d
  rw [← T.jPlate, ← T.jPlate]
  apply congrArg Pebble.sub
  refine le_antisymm (le_sieve.mpr ⟨sieve_le, fun x y g => ?_⟩) (sieve_inc ?_)
  · obtain ⟨X, Y, hx, hy, rfl, rfl, s⟩ := fits_iff.mp g
    exact (T.rectPlate.mpr h).reads_hit ne hx hy s
  · rintro _ _ ⟨_, _, u, v, ⟨X, Y, hf, rfl, rfl⟩, uv, rfl, rfl⟩
    rw [← rake_eq, ← rake_eq]
    have tw := twinRect_iff.mpr hf
    exact fits_iff.mpr
      ⟨_, _, (rake_nn u tw.1).2, (rake_nn v tw.2.1).2, rfl, rfl, rake_sum tw uv.le⟩

-- As in RR.Rect.soak_sup
lemma cut_overlap (h : (D.rect U).Rect) (ne : i ≠ j) (cf : Continuous F) (cg : Continuous G) :
    cut D U i j F d ⊓ cut D U i j G d = cut D U i j (F ⊔ G : Profile K) d := by
  let T := Tray.fromPlate _ h
  have eqn (p : Profile K) :
      cut D U i j p d = (sieve T.W i j (Reads p) d).sub :=
    (sieve_reads h ne p).symm.trans (T.jPlate ..).symm
  rw [eqn, eqn, eqn]
  change (sieve T.W i j (Reads F) d ⊓ sieve T.W i j (Reads G) d).sub =
    (sieve T.W i j (Reads (F ⊔ G)) d).sub
  apply congrArg Pebble.sub
  refine le_antisymm (le_sieve.mpr ⟨inf_le_left.trans sieve_le, ?_⟩)
    (le_inf (sieve_inc fun _ _ h => h.mono le_sup_left)
      (sieve_inc fun _ _ h => h.mono le_sup_right))
  rintro _ _ ⟨_, _, s, t, ⟨X, Y, hmax, rfl, rfl⟩, st, rfl, rfl⟩
  rw [← rake_eq, ← rake_eq]
  refine (T.rectPlate.mpr h).tiles_scale ne (inf_le_left.trans sieve_le)
    ((HaveEdgeGeometry.geom K).sup cf cg (twinRect_iff.mpr hmax))
    ((le_self_add (b := t)).trans st.le) ((le_add_self (a := t)).trans st.le) ?_
  rintro x y _ _ hit
  rw [rake_eq, rake_eq]
  rcases hit with f | g
  · exact inf_le_left.trans (sieve_hit ((twinRect_iff.mp f).pairTest.reads st))
  · exact inf_le_right.trans (sieve_hit ((twinRect_iff.mp g).pairTest.reads st))

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K] {R : Rates K}

open Rectangular (duet)

omit [HaveEdgeGeometry] in
private lemma pull_sieve {E : Point} (T : Tray K E) (h : Price R.catalog.pulse T.t T.W)
    (ne : i ≠ j) (gen : Gentle F) (le : d ≤ e) :
    T.W d ⊓ sieve T.W i j (Reads F) e = sieve T.W i j (Reads F) d := by
  let q : Bool → Pole K := fun b => if b then e j - d j else e i - d i
  have nn : 0 ≤ q := by
    rintro (_|_)
    · exact sub_nonneg.mpr (le i)
    · exact sub_nonneg.mpr (le j)
  let c := d + duet i j q
  have ci : c i = e i := by simp [c, Rectangular.duet_left ne, q]
  have cj : c j = e j := by simp [c, Rectangular.duet_right ne, q]
  have each (k) : d k ≤ c k ∧ c k ≤ e k := by
    by_cases hi : k = i
    · rw [hi, ci]; exact ⟨le i, le_rfl⟩
    by_cases hj : k = j
    · rw [hj, cj]; exact ⟨le j, le_rfl⟩
    rw [show c k = d k by simp [c, Rectangular.duet_def, hi, hj]]
    exact ⟨le_rfl, le k⟩
  have dc : d ≤ c := fun k => (each k).1
  have ce : c ≤ e := fun k => (each k).2
  -- Spectator changes pull back by rectangular lattice theory
  have trace : T.W c ⊓ sieve T.W i j (Reads F) e = sieve T.W i j (Reads F) c :=
    h.toRect.sieve_trace ne ce (fun _ _ r => by
      rw [ci, cj, sub_self, sub_self]; exact ⟨inf_eq_left.mpr r.left, inf_eq_left.mpr r.right⟩)
  -- Pair width changes pull back by the profile law
  calc
    _ = T.W d ⊓ sieve T.W i j (Reads F) c := by
      rw [← trace, ← inf_assoc, inf_eq_left.mpr (h.toRect.mono dc)]
    _ = _ := h.pull ne gen nn

lemma cut_pull (h : (D.rect U).OK R.catalog.pulse) (ne : i ≠ j) (gen : Gentle F) :
    D.X U d ⊓ ideal D U i j F = cut D U i j F d := by
  have pull {a b : ℕ →₀ Pole K} (le : a ≤ b) :
      D.X U a ⊓ cut D U i j F b = cut D U i j F a := by
    let T := Tray.fromPlate _ h.toRect
    have eqn (a) : cut D U i j F a = (sieve T.W i j (Reads F) a).sub :=
      (sieve_reads h.toRect ne F).symm.trans (T.jPlate ..).symm
    rw [eqn, eqn]
    exact congrArg Pebble.sub (pull_sieve T (T.price h) ne gen le)
  have mono : Monotone (cut D U i j F) :=
    fun _ _ le => (pull le).ge.trans inf_le_right
  refine le_antisymm ?_ (le_inf inf_le_left (le_iSup _ d))
  rintro x ⟨hx, hx'⟩
  obtain ⟨e, he⟩ := (Submodule.mem_iSup_of_directed _ mono.directed_le).mp hx'
  rw [← pull (show d ≤ d ⊔ e from le_sup_left)]
  exact ⟨hx, mono le_sup_right he⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer
