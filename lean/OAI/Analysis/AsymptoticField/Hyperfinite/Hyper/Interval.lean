module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Basic

/-!
# Time variables on the ultrapower

Numerals, intervals in hypertime and projection to Col intervals.

`transfer` on scientific literals can leave the induced coercions through
nontrivial instances (e.g., numeral cast via nonnegative rationals and
pointwise ops in functions). Rewrite a hyperreal literal with
`← Hyper.std_ofScientific` (or similar) before transferring.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite.Hyper

section

open OfScientific

theorem std_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    std (ofScientific m s e : ℝ) = ofScientific m s e := by
  let F : ℝ →+* Hyper ℝ := (Filter.Germ.coeRingHom _).comp (Pi.constRingHom _ _)
  simpa only [Rat.cast_ofScientific] using! map_ratCast F (ofScientific m s e)

variable [Scale]

theorem projectsTo_natCast (n : ℕ) : (n : Hyper ℝ).ProjectsTo n :=
  projectsTo_mk.mpr (Represents.natCast n)

theorem projectsTo_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Hyper ℝ).ProjectsTo (ofNat(n)) := by
  exact projectsTo_natCast _

theorem moderate_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Hyper ℝ).Moderate :=
  (projectsTo_ofNat n).moderate

theorem col_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Hyper ℝ).col = ofNat(n) :=
  (projectsTo_ofNat n).col

theorem projectsTo_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    (ofScientific m s e : Hyper ℝ).ProjectsTo (ofScientific m s e) := by
  rw [← std_ofScientific]
  exact projectsTo_mk.mpr (Represents.ofScientific ..)

theorem moderate_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    (ofScientific m s e : Hyper ℝ).Moderate :=
  (projectsTo_ofScientific m s e).moderate

theorem col_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    (ofScientific m s e : Hyper ℝ).col = ofScientific m s e :=
  (projectsTo_ofScientific m s e).col

end

/-! ## Intervals -/

section

open Set

variable [Scale] {x y z : Hyper ℝ} {a b : 𝓡}

theorem ProjectsTo.min (hx : x.ProjectsTo a) (hy : y.ProjectsTo b) :
    (min x y).ProjectsTo (min a b) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h, min_eq_left (hx.le hy h)]
  · rwa [min_eq_right h, min_eq_right (hy.le hx h)]

theorem ProjectsTo.max (hx : x.ProjectsTo a) (hy : y.ProjectsTo b) :
    (max x y).ProjectsTo (max a b) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h, max_eq_right (hx.le hy h)]
  · rwa [max_eq_left h, max_eq_left (hy.le hx h)]

theorem ProjectsTo.exists_Icc (hx : x.ProjectsTo a) (hy : y.ProjectsTo b)
    (h : x ≤ y) {c} (hc : c ∈ Icc a b) : ∃ z ∈ Icc x y, z.col = c := by
  obtain ⟨z, hz⟩ := exists_projectsTo c
  refine ⟨Max.max x (Min.min z y), ⟨le_max_left .., max_le h (min_le_right ..)⟩, ?_⟩
  rw [(hx.max (hz.min hy)).col, min_eq_left hc.2, max_eq_right hc.1]

namespace Moderate

theorem min (hx : x.Moderate) (hy : y.Moderate) : (min x y).Moderate :=
  (hx.represents.min hy.represents).moderate

theorem max (hx : x.Moderate) (hy : y.Moderate) : (max x y).Moderate :=
  (hx.represents.max hy.represents).moderate

theorem col_min (hx : x.Moderate) (hy : y.Moderate) :
    col (Min.min x y) = Min.min x.col y.col := (hx.represents.min hy.represents).col

theorem col_max (hx : x.Moderate) (hy : y.Moderate) :
    col (Max.max x y) = Max.max x.col y.col := (hx.represents.max hy.represents).col

theorem between (hx : x.Moderate) (hy : y.Moderate) (hxz : x ≤ z) (hzy : z ≤ y) :
    z.Moderate := by
  rcases le_total 0 z with h | h
  · exact hy.of_le h hzy
  · exact hx.of_abs_le (by rwa [abs_of_nonpos h, abs_of_nonpos (hxz.trans h), neg_le_neg_iff])

theorem of_mem_uIcc (hx : x.Moderate) (hy : y.Moderate) (hz : z ∈ uIcc x y) :
    z.Moderate :=
  (hx.min hy).between (hx.max hy) hz.1 hz.2

theorem col_mem_uIcc (hx : x.Moderate) (hy : y.Moderate) (hz : z ∈ uIcc x y) :
    z.col ∈ uIcc x.col y.col := by
  rw [uIcc, ← hx.col_min hy, ← hx.col_max hy]
  have h := hx.of_mem_uIcc hy hz
  exact ⟨(hx.min hy).col_le h hz.1, h.col_le (hx.max hy) hz.2⟩

theorem image_col_uIcc (hx : x.Moderate) (hy : y.Moderate) :
    col '' uIcc x y = uIcc x.col y.col := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ => hx.col_mem_uIcc hy) fun c hc => ?_
  exact (hx.represents.min hy.represents).exists_Icc (hx.represents.max hy.represents)
    (min_le_max ..) hc

end Moderate

/-- Hypertimes with Col value in the given set. -/
def colRange (s : Set 𝓡) : Set (Hyper ℝ) := {t | t.Moderate ∧ t.col ∈ s}

theorem ProjectsTo.mem_colRange (hx : x.ProjectsTo a) {s} (ha : a ∈ s) :
    x ∈ colRange s := ⟨hx.moderate, hx.col.symm ▸ ha⟩

theorem image_colRange (s) : col '' colRange s = s := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h => h.2) fun a ha => ?_
  obtain ⟨x, hx⟩ := exists_projectsTo a
  exact ⟨x, hx.mem_colRange ha, hx.col⟩

theorem ordConnected_colRange {s : Set 𝓡} (hs : s.OrdConnected) :
    (colRange s).OrdConnected := by
  constructor
  intro x hx y hy z hz
  exact ⟨hx.1.between hy.1 hz.1 hz.2,
    hs.uIcc_subset hx.2 hy.2 (hx.1.col_mem_uIcc hy.1 (Icc_subset_uIcc hz))⟩

open Classical in
/-- Hyper time projected to the Col segment. -/
def clipCol (a b : 𝓡) (t : Hyper ℝ) : 𝓡 :=
  if t.Moderate then min (max a b) (max (min a b) t.col)
  else if t ≤ 0 then min a b else max a b

theorem clipCol_mem (a b : 𝓡) (t : Hyper ℝ) : clipCol a b t ∈ uIcc a b := by
  unfold clipCol
  split
  · exact ⟨le_min (min_le_max ..) (le_max_left ..), min_le_left ..⟩
  · split
    · exact ⟨le_rfl, min_le_max ..⟩
    · exact ⟨min_le_max .., le_rfl⟩

theorem clipCol_eq {t} (h : t ∈ colRange (uIcc a b)) : clipCol a b t = t.col := by
  rw [clipCol, ite_eq_left h.1, max_eq_right h.2.1, min_eq_right h.2.2]

theorem ProjectsTo.clipCol (hx : x.ProjectsTo a) (hy : y.ProjectsTo b) (z : Hyper ℝ) :
    (Min.min (Max.max x y) (Max.max (Min.min x y) z)).ProjectsTo (clipCol a b z) := by
  unfold Hyper.clipCol
  split
  next hz => exact (hx.max hy).min ((hx.min hy).max hz.represents)
  next hz =>
    split
    next hz' =>
      have h : z ≤ Min.min x y :=
        not_lt.mp fun w => hz ((hx.min hy).moderate.between
          slow_zero.moderate w.le hz')
      rw [max_eq_left h, min_eq_right (min_le_max ..)]
      exact hx.min hy
    next hz' =>
      have h : Max.max x y ≤ z :=
        not_lt.mp fun w => hz ((hx.max hy).moderate.of_le (not_le.mp hz').le w.le)
      rw [min_eq_left (h.trans (le_max_right ..))]
      exact hx.max hy

theorem represents_clipCol {r s : RepresentativeSequence ℝ}
    (ha : Represents r a) (hb : Represents s b) (t : RepresentativeSequence ℝ) :
    Represents (fun i => min (max (r i) (s i)) (max (min (r i) (s i)) (t i)))
      (clipCol a b (mk t)) :=
  projectsTo_mk.mp ((projectsTo_mk.mpr ha).clipCol (projectsTo_mk.mpr hb) _)

theorem ni_clipCol : NearlyInternal (fun p : 𝓡 × 𝓡 × Hyper ℝ => clipCol p.1 p.2.1 p.2.2) := by
  refine ⟨fun i p => min (max p.1 p.2.1) (max (min p.1 p.2.1) p.2.2), ?_⟩
  intro p q _ hp
  have h : mk (fun i => (p i).2.2) = q.2.2 := hp.snd.snd
  dsimp only
  rw [← h]
  exact represents_clipCol hp.fst hp.snd.fst _

end

open Set
variable [Scale]

/-- Even with half-open hyper interval, we cover the closed Col interval. -/
theorem ProjectsTo.exists_Ico {a b : Hyper ℝ} {s t r : 𝓡}
    (ha : a.ProjectsTo s) (hb : b.ProjectsTo t)
    (h : s < t) (hr : r ∈ Icc s t) : ∃ v ∈ Ico a b, v.col = r := by
  obtain ⟨d, hp, hd⟩ := exists_pos_rapid
  have n : (mk d).ProjectsTo 0 :=
    projectsTo_mk.mpr (Represents.zero.congr_rapid (hd.sub Rapid.zero))
  have hu : (b - mk d).ProjectsTo t := sub_zero t ▸ hb.sub n
  have u : b - mk d < b := sub_lt_self _ (by transfer i; exact hp i)
  obtain ⟨v, hv, eq⟩ := ha.exists_Icc hu (ha.lt hu h).le hr
  exact ⟨v, ⟨hv.1, hv.2.trans_lt u⟩, eq⟩

end Hyperfinite.Hyper

end

end OAI.Analysis.AsymptoticField
