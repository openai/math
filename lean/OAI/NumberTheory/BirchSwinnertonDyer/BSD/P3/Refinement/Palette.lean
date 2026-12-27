module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Ink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Dye


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Refinement

noncomputable def ink {R : P2.Realization} [R.World]
    {z : ℝ} {c p : Nat.Primes} (_M : Refinement R z c p) :
    Ink R z c := by
  exact _M.dye.ink

variable {R : P2.Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

def pigments (n : ℕ) (s : Set (Axis z)) :
    Set (End (R.Wmod (c.val ^ n))) :=
  {x | x ∈ R.paletteMod _ (incl z '' s) ∨ x ∈ M.ink.gen n s}

private theorem pigments_mono {n : ℕ} : Monotone (M.pigments n) := by
  intro s t h x hx
  rcases hx with hx | hx
  · exact Or.inl ((R.paletteMod _).mono (Set.image_mono h) hx)
  · exact Or.inr (M.ink.mono h hx)

private theorem pigments_red {m n} (h : m ≤ n) {s x} (hx : x ∈ M.pigments n s) :
    R.red (pow_dvd_pow _ h) x ∈ M.pigments m s :=
  Or.imp (fun h' => R.red_finiteSupport _ h') (M.ink.red h) hx

private theorem pigments_reserve {n s x} (hx : x ∈ M.pigments n s) :
    x ∈ R.paletteMod _ (insert z (incl z '' s)) := by
  rcases hx with hx | hx
  · exact (R.paletteMod _).mono (Set.subset_insert _ _) hx
  · exact M.ink.reserve hx

omit [R.World] in
theorem disjoint_insert {s t : Set (Axis z)} (h : Disjoint s t) :
    Disjoint (incl z '' s) (insert z (incl z '' t)) := by
  refine Set.disjoint_insert_right.mpr ⟨?_, Set.disjoint_left.mpr ?_⟩
  · rintro ⟨x, _, hx⟩
    exact x.property hx
  · rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    cases (incl z).injective e
    exact Set.disjoint_left.mp h hx hy

private theorem pigments_commute {n s t} (h : Disjoint s t)
    {x y} (hx : x ∈ M.pigments n s) (hy : y ∈ M.pigments n t) :
    Commute x y := by
  rcases hx with hx | hx
  · exact (R.paletteMod _).commute (disjoint_insert h) _ hx _ (M.pigments_reserve hy)
  rcases hy with hy | hy
  · exact ((R.paletteMod _).commute (disjoint_insert h.symm) _ hy _ (M.ink.reserve hx)).symm
  exact M.ink.commute h _ hx _ hy

private def hull (n : ℕ) (s : Set (Axis z)) :=
  R.paletteMod (c.val ^ n) (insert z (incl z '' s)) ⊓
    Subring.centralizer (M.pigments n s).centralizer

private theorem hull_mono {n : ℕ} : Monotone (M.hull n) :=
  fun _ _ h => inf_le_inf
    ((R.paletteMod _).mono (Set.insert_subset_insert (Set.image_mono h)))
    (Subring.centralizer_le _ _ (Set.centralizer_subset (M.pigments_mono h)))

private theorem hull_of_pigment {n s x} (hx : x ∈ M.pigments n s) :
    x ∈ M.hull n s :=
  ⟨M.pigments_reserve hx, fun _ hg => (hg x hx).symm⟩

private theorem hull_commute {n s t} (h : Disjoint s t)
    {x y} (hx : x ∈ M.hull n s) (hy : y ∈ M.hull n t) :
    Commute x y := by
  refine hy.2 x ?_
  intro g hg
  exact hx.2 g (fun _ hw => (M.pigments_commute h hw hg).eq)

private def overHull (n : ℕ) (s : Set (Axis z)) :
    Subring (End (R.Wmod (c.val ^ n))) :=
  ⨅ m, ⨅ h : m ≤ n, (M.hull m s).comap (R.red (pow_dvd_pow _ h))

private theorem mem_overHull {n s x} :
    x ∈ M.overHull n s ↔
    ∀ m, ∀ h : m ≤ n, R.red (pow_dvd_pow _ h) x ∈ M.hull m s := by
  simp [overHull, Subring.mem_iInf]

private theorem overHull_le (n s) :
    M.overHull n s ≤ M.hull n s := by
  intro x hx
  simpa only [R.red_rfl] using (M.mem_overHull.mp hx n le_rfl)

/-- Supports of the refinement. -/
def palettePlus (n : ℕ) :
    Log.Support (Axis z) (End (R.Wmod (c.val ^ n))) where
  atSet := M.overHull n
  mono _ _ h := fun _ hx =>
    M.mem_overHull.mpr fun m k => M.hull_mono h (M.mem_overHull.mp hx m k)
  commute h _ hx _ hy :=
    M.hull_commute h (M.overHull_le _ _ hx) (M.overHull_le _ _ hy)

theorem palettePlus_eq (n : ℕ) (s : Set (Axis z)) :
    M.palettePlus n s =
      ⨅ m, ⨅ h : m ≤ n,
        (R.paletteMod (c.val ^ m) (insert z (incl z '' s)) ⊓
          Subring.centralizer (M.pigments m s).centralizer).comap
            (R.red (pow_dvd_pow _ h)) := by rfl

private theorem mem_plus {n s x} (hx : x ∈ M.pigments n s) :
    x ∈ M.palettePlus n s :=
  M.mem_overHull.mpr fun _ h => M.hull_of_pigment (M.pigments_red h hx)

theorem ink_mem {n s x} (hx : x ∈ M.ink.gen n s) : x ∈ M.palettePlus n s :=
  M.mem_plus (Or.inr hx)

theorem le_plus (n : ℕ) (s : Set (Axis z)) :
    R.paletteMod (c.val ^ n) (incl z '' s) ≤ M.palettePlus n s :=
  fun _ hx => M.mem_plus (Or.inl hx)

theorem plus_le (n : ℕ) (s : Set (Axis z)) :
    M.palettePlus n s ≤ R.paletteMod (c.val ^ n) (insert z (incl z '' s)) :=
  fun _ hx => (M.overHull_le _ _ hx).1

theorem red_mem {m n : ℕ} (h : m ≤ n) {s x} (hx : x ∈ M.palettePlus n s) :
    R.red (pow_dvd_pow _ h) x ∈ M.palettePlus m s := by
  refine M.mem_overHull.mpr fun k h' => ?_
  rw [R.red_red]
  exact M.mem_overHull.mp hx k (h'.trans h)

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
