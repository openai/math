module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps

/-! # Blowup: opening the entire phase sigma algebra at one prime -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (B : Surface G) (p : Nat.Primes)

def pushSideFn (x : B.Axis) : (B.corner p).Axis :=
  (B.corner p).table (fun q => Mask.push (B.m_le_corner p q) (B.depth q x)) (by
    refine (B.supp x).finite_toSet.subset fun q h => (B.mem_supp q x).mpr fun e => h ?_
    rw [e, map_zero])

theorem depth_pushSideFn (x q) : (B.corner p).depth q (B.pushSideFn p x) =
    Mask.push (B.m_le_corner p q) (B.depth q x) := depth_table ..

/-- Axis divisor pushforward to a corner. -/
def pushSide : LHom B.Axis (B.corner p).Axis where
  toFun := B.pushSideFn p
  map_add' _ _ := by apply axis_ext; intro; simp [depth_pushSideFn]
  map_smul' _ _ := by apply axis_ext; intro; simp [depth_pushSideFn]
  map_sup' _ _ := by apply axis_ext; intro; simp [depth_pushSideFn]
  map_inf' _ _ := by apply axis_ext; intro; simp [depth_pushSideFn]

@[simp] theorem depth_pushSide (x q) : (B.corner p).depth q (B.pushSide p x) =
    Mask.push (B.m_le_corner p q) (B.depth q x) := depth_pushSideFn ..

@[simp] theorem pushSide_prime (q x) : B.pushSide p (B.prime q x) =
    (B.corner p).prime q (Mask.push (B.m_le_corner p q) x) := by
  apply axis_ext; intro r
  by_cases h : r = q
  · subst r; simp
  · simp [h]

@[simp] theorem mass_pushSide (x) :
    (B.corner p).mass (B.pushSide p x) = B.mass x := by
  rw [← B.sum_depth x]; simp

theorem pushSide_exists_le (y : (B.corner p).Axis) : ∃ x, B.pushSide p x ≤ y := by
  choose c _ hc using fun q => ((B.corner p).depth q y).bounded
  rw [← (B.corner p).sum_depth y]
  refine ⟨∑ q ∈ (B.corner p).supp y, B.prime q (Mask.const (-c q)), ?_⟩
  rw [map_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [pushSide_prime]
  apply ((B.corner p).prime q).monotone
  rw [Mask.le_def]
  intro w
  simpa using (abs_le.mp (hc q w)).1

/-- Pushforward from divisor system to corner system. -/
def push : LHom B.D (B.corner p).D where
  toFun d := (B.corner p).make (B.age d) (fun i => B.pushSide p (B.side i d))
  map_add' _ _ := by apply extDiv <;> simp
  map_smul' _ _ := by apply extDiv <;> simp
  map_sup' _ _ := by apply extDiv <;> simp
  map_inf' _ _ := by apply extDiv <;> simp

@[simp] theorem push_age (d) : (B.corner p).age (B.push p d) = B.age d := age_make ..

@[simp] theorem push_side (i d) : (B.corner p).side i (B.push p d) =
    B.pushSide p (B.side i d) := side_make ..

@[simp] theorem push_rel (x) : B.push p (B.rel x) = (B.corner p).rel x := by
  apply extDiv <;> simp

@[simp] theorem push_axis (i x) :
    B.push p (B.axis i x) = (B.corner p).axis i (B.pushSide p x) := by
  apply extDiv
  · simp
  intro j; by_cases h : j = i <;> simp [h]

@[simp] theorem deg_push (d) : (B.corner p).D.deg (B.push p d) = B.D.deg d := by
  funext i; simp [deg_eq]

@[simp] theorem push_mem (d) : B.push p d ∈ (B.corner p).D.pr ↔ d ∈ B.D.pr := by
  simp [mem_pr]

/-- Principal pushforward (additive as required for family extensions). -/
def pushP : B.D.pr →+ (B.corner p).D.pr where
  toFun d := ⟨B.push p d, (B.push_mem p _).mpr d.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add ..)

@[simp] theorem coe_pushP (d) : (B.pushP p d : (B.corner p).D) = B.push p d := rfl

@[simp] theorem pushP_ax (i x) :
    B.pushP p (B.ax i x) = (B.corner p).ax i (B.pushSide p x) :=
  Subtype.ext (B.push_axis ..)

theorem pushP_mono : Monotone (B.pushP p) := fun _ _ h => (B.push p).monotone h

theorem pushP_exists_le (d : (B.corner p).D.pr) : ∃ x, B.pushP p x ≤ d := by
  choose a ha using fun i => B.pushSide_exists_le p ((B.corner p).side i d)
  have hm : B.make ((B.corner p).age d) a ∈ B.D.pr := by
    rw [mem_pr, age_make]
    exact ((B.corner p).mem_pr d).mp d.2
  refine ⟨⟨_, hm⟩, ((B.corner p).le_iff).mpr ⟨?_, fun i => ?_⟩⟩
  · simp
  · simpa using ha i

end OAI.NumberTheory.Langlands.BlochKato.Surface
