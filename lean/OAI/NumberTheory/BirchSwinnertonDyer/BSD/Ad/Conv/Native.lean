module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BAmbient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv.Thermal

/-!
Dial ignition holds in native environments. Probe at finite distance:
turning the dial is precisely thermal action, for score the sum-layout
branch tag at zero, and joint turning is product-score action up to
tensor permutation. Apply `thermal`. Pass to the limit in probe distance.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
open H Flat Set Filter Topology
open scoped Classical

section Finite
variable {A B I J : Type} {R : Rack I} {S : Rack J} {l : ℝ}

private lemma tag (R : Rack I) (S : Rack J) :
    ∃ f : (R.sum S).box.I → ℝ, (R.sum S).box.fmt.Local 0 f ∧
      (∀ i, f i ∈ Icc 0 1) ∧
      ∀ i, f ((R.sum S).code i) = Sum.elim (fun _ => 0) (fun _ => 1) i := by
  let t := R.stack S
  let F := (R.sum S).box.fmt
  refine ⟨fun j => if ∃ k, F.agrees 0 j (t.right k) then 1 else 0, ?_, ?_, ?_⟩
  · intro i j h
    have eq (k) : F.agrees 0 i k ↔ F.agrees 0 j k :=
      ⟨F.trans (F.symm h), F.trans h⟩
    simp only [eq]
  · intro i; beta_reduce; split <;> simp
  · rintro (i|i) <;> beta_reduce
    · rw [t.left_code, _root_.ite_eq_right]
      · rfl
      · rintro ⟨k, hk⟩
        exact t.disjoint _ _ (R.zero_mem_tags S) hk
    · rw [t.right_code, _root_.ite_eq_left]
      · rfl
      · exact ⟨_, F.refl ..⟩

variable [Finite A] [Finite B] {X X' : Matrix A I ℂ} {Y : Matrix B J ℂ}
variable {Z : Matrix (A × B) (I × J) ℂ}

private lemma nz_one (hne : X ≠ 0) (q : Base) : (R.tensor X q).NZ := by
  rw [Ten.nz_iff]
  contrapose! hne
  ext a i
  simpa using hne (a, R.code i)

private lemma action {r : R.box.I → ℝ}
    (h : ∀ a i, X' a i = scale l (r (R.code i)) * X a i) (q : Base) :
    hot l (R.tensor X q) (fun i => r i.2) = R.tensor X' q := by
  unfold hot
  change ((Box.leg q A).prod R.box).tensor _ = ((Box.leg q A).prod R.box).tensor _
  congr 1
  funext ⟨a, i⟩
  rw [Rack.tensor_val]
  by_cases e : i ∈ range R.code
  · obtain ⟨i, rfl⟩ := e
    simpa using (h a i).symm
  · simp [R.pad_of_not _ _ e]

private def actionPair {r : R.box.I → S.box.I → ℝ}
    (h : ∀ a b i j, Z (a,b) (i,j) = scale l (r (R.code i) (S.code j)) * (X a i * Y b j))
    (q : Base) :
    Ten.Iso (hot l (R.tensor X q * S.tensor Y q) (fun i => r i.1.2 i.2.2))
      ((R.prod S).tensor Z q) where
  toFun i := ((i.1.1,i.2.1),(i.1.2,i.2.2))
  invFun i := ((i.1.1,i.2.1),(i.1.2,i.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  agrees_iff := by
    rintro p ⟨⟨a,i⟩, b,j⟩ ⟨⟨a',i'⟩, b',j'⟩
    let F := R.box.fmt.agrees p i i'
    let G := S.box.fmt.agrees p j j'
    change (((q = p → (a,b) = (a',b')) ∧ F ∧ G) ↔
      ((q = p → a = a') ∧ F) ∧ ((q = p → b = b') ∧ G))
    rw [Prod.mk.injEq, imp_and, and_and_and_comm]
  val_eq := by
    rintro ⟨⟨a,i⟩, b,j⟩
    change (R.prod S).pad Z (a,b) (i,j) =
      scale l (r i j) * (R.pad X a i * S.pad Y b j)
    by_cases ei : i ∈ range R.code
    · by_cases ej : j ∈ range S.code
      · obtain ⟨i, rfl⟩ := ei
        obtain ⟨j, rfl⟩ := ej
        rw [show (R.code i, S.code j) = (R.prod S).code (i,j) from rfl,
          Rack.pad_code, h, Rack.pad_code, Rack.pad_code]
      · rw [S.pad_of_not _ _ ej, mul_zero, mul_zero]
        apply Rack.pad_of_not
        rintro ⟨⟨i,j⟩, e⟩
        exact ej ⟨j, congrArg Prod.snd e⟩
    · rw [R.pad_of_not _ _ ei, zero_mul, mul_zero]
      apply Rack.pad_of_not
      rintro ⟨⟨i,j⟩, e⟩
      exact ei ⟨i, congrArg Prod.fst e⟩

private lemma heat_zero (z : Ten Base ℂ) : hot l z (fun _ => 0) = z := by
  change z.toBox.tensor _ = z.toBox.tensor z.val
  congr 1
  funext
  simp [scale]

private lemma finite_cost (P : Price Base l)
    (X : ℝ → Matrix A I ℂ) (Y : ℝ → Matrix B J ℂ)
    (Z : ℝ → Matrix (A × B) (I × J) ℂ)
    (xn : X 0 ≠ 0) (yn : Y 0 ≠ 0)
    {u : R.box.I → ℝ} {v : S.box.I → ℝ}
    (lu : R.box.fmt.Local 0 u) (lv : S.box.fmt.Local 0 v)
    (bu : ∀ i, u i ∈ Icc 0 1) (bv : ∀ i, v i ∈ Icc 0 1)
    (hx : ∀ t a i, X t a i = scale l (t * u (R.code i)) * X 0 a i)
    (hy : ∀ t b j, Y t b j = scale l (t * v (S.code j)) * Y 0 b j)
    (hz : ∀ t a b i j, Z t (a,b) (i,j) =
      scale l (t * (u (R.code i) * v (S.code j))) * (X 0 a i * Y 0 b j))
    (h : ℝ) :
    Ignition 2
      (fun t => P.cost R (X t) h - P.cost R (X 0) h)
      (fun t => P.cost S (Y t) h - P.cost S (Y 0) h)
      (fun t => P.cost (R.prod S) (Z t) h - P.cost (R.prod S) (Z 0) h) := by
  let q := coord h 0
  have xeq t := action (r:=fun i => t*u i) (hx t) q
  have yeq t := action (r:=fun i => t*v i) (hy t) q
  have zeq t := P.real_iso (actionPair (r:=fun i j => t*(u i * v j)) (hz t) q)
  have z0 := zeq 0
  simp only [zero_mul, heat_zero] at z0
  have m := thermal P (p := 0) (nz_one (R:=R) xn q) (nz_one (R:=S) yn q)
    (fun i => u i.2) (fun i => v i.2)
    (fun _ _ h => lu h.2) (fun _ _ h => lv h.2) (fun _ => bu _) (fun _ => bv _)
  simp only [Price.cost, sub_sub_sub_cancel_right]
  simpa only [gain, xeq, yeq, zeq, z0] using m

end Finite

variable {a : Ambient} {A B : Slot}

private lemma extracted (x : Dial a.env A) (i : ℕ) :
    ∃ f : (x.lay.rack i).box.I → ℝ, (x.lay.rack i).box.fmt.Local 0 f ∧
      (∀ b, f b ∈ Icc 0 1) ∧ ∀ b, f ((x.lay.rack i).code b) = x.side b :=
  tag (x.left.lay.rack i) (x.right.lay.rack i)

private lemma matrix_nonzero (G : a.env.Gen A) (i : ℕ) [Nonempty (A i)] :
    G.row i ≠ 0 := by
  obtain ⟨q,h⟩ := G.full
  have h' : G.row i * q i = 1 := congrArg (fun f : Op A A => f i) h
  intro e
  rw [e, Matrix.zero_mul] at h'
  exact zero_ne_one h'

private def changeAt (G : ℝ → a.env.Gen A) (i : ℕ) (h t : ℝ) : ℝ :=
  (a.P i).cost ((G t).lay.rack i) ((G t).row i) h -
  (a.P i).cost ((G 0).lay.rack i) ((G 0).row i) h

private lemma tends (G : ℝ → a.env.Gen A) (i : ℕ) (t : ℝ) :
    Tendsto (fun h => changeAt G i h t) atTop (𝓝 (a.per (G t) i - a.per (G 0) i)) :=
  (a.tendsto_per _ i).sub (a.tendsto_per _ i)

private lemma changeAt_ignition (x : Dial a.env A) (y : Dial a.env B) (i : ℕ)
    [Nonempty (A i)] [Nonempty (B i)] (h : ℝ) :
    Ignition 2 (changeAt x.turn i h) (changeAt y.turn i h) (changeAt (x.localJoint y) i h) := by
  obtain ⟨u, lu, bu, eu⟩ := extracted x i
  obtain ⟨v, lv, bv, ev⟩ := extracted y i
  refine finite_cost (a.P i) (fun t => x.turnRow t i) (fun t => y.turnRow t i)
    (fun t => x.jointRow y t i)
    (matrix_nonzero (x.turn 0) i) (matrix_nonzero (y.turn 0) i) lu lv bu bv ?_ ?_ ?_ h
  · intro t j k; rw [eu]; exact x.turnRow_entry ..
  · intro t j k; rw [ev]; exact y.turnRow_entry ..
  · intro t j j' k k'; rw [eu, ev]; exact x.jointRow_entry ..

open H.Row

public theorem ignites (a : Ambient) : Ignites a.env := by
  intro A B x y i
  simp only [a.total_eq, Pi.mul_apply, Shape.dim_mul, ← mul_sub]
  cases isEmpty_or_nonempty (A i)
  · have : A.dim i = 0 := by simp [Shape.dim, Shape.card]
    simp [this, Ignition]
  cases isEmpty_or_nonempty (B i)
  · have : B.dim i = 0 := by simp [Shape.dim, Shape.card]
    simp [this, Ignition]
  exact (Ignition.limit (Eventually.of_forall (changeAt_ignition x y i))
    tendsto_const_nhds (tends _ i) (tends _ i) (tends _ i)).scale
    (A.dim_nonneg i) (B.dim_nonneg i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Conv
