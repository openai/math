module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist

/-!
# Transfer from the auxiliary curve
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

variable {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

private def ab (X : K) := (X + 4/X)/4

private def ord (X Y : K) := Y*(1 - 4/X^2)/8

private theorem valid {X Y : K} (hX : X ≠ 0) (e : Y^2 = X^3 + 4*X) :
    ord X Y ^ 2 = ab X ^ 3 - ((1 : ℕ) : K)^2 * ab X := by
  unfold ord ab
  push_cast
  field_simp
  rw [e]
  ring

open scoped Classical in
private def raw (P : E4.pts K) : (E 1).pts K :=
  if h : x P = 0 then 0 else pt 1 _ _ (valid h (eqnE4 P))

private theorem map_raw (i : K →ₐ[ℚ] L) (P : E4.pts K) :
    (E 1).mapPts i (raw P) = raw (E4.mapPts i P) := by
  unfold raw
  split_ifs with h h' h'
  · simp
  · exact (h' (by simp [h])).elim
  · simp [h] at h'
  · rw [map_pt]
    congr 1 <;> simp [ab, ord, map_ofNat]

private def phi (i : K) (h : i^2 = -1) : E4.pts K ≃+ (E 1).pts K :=
  GS.isoPt (beam ((1+i)/2) (by grind)) (.id K)

private theorem coord_phi (i : K) (h : i^2 = -1) (P : E4.pts K) :
    x (phi i h P) = i/2 * x P ∧ y (phi i h P) = (i-1)/4 * y P := by
  have hp : ((1+i)/2)^4 * 4 = -1 := by grind
  constructor
  · rw [show i/2 = ((1+i)/2)^2 by grind]
    exact x_beam _ hp P
  · rw [show (i-1)/4 = ((1+i)/2)^3 by grind]
    exact y_beam _ hp P

private theorem sum_phi (i : K) (h : i^2 = -1) (P : E4.pts K) :
    phi i h P + phi (-i) (by simpa) P = raw P := by
  have h' : (-i)^2=-1 := by simpa
  rcases eq_or_ne P 0 with rfl|hne
  · simp [raw]
  have hn : phi i h P ≠ 0 := by simpa
  have hn' : phi (-i) h' P ≠ 0 := by simpa
  obtain ⟨a,b⟩ := coord_phi i h P
  obtain ⟨c,d⟩ := coord_phi (-i) h' P
  unfold raw
  split
  next hx =>
    rw [((x_eq_zero _).mp (show x (phi i h P)=0 by simp [a,hx])).resolve_left hn,
      ((x_eq_zero _).mp (show x (phi (-i) h' P)=0 by simp [c,hx])).resolve_left hn']
    exact (dup_zero_E _).mpr (y_D ..)
  next hx =>
    obtain ⟨nz,X,Y⟩ := chordE (y P/(2*x P)) hn hn'
      (by rw [a,c]; clear * - h hx; grind) (by rw [a,b,c,d]; field_simp; ring)
    have X' : x (phi i h P + phi (-i) h' P) = ab (x P) := by
      rw [X,a,c]
      unfold ab
      field_simp
      rw [eqnE4]
      ring
    apply xy_ext nz (pt_ne _ _ _ _)
    · simpa
    · rw [Y,X',a,b,y_pt]
      unfold ab ord
      field_simp
      ring

private theorem raw_add (P Q : E4.pts K) : raw (P+Q) = raw P + raw Q := by
  let i := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  obtain ⟨a,h⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) (n := 2) (by decide)
  have inj : Function.Injective ((E 1).mapPts i) := by
    rw [injective_iff_map_eq_zero]
    intro S hs
    have := congr_arg x hs
    rw [x_mapPts, x_zero, map_eq_zero] at this
    rcases (x_eq_zero _).mp this with rfl|rfl
    · rfl
    · simp at hs
  apply inj
  rw [map_raw,map_add,map_add,map_raw,map_raw, ← sum_phi a h, ← sum_phi a h, ← sum_phi a h,
    map_add, map_add]
  abel

variable (K)

/-- Rational transfer, sum of the two beam rotations. -/
def transfer : E4.pts K →+ (E 1).pts K where
  toFun := raw
  map_zero' := by simp [raw]
  map_add' := raw_add

variable {K}

theorem map_transfer (i : K →ₐ[ℚ] L) (P : E4.pts K) :
    (E 1).mapPts i (transfer K P) = transfer L (E4.mapPts i P) :=
  map_raw _ _

theorem transfer_zero_iff (P : E4.pts K) : transfer K P = 0 ↔ x P = 0 := by
  change raw P = 0 ↔ _
  unfold raw
  split <;> simp [*]

theorem x_transfer (P : E4.pts K) :
    x (transfer K P) = (x P + 4/x P)/4 := by
  change x (raw P) = _
  unfold raw
  split <;> simp [*,ab]

theorem y_transfer (P : E4.pts K) :
    y (transfer K P) = y P*(1-4/x P^2)/8 := by
  change y (raw P) = _
  unfold raw
  split
  next h =>
    have hy : y P = 0 := by simpa [h] using eqnE4 P
    simp [hy]
  · simp [ord]

variable (a : K) (h : a^2+a+2=0)

theorem dup_lamp :
    x (lamp a h + lamp a h) = (2-5*a)/4 ∧
    y (lamp a h + lamp a h) = (15*a-6)/8 := by
  obtain ⟨-,X,Y⟩ := tangent (1+a/2) (lamp_ne a h) (by simp; grind)
    (by simp; grind)
  rw [Y,X]
  simp
  grind

theorem x_four_lamp :
    x ((4 : ℕ) • lamp a h) = -175/144 := by
  rw [show (4:ℕ) = 2*2 by decide,mul_smul,two_smul,two_smul,x_dup_E4,
    (dup_lamp a h).1,(dup_lamp a h).2]
  field_simp [show 15*a-6 ≠ 0 by grind]
  grind

private theorem lamp_transfer_coord :
    transfer K (lamp a h) ≠ 0 ∧
    x (transfer K (lamp a h)) = a^2/4 ∧
    y (transfer K (lamp a h)) = (a^2-4)/8 := by
  have ha : a ≠ 0 := by grind
  rw [Ne, transfer_zero_iff, x_transfer, y_transfer, x_lamp, y_lamp]
  refine ⟨ha, ?_, ?_⟩ <;> field_simp
  grind

theorem twist_transfer_lamp :
    twist 1 7 (2*a+1) (by push_cast; grind)
      (transfer K (lamp a h - lamp (-1-a) (by grind))) =
        (E 7).extend ℚ K G := by
  have h' : (-1-a)^2+(-1-a)+2=0 := by grind
  obtain ⟨n,x₁,y₁⟩ := lamp_transfer_coord a h
  obtain ⟨n',x₂,y₂⟩ := lamp_transfer_coord (-1-a) h'
  obtain ⟨-,X,Y⟩ := chordE (-11*(2*a+1)/14) n (neg_ne_zero.mpr n')
    (by rw [x_neg_ec,x₁,x₂]; clear * - h; grind)
    (by rw [y_neg_E,x_neg_ec,x₁,x₂,y₁,y₂]; clear * - h; grind)
  rw [map_sub,sub_eq_add_neg]
  suffices ∀ (P : (E 7).pts K), x P = 25 → y P = -120 → P = (E 7).extend ℚ K G by
    apply this
    · rw [x_twist,X,x_neg_ec,x₁,x₂]; clear * - h; grind
    · rw [y_twist,Y,X,x_neg_ec,x₁,x₂,y₁]; clear * - h; grind
  intro P hp hq
  have ne (Q : (E 7).pts K) (e : x Q = 25) : Q ≠ 0 := by rintro rfl; norm_num at e
  have hx : x ((E 7).extend ℚ K G) = 25 := by rw [x_extend,x_G,map_ofNat]
  exact xy_ext (ne P hp) (ne _ hx) (hp.trans hx.symm)
    (by rw [hq, y_extend,y_G,map_neg,map_ofNat])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
