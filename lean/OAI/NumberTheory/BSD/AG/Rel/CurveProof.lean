module
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Curve.Degree

/-!
# Auxiliary curve RR via the general unary theory
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom
namespace UnaryRR

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

/-! ## Degree and center -/

variable {L N : Line M.sp}

theorem P_const_eq (t : M.K) :
    P .id (.const t) = pointD (-t) - pointD 0 := by
  rw [pointD_zero,pointD_eq,neg_neg,add_sub_cancel_left]

section center
variable [Curve.RRAPI]

def d : Line M.sp →+ ℤ := Curve.degreeHom auxCurve k
def c : Line M.sp →+ M.K := Curve.centerHom auxCurve k

theorem iso_iff : Nonempty (L.Iso N) ↔ d L = d N ∧ c L = c N :=
  Curve.RRAPI.iso_iff L N

@[simp] theorem d_pointD (x : M.K) : d (pointD x) = 1 :=
  Curve.RRAPI.degree_point (test x)

@[simp] theorem c_pointD (x : M.K) : c (pointD x) = x :=
  (Curve.RRAPI.center_point (test x)).trans (test_id _)

theorem degree_center {U : AddSubgroup M.K} {n : ℤ} (h : DegWith U L n) :
    d L = n ∧ c L ∈ U := by
  obtain ⟨-,t,ht,e⟩ := h
  obtain ⟨hd,hc⟩ := iso_iff.mp (Pic.cl_eq.mp e)
  rw [hd,hc,P_const_eq, ← pointD_zero]
  simp only [map_add,map_sub,map_zsmul,d_pointD,c_pointD]
  exact ⟨by simp, by simpa using U.neg_mem ht⟩

theorem poincare_zero (x : M.K) :
    Pic.cl (P .id (.const x)) = 0 ↔ x = 0 := by
  rw [P_const_eq,Pic.cl_zero,iso_iff,map_sub,map_sub,d_pointD,d_pointD,c_pointD,c_pointD]
  simp

end center

/-! ## Reduced torsion representatives -/

theorem tors_pair (z : Tors) (A : Finset Tors) :
    ∃ x ∉ A, ∃ y ∉ A, x ≠ y ∧ x + y = z := by
  classical
  obtain ⟨x,h⟩ := Infinite.exists_notMem_finset
    (A ∪ A.image (z - ·) ∪ Tors.fiber 2 z)
  simp only [Finset.mem_union,Tors.mem_fiber (n := 2) (by decide),not_or] at h
  refine ⟨x,h.1.1,z-x,fun e => h.1.2 (Finset.mem_image.mpr ⟨_,e,sub_sub_cancel ..⟩),
    fun h' => h.2 ?_,add_sub_cancel ..⟩
  rw [two_smul, eq_sub_iff_add_eq.mp h']

theorem tors_subset (n : ℤ) (hn : 0 < n) (z : Tors) (A : Finset Tors)
    (hA : A = ∅ ∨ 1 < n) :
    ∃ B : Finset Tors, (B.card : ℤ) = n ∧ Disjoint A B ∧ ∑ t ∈ B, t = z := by
  classical
  by_cases h : n = 1
  · subst n
    have := hA.resolve_right (lt_irrefl _)
    exact ⟨{z},by simp [this]⟩
  obtain ⟨B,hB,hcard⟩ := A.finite_toSet.infinite_compl.exists_subset_card_eq (n-2).toNat
  obtain ⟨x,hx,y,hy,hxy,e⟩ := tors_pair (z - ∑ t ∈ B, t) (A ∪ B)
  simp only [Finset.mem_union,not_or] at hx hy
  have hx' : x ∉ insert y B := by simp [hxy,hx.2]
  refine ⟨insert x (insert y B), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hx',Finset.card_insert_of_notMem hy.2,hcard]
    omega
  · simp only [Finset.disjoint_insert_right]
    exact ⟨hx.1,hy.1,Finset.disjoint_left.mpr fun _ ha hb => hB hb ha⟩
  · rw [Finset.sum_insert hx',Finset.sum_insert hy.2,← add_assoc, e, sub_add_cancel]

theorem reduced [Curve.RRAPI] {n} (h : Deg L n) (hn : 0 < n) (A : Finset Tors)
    (hA : A = ∅ ∨ 1 < n) :
    ∃ B : Finset Tors, (B.card : ℤ) = n ∧ Disjoint A B ∧
      Nonempty (L.Iso (∑ t ∈ B, pointD t.pt)) := by
  obtain ⟨hd,z,hz⟩ := degree_center h
  obtain ⟨B,hB,hAB,rfl⟩ := tors_subset n hn z A hA
  refine ⟨B,hB,hAB,iso_iff.mpr ⟨?_,?_⟩⟩
  · simp [hd,hB]
  · simp [← hz]

/-! ## Division -/

variable {s f : M.K → k}

theorem pointD_values (x : M.K) :
    values (X := M) id (Curve.pointZ (test x)) = pointS x := by
  funext y
  change Curve.Z auxCurve (y - test x (RingHom.id k)) = _
  rw [test_id]; rfl

theorem divide [Curve.CoordAPI] [Curve.DivisorAPI]
    (hf : f ∈ Γ' L) {x} (hz : f x = 0) :
    ∃ g ∈ Γ' (L - pointD x), f = pointS x * g := by
  obtain ⟨f,hf,rfl⟩ := hf
  have : Smooth auxCurve 𝕜 := inferInstanceAs (Smooth auxCurve k)
  obtain ⟨g,hg,e⟩ := Curve.divide_atPt x hf hz
  change (L - pointD x).Section g at hg
  exact ⟨_, ΓOn.mem hg _, by rw [e,map_mul,pointD_values]⟩

variable [Curve.RRAPI]

theorem unit (h : d L = 0) (hf : f ∈ Γ' L) (hf0 : f ≠ 0) :
    ∃ e : (0 : Line M.sp).Iso L, values id e.val = f := by
  obtain ⟨f,hf,rfl⟩ := hf
  have hfn : f ≠ 0 := by rintro rfl; exact hf0 (map_zero _)
  have hu := Curve.RRAPI.unit hf hfn h
  exact ⟨⟨hu.unit,by rw [sub_zero]; exact hf⟩,rfl⟩

theorem divide_by [Curve.CoordAPI] [Curve.DivisorAPI]
    (hs : s ∈ Γ' N) (hs0 : s ≠ 0)
    (A : Finset M.K) (hA : d N = A.card) (hz : ∀ x ∈ A, s x = 0)
    (hf : f ∈ Γ' L) (h : ∀ x ∈ A, f x = 0) :
    ∃ g ∈ Γ' (L - N), f = s * g := by
  classical
  induction A using Finset.induction_on generalizing L N s f with
  | empty =>
    obtain ⟨e,rfl⟩ := unit (by simpa using hA) hs hs0
    have := ΓOn.mul (ΓOn.mem e.symm.isSection id) hf
    rw [zero_sub, add_comm (-N), ← sub_eq_add_neg] at this
    exact ⟨_,this,by rw [← mul_assoc,← map_mul,Line.Iso.val_mul_symm,map_one,one_mul]⟩
  | @insert x A hx ih =>
    obtain ⟨t,ht,rfl⟩ := divide hs (hz x (by simp))
    obtain ⟨g,hg,rfl⟩ := divide hf (h x (by simp))
    have ht0 : t ≠ 0 := by rintro rfl; exact hs0 (mul_zero _)
    have step {w : M.K → k} (hw : ∀ y ∈ insert x A, (pointS x * w) y = 0)
        (y) (hy : y ∈ A) : w y = 0 := by
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      simpa only [Pi.mul_apply,pointS_one ne,one_mul] using hw y (Finset.mem_insert_of_mem hy)
    have hd : d (N - pointD x) = A.card := by simp [hA,hx]
    obtain ⟨r,hr,rfl⟩ := ih ht ht0 hd (step hz) hg (step h)
    rw [sub_sub_sub_cancel_right] at hr
    exact ⟨r,hr,(mul_assoc ..).symm⟩

theorem detect [Curve.CoordAPI] [Curve.DivisorAPI]
    (A : Finset M.K) (hA : d L < A.card)
    (hf : f ∈ Γ' L) (hz : ∀ x ∈ A, f x = 0) : f = 0 := by
  obtain ⟨f,hf,rfl⟩ := hf
  have : f = 0 := by
    by_contra h
    exact hA.not_ge (Curve.zeros_bound hf h A hz)
  rw [this,map_zero]

theorem interpolate [Curve.CoordAPI] [Curve.ThetaAPI]
    (A : Finset M.K) (hA : A.card < d L)
    (v : A → k) : ∃ f ∈ Γ' L, ∀ x : A, f x = v x := by
  classical
  obtain ⟨f,hf,e⟩ := Curve.interpolation (L := L) A hA (fun x => if h : x ∈ A then v ⟨x,h⟩ else 0)
  exact ⟨_, ΓOn.mem hf id, fun x => (e x x.property).trans (dite_eq_left x.property)⟩

variable [Basic]

theorem exists_zero (h : 0 < d L) (hf : f ∈ Γ' L) : ∃ x, f x = 0 := by
  obtain ⟨f,hf,rfl⟩ := hf
  by_contra! hall
  have ho : IsOpen {p : Point M.sp | IsUnit (f p.x)} :=
    isOpen_iff_mem_nhds.mpr fun p => (hf p).eventually_unit
  have hu := (Basic.dense M).subset isOpen_univ ho (by
    rintro _ ⟨-,x,rfl⟩
    exact isUnit_iff_ne_zero.mpr (hall x))
  let e : (0 : Line M.sp).Iso L :=
    .mk' f (by rw [sub_zero]; exact hf) (fun _ => hu trivial)
  rw [← (iso_iff.mp ⟨e⟩).1,map_zero] at h; exact h.false

variable [Curve.CoordAPI] [Curve.ThetaAPI] [Tors.PtAPI]

/-- Nonempty multiplication fibers by positivity of degree.
Cardinality by the torsion-point model. -/
theorem roots {n : ℤ} (hn : n ≠ 0) (y : M.K) :
    ∃ A : Finset M.K, (A.card : ℤ) = n^2 ∧ ∀ x, x ∈ A ↔ n • x = y := by
  let g : Map M M := n • Map.id
  have hd : d ((pointD y).pull g.hom) = n^2 :=
    (Curve.RRAPI.degree_pull (pointD y) g.raw).trans <| by
      have he : (Curve.degree ((Curve.θ auxCurve).pull g.raw)) = n ^ 2 :=
        Curve.RRAPI.degree_theta_mul auxCurve k n
      change _ * d (pointD y) = _
      rw [he,d_pointD,mul_one]
  obtain ⟨z,hz⟩ := exists_zero (by rw [hd]; exact sq_pos_of_ne_zero hn)
    (Γ'.pull (pointS_mem y) g)
  have ez : n • z = y := pointS_eq_zero.mp hz

  let B := Tors.fiber n.natAbs 0
  have hb (t : Tors) : t ∈ B ↔ n • t.pt = 0 := by
    rw [Tors.mem_fiber (by omega), ← natCast_zsmul, Int.natCast_natAbs, abs_zsmul_eq_zero,
      ← map_zsmul, map_eq_zero_iff _ Tors.pt_injective]
  let j : Tors ↪ M.K := ⟨fun t => t.pt + z,fun _ _ h => Tors.pt_injective (add_right_cancel h)⟩
  refine ⟨B.map j,by rw [Finset.card_map,Tors.card_fiber,Nat.cast_pow,Int.natAbs_sq],fun x => ?_⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t,ht,rfl⟩
    change n • (t.pt + z) = _
    rw [zsmul_add,(hb t).mp ht,zero_add,ez]
  · intro hx
    have h : n • (x-z) = 0 := by rw [zsmul_sub,hx,ez,sub_self]
    obtain ⟨t,ht⟩ := (Tors.mem_range_pt (x-z)).mpr
      (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n,hn,h⟩)
    exact ⟨t,(hb t).mpr (by rw [ht]; exact h), eq_sub_iff_add_eq.mp ht⟩

public theorem curveRR [Curve.DivisorAPI] : CurveRR where
  divide' := divide
  divide_by' h _ hs hne A hA hz _ hf :=
    divide_by hs hne A ((degree_center h).1.trans hA.symm) hz hf
  finrank' {L} _ h hd := by
    rw [← (Γ'.equiv L).finrank_eq, ← (degree_center h).1]
    exact Curve.RRAPI.rank (L := L) (hd.trans_eq (degree_center h).1.symm)
  unit' h := unit (degree_center h).1
  poincare_zero := poincare_zero
  detect' h A hA := detect A ((degree_center h).1.trans_lt hA)
  interpolate' h A hA := interpolate A (hA.trans_eq (degree_center h).1.symm)
  exists_zero h hd := exists_zero (hd.trans_eq (degree_center h).1.symm)
  reduced := reduced
  roots := roots

end UnaryRR
end OAI.NumberTheory.BSD.C11.AuxGeom
