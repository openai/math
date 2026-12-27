module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Planes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Duality

/-!
Projective space rational cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

namespace Space
open BSD.Common Function Sing _root_.Topology Topology
open scoped Analytic

private theorem compact_cell (n : ℕ) :
    (CompactBetti ((QP.affine ℚ (Fin n)).space.pt archQ) ℚ).Single (2*n) := by
  let X := QP.affine ℚ (Fin n)
  have h : X.Dim n := by simpa using QP.affine_dim ℚ (Fin n)
  let o := (X.scene archQ).orientation
  have pair : PairAt (2*n+0) (o.pd ℚ) := by simpa using o.pairAt_pd (h.rdim archQ) ℚ
  intro x
  apply o.pd_injective (h.rdim archQ) ℚ
  exact LinearMap.ext fun y =>
    pair.part_left x (Betti_single_contractible (X.pt archQ) ℚ y)

private theorem rel_single (n : ℕ) :
    (RelBetti ((QP.psLast ℚ n).hom.continuous_app archQ) ℚ).Single (2*n) := by
  let := QP.ps_proj ℚ (Fin n)
  let := QP.ps_proj ℚ (Fin (n+1))
  have he := (lastChart n).incl.hom.isOpenEmbedding_app archQ
  have hf := ((QP.psLast ℚ n).hom.continuous_app archQ).isClosedEmbedding
    (QP.psExtend_injective _ _)
  have k := kRel_qi_closed hf
    (s := Set.range ((lastChart n).incl.hom.app archQ))
    (by rw [last_range,compl_compl]) ℚ
  have c := DG.Hom.qi_of_bijective _ (compactInside_bijective he ℚ)
  exact ((compact_cell n).of_surjective _ c.2).of_surjective _ k.2

abbrev last (n : ℕ) : Space n ⟶ Space (n+1) := QP.psLast ℚ n

variable {n : ℕ} {i : ℤ}

theorem last_inj (hi : i ≠ 2*n) {x y}
    (hx : (Space (n+1)).BQ.Deg i x) (hy : (Space (n+1)).BQ.Deg i y)
    (e : (last n).BQ x = (last n).BQ y) : x = y := by
  have k := DG.injective_sliceMap_of_exact
    (rel_les ((last n).hom.continuous_app archQ) ℚ).middle
    ((rel_single n).vanishes (by simpa using hi)) i (add_zero i)
  exact congrArg Subtype.val (k (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (Subtype.ext e))

theorem last_onto (hi : i+1 ≠ 2*n) {y} (hy : (Space n).BQ.Deg i y) :
    ∃ x, (Space (n+1)).BQ.Deg i x ∧ (last n).BQ x = y := by
  obtain ⟨⟨x,hx⟩,e⟩ := DG.surjective_sliceMap_of_exact
    (rel_les ((last n).hom.continuous_app archQ) ℚ).right
    ((rel_single n).vanishes hi) i (add_zero i) ⟨y,hy⟩
  exact ⟨x,hx,congrArg Subtype.val e⟩

theorem last_ne (hi : i ≠ 2*n) {x} (hx : (Space (n+1)).BQ.Deg i x) (nx : x ≠ 0) :
    (last n).BQ x ≠ 0 :=
  fun h => nx (last_inj hi hx (DG.deg_zero ..) (h.trans (map_zero _).symm))

theorem sparse {x} (hx : (Space n).BQ.Deg i x) (nx : x ≠ 0) :
    ∃ j < n, i = 2 * (j : ℤ) := by
  induction n with
  | zero =>
    let := empty archQ
    exact (nx (Subsingleton.elim (α:=(Betti ((Space 0).space.pt archQ) ℚ)) ..)).elim
  | succ n ih =>
    by_cases hi : i = 2*n
    · exact ⟨n,n.lt_succ_self,hi⟩
    obtain ⟨j,hj,e⟩ := ih ((last n).BQ.deg₀ hx) (last_ne hi hx nx)
    exact ⟨j,Nat.lt_succ_of_lt hj,e⟩

theorem le (n : ℕ) : (Space n).BQ.LE (2*n-2) := by
  intro i hi x hx
  by_contra nx
  obtain ⟨j,hj,e⟩ := sparse hx nx
  omega

theorem unit_ne (hn : 0 < n) : (Space n).bqOne ≠ 0 := by
  obtain _|n := n
  · omega
  let X := (Space (n+1)).space.pt archQ
  have : Nonempty X := ⟨(lastChart n).incl.hom.app archQ (fun _ => 0)⟩
  exact (map_ne_zero_iff _ (bCnst_injective X ℚ)).mpr one_ne_zero

theorem unit_span {x} (hx : (Space (n+1)).BQ.Deg 0 x) :
    ∃ r : ℚ, x = r • (Space (n+1)).bqOne := by
  induction n with
  | zero =>
    let X := (Space 1).space.pt archQ
    have s : Surjective ((lastChart 0).incl.hom.app archQ) := by
      let := empty archQ
      intro z
      rw [← Set.mem_range,last_range]
      rintro ⟨t,_⟩
      exact (empty archQ).false t
    have : Subsingleton X :=
      ⟨s.forall₂.mpr fun _ _ => congrArg _ (funext fun i => Fin.elim0 i)⟩
    obtain ⟨r,e⟩ := bCnst_surjective X ℚ x
    exact ⟨r,e.symm.trans (bCnst_eq_smul X r)⟩
  | succ n ih =>
    obtain ⟨r,e⟩ := ih ((last (n+1)).BQ.deg₀ hx)
    refine ⟨r,last_inj (by omega) hx ((QP.deg_bqOne _).smul r) ?_⟩
    rw [map_rat_smul,QP.Hom.BQ_one,e]


private def p (n : ℕ) :
    (Space (n+1)).BQ →ₗ[ℚ] (Space (n+1)).BQ →ₗ[ℚ] ℚ :=
  (Space (n+1)).pd (QP.ps_proj ..) archQ ℚ

private theorem p_left {x} (hx : (Space (n+1)).BQ.Deg i x)
    {j : ℤ} (e : i+j=2*n)
    (h : ∀ y, (Space (n+1)).BQ.Deg j y → p n x y = 0) : x = 0 := by
  have h' : (slicePair (p n) i j).IsPerfPair :=
    QP.pd_slice_perfect _ _ (dim _) _ _ e
  have z : (⟨x,hx⟩ : (Space (n+1)).BQ.slice i) = 0 := by
    apply h'.bijective_left.1
    rw [map_zero]
    exact LinearMap.ext fun y => h y.1 y.2
  exact congrArg Subtype.val z

private theorem p_top {x} (hx : (Space (n+1)).BQ.Deg (2*n) x)
    (h : p n x (Space (n+1)).bqOne = 0) : x = 0 := by
  apply p_left hx (add_zero _)
  intro y hy
  obtain ⟨r,rfl⟩ := unit_span hy
  rw [map_smul,h,smul_zero]

theorem thin {x y} (hx : (Space n).BQ.Deg i x)
    (nx : x ≠ 0) (hy : (Space n).BQ.Deg i y) : ∃ r : ℚ, y = r • x := by
  induction n with
  | zero =>
    obtain ⟨_,h,_⟩ := sparse hx nx
    omega
  | succ n ih =>
    by_cases hi : i = 2*n
    · subst i
      let u := (Space (n+1)).bqOne
      refine ⟨p n y u / p n x u, sub_eq_zero.mp (p_top (hy.sub (hx.smul _)) ?_)⟩
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
        smul_eq_mul,div_mul_cancel₀ _ (mt (p_top hx) nx),sub_self]
    obtain ⟨r,e⟩ := ih ((last n).BQ.deg₀ hx) (last_ne hi hx nx) ((last n).BQ.deg₀ hy)
    exact ⟨r,last_inj hi hy (hx.smul r) (by rw [map_rat_smul,e])⟩

theorem cup_ne {j} {x y} (hx : (Space (n+1)).BQ.Deg i x)
    (hy : (Space (n+1)).BQ.Deg j y) (e : i+j=2*n) (nx : x ≠ 0) (ny : y ≠ 0) :
    (Space (n+1)).bqCup x y ≠ 0 := by
  intro h
  apply nx
  apply p_left hx e
  intro z hz
  obtain ⟨r,rfl⟩ := thin hy ny hz
  have h' : p n x y = 0 :=
    (congrArg ((Space (n+1)).trace (QP.ps_proj ..) archQ ℚ) h).trans (map_zero _)
  rw [map_smul,h',smul_zero]

theorem cup_ne_lt {j} {x y} (hx : (Space n).BQ.Deg i x)
    (hy : (Space n).BQ.Deg j y) (e : i+j<2*n) (nx : x ≠ 0) (ny : y ≠ 0) :
    (Space n).bqCup x y ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨_,h,_⟩ := sparse hx nx
    omega
  | succ n ih =>
    by_cases h : i+j = 2*n
    · exact cup_ne hx hy h nx ny
    obtain ⟨a,_,e₁⟩ := sparse hx nx
    obtain ⟨b,_,e₂⟩ := sparse hy ny
    intro k
    apply ih ((last n).BQ.deg₀ hx) ((last n).BQ.deg₀ hy) (by omega)
      (last_ne (by omega) hx nx) (last_ne (by omega) hy ny)
    rw [← QP.Hom.BQ_bqCup,k,map_zero]

variable {X Y : QP ℚ}

/-- Powers in rational cohomology. -/
def seq (x : X.BQ) : ℕ → X.BQ
| 0 => X.bqOne
| j+1 => X.bqCup x (seq x j)

theorem seq_pull (f : X ⟶ Y) (x : Y.BQ) (k) :
    f.BQ (seq x k) = seq (f.BQ x) k := by
  induction k with
  | zero => exact f.BQ_one
  | succ j ih => rw [seq,seq,f.BQ_bqCup,ih]

theorem seq_zsmul (x : X.BQ) (a : ℤ) (k) :
    seq (a • x) k = a^k • seq x k := by
  induction k with
  | zero => simp [seq]
  | succ j ih =>
    rw [seq,ih,map_zsmul,map_zsmul,AddMonoidHom.smul_apply,
      smul_smul,pow_succ,seq]

theorem seq_deg {x} (hx : X.BQ.Deg 2 x) (k : ℕ) :
    X.BQ.Deg (2*k) (seq x k) := by
  induction k with
  | zero => simpa [seq] using X.deg_bqOne
  | succ j ih =>
    rw [seq,show (2:ℤ)*((j+1:ℕ):ℤ)=2+2*j by omega]
    exact X.bqCup.deg hx ih

theorem seq_ne {x} (hx : (Space n).BQ.Deg 2 x) (nx : 2 ≤ n → x ≠ 0)
    {k : ℕ} (hk : k < n) : seq x k ≠ 0 := by
  induction k with
  | zero => exact unit_ne hk
  | succ j ih =>
    exact cup_ne_lt hx (seq_deg hx j) (by omega) (nx (by omega)) (ih (by omega))

theorem gap (n : ℕ) (k : ℤ) : (Space n).BQ.Vanishes (2*k-1) := by
  intro x hx
  by_contra nx
  obtain ⟨j,_,e⟩ := sparse hx nx
  omega

theorem last_bij (hi : i+1 < 2*n) :
    Bijective ((last n).BQ.slice i) := by
  constructor
  · intro x y e
    exact Subtype.ext (last_inj (by omega) x.2 y.2 (congrArg Subtype.val e))
  · intro y
    obtain ⟨x,hx,e⟩ := last_onto hi.ne y.2
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩

abbrev sqr (n : ℕ) : Space n ⟶ Space n := sq _

theorem doubled_lift (hn : 2 ≤ n) {y} (hy : (Space (n+1)).BQ.Deg 2 y)
    (h : (sqr n).BQ ((last n).BQ y) = (2:ℤ) • (last n).BQ y) :
    (sqr (n+1)).BQ y = (2:ℤ) • y := by
  apply last_inj (by omega) ((sqr (n+1)).BQ.deg₀ hy) (hy.smul _)
  rw [map_zsmul,← h,← DG.Hom.comp_apply,← QP.Hom.BQ_comp,
    show last n ≫ sqr (n+1) = sqr n ≫ last n from sq_last n,
    QP.Hom.BQ_comp,DG.Hom.comp_apply]

open BSD.Plate.Dia

def cut (n : ℕ) : of (Space n) ⟶ᵈ of (Space n) :=
  ofHom (sqr n) - (2:ℤ) • (of (Space n)).id

variable {x : (Space n).BQ} (hx : (Space n).BQ.Deg 2 x)
    (nx : x ≠ 0) (dx : (sqr n).BQ x = (2:ℤ) • x)
include hx nx dx

theorem cut_eq {k : ℕ} {y} (hy : (Space n).BQ.Deg (2*k) y) :
    (cut n).BQ y = ((2:ℚ)^k-2) • y := by
  by_cases ny : y = 0
  · simp [ny]
  obtain ⟨j,hj,e⟩ := sparse hy ny
  obtain ⟨r,rfl⟩ := thin (seq_deg hx k) (seq_ne hx (fun _ => nx) (by omega)) hy
  rw [map_rat_smul,cut,Hom.BQ_sub,Hom.BQ_zsmul,Hom.BQ_id]
  change r • ((sqr n).BQ (seq x k) - (2:ℤ) • seq x k) = _
  rw [seq_pull,dx,seq_zsmul,← sub_smul,smul_comm,← Int.cast_smul_eq_zsmul ℚ]
  norm_cast

theorem cut_zero (y) (hy : (Space n).BQ.Deg 2 y) :
    (cut n).BQ y = 0 := by
  simpa using cut_eq hx nx dx (k:=1) hy

theorem cut_bij (i : ℤ) (hi : i ≠ 2) :
    Bijective ((cut n).BQ.slice i) := by
  have hp {k : ℕ} (e : i = 2*k) : (2:ℚ)^k-2 ≠ 0 := by
    apply sub_ne_zero.mpr
    nth_rw 2 [← pow_one (2:ℚ)]
    exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective.ne (by omega)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨y,hy⟩ h
    apply Subtype.ext
    change y = 0
    by_contra ny
    obtain ⟨k,_,rfl⟩ := sparse hy ny
    apply smul_ne_zero (hp rfl) ny
    rw [← cut_eq hx nx dx hy]
    exact congrArg Subtype.val h
  · rintro ⟨y,hy⟩
    by_cases ny : y = 0
    · exact ⟨0,(map_zero _).trans (Subtype.ext ny.symm)⟩
    obtain ⟨k,_,rfl⟩ := sparse hy ny
    refine ⟨⟨_,DG.Deg.smul hy ((2:ℚ)^k-2)⁻¹⟩,Subtype.ext ?_⟩
    change (cut n).BQ ((_:ℚ) • y) = y
    rw [map_rat_smul,cut_eq hx nx dx hy,inv_smul_smul₀ (hp rfl)]

end Space

open scoped BSD.Common.Analytic in
theorem ps_bool_le : (QP.ps ℚ Bool).BQ.LE 2 := by
  have h : (QP.ps ℚ Bool).Dim 1 := by simpa using QP.ps_dim ℚ Bool
  exact ((QP.ps ℚ Bool).scene archQ).orientation.betti_le (h.rdim archQ) ℚ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
