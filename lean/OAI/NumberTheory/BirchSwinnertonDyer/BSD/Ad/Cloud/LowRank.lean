module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.B.API
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.PosDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Climbing

/-!
# Low rank

Between comparable sizes, operators of negligible rank (and admitted
— for example tame) carry **any** cloud points.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud

open H.Row Mat H2 _root_.Filter Filter Topology
open scoped Classical _root_.Matrix

variable {A B : Slot} [Live A] [Live B] {e : Env}
  {f : Op B A} {X : Cloud e A} {Y : Cloud e B}

theorem carry_all (h : ∀ s, Carry (e:=e) (shift s 0) f 0) : X.Carry f Y := by
  apply carry_of_limit (near 0 X).tendsto_crop (near 0 Y).tendsto_crop
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hs := (h (t+t)).shift (-t)
  rw [shift_shift, neg_add_cancel_left] at hs
  rw [crop_inf_sup 0 Y ht]
  exact hs.mono inf_le_right le_sup_right

theorem carry_free (hp : e.Peers A B) (h : ∀ s, e.Cost f s) : X.Carry f Y :=
  carry_all fun s => by simpa using (Carry.cost hp (h (-s))).shift s

/-- Sparse column support. -/
theorem carry_columns (hf : e.Admits f) (S : ∀ i, Finset (A i))
    (hs : Tendsto (fun i => (S i).card / A.dim i) e.u (𝓝 0))
    (h : ∀ i b a, a ∉ S i → f i b a = 0) : X.Carry f Y := by
  let z (i) (a : A i) : ℂ := if a ∈ S i then 1 else 0
  have he : f ◆ diagOp z = f := by
    ext i b a : 3
    simp [z]
    exact fun ha => (h i b a ha).symm
  rw [← he]
  refine Carry.mm ?_ (.cut hf X Y)
  apply carry_all
  have hc := Carry.free (e:=e) .refl (f:=diagOp z)
    (.diag_one (Eventually.of_forall fun _ _ => by dsimp [z]; split <;> simp))
  intro t
  let s : Profile A := fun i a => if a ∈ S i then t else 0
  have ht : Tendsto (Profile.avg (s ^ 2)) e.u (𝓝 0) := by
    have v := hs.mul_const (t ^ 2)
    rw [zero_mul] at v
    apply v.congr fun i => ?_
    simp [Profile.avg, s, apply_ite (· ^ (2 : ℕ)), div_mul_eq_mul_div]
  have hd := Attuned.zero.dist_sq_le_lim (e:=e) ht
  have he : act (e.climb s) (0 : Cloud e A) = 0 :=
    (dist_eq_zero.mp (by nlinarith)).symm
  rw [← carry_coin]
  have hm := Matches.act (e:=e) (.climb (.of_tendsto ht)) 0
  rw [he] at hm
  convert hc.mm hm.fwd using 1
  rw [Place.climb_mat, ← diagOp_mul, ← diagOp_smul]
  congr 1
  funext i a
  by_cases ha : a ∈ S i <;> simp [z, ha, s]

open scoped ComplexOrder in
private theorem sparsify {α β : Type} [Fintype α] [Fintype β] (m : Matrix β α ℂ) :
    ∃ (u : Matrix α α ℂ) (S : Finset α), uᴴ * u = 1 ∧ u * uᴴ = 1 ∧ S.card = m.rank ∧
      ∀ b a, a ∉ S → (m * u) b a = 0 := by
  have h := Matrix.isHermitian_conjTranspose_mul_self m
  let u : Matrix α α ℂ := h.eigenvectorUnitary
  have hu : uᴴ * u = 1 := h.eigenvectorUnitary.prop.1
  refine ⟨u, Finset.univ.filter (fun a => h.eigenvalues a ≠ 0), hu, h.eigenvectorUnitary.prop.2,
    by rw [← m.rank_conjTranspose_mul_self, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype],
    fun b a ha => ?_⟩
  simp at ha
  let d (a) : ℂ := h.eigenvalues a
  have hs : mᴴ * m = u * Matrix.diagonal d * uᴴ := h.spectral_theorem
  have he : (m * u) *ᵥ Pi.single a 1 = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul_self_mulVec_eq_zero,
      Matrix.mulVec_mulVec, hs, Matrix.mul_assoc, hu, Matrix.mul_one]
    ext
    simp [Matrix.mulVec_single, d, ha]
  simpa [Matrix.mulVec_single] using congrFun he b

theorem carry_low_rank (hf : e.Admits f)
    (hr : Tendsto (fun i => (f i).rank / A.dim i) e.u (𝓝 0)) :
    X.Carry f Y := by
  choose u S hu hu' hs hm using fun i => sparsify (f i)
  let g : BasisChange A A := ⟨u, fun i => (u i)ᴴ, funext hu', funext hu⟩
  have hg : e.Ready g := .unitary rfl
  have hc : (act g.symm X).Carry (f ◆ g.mat) Y :=
    carry_columns (hf.mm hg.admits) S (by simpa [hs] using hr) hm
  simpa using (Matches.act hg.symm X).fwd.mm hc

/-- Admitted error can be discarded if it has universal carry. -/
theorem carry_congr {g : Op B A} (err : X.Carry (f - g) Y) :
    X.Carry f Y ↔ X.Carry g Y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.add err.neg
  · simpa using err.add h

theorem carry_eventuallyEq (hp : e.Peers A B) {g : Op B A}
    (he : ∀ᶠ i in e.u, f i = g i) :
    X.Carry f Y ↔ X.Carry g Y := by
  refine carry_congr (carry_free hp fun _ _ _ => he.mono fun i hi => ?_)
  simpa [hi] using (e.budget_pos _ i).le

theorem act_congr {u v : BasisChange B A} (hu : e.Ready u) (hv : e.Ready v)
    (err : ∀ Y, X.Carry (u.mat - v.mat) Y) :
    act u X = act v X :=
  eq_of_forall_ge_iff fun _ => by
    rw [← carry_act_iff hu, ← carry_act_iff hv]
    exact carry_congr (err _)

theorem act_columns {u v : BasisChange B A} (hu : e.Ready u) (hv : e.Ready v)
    (S : ∀ i, Finset (A i)) (hs : Tendsto (fun i => (S i).card / A.dim i) e.u (𝓝 0))
    (h : ∀ i b a, a ∉ S i → u.mat i b a = v.mat i b a) :
    act u X = act v X := by
  refine act_congr hu hv fun _ => carry_columns ?_ S hs ?_
  · rw [sub_eq_add_neg]; exact hu.admits.add hv.admits.neg
  · exact fun i b a ha => sub_eq_zero.mpr (h i b a ha)

theorem act_low_rank {u v : BasisChange B A} (hu : e.Ready u) (hv : e.Ready v)
    (h : Tendsto (fun i => (u.mat i - v.mat i).rank / A.dim i) e.u (𝓝 0)) :
    act u X = act v X := by
  refine act_congr hu hv fun _ => carry_low_rank ?_ h
  rw [sub_eq_add_neg]; exact hu.admits.add hv.admits.neg

theorem act_eventuallyEq {u v : BasisChange B A} (hu : e.Ready u) (hv : e.Ready v)
    (h : ∀ᶠ i in e.u, u.mat i = v.mat i) :
    act u X = act v X :=
  eq_of_forall_ge_iff fun _ => by
    rw [← carry_act_iff hu, ← carry_act_iff hv]
    exact carry_eventuallyEq hu.admits.peers h

theorem perm_sparse {s t : Reindex A B} (S : ∀ i, Finset (A i))
    (hs : Tendsto (fun i => (S i).card / A.dim i) e.u (𝓝 0))
    (h : ∀ i a, a ∉ S i → s i a = t i a) :
    perm s X = perm t X := by
  refine act_columns (.perm s) (.perm t) S hs fun i b a ha => ?_
  simp [Reindex.mat, Mat.graph, h i a ha]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
