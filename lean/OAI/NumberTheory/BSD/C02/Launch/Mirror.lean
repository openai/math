module

public import OAI.NumberTheory.BSD.C02.Launch.CoGraphs
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.Cat.Wire.Unit
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C02
open Graphs

/-! Matrix identities used in this file and the assembly. -/

namespace Graphs

variable {F : NF} {i j k : ℕ}

public theorem swap_append (e : i + j = k) (e' : j + i = k) (d) (a b) :
    swap e e' d (append e d (a,b)) = append e' d (b,a) := by
  simp [swap]

public theorem swap_inv (e : i + j = k) (e' : j + i = k) (d) :
    (swap e e' d).symm = swap e' e d := rfl

namespace Sq

public theorem braid_left_unit (F : NF) (j) :
    braid F (Nat.zero_add j) (Nat.add_zero j) = 1 := by
  apply ext; intro d; apply Matrix.ext; intro a c
  rw [braid_def _ _ _ d a c, one_apply, Matrix.one_apply]
  obtain ⟨⟨x,y⟩,rfl⟩ := (append (Nat.zero_add j) d).surjective c
  rw [swap_append, append_unit_right, append_unit_left]
  simp [eq_comm]

public theorem braid_tens (e : i + j = k) (e' : j + i = k) (M : Sq F i) (N : Sq F j) :
    braid F e e' * M.tens e N = N.tens e' M * braid F e e' := by
  apply ext; intro d; apply Matrix.ext; intro a c
  obtain ⟨⟨y,x⟩,rfl⟩ := (append e' d).surjective a
  obtain ⟨⟨z,w⟩,rfl⟩ := (append e d).surjective c
  simp only [mul_apply, Matrix.mul_apply]
  simp_rw [show ∀ a c, braid F e e' d a c = if swap e e' d c = a then 1 else 0 from
             braid_def F e e' d,
    ← Equiv.eq_symm_apply (swap e e' d) (x := append e' d (y,x)),
    swap_inv, swap_append]
  simpa [tens_append] using mul_comm (M d x z) (N d y w)

public theorem tens_mul (e : i + j = k) (M M' : Sq F i) (N N' : Sq F j) :
    (M*M').tens e (N*N') = M.tens e N * M'.tens e N' := by
  apply ext; intro d
  rw [mul_apply, tens_apply, tens_apply, tens_apply, mul_apply, mul_apply,
    Matrix.mul_kronecker_mul]
  exact map_mul (Matrix.reindexRingEquiv F (append e d)) _ _

public theorem transpose_braid (F : NF) (e : i + j = k) (e' : j + i = k) :
    (braid F e e').transpose = braid F e' e := by
  apply ext; intro d; apply Matrix.ext; intro a c
  rw [transpose_apply, Matrix.transpose_apply,
    braid_def _ _ _ d c a, braid_def _ _ _ d a c]
  simp [← Equiv.eq_symm_apply (swap e e' d), swap_inv, eq_comm]

end Sq
end Graphs

@[expose] public section
namespace Mirror

/-- Distribute an identification `t` over a pair. -/
def distR {G : Stage} [G.Tensor] {X Y Z : G.Obj} (t : Z ≅ₒ X ⊗ₒ Y) :
    (X ×ₒ X) ⊗ₒ Y ⟶ₒ Z ×ₒ Z :=
  (t.symm.hom ∘ₒ fst X X ⊗ₕ Y.id).prod (t.symm.hom ∘ₒ snd X X ⊗ₕ Y.id)

end Mirror
open Mirror

structure Mirror (F : NF) {A : AC} [A.Tensor] (v : F.Pl → A.Place) where
  weight (p) : (v p).n = F.wt p
  coprime {p q} : p ≠ q → (v p).coprime (v q)
  U : Ultrafilter ℕ+
  large : (U : Filter ℕ+) ≤ Lit.dlarge

  B : ℕ → A.Bundle
  neutral (j) : (B j).Neutral
  rank (j) : (B j).rank = 1
  unitIso : B 0 ≅ᵦ A.unit
  tensIso {i j k : ℕ} (e : i + j = k) : B k ≅ᵦ B i ⊗ᵦ B j
  assoc {i j k ij jk ijk}
      (e₁ : i + j = ij) (e₂ : ij + k = ijk)
      (e₃ : j + k = jk) (e₄ : i + jk = ijk) :
    (B i).fiber.id ⊗ₕ (tensIso e₃).fiber.hom ∘ₒ (tensIso e₄).fiber.hom =
    (Stage.Obj.assoc _ _ _).hom ∘ₒ
      (tensIso e₁).fiber.hom ⊗ₕ (B k).fiber.id ∘ₒ (tensIso e₂).fiber.hom
  unitRight (i) :
    (B i).fiber.id = (Stage.Obj.unitRight _).hom ∘ₒ
      (B i).fiber.id ⊗ₕ unitIso.fiber.hom ∘ₒ (tensIso (Nat.add_zero i)).fiber.hom

  graph {j} (M : Sq F j) : (B j ×ᵦ B j).fiber.Cut
  graph_len {j} (M : Sq F j) : len (graph M) = 1
  graph_sup {j} (M : Sq F j) : graph M ⊔ (snd ..).ker = ⊤
  graph_deg {j} {M : Sq F j} {b} : Growth M b → ↑(-b) ≤ (B j ×ᵦ B j).deg (graph M)
  graph_rank {j} (M : Sq F j) :
    Tendsto M.rank U (𝓝 (1 - len (graph M ⊓ (fst ..).ker)))
  depth {M : Sq F 0} {p} {t} : 0 < t → M.Deeper p t →
    (v p).spec t (B 0 ×ᵦ B 0) (graph M) =
      (v p).spec t (B 0 ×ᵦ B 0) (fst ..).ker
  cylinder {i j k} (e : i + j = k) (M : Sq F i) :
    graph (M.tens e 1) = (distR (tensIso e).fiber).map (graph M ⊗ₛ ⊤)
  braid {i j k} (e : i + j = k) (e' : j + i = k) :
    ∃ f : (B k).fiber.End,
      (tensIso e').fiber.hom ∘ₒ f = (Stage.Obj.braid _ _).hom ∘ₒ (tensIso e).fiber.hom ∧
        ∀ x, (-f x, x) ∈ graph (Sq.braid F e e')

  fork {j} (M N : Sq F j) : ((B j ×ᵦ B j) ×ᵦ (B j ×ᵦ B j)).fiber.Cut
  fork_len {j} (M N : Sq F j) : len (fork M N) = 3
  fork_deg {j} {M N : Sq F j} {b} : Growth M b → Growth N b →
    ↑(-b) ≤ ((B j ×ᵦ B j) ×ᵦ (B j ×ᵦ B j)).deg (fork M N)
  fork_graph {j} (M N : Sq F j) : (graph M).prod (graph N) ≤ fork M N
  fork_diag {j} (M N : Sq F j) (x : (B j).fiber) :
    ((x,0),(-x,0)) ∈ fork M N
  fork_mul {j} (M P : Sq F j) {x y : (B j).fiber} :
    (x,y) ∈ graph P → ((0,x),(0,y)) ∈ fork M (M*P)
  fork_add {j} (M N P : Sq F j) (h : M + N = P + P)
      {x y : (B j).fiber} : (x,y) ∈ graph P → ((x,y),(x,y)) ∈ fork M N

end

namespace Mirror
open CoGraphs Function
variable {F : NF} {A : AC} [A.Tensor] {v : F.Pl → A.Place} (D : Mirror F v)
  {j : ℕ}

abbrev X (j) := (D.B j).fiber
lemma vol (j) : (D.X j).vol = 1 := D.rank j

/-- The second coordinate identifies the "graph" with the full object. -/
def sndGraph (M : Sq F j) : (D.graph M).sub ≅ₒ D.X j :=
  ⟨snd .. ∘ₒ (D.graph M).incl, by
    have s := snd_surjective (X := D.X j) (Y := D.X j)
    have h : Surjective (snd .. ∘ₒ (D.graph M).incl) := by
      rw [← Hom.range_eq_top, Hom.range_comp, Cut.range_incl,
        ← Hom.map_comap_of_surjective s ((snd ..).map _),
        Hom.comap_map, sup_comm, D.graph_sup, Hom.map_top]
      exact Hom.range_eq_top.mpr s
    refine ⟨Hom.rk_eq_src.mp ?_, h⟩
    rw [Hom.rk_of_surjective h, Cut.vol_sub, D.graph_len, D.vol]⟩

def read (M : Sq F j) : (D.X j).End :=
  -((fst .. ∘ₒ (D.graph M).incl) ∘ₒ (D.sndGraph M).symm.hom)

lemma graph_eq (M : Sq F j) : D.graph M = (row (D.read M)).ker := by
  refine eq_of_len_eq ?_ ?_
  · rintro ⟨x,y⟩ h
    let p : (D.graph M).sub := ⟨(x,y), h⟩
    change x + -((D.graph M).incl ((D.sndGraph M).symm (D.sndGraph M p))).1 = 0
    rw [Iso.symm_apply_apply]; exact add_neg_cancel x
  · have s : Surjective (row (D.read M)) := fun x => ⟨(x,0), by simp⟩
    rw [D.graph_len, Hom.len_ker_eq_sub, Hom.rk_of_surjective s, vol_prod, D.vol,
      add_sub_cancel_right]

lemma graph_mem (M : Sq F j) (x : D.X j) : (-D.read M x,x) ∈ D.graph M := by
  rw [D.graph_eq, Hom.mem_ker]
  exact neg_add_cancel _

lemma tendsto_rank (M : Sq F j) : Tendsto M.rank D.U (𝓝 (D.read M).rk) := by
  rw [read, Hom.rk_neg, Iso.rk_pre, Hom.rk_comp_incl, Hom.len_map, gap, D.graph_len]
  exact D.graph_rank M

lemma read_zero (j) : D.read (0 : Sq F j) = 0 := by
  have h := D.tendsto_rank (0 : Sq F j)
  have e : (0 : Sq F j).rank = fun _ => 0 := by ext; simp [Sq.rank]
  rw [e] at h
  exact Hom.rk_eq_zero.mp (tendsto_nhds_unique h tendsto_const_nhds)

lemma read_one_surj (j) : Surjective (D.read (1 : Sq F j)) := by
  have h := D.tendsto_rank (1 : Sq F j)
  have e : (1 : Sq F j).rank = fun _ => 1 := by
    funext d
    rw [Sq.rank, Sq.one_apply, Matrix.rank_one, card_idx, Nat.cast_pow, div_self]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Lit.K_pos _).ne')
  rw [e] at h
  rw [← Hom.rk_eq_tgt, D.vol]
  exact tendsto_nhds_unique h tendsto_const_nhds

lemma fork_eq (M N : Sq F j) : D.fork M N = (CoGraphs.fork (D.read M) (D.read N)).ker := by
  symm
  refine eq_of_len_eq ?_ ?_
  · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ h
    change x + D.read M y + (z + D.read N w) = 0 at h
    have e : -(x + D.read M y) = z + D.read N w := neg_eq_of_add_eq_zero_right h
    have m := D.fork_diag M N (x + D.read M y)
    rw [e] at m
    have p : ((-D.read M y,y),(-D.read N w,w)) ∈ D.fork M N :=
      D.fork_graph M N ⟨D.graph_mem M y, D.graph_mem N w⟩
    have add := (D.fork M N).add_mem m p
    change ((x + _ + _, 0+y), (z + _ + _, 0+w)) ∈ D.fork M N at add
    simpa using add
  · have s : Surjective (CoGraphs.fork (D.read M) (D.read N)) :=
      fun x => ⟨((x,0),(0,0)), by simp⟩
    rw [Hom.len_ker_eq_sub, Hom.rk_of_surjective s, vol_prod, vol_prod, D.vol, D.fork_len]
    norm_num

lemma read_mul (M P : Sq F j) : D.read (M*P) = D.read M ∘ₒ D.read P := by
  ext y
  have h := D.fork_mul M P (D.graph_mem P y)
  rw [D.fork_eq, Hom.mem_ker] at h
  change 0 + D.read M (-D.read P y) + (0 + D.read (M*P) y) = 0 at h
  rw [zero_add, zero_add, map_neg, neg_add_eq_zero] at h
  exact h.symm

lemma read_one (j) : D.read (1 : Sq F j) = 1 :=
  (Hom.cancel_right (D.read_one_surj j)).mp (by rw [← D.read_mul, one_mul]; rfl)

lemma read_midpoint (M N P : Sq F j) (h : M + N = P + P) (x : D.X j) :
    D.read M x + D.read N x = D.read P x + D.read P x := by
  have e := D.fork_add M N P h (D.graph_mem P x)
  rw [D.fork_eq, Hom.mem_ker] at e
  change -D.read P x + D.read M x + (-D.read P x + D.read N x) = 0 at e
  rw [add_add_add_comm, ← neg_add, neg_add_eq_zero] at e
  exact e.symm

lemma read_double (M : Sq F j) (x : D.X j) :
    D.read (M+M) x = D.read M x + D.read M x := by
  simpa [D.read_zero] using D.read_midpoint (M+M) 0 M (add_zero _) x

lemma read_add [A.G.Rational] (M N : Sq F j) :
    D.read (M+N) = D.read M + D.read N := by
  ext x
  apply (Stage.Rational.nsmul_bijective (D.X j) 2 (by decide)).injective
  dsimp only
  rw [two_smul, two_smul, Hom.add_apply, add_add_add_comm (D.read M x),
    ← D.read_double M, ← D.read_double N]
  exact (D.read_midpoint _ _ _ (add_add_add_comm ..) x).symm

variable {i k : ℕ}
abbrev tens (e : i + j = k) : D.X k ≅ₒ D.X i ⊗ₒ D.X j := (D.tensIso e).fiber

lemma read_braid (e : i + j = k) (e' : j + i = k) :
    Stage.Sq (D.tens e).hom (D.tens e').hom
      (D.read (Sq.braid F e e')) (Stage.Obj.braid _ _).hom := by
  obtain ⟨f,h,m⟩ := D.braid e e'
  have eq : f = D.read (Sq.braid F e e') := by
    ext x
    have g := m x
    rw [D.graph_eq, Hom.mem_ker] at g
    exact neg_add_eq_zero.mp g
  rw [← eq]
  exact ⟨h⟩

lemma distR_apply {G : Stage} [G.Tensor] {X Y Z : G.Obj} (t : Z ≅ₒ X ⊗ₒ Y)
    (f : X.End) (x : X ⊗ₒ Y) :
    distR t (((-f).prod X.id ⊗ₕ Y.id) x) = (-t.symm ((f ⊗ₕ Y.id) x), t.symm x) := by
  simp [distR]

lemma read_cylinder (e : i + j = k) (M : Sq F i) :
    Stage.Sq (D.tens e).hom (D.tens e).hom (D.read (M.tens e 1)) (D.read M ⊗ₕ (D.X j).id) := by
  have inc : ((-D.read M).prod (D.X i).id ⊗ₕ (D.X j).id).range ≤ D.graph M ⊗ₛ ⊤ := by
    rw [Hom.range_tens]
    refine Cut.tens_mono ?_ le_top
    intro y h
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp h
    exact D.graph_mem M x
  apply Stage.Sq.of_apply; intro x
  have m := (distR (D.tens e)).map_mem
    (inc (((-D.read M).prod (D.X i).id ⊗ₕ (D.X j).id).range_mem (D.tens e x)))
  rw [distR_apply, Iso.symm_apply_apply, ← D.cylinder, D.graph_eq, Hom.mem_ker, row_apply] at m
  rw [← neg_add_eq_zero.mp m]
  exact (D.tens e).apply_symm_apply _

lemma read_cylinder' (e : i + j = k) (N : Sq F j) :
    Stage.Sq (D.tens e).hom (D.tens e).hom (D.read (Sq.tens e 1 N)) ((D.X i).id ⊗ₕ D.read N) := by
  have e' : j + i = k := (Nat.add_comm ..).trans e
  refine Stage.Sq.of_right ?_ (D.read_braid e e') (Iso.injective _)
  rw [← D.read_mul, Sq.braid_tens, D.read_mul, braid_nat]
  exact (D.read_braid e e').horiz (D.read_cylinder e' N)

lemma read_tens (e : i + j = k) (M : Sq F i) (N : Sq F j) :
    Stage.Sq (D.tens e).hom (D.tens e).hom (D.read (M.tens e N)) (D.read M ⊗ₕ D.read N) := by
  have h := (D.read_cylinder e M).horiz (D.read_cylinder' e N)
  rwa [← D.read_mul, ← Sq.tens_mul, one_mul, mul_one,
    Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id] at h

lemma unitLeft (j) :
    (D.X j).id = (D.X j).unitLeft.hom ∘ₒ
      D.unitIso.fiber.hom ⊗ₕ (D.X j).id ∘ₒ (D.tens (Nat.zero_add j)).hom := by
  have h := (D.read_braid (Nat.zero_add j) (Nat.add_zero j)).w
  rw [Sq.braid_left_unit, D.read_one] at h
  rw [← unitRight_braid, Hom.assoc, (braid_sq _ _).w_assoc, ← h]
  exact D.unitRight j

/-- Extract coordinate actions from cuts. -/
public def coGraphs [A.G.Rational] : CoGraphs F v where
  weight := D.weight
  coprime := D.coprime
  U := D.U
  large := D.large
  B := D.B
  neutral := D.neutral
  rank := D.rank
  unitIso := D.unitIso
  tensIso := D.tensIso
  assoc := D.assoc
  unitRight := D.unitRight
  unitLeft := D.unitLeft
  map j := {
    toFun := D.read
    map_zero' := D.read_zero j
    map_add' := D.read_add
    map_one' := D.read_one j
    map_mul' := D.read_mul }
  tendsto_rank := D.tendsto_rank
  braid e e' := (D.read_braid e e').w
  tens_nat e M N := (D.read_tens e M N).w
  graph_deg h := D.graph_eq _ ▸ D.graph_deg h
  fork_deg h h' := D.fork_eq .. ▸ D.fork_deg h h'
  depth ht h := D.graph_eq _ ▸ D.depth ht h

end Mirror
end OAI.NumberTheory.BSD.C02
