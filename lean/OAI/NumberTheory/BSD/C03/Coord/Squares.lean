module

public import OAI.NumberTheory.BSD.C02.Launch.CoGraphs
public import OAI.NumberTheory.BSD.C03.Lit.Rank
public import OAI.NumberTheory.BSD.C03.Lit.Cost
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.C03.Lit.Clear
import OAI.NumberTheory.BSD.Cat.Mat.KLin

namespace OAI.NumberTheory.BSD.C02.CoGraphs
open ShaFiniteness Stage Obj Function HeckeWeil.AR Filter
open Graphs Lit Space
open scoped Classical Topology

noncomputable section

variable {F : NF} {A : AC} [A.Tensor] {v : F.Pl → A.Place} {i j k : ℕ}

@[expose] public section

abbrev box (i : ℕ) : Space where
  idx := Idx i
  grade := i
  bound := ⟨1, .of_forall (by simp)⟩

abbrev MatrixAt (i : ℕ) := (box i).Mat (box i)

abbrev mboth (e : i + j = k) : ((box i).tens (box j)).Mat (box k) :=
  .reindex (append e)

abbrev mparts (e : i + j = k) : (box k).Mat ((box i).tens (box j)) :=
  .reindex fun D => (append e D).symm

@[simp] theorem mparts_both (e : i + j = k) : mparts e * mboth e = 1 :=
  Mat.reindex_symm_mul_reindex _

@[simp] theorem mboth_parts (e : i + j = k) : mboth e * mparts e = 1 :=
  Mat.reindex_mul_reindex_symm _

def literal (m : Sq F i) : MatrixAt i :=
  ⟨fun D => (m D).map F.field.val.toRingHom⟩

variable (c : CoGraphs F v)

abbrev Arrow (i : ℕ) := (c.B i).fiber.End

def Seed (M : MatrixAt i) (f : c.Arrow i) : Prop :=
  ∃ m : Sq F i, (∀ᶠ D in dlarge, M D = literal m D) ∧ f = c.map i m

def Read (M : MatrixAt i) (f : c.Arrow i) : Prop :=
  ∃ (z : ℕ+ → ℂ) (d : c.Arrow i), (∀ D, z D ≠ 0) ∧
    c.Seed (.scalar _ z) d ∧ c.Seed (z • M) (d ∘ₒ f)

end

variable {M N : MatrixAt i} {P : MatrixAt j} {z : ℕ+ → ℂ}

/-! Seeds -/
variable {c : CoGraphs F v} {f g : c.Arrow i} {h : c.Arrow j}

theorem literal_apply (m : Sq F i) (D) :
    literal m D = (m D).map F.field.val.toRingHom := rfl

namespace Seed

lemma one : c.Seed (i := i) 1 (c.B i).fiber.id :=
  ⟨1, .of_forall fun _ => by
    rw [Mat.one_apply, literal_apply, Sq.one_apply, Matrix.map_one _ (map_zero _) (map_one _)],
    (map_one _).symm⟩

lemma neg (a : c.Seed M f) : c.Seed (-M) (-f) := by
  obtain ⟨m,h,rfl⟩ := a
  refine ⟨-m, ?_, (map_neg ..).symm⟩
  filter_upwards [h] with D hD
  rw [Mat.neg_apply, hD, literal_apply, literal_apply, Sq.neg_apply]
  rfl

lemma add (a : c.Seed M f) (b : c.Seed N g) : c.Seed (M + N) (f+g) := by
  obtain ⟨m,h,rfl⟩ := a
  obtain ⟨n,h',rfl⟩ := b
  refine ⟨m+n, ?_, (map_add ..).symm⟩
  filter_upwards [h,h'] with D hD hD'
  rw [Mat.add_apply, hD, hD', literal_apply, literal_apply, literal_apply, Sq.add_apply]
  rfl

lemma mul (a : c.Seed M f) (b : c.Seed N g) : c.Seed (M * N) (f ∘ₒ g) := by
  obtain ⟨m,h,rfl⟩ := a
  obtain ⟨n,h',rfl⟩ := b
  refine ⟨m*n, ?_, (map_mul (c.map i) ..).symm⟩
  filter_upwards [h,h'] with D hD hD'
  rw [Mat.mul_apply, hD, hD', literal_apply, literal_apply, literal_apply, Sq.mul_apply,
    Matrix.map_mul]

lemma congr (a : c.Seed M f) (e : ∀ᶠ D in dlarge, M D = N D) : c.Seed N f := by
  obtain ⟨m,h,rfl⟩ := a
  exact ⟨m, (e.and h).mono (fun _ hd => hd.1.symm.trans hd.2), rfl⟩

lemma tens (a : c.Seed M f) (b : c.Seed P h) (e : i + j = k) :
    c.Seed (mboth e * (M.tens P * mparts e))
      ((c.tensIso e).fiber.symm.hom ∘ₒ f ⊗ₕ h ∘ₒ (c.tensIso e).fiber.hom) := by
  obtain ⟨m,hm,rfl⟩ := a
  obtain ⟨n,hn,rfl⟩ := b
  refine ⟨m.tens e n, ?_, ?_⟩
  · filter_upwards [hm,hn] with D hm' hn'
    apply Matrix.ext
    intro x y
    obtain ⟨⟨r,s⟩,rfl⟩ := (append e D).surjective x
    obtain ⟨⟨t,u⟩,rfl⟩ := (append e D).surjective y
    rw [Mat.reindex_mul, Mat.mul_reindex, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Mat.tens_apply_apply, hm', hn']
    simp only [literal_apply, Matrix.map_apply, Sq.tens_append, map_mul]
  · rw [← c.tens_nat, ← Hom.assoc, Iso.symm_hom_comp, Hom.id_comp]

lemma rk (a : c.Seed M f) : f.rk = M.rank c.U := by
  obtain ⟨m,h,rfl⟩ := a
  refine tendsto_nhds_unique_of_eventuallyEq (c.tendsto_rank m) (M.tendsto_rank c.large) ?_
  filter_upwards [c.large h] with D hd
  rw [hd, literal_apply, matrix_rank_map]
  rfl

lemma unique (a : c.Seed M f) (b : c.Seed M g) : f = g := by
  have h := (a.add b.neg).rk
  rw [add_neg_cancel, Mat.rank_zero, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp (Hom.rk_eq_zero.mp h)

lemma central (a : c.Seed (.scalar _ z) f) (b : c.Seed N g) : f ∘ₒ g = g ∘ₒ f := by
  apply (a.mul b).unique
  rw [Mat.scalar_mul, ← Mat.mul_scalar]
  exact b.mul a

end Seed

lemma bijective_of_rk (he : f.rk = (box i).rank c.U) : Bijective f := by
  have e := (Seed.one (c := c) (i := i)).rk
  rw [Hom.rk_id, Mat.rank_one] at e
  exact ⟨Hom.rk_eq_src.mp (he.trans e.symm), Hom.rk_eq_tgt.mp (he.trans e.symm)⟩

lemma Seed.bijective (a : c.Seed (.scalar _ z) f) (hz : ∀ D, z D ≠ 0) : Bijective f :=
  bijective_of_rk (a.rk.trans (Mat.rank_scalar (.of_forall hz)))

lemma Seed.read (a : c.Seed M f) : c.Read M f := by
  refine ⟨1, (c.B i).fiber.id, fun _ => one_ne_zero, ?_, ?_⟩
  · rw [Mat.scalar_one]; exact one
  · rw [one_smul, Hom.id_comp]; exact a

public section

namespace Read

theorem congr (a : c.Read M f) (e : ∀ᶠ D in dlarge, M D = N D) : c.Read N f := by
  obtain ⟨z,d,hz,u,x⟩ := a
  exact ⟨z,d,hz,u,x.congr (e.mono fun D eD => by rw [Mat.smul_apply, Mat.smul_apply, eD])⟩

theorem one : c.Read (i := i) 1 (c.B i).fiber.id := Seed.one.read

theorem neg (a : c.Read M f) : c.Read (-M) (-f) := by
  obtain ⟨z,d,hz,u,x⟩ := a
  exact ⟨z,d,hz,u, by rw [smul_neg, Hom.comp_neg]; exact x.neg⟩

theorem add (a : c.Read M f) (b : c.Read N g) : c.Read (M + N) (f+g) := by
  obtain ⟨z,d,hz,u,x⟩ := a
  obtain ⟨w,e,hw,v,y⟩ := b
  refine ⟨z*w,d ∘ₒ e, fun i => mul_ne_zero (hz i) (hw i), ?_, ?_⟩
  · rw [← Mat.scalar_mul_scalar]; exact u.mul v
  · rw [smul_add, Hom.comp_add]
    apply Seed.add
    · rw [mul_comm z w, mul_smul, u.central v, Hom.assoc, ← Mat.scalar_mul]
      exact v.mul x
    · rw [mul_smul, Hom.assoc, ← Mat.scalar_mul]
      exact u.mul y

theorem zero : c.Read (i := i) 0 0 := by
  simpa using (one (c := c) (i := i)).add one.neg

theorem sum {ι : Type*} {M : ι → MatrixAt i} {f : ι → c.Arrow i} (s : Finset ι)
    (h : ∀ j, c.Read (M j) (f j)) :
    c.Read (∑ j ∈ s, M j) (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact (h _).add ih

theorem mul (a : c.Read M f) (b : c.Read N g) : c.Read (M * N) (f ∘ₒ g) := by
  obtain ⟨z,d,hz,u,x⟩ := a
  obtain ⟨w,e,hw,v,y⟩ := b
  refine ⟨w*z,e ∘ₒ d, fun i => mul_ne_zero (hw i) (hz i), ?_, ?_⟩
  · rw [← Mat.scalar_mul_scalar]; exact v.mul u
  · have t := x.mul y
    rw [Mat.mul_smul, Mat.smul_mul, ← mul_smul] at t
    rw [← Hom.assoc, Hom.assoc e d, v.central x, Hom.assoc]
    exact t

theorem tens (a : c.Read M f) (b : c.Read P h) (e : i + j = k) :
    c.Read (mboth e * (M.tens P * mparts e))
      ((c.tensIso e).fiber.symm.hom ∘ₒ f ⊗ₕ h ∘ₒ (c.tensIso e).fiber.hom) := by
  obtain ⟨z,d,hz,u,x⟩ := a
  obtain ⟨w,l,hw,v,y⟩ := b
  refine ⟨z*w, (c.tensIso e).fiber.symm.hom ∘ₒ d ⊗ₕ l ∘ₒ (c.tensIso e).fiber.hom,
    fun i => mul_ne_zero (hz i) (hw i), ?_, ?_⟩
  · have t := u.tens v e
    rw [Mat.scalar_tens_scalar, Mat.scalar_mul, Mat.mul_smul, mboth_parts] at t
    exact t
  · have t := x.tens y e
    rw [Mat.smul_tens, Mat.tens_smul, ← mul_smul, Mat.smul_mul, Mat.mul_smul] at t
    rw [Hom.assoc, Hom.assoc, ← Hom.assoc (c.tensIso e).fiber.hom,
      Iso.hom_symm_comp, Hom.id_comp, ← Hom.assoc (d ⊗ₕ l), ← Hom.tens_comp]
    exact t

theorem rk (a : c.Read M f) : f.rk = M.rank c.U := by
  obtain ⟨z,d,hz,u,x⟩ := a
  rw [← Hom.rk_comp_of_injective (u.bijective hz).1 f, x.rk]
  apply le_antisymm
  · rw [← Mat.scalar_mul]
    exact Mat.rank_mul_le_right _ _ c.large
  · have e : Mat.scalar (box i) z⁻¹ * (z • M) = M := by
      rw [Mat.scalar_mul, ← mul_smul, show z⁻¹ * z = 1 from funext fun D => inv_mul_cancel₀ (hz D),
        one_smul]
    exact (congrArg (fun m : MatrixAt i => m.rank c.U) e).symm.trans_le
      (Mat.rank_mul_le_right _ _ c.large)

theorem unique (a : c.Read M f) (b : c.Read M g) : f = g := by
  have h := (a.add b.neg).rk
  rw [add_neg_cancel, Mat.rank_zero, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp (Hom.rk_eq_zero.mp h)

end Read

theorem read_sq (c : CoGraphs F v) (m : Sq F i)
    (e : ∀ᶠ D in dlarge, M D = literal m D) : c.Read M (c.map i m) :=
  Seed.read ⟨m,e,rfl⟩

end

/-! Clearing -/

private theorem represent {b : ℝ} (hb : 0 ≤ b)
    (hM : M.Cost (b • Budget.rat none : Budget F.field))
    (hi : ∀ᶠ D in dlarge, ∀ x y, IsIntegral ℤ (M D x y)) :
    ∃ m : Sq F i, Growth m b ∧ ∀ᶠ D in dlarge, M D = literal m D := by
  let n : Squares F i := fun D => Matrix.of fun x y =>
    if h : M D x y ∈ F.field ∧ IsIntegral ℤ (M D x y) then ⟨M D x y,h.1⟩ else 0
  have hn (D x y) : IsIntegral ℤ (n D x y) := by
    simp only [n, Matrix.of_apply]
    split
    · rename_i h
      exact isIntegral_algebraMap_iff.mp h.2
    · exact isIntegral_zero
  have he : ∀ᶠ D in dlarge, ∀ x y, M D x y = ↑(n D x y) := by
    filter_upwards [hM.over, hi] with D hd hd' x y
    simp [n, hd, hd']
  have hg : Growth n b := by
    refine ⟨hb, fun ε hε => ?_⟩
    filter_upwards [hM.uniform hε, he] with D hd hd' f x y
    simpa [hd', Spot.world_abs, Budget.rat_apply, radius] using hd (Spot.arch f).world x y
  refine ⟨⟨n,hn,b,hg⟩, hg, ?_⟩
  filter_upwards [he] with D hd
  exact Matrix.ext hd

public section

variable {d : Budget F.field}

theorem clear (hM : M.Cost d) (hd : 0 ≤ d) :
    ∃ z : ℕ+ → ℂ, (∀ D, z D ≠ 0) ∧
      (Mat.scalar .unit z).Cost (d.degree • Budget.rat none - d) ∧
      (∀ j, ∃ m : Sq F j, Growth m d.degree ∧
        ∀ᶠ D in dlarge, Mat.scalar (box j) z D = literal m D) ∧
      ∃ n : Sq F i, Growth n d.degree ∧
        ∀ᶠ D in dlarge, (z • M) D = literal n D := by
  obtain ⟨z,hz,hc,hi,hi'⟩ := hM.clear_nonneg hd
  refine ⟨z,hz,hc,fun j => ?_,?_⟩
  · refine represent (Budget.degree_nonneg hd)
      (hc.scalar.mono (sub_le_self _ hd)) ?_
    filter_upwards [hi] with D h x y
    rw [Mat.scalar_apply_apply]
    split
    · exact h
    · exact isIntegral_zero
  · have c := hM.smul hc
    rw [sub_add_cancel] at c
    exact represent (Budget.degree_nonneg hd) c hi'

theorem exists_read (c : CoGraphs F v) (h : M.Good F.field) : ∃ f, c.Read M f := by
  obtain ⟨d,hM⟩ := h.2
  obtain ⟨z,hz,-,a,n,-,hn⟩ := clear (hM.mono (le_sup_left (b := 0))) le_sup_right
  obtain ⟨m,-,hm⟩ := a i
  have s : c.Seed (.scalar _ z) (c.map i m) := ⟨m,hm,rfl⟩
  let e := Iso.mk (c.map i m) (s.bijective hz)
  refine ⟨e.symm.hom ∘ₒ c.map i n,z,e.hom,hz,s,?_⟩
  rw [← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]
  exact ⟨n,hn,rfl⟩

theorem deeper {M : MatrixAt 0} (hM : M.Cost d) {m : Sq F 0}
    (hm : ∀ᶠ D in dlarge, M D = literal m D) (p : F.Pl)
    {t : ℝ} (ht : d (Spot.finite (F := F.field) p.2).world < -t) :
    m.Deeper p t := by
  let w := (Spot.finite (F := F.field) p.2).world
  obtain ⟨s, hs, hs'⟩ := exists_between (show d w < -t from ht)
  refine ⟨-s, by linarith, ?_⟩
  filter_upwards [hm, hM.uniform (sub_pos.mpr hs)] with D hd h x y
  have e : d w + (s - d w) = s := by ring
  specialize h w x y
  rw [e, hd, literal_apply, Matrix.map_apply] at h
  rw [mul_neg, neg_neg]
  change w.v (m D x y) ≤ _ at h
  unfold w at h
  rw [Spot.world_abs] at h
  exact h

/-! Scalars -/
section
variable {G : Stage} [G.Tensor] (X Y : G.Obj)

def roll : G.unit.End →+* X.End :=
  (KLin.ofUnit (RingHom.id _)).map X

@[simp] theorem roll_unit (r : G.unit.End) : roll G.unit r = r := by
  rw [roll, KLin.ofUnit_map]
  rfl

theorem roll_tens (r : G.unit.End) : roll (X ⊗ₒ Y) r = roll X r ⊗ₕ Y.id :=
  KLin.map_tens ..

theorem roll_tens' (r : G.unit.End) : roll (X ⊗ₒ Y) r = X.id ⊗ₕ roll Y r :=
  KLin.map_tens' ..

variable {X Y}

theorem roll_comm (r : G.unit.End) (f : X ⟶ₒ Y) : f ∘ₒ roll X r = roll Y r ∘ₒ f :=
  Scalars.comm ..

theorem roll_mul (r s : G.unit.End) : roll X (r ∘ₒ s) = roll X r ∘ₒ roll X s :=
  map_mul (roll X) r s

theorem roll_id : roll X G.unit.id = X.id := map_one _

end

/-- Read a scalar as a generic endomorphism of the unit. -/
@[expose] def SRead (c : CoGraphs F v) (z : ℕ+ → ℂ) (r : A.G.unit.End) : Prop :=
  c.Read (.scalar (box 0) z) (roll _ r)

namespace SRead

variable {w : ℕ+ → ℂ} {r s : A.G.unit.End}

theorem one : c.SRead 1 A.G.unit.id := by
  rw [SRead, Mat.scalar_one, roll_id]; exact Read.one

theorem add (a : c.SRead z r) (b : c.SRead w s) : c.SRead (z+w) (r+s) := by
  rw [SRead, Mat.scalar_add, map_add]
  exact Read.add a b

theorem mul (a : c.SRead z r) (b : c.SRead w s) : c.SRead (z*w) (r ∘ₒ s) := by
  rw [SRead, ← Mat.scalar_mul_scalar, roll_mul]
  exact Read.mul a b

theorem unique (a : c.SRead z r) (b : c.SRead z s) : r = s := by
  apply (Hom.cancel_right c.unitIso.fiber.surjective).mp
  erw [← roll_unit r, ← roll_unit s, ← roll_comm, ← roll_comm, Read.unique a b]

theorem read (a : c.SRead z r) (i : ℕ) : c.Read (.scalar (box i) z) (roll _ r) := by
  have h := Read.tens a Read.one (zero_add i)
  simp only [Mat.scalar, Mat.smul_tens, Mat.one_tens_one, Mat.smul_mul, Mat.one_mul,
    Mat.mul_smul, mboth_parts, ← roll_tens] at h
  rw [← roll_comm, ← Hom.assoc, Iso.symm_hom_comp, Hom.id_comp] at h
  exact h

end SRead

theorem exists_sread (c : CoGraphs F v) (a : (Mat.scalar .unit z).Good F.field) :
    ∃ r, c.SRead z r := by
  obtain ⟨f,hf⟩ := c.exists_read (i:=0) a.scalar
  let e := c.unitIso.fiber
  let r : A.G.unit.End := e.hom ∘ₒ f ∘ₒ e.symm.hom
  have hr : roll _ r = f := by
    apply (Hom.cancel_left e.injective).mp
    erw [roll_comm, roll_unit]
    dsimp only [r]
    rw [ Hom.assoc, Hom.assoc, Iso.symm_hom_comp, Hom.comp_id]
  exact ⟨r, by rw [SRead, hr]; exact hf⟩

end
end
end OAI.NumberTheory.BSD.C02.CoGraphs
