module

public import OAI.NumberTheory.HeckeWeil.G.Relative
public import OAI.NumberTheory.BSD.C02.Boreal.GaussianLift
public import OAI.NumberTheory.BSD.C02.Launch.Base
public import OAI.NumberTheory.BSD.C05.Sep.StageFlag
public import OAI.NumberTheory.BSD.C02.Fence.Defs
public import OAI.NumberTheory.BSD.C05.Sep.Tests
import OAI.NumberTheory.HeckeWeil.G.RelativeRoot
import OAI.NumberTheory.HeckeWeil.AR.ProductProof
import OAI.NumberTheory.HeckeWeil.G.Trim
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C02.Fence.Mesh
import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Preparing payloads on the generic side
-/

/-!
## Payload for binary permutation data

A Gaussian lift supplies this payload: an entropy geometry embedded
in the stage with Gaussian relative displacements (i.e. the
displacement for **each pair** is Gaussian).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil AR G Ent

variable {P : Type} {ν : P → ℝ} {s : Ent.Scale}

/-- Entropy states realize in a stage compatibly with cleanliness. -/
structure Beacon (M : Sys s ν) (S : Stage ν) where
  r : Recode (frame s) S.F
  gen : Site M.G S.X r
  height {A} (x : M.G A) : S.h (gen x) = M.h x
  relative {A} (x y : M.G A) : RelativeGaussian (gen x) (gen y)

end OAI.NumberTheory.BSD.C02
end
end

/-!
## Gaussian lifts give the binary payload
-/

public section

namespace OAI.NumberTheory.BSD.C02.GaussianLift

open HeckeWeil AR G Ent

variable {P : Type} {ν : P → ℝ} {s : Ent.Scale}
variable {M : Sys s ν} {S : Stage ν} (L : GaussianLift M S)

attribute [local instance] productDisplAPI

/-- All pairwise displacements are Gaussian. Same argument as
`OAI.NumberTheory.HeckeWeil.G.Upgrade.relative`: joint tensor roots exist for every order and are
score-Gaussian. -/
lemma beacon_relative {A} (x y : M.G A) :
    RelativeGaussian (L.gen x) (L.gen y) := by
  apply relative_of_roots
  intro n hn
  obtain ⟨_, g, h⟩ := L.roots A n hn
  obtain ⟨_, c, p, e⟩ := h x
  obtain ⟨_, d, q, f⟩ := h y
  exact ⟨_, g, _, _, c, d, p.both_le q, e, f⟩

def beacon : Beacon M S where
  r := L.r
  gen := L.gen
  height := L.height_eq
  relative := L.beacon_relative

end OAI.NumberTheory.BSD.C02.GaussianLift
end

section
/-!
## Clean cuts

Every level of a height-zero flag has height zero.
-/

open OAI.NumberTheory.HeckeWeil.AR Region

namespace OAI.NumberTheory.HeckeWeil.G.Stage

variable {P : Type} {ν : P → ℝ} (S : Stage ν) {a : S.F}

public lemma clean_ind_cut {x : S.X a} (hx : S.h x = 0) (t : ℝ) :
    S.h (ind (cut x t)) = 0 := by
  change _ ∈ S.cleanSet a
  apply Geo.closed.mem_of_tendsto (tendsto_clip_cut x t)
  change x ∈ S.cleanSet a at hx
  exact .of_forall fun _ => Region.Lat.sup_mem
    (Region.Lat.inf_mem (ShiftClosed.shift_mem (DilClosed.dil_mem hx _) _) (S.h_anchor _))
    (S.h_anchor _)

end OAI.NumberTheory.HeckeWeil.G.Stage
end

/-!
## Generic flag realization

At a launch from metric stage to arithmetic category, realize **every**
state of the generic web as a flag in the generic category. Calls of
displacement, distance, gate actions, and tensor product are respected.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.LaunchBase

open HeckeWeil G AR ShaFiniteness.Stage.Obj

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {a b : S.F}
variable {C : ShaFiniteness.Stage} [C.Tensor] [C.Full] (L : LaunchBase S C)

/-- Realize a generic state. -/
def genF (x : S.X a) : (L.obj a).Flt := ShaFiniteness.push (L.gen a) x

lemma embed_gen (a : S.F) : ShaFiniteness.Embed 1 (L.gen a) where
  nonneg := zero_le_one
  top := (L.gen a).map_top
  mono := (L.gen a).mono
  len_eq u := by rw [Pixel.len_cut, L.vol_obj]
  inf := (L.gen a).map_inf

lemma cut_genF (x : S.X a) (t : ℝ) :
    cut (L.genF x) t = L.gen a (cut x t) :=
  (L.embed_gen a).toPush.cut_push (Y := (L.obj a).Flt) _ _

lemma genF_zero : L.genF (0 : S.X a) = 0 :=
  (L.embed_gen a).toPush.push_zero (X := S.X a) (Y := (L.obj a).Flt)

lemma call_genF (x y : S.X a) (t : ℝ) :
    call (L.genF x) (L.genF y) t = call x y t :=
  ((L.embed_gen a).call_push (Y := (L.obj a).Flt) ..).trans (one_mul _)

lemma dist_genF (x y : S.X a) :
    dist (L.genF x) (L.genF y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <|
    ((L.embed_gen a).dist_push_sq (Y := (L.obj a).Flt) ..).trans (one_mul _)

lemma genF_cadd (x y : S.X a) :
    L.genF (cadd x y) = cadd (L.genF x) (L.genF y) :=
  (L.embed_gen a).push_cadd (Y := (L.obj a).Flt) ..

lemma genF_act (g : a ⟶ᵍ b) (x : S.X a) :
    L.genF (g ▷ᵍ x) = (L.gate g).mapF (L.genF x) := by
  apply cut_ext
  intro t
  rw [Iso.cut_mapF, cut_genF, cut_genF, cut_act, L.gen_act]

lemma cut_genF_ten_zero (x : S.X a) (b : S.F) (t : ℝ) :
    cut ((L.tens a b).mapF (L.genF (x ⊗ᵍ S.X.o b))) t =
      cut (L.genF x) t ⊗ₛ ⊤ := by
  have e : (L.tens a b).hom ∘ₒ (L.tens a b).symm.hom = (_ : C.Obj).id :=
    Hom.ext (L.tens a b).apply_symm_apply
  rw [Iso.cut_mapF, cut_genF, cut_genF, cut_ten_zero, L.gen_cylR, ← Hom.comp_map, e, Hom.id_map]

lemma cut_genF_zero_ten (a : S.F) (y : S.X b) (t : ℝ) :
    cut ((L.tens a b).mapF (L.genF (S.X.o a ⊗ᵍ y))) t =
      ⊤ ⊗ₛ cut (L.genF y) t := by
  rw [← S.X.act_swap, L.genF_act, Iso.cut_mapF, Iso.cut_mapF, ← Hom.comp_map, L.swap,
    Hom.comp_map, ← Iso.cut_mapF, L.cut_genF_ten_zero, map_braid_tens]

/-- Realization respects tensor: the RHS is the push formula for the
tensor of two flags. -/
lemma genF_ten (x : S.X a) (y : S.X b) :
    (L.tens a b).mapF (L.genF (x ⊗ᵍ y)) =
      cadd (ShaFiniteness.pushF (· ⊗ₛ ⊤) (L.genF x)) (ShaFiniteness.pushF (⊤ ⊗ₛ ·) (L.genF y)) := by
  have h : x ⊗ᵍ y = cadd (x ⊗ᵍ S.X.o b) (S.X.o a ⊗ᵍ y) := by
    rw [← ten_cadd, cadd_zero, zero_cadd]
  have f {X Y : C.Obj} (e : X ≅ₒ Y) (u v : X.Flt) :
      e.mapF (cadd u v) = cadd (e.mapF u) (e.mapF v) :=
    e.embed_map.push_cadd (Y := Y.Flt) ..
  rw [h, genF_cadd, f]
  unfold ShaFiniteness.pushF ShaFiniteness.push
  rw [← funext (L.cut_genF_ten_zero x b), ← funext (L.cut_genF_zero_ten a y),
    assemble_cut, assemble_cut]

end OAI.NumberTheory.BSD.C02.LaunchBase
end
end

/-!
## From separating flags to category displacement tests

For a launch, compare the displacement in any gate test with that
of the array cuts of the flag. Rounding on an n-step mesh introduces
error ≤ 4K/n. We apply the mesh comparison on the metric side, where
we know the dispersion and bounds of the original (unrounded) flag;
length preservation for meets and the array operations let the comparison
go through directly.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.Sep.Gate

open C02 HeckeWeil AR G ShaFiniteness.Stage.Obj
open Fintype (card)

variable {P : Type} {ν : P → ℝ} {S : Stage ν}
variable {D : Slot} (g : Gate D)

private abbrev both : Slots := g.k.slots.prod D.slots

section reshape
variable {C : ShaFiniteness.Stage}

private def collapse (X : C.Obj) :
    C.copies g.k (C.copies D X) ⟶ₒ C.copies g.both X :=
  Hom.pi (fun ij => ShaFiniteness.Stage.Obj.eval _ ij.2 ∘ₒ ShaFiniteness.Stage.Obj.eval _ ij.1)

private lemma collapse_inj (X : C.Obj) : Function.Injective (g.collapse X) := by
  intro x y h
  funext i d
  exact congrFun h (i,d)

private lemma collapse_act [C.Rational] (X : C.Obj) :
    g.collapse X ∘ₒ g.act X =
      X.matrix (C.rat.map X) g.mat ∘ₒ g.collapse X := by
  apply Hom.ext
  intro x
  funext ij
  change g.act X x ij.1 ij.2 = X.matrix _ g.mat (g.collapse X x) ij
  rw [act_apply, matrix_apply, Fintype.sum_prod_type]
  rfl

end reshape

section samples
variable {C : ShaFiniteness.Stage} [C.Tensor]
variable (L : LaunchBase S C) {a : S.F} (x : S.X (S.F.copy D.slots ▣ a))

/-- Meet lengths on copies compare to lengths of metric cuts,
scaled by the full array volume. -/
private lemma len_collapse
    {U V : (C.copies g.k (C.copies D (L.obj a))).Cut}
    {u v : Obj (S.X (S.F.copy g.both ▣ a))}
    (hu : (g.collapse _).map U = L.arr a g.both u)
    (hv : (g.collapse _).map V = L.arr a g.both v) :
    len (U ⊓ V) = (card D : ℝ) * card g.k * len (u ⊓ v) := by
  rw [← Hom.len_map_of_injective (g.collapse_inj _),
    Hom.map_inf_of_injective (g.collapse_inj _), hu, hv,
    ← Pixel.map_inf, Pixel.len_cut, L.vol_arr]
  have : card g.both = card g.k * card D := Fintype.card_prod _ _
  rw [this, Nat.cast_mul, mul_comm (card g.k : ℝ)]

variable [C.Rational] (s : Schedule) (l : ShaFiniteness.Levels)

/-- Exact formula on the grid. -/
private lemma disp_grid
    (hl : ∀ i, l.jump i = 2 * s.K / l.n) :
    g.disp s (fun i => L.arr a D.slots (l.sample x i)) =
      dist (l.round (g.mReps x)) (l.round (mix g.both g.glq (g.mReps x))) := by
  let y := g.mReps x
  let z := mix g.both g.glq y
  have h (i) : len (l.sample y i) = len (l.sample z i) := by
    dsimp only [z, ShaFiniteness.Levels.sample]
    rw [← len_ind (cut (mix ..) _), ind_cut_mix, len_mix, len_ind]
  have hs := s.pos
  change _ = dist (l.flag (l.sample y)) (l.flag (l.sample z))
  rw [l.dist_flag_of_jump_eq _ hl (l.sample_anti y) (l.sample_anti z) h]
  swap; · positivity
  let V : Fin l.n → (C.copies g.k (C.copies D (L.obj a))).Cut := fun i =>
    Cut.pi fun _ => L.arr a D.slots (l.sample x i)
  have hy (i) : (g.collapse _).map (V i) = L.arr a g.both (l.sample y i) := by
    dsimp only [ShaFiniteness.Levels.sample, y, mReps]
    rw [cut_act, cut_stack]
    exact (L.arr_block ..).symm

  have hz (i) : (g.collapse _).map ((g.act _).map (V i)) =
      L.arr a g.both (l.sample z i) := by
    rw [← Hom.comp_map, collapse_act, Hom.comp_map, hy]
    dsimp only [ShaFiniteness.Levels.sample, z]
    rw [cut_mix, L.arr_mix, mat_glq]
  unfold disp
  change _ * Real.sqrt (2 * (∑ i, ∑ j,
    (len (V i ⊓ V j) - len (V i ⊓ (g.act _).map (V j)))) / _) = _
  congr 2
  simp_rw [g.len_collapse L (hy _) (hy _), g.len_collapse L (hy _) (hz _),
    ← mul_sub, ← Finset.mul_sum]
  rw [mul_div_assoc, mul_div_cancel_left₀]
  exact (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)).ne'

end samples

variable {C : ShaFiniteness.Stage} [C.Tensor] [C.Rational]

/-- Comparison for the uniform mesh (the formula for thresholds is
also used at the neutral category). -/
public lemma disp_arr_approx (L : LaunchBase S C) (s : Schedule)
    {a : S.F} {x : S.X (S.F.copy D.slots ▣ a)}
    (hx : InCap (-s.K) s.K x)
    {n : ℕ} (hn : 0 < n) :
    |g.disp s (fun i : Fin n =>
        L.arr a D.slots (cut x (-s.K + i.succ.val * (2 * s.K / n)))) -
      g.mDisp x| ≤ 4 * s.K / n := by
  have hs := s.pos
  let l := ShaFiniteness.Levels.uniform n (-s.K) (2 * s.K / n) (by positivity)
  change |g.disp s (fun i => L.arr a D.slots (l.sample x i)) - _| ≤ _
  have hl (i) : l.jump i = 2 * s.K / n := ShaFiniteness.Levels.uniform_jump ..
  rw [g.disp_grid L x s l hl, mDisp]

  have e₀ : l.lo = -s.K := ShaFiniteness.Levels.uniform_lo ..
  have e₁ : l.hi = s.K := by
    unfold l
    rw [ShaFiniteness.Levels.uniform_hi, mul_div_cancel₀ _ (by positivity)]
    ring
  have hy : InCap l.lo l.hi (g.mReps x) := by
    rw [e₀, e₁]
    exact (inCap_stack g.k.slots (fun _ => hx)).gact _
  have hz : InCap l.lo l.hi (mix g.both g.glq (g.mReps x)) := by
    constructor
    · simpa using (mix_le_iff g.both g.glq _ _).mpr hy.1
    · simpa using (mix_le_iff g.both g.glq _ _).mpr hy.2
  rw [← Real.dist_eq]
  refine (dist_dist_dist_le _ _ _ _).trans
    ((add_le_add (l.dist_round hy) (l.dist_round hz)).trans ?_)
  rw [Lat.rate_one, Real.sqrt_one, one_mul]
  have hem := l.mesh_le (by positivity) (fun i => (hl i).le)
  exact (add_le_add hem hem).trans_eq (by ring)

end OAI.NumberTheory.BSD.Sep.Gate
end
