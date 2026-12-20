module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathDivisor
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.H.DisjointDiv
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PicDiv
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Pencil
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cartier

/-! Parallel path divisors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

lemma pointBpf {x y : Γ} (h : x ≠ y) : Bpf (pointS x) (pointS y) := by
  rw [pointS_eq, pointS_eq, bpf_iff_isCoprime]
  exact Curve.coprime_zAt (torpt_injective.ne h)

lemma pointDivisor (x : Γ) {B : Type} [CommRing B] (φ : KB →+* B) :
    Divisor (M.extend φ (pointS x)) ((tor (X := pt KB) x).base φ) := by
  let := Curve.aux.smooth_map φ
  rw [pointS, stepM, tor_neg, one_smul, ← sub_eq_neg_add]
  let p : pt B ⟶ Curve.aux.X B := (tor (X := pt KB) x).base φ
  exact (Curve.divisor_point p : _)

lemma divUniversal (D : Finset Γ) :
    UniversalDiv (divS D) (fun x : D => tor (X := pt KB) x) := by
  rw [divS, ← Finset.prod_attach]
  exact DivisorFamily.universal_prod (s := fun x : D => pointS x)
    (u := fun x => tor (X := pt KB) x)
    (fun _ _ h => pointBpf (Subtype.val_injective.ne h))
    (fun _ => pointS_mem _) (fun φ x => pointDivisor x φ)

lemma PathDivisor.sect_pull (a : Tor2) (w : BVec) :
    sect a w = (row 0 (perp w)).comap (pointS (height a w)) := by
  rw [sect, pointS, normal, centered, row_eq (-_), stepM, one_smul]
  rfl

/-- Parallel divisor configuration in a primitive direction. -/
structure Parallel (w : BVec) where
  k : ℕ
  a : Fin k → Tor2
  prim : IsCoprime (w 0) (w 1)
  inj : Function.Injective (fun i => PathDivisor.height (a i) w)

namespace Parallel

variable {w : BVec}

lemma exists_card (hw : IsCoprime (w 0) (w 1)) (k : ℕ) :
    ∃ P : Parallel w, P.k = k := by
  let e := (@Fin.valEmbedding k).trans (Infinite.natEmbedding Γ)
  choose a ha using fun i => PathDivisor.height_surjective hw (e i)
  exact ⟨⟨k,a,hw,by simpa only [ha] using e.injective⟩,rfl⟩

variable (P : Parallel w)

def Z : Line surf := ∑ i, PathDivisor.line (P.a i) w
def z : surf.Fn := ∏ i, PathDivisor.sect (P.a i) w
def g (i : Fin P.k) := path (P.a i) w
def weight : BMat := (P.k : ℤ) • outer (perp w)

lemma width : IsMat P.Z P.weight := by
  simpa only [Z, weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    natCast_zsmul] using IsMat.sum (s := Finset.univ) (fun i _ => PathDivisor.width (P.a i) w)

lemma mem : P.z ∈ P.Z.sects :=
  Line.prod_mem _ _ fun _ _ => PathDivisor.mem _ _

lemma qzero : qval P.weight w = 0 := by
  rw [weight, smul_qval, qval_outer, perp_dot_self]; simp

lemma bpf {i j} (hne : i ≠ j) :
    Bpf (PathDivisor.sect (P.a i) w) (PathDivisor.sect (P.a j) w) := by
  simp only [PathDivisor.sect_pull]
  exact (pointBpf (P.inj.ne hne)).comap _

lemma universal : UniversalDiv P.z P.g :=
  DivisorFamily.universal_prod (u := P.g)
    (fun _ _ h => P.bpf h) (fun _ => PathDivisor.mem ..)
    (fun φ _ => PathDivisor.divisor _ P.prim φ)

lemma z_zero_iff (x : Tor2) :
    P.z (torspt x) = 0 ↔ ∃ i, PathDivisor.sect (P.a i) w (torspt x) = 0 :=
  DivisorFamily.prod_zero_iff (fun _ _ h => P.bpf h) (torspt x)

lemma image (x : Tor2) :
    P.z (torspt x) = 0 ↔ ∃ i y, pathT (P.a i) w y = x :=
  (P.z_zero_iff x).trans (exists_congr fun _ => PathDivisor.imageT _ P.prim x)

open PathDivisor

variable (b : Tor2) (v : BVec) (hv : perp w ⬝ᵥ v ≠ 0)

def offsets : Fin P.k ↪ Γ where
  toFun i := height (P.a i) w - height b w
  inj' := fun _ _ h => P.inj (sub_left_inj.mp h)

/-- Crossings with this positive divisor, as coordinates on a given path. -/
def crossings : Finset Γ :=
  Γ.zpull (perp w ⬝ᵥ v) (Finset.univ.map (P.offsets b))

include hv

lemma crossings_card : ((P.crossings b v).card : ℤ) = qval P.weight v := by
  rw [crossings, Γ.card_zpull hv, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    weight, smul_qval, qval_outer]
  simp [mul_comm]

lemma crossing (x : Γ) :
    evalT ((path b v).comap P.z) x = 0 ↔ x ∈ P.crossings b v := by
  rw [evalT_apply, Hom.comap_apply, path_torpt, P.z_zero_iff, crossings,
    Γ.mem_zpull hv, Finset.mem_map]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  rw [sect_zero_torspt, height, rowT_pathT, add_comm]
  exact eq_sub_iff_add_eq.symm.trans eq_comm

lemma divide [CodeFacts] {D : Finset Γ} (h : P.crossings b v ⊆ D) :
    ∃ c ∈ (divL D - P.Z.pull (path b v)).sects, divS D = c * (path b v).comap P.z := by
  have hZ := P.width.pull_path b v
  have hz := Line.comap_mem _ (path b v) P.mem
  let L := divL D - P.Z.pull (path b v)
  have e : P.Z.pull (path b v) + L = divL D := add_sub_cancel ..
  have hd : divS D ∈ (P.Z.pull (path b v) + L).sects := e.symm ▸ divS_mem D
  obtain ⟨w,hw,he⟩ := CodeFacts.code_div hZ (P.crossings_card b v hv) (evalT_mem hz)
    (P.crossing b v hv) (evalT_mem hd) (fun x hx => (evalT_divS_zero ..).mpr (h hx))
  obtain ⟨c,hc,rfl⟩ := mem_code.mp hw
  refine ⟨c,hc,?_⟩
  rw [mul_comm]
  exact CodeFacts.sect_ext hd (Line.mul_mem hz hc) (by rw [map_mul, he])

end Parallel
end OAI.NumberTheory.BSD.RADCOM.C11EC
