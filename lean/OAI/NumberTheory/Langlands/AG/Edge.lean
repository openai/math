module

public import OAI.NumberTheory.Langlands.AG.WP.Off
public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec

import OAI.NumberTheory.Langlands.AG.SpaceResidue

/-!
# Edge sections on WP of lines

A general construction for a word-power input line.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.AG
namespace WordTensor

lemma power_smul {I R : Type} [CommRing R] {M : I → ModuleCat.{0} R}
    (i : I) (r : R) (a : M i) (n) :
    power i (r • a) n = r ^ n • power i a n := by
  induction n with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [power, power, ih, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul,pow_succ]

open QC QC.Line QC.Line.Frame

variable {k : Type} [CommRing k] {X Y : Space k} {I : Type}
  {A B : CommAlgCat.{0} k} {x : X A}

abbrev lines (L : I → Line X) (i : I) := (L i).sheaf
abbrev powerWord (L : I → Line X) (i : I) (n : ℕ) :=
  word (lines L) (List.replicate n i)

section
variable (L : I → Line X) (i : I) (n : ℕ)
    {M : QC X} (g : powerWord L i n ⟶ M)

lemma exists_powerSec :
    ∃ s : ((((L i).dual.pow n).sheaf).tensor M).Sec,
      ∀ {A} {x : X A} (e : (L i).Frame x), s.eval x =
        (e.dual.pow n).vec ⊗ₜ g.app x (power i e.vec n) := by
  refine exists_sec_of_local (M := (((L i).dual.pow n).sheaf.tensor M)) (L i).locallyNonempty_frames
    (fun (e : (L i).Frame _) => (e.dual.pow n).vec ⊗ₜ g.app _ (power i e.vec n)) ?_ ?_
  · intro A B x y φ h e
    rw [tensor_map_tmul, frames_map, ← dual_map, ← pow_map, vec_map,
      vec_map, ← g.naturality]
    exact congrArg (fun z => _ ⊗ₜ[B] g.app y z)
      (map_power (fun j => (lines L j).mapL φ h) i e.vec n)
  · intro A x e e'
    change (L i).Frame x at e e'
    rw [← e.scale_ratio e', dual_scale, pow_scale, vec_scale, vec_scale, power_smul,
      Hom.app_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
    simp [← mul_pow]

def powerSec : (((L i).dual.pow n).sheaf.tensor M).Sec :=
  (exists_powerSec L i n g).choose

lemma eval_powerSec (e : (L i).Frame x) :
    (powerSec L i n g).eval x =
      (e.dual.pow n).vec ⊗ₜ g.app x (power i e.vec n) :=
  (exists_powerSec L i n g).choose_spec e

set_option backward.isDefEq.respectTransparency.types false in
lemma pull_powerSec (f : Y ⟶ X) :
    (powerSec L i n g).pull f =
      powerSec (fun j => (L j).pull f) i n ((QC.pull f).map g) := by
  refine sec_ext_frame ((L i).pull f) fun {B y} e => ?_
  rw [eval_powerSec _ _ _ _ e]
  exact eval_powerSec L i n g ⟨e.coeffL⟩

end

/-- Edge-line iso from block and total-line isomorphisms. -/
def edgeIso (L K : Line X) (n : ℤ) (e : L.sheaf ≅ K.sheaf)
    {M N : QC X} (d : M ≅ N) :
    ((L.dual.pow n).sheaf.tensor M) ≅ ((K.dual.pow n).sheaf.tensor N) :=
  tensorIso (L.dual.powIso K.dual (dualIso _ _ e) n) d

lemma map_powerSec (L K : I → Line X) (i : I) (n : ℕ) {M N : QC X}
    (g : powerWord L i n ⟶ M) (g' : powerWord K i n ⟶ N)
    (e : ∀ j, (L j).sheaf ≅ (K j).sheaf) (d : M ≅ N)
    (comm : g ≫ d.hom = wordHom (M := lines L) (N := lines K) (fun j => (e j).hom) _ ≫ g') :
    (powerSec L i n g).map (edgeIso (L i) (K i) n (e i) d).hom =
      powerSec K i n g' := by
  refine sec_ext_frame (L i) fun {A x} a => ?_
  let b : (K i).Frame x := a.transport (e i)
  have h : a.To b (e i).hom := To.transport ..
  have hd : a.dual.To b.dual (dualIso _ _ (e i)).hom := h.inv.dual
  rw [Sec.eval_map, eval_powerSec _ _ _ _ a, eval_powerSec _ _ _ _ b]
  refine (tensorHom_app_tmul ..).trans ?_
  rw [(hd.pow n).vec, ← QC.comp_app, comm, QC.comp_app, ← h.vec]
  exact congrArg (fun z => (b.dual.pow n).vec ⊗ₜ[A] g'.app x z)
    (map_power (fun j => (e j).hom.appL x) i a.vec n)

end WordTensor

namespace WP

open WordTensor QC
variable {k : Type} [CommRing k] {X : Space k} {I : Type}
    [Finite I] (w : Weights I) (L : I → Line X) (i : I)
    {A : CommAlgCat.{0} k}

abbrev onSpace : Line (space w (lines L)) :=
  (L i).pull (π w (lines L))

abbrev edgeTwist : Line (space w (lines L)) :=
  ((onSpace w L i).dual.pow (w.mult i)).mul (line w (lines L))

def edgeLine : (edgeTwist w L i).sheaf.Sec :=
  powerSec (onSpace w L) i (w.mult i) (edge w (lines L) i)

lemma eval_edgeLine (p : space w (lines L) A) (e : (onSpace w L i).Frame p) :
    (edgeLine w L i).eval p =
      (e.dual.pow (w.mult i)).vec ⊗ₜ
        (edge w (lines L) i).app p (power i e.vec (w.mult i)) :=
  eval_powerSec _ _ _ _ e

lemma coeff_edgeLine {x : X A} (z : Vec (lines L) x) (hz : z.Regular w)
    (e : (onSpace w L i).Frame (z.pt hz)) :
    ((e.dual.pow (w.mult i)).mul (z.frame hz)).coeff
      ((edgeLine w L i).eval (z.pt hz)) = z.v i e.vec ^ w.mult i := by
  erw [eval_edgeLine _ _ _ _ e, Line.Frame.coeff_mul,
    Line.Frame.coeff_vec, one_mul, frame_edge]
  exact WordTensor.eval_power z.v i e.vec _

abbrev onAff : Line (aff (lines L)) :=
  (L i).pull (affπ (lines L))

def dualOf {Y : Space k} (K : Line Y) (a : K.sheaf ⟶ unit Y) :
    K.dual.sheaf.Sec where
  eval y := a.appL y
  naturality {A B x y} φ h := by
    apply (K.sheaf.isBC φ h).ext
    intro b
    exact (happ_map (E := K.bund) φ h _ b).trans (a.naturality φ h b).symm

/-- The affine block coordinate, as section of the dual. -/
def vi : (onAff L i).dual.sheaf.Sec :=
  dualOf _ (affV (lines L) i)

omit [Finite I] in
lemma coeff_vi (p : aff (lines L) A) (e : (onAff L i).Frame p) :
    e.dual.coeff ((vi L i).eval p) = p.val.2.v i e.vec := rfl

lemma edge_aff (p : aff (lines L) A) (a) :
    let z := (affι w (lines L)).app p
    (edge w (lines L) i).app z (power i a (w.mult i)) =
      p.val.2.v i a ^ w.mult i • (boundary w (lines L)).eval z := by
  have hr := Pivot.u.slice_le w p.property
  change (edge w (lines L) i).app (p.val.2.pt hr) (power i a (w.mult i)) =
      p.val.2.v i a ^ w.mult i • (boundary w (lines L)).eval (p.val.2.pt hr)
  apply (p.val.2.frame hr).coeff_injective
  erw [Line.Frame.coeff_smul, frame_edge, ← Pivot.sec_u, Pivot.frame_sec,
    show Pivot.u.coord p.val.2 = 1 from p.property, one_pow, mul_one]
  exact WordTensor.eval_power p.val.2.v i a _

private lemma tensor_pow {Y : Space k} (K : Line Y) (M : QC Y) (s : K.sheaf.Sec)
    (t : M.Sec) (n : ℕ) (x : Y A) (e : K.Frame x) :
    ((K.powSec s n).tensor t).eval x =
      (e.pow n).vec ⊗ₜ (e.coeff (s.eval x) ^ n • t.eval x) := by
  rw [Sec.eval_tensor, ← e.coeff_powSec, ← TensorProduct.smul_tmul,
    Line.Frame.coeff_smul_vec]

lemma aff_edgeLine :
    (edgeLine w L i).pull (affι w (lines L)) =
      ((onAff L i).dual.powSec (vi L i) (w.mult i)).tensor
        ((boundary w (lines L)).pull (affι w (lines L))) := by
  apply (onAff L i).sec_ext_frame
  intro A p e
  rw [tensor_pow _ _ _ _ _ _ e.dual, coeff_vi]
  let d : (onSpace w L i).Frame ((affι w (lines L)).app p) := ⟨e.coeffL⟩
  refine (eval_edgeLine w L i _ d).trans ?_
  exact congrArg (fun b => (d.dual.pow (w.mult i)).vec ⊗ₜ[A] b)
    (edge_aff w L i p d.vec)

open Space

lemma cover_edge (p : (space w (lines L)).Pt) :
    p ∈ (boundary w (lines L)).nonvanishing ∨
      ∃ i, p ∈ (edgeLine w L i).nonvanishing := by
  induction p using inductionVec with | pt K x z hz =>
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
  rcases Vec.regular_iff.mp hz with hu | ⟨i,a,ha⟩
  · left
    rw [← Pivot.sec_u, Sec.point_mem_nonvanishing_frame _ (z.frame hz), Pivot.frame_sec]
    exact (hu.pow _).ne_zero
  · right
    refine ⟨i,?_⟩
    obtain ⟨e⟩ := Line.Frame.nonempty (onSpace w L i) (z.pt hz)
    rw [Sec.point_mem_nonvanishing_frame _ ((e.dual.pow (w.mult i)).mul (z.frame hz)),
        coeff_edgeLine]
    have h : IsUnit (e.coeff a * z.v i e.vec) := by
      erw [← smul_eq_mul, ← map_smul, e.coeff_smul_vec]; exact ha
    exact ((isUnit_of_mul_isUnit_right h).pow _).ne_zero

omit [Finite I] in
lemma nonvanishing_vi :
    (vi L i).nonvanishing = surjLocus (affV (lines L) i) := by
  ext p
  induction p using Pt.inductionField with | point K p =>
  have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
  obtain ⟨e⟩ := Line.Frame.nonempty (onAff L i) p
  rw [Sec.point_mem_nonvanishing_frame _ e.dual, coeff_vi, surjLocus_field]
  let v : (onAff L i).sheaf.obj p →ₗ[CommAlgCat.of k K] CommAlgCat.of k K := p.val.2.v i
  change v e.vec ≠ 0 ↔ Function.Surjective v
  constructor
  · intro h a
    refine ⟨(a * (v e.vec)⁻¹) • e.vec, ?_⟩
    rw [map_smul,smul_eq_mul,mul_assoc]
    rw [inv_mul_cancel₀ h, mul_one]
  · intro h h0
    obtain ⟨a,ha⟩ := h 1
    rw [← e.coeff_smul_vec a,map_smul,h0,smul_zero] at ha
    exact zero_ne_one ha

omit [Finite I] in
lemma off_vi (p : aff (lines L) A) :
    (off (lines L)).mem p ↔ ∀ i, (vi L i).away.mem p := by
  simp_rw [Sec.away,nonvanishing_vi]
  exact (forall_congr' fun _ => Set.mem_iInter).trans forall_comm

end WP
end OAI.NumberTheory.Langlands.AG
