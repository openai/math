module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Twin
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Paid
import OAI.NumberTheory.BSD.RADCOM.HMat.IntegralFrame

/-!
# Kernel interpolants
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open AG AG.Space CategoryTheory Curve
open QMat (unitRow)

variable {E : Curve} {g : ℕ} {r : Chart g}

def header (E : Curve) (r : Chart g) (m : ℕ) : Line (Box E (Fin g)) :=
  (sheet E (fun _ => 8*m)).pull (beam E r.φ)

/-- Auxiliary family fixed independently of growth and spread. -/
structure Header (E : Curve) (r : Chart g) where
  m : ℕ
  cost : ℝ
  p : Fin r.b → Fin g → Site E
  sec : Fin r.b → (Box E (Fin g)).Fn
  pos : 0 < m
  ker (i) : act r.φ (p i) = 0
  paid (j) : Paid E (fun _ => True) (header E r m) (sec j) cost
  det : (Matrix.of (fun i j => spot (p i) (sec j))).det ≠ 0

lemma spot_comap {ι κ : Type} [Fintype κ] (A : QMat ι κ)
    (s : (Box E ι).Fn) (p : κ → Site E) :
    spot p ((beam E A).comap s) = spot (act A p) s := by
  have h : (fun i => (act A p i).toProj) =
      beam E A (R := LR.self KB) (fun i => (p i).toProj) := by
    rw [beam_apply]
    exact funext (map_act A (E.project KB).toAddMonoidHom p)
  rw [spot, spot, h]; rfl

section
variable [CubeLaw]

lemma tracks_header (E : Curve) (hr : r.Valid) (m : ℕ) :
    Tracks (header E r m) ((8*m) • r.φ.sq) :=
  tracks_flat_pull E ((show Even 8 from ⟨4,rfl⟩).mul_right m) hr.int

variable [BandBasis] [BandAPI] [WidthRank] [Unary] [JetDivision]

private lemma choose_cols {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (p : I → ι → Site E) (hp : Function.Injective p)
    (d : ι → ℕ) (hd : ∀ i, Fintype.card I < d i) :
    ∃ k : I → Ix d,
      (Matrix.of fun i j => spot (p i) ((boxFrame E d).sec (k j))).det ≠ 0 := by
  choose s hs ev using sheet_singleton hd p hp
  choose v hv using (fun i => make_surj (fun j => Nat.zero_le _ |>.trans_lt (hd j)) (hs i))
  let u (k : Ix d) (i) := spot (p i) ((boxFrame E d).sec k)
  let D := (Matrix.detRowAlternating (n := I) (R := KB)).toMultilinearMap
  have h : D (fun j => ∑ k, v j k • u k) ≠ 0 := by
    change (Matrix.of fun j => ∑ k, v j k • u k).det ≠ 0
    convert (Matrix.det_one (n := I) (R := KB)).trans_ne one_ne_zero using 2
    ext j i
    simpa [←hv, make, Frame.synth_apply, Finset.sum_apply, u, Matrix.one_apply,
      eq_comm] using ev j i
  rw [D.map_sum] at h
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [D.map_smul_univ, smul_eq_mul] at hk
  exact ⟨k, by rw [←Matrix.det_transpose]; exact right_ne_zero_of_mul hk⟩

lemma exists_header (E : Curve) (hr : r.Valid) : Nonempty (Header E r) := by
  obtain ⟨p,hp,hker⟩ := kernel_sites E hr
  obtain ⟨J⟩ := twin hr
  obtain ⟨m,c,B,hb,hm,e⟩ := J.int.exists_complement
  let A := B * r.φ
  let d := fun _ : Fin g => 8*r.b
  let d' := fun _ : Fin c => 8
  let L := (sheet E d').pull (beam E A) + sheet E d
  have he : Even 8 := ⟨4,rfl⟩
  have hw : Tracks L ((8*m) • r.φ.sq) := by
    have hw' := (tracks_flat_pull E he (hb.mul hr.int)).add
      (tracks_flat E (he.mul_right r.b))
    rw [QMat.sq_mul, SemigroupAction.mul_smul, ←J.width_scale_left, ←smul_add,
      add_comm (B.sq.pull r.φ), ←HMat.add_pull, e,
      width_nsmul_pull, HMat.one_pull, ←SemigroupAction.mul_smul] at hw'
    exact hw'
  obtain ⟨j,hj⟩ := sheet_wake (d := d') (fun _ => by simp [d'])
    (0 : Fin c → Site E)
  let s := (beam E A).comap ((boxFrame E d').sec j)
  have ps : Paid E (fun _ => True) _ s _ :=
    (Paid.basic (E := E) (d := d') (fun _ => by simp [d']) j).comap
      (sheet_canon E d') (beam_add E A) (fun _ => over_beam E A)
  have hd (i) : Fintype.card (Fin r.b) < d i := by
    have := hr.bpos
    simp [d]; omega
  obtain ⟨k,hk⟩ := choose_cols p hp d hd
  let t := (header E r m - L).canon 0
  refine ⟨⟨m, _, p, (fun i => t * (s * (boxFrame E d).sec (k i))), hm, hker,
    fun i => (ps.mul (.basic (fun j => lt_of_le_of_lt (Nat.zero_le _) (hd j)) (k i))).shift_box
      hw (tracks_header _ hr _), ?_⟩⟩
  let M := Matrix.of fun i j => spot (p i) ((boxFrame E d).sec (k j))
  have hspot (i) : spot (p i) (t*s) ≠ 0 := by
    rw [map_mul]
    apply mul_ne_zero
    · exact (((Line.canon_isUnit _ _).map (spot (p i))).ne_zero)
    · dsimp [s,A]
      rwa [spot_comap, act_mul hb hr.int, hker, map_zero]
  have ne : (Matrix.of fun i j => spot (p i) (t*s) * M i j).det ≠ 0 := by
    rw [Matrix.det_mul_column _ M]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hspot i) hk
  simpa [M, mul_assoc] using ne


end

private lemma det_mem {X : Space KB} {L : Line X} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) X.Fn) (h : ∀ i j, M i j ∈ L.sects) :
    M.det ∈ (n • L).sects := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have hm := Line.prod_mem Finset.univ (fun _ => L) (fun i _ => h (σ i) i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hm
  exact Submodule.smul_of_tower_mem _ (σ.sign : ℤ) hm

namespace Header

variable (H : Header E r) (J : Twin r)

def degree : ℕ := r.b * (8 * H.m * r.b)

/-- Fibre of paths above the scalar image. -/
def move (z : Fin g → Path E) (i : Fin r.b) :=
  act J.mat z + (fun j => rise (H.p i j))

lemma move_act (z : Fin g → Path E) (i : Fin r.b) :
    act r.φ (H.move J z i) = J.d • z := by
  have hh : act r.φ (fun j => rise (H.p i j)) = 0 := by
    funext j; rw [←map_act, H.ker]; simp
  rw [move, map_add, hh, add_zero, J.act_scale]

private def center (i : Fin r.b) : pt KB ⟶ Box E (Fin g) :=
  ofValue (fun j => (H.p i j).toProj)

private lemma center_beam (i) : H.center i ≫ beam E r.φ = 0 := by
  apply value_injective
  rw [value_zero]
  change beam E r.φ (value (H.center i)) = 0
  rw [beam_apply, center, value_ofValue]
  funext j
  change act r.φ (fun k => (E.project KB).toAddMonoidHom (H.p i k)) j = 0
  rw [←map_act, H.ker]; simp

private def mat : Matrix (Fin r.b) (Fin r.b) (Box E (Fin g)).Fn :=
  Matrix.of (fun i j => (translate (H.center i)).comap (H.sec j))

private lemma mat_mem (i j) : H.mat i j ∈ (header E r H.m).sects := by
  have hs := Line.comap_mem _ (translate (H.center i)) (H.paid j).mem
  rw [header, ←Line.pull_comp, (beam_add E r.φ).translate_comp,
    center_beam, translate_zero, Category.comp_id] at hs
  exact hs

private lemma eval_ne :
    (Fn.eval (0 : Box E (Fin g) (LR.self KB))) H.mat.det ≠ 0 := by
  rw [AlgHom.map_det]
  convert H.det using 3
  ext i j
  change H.sec j (translate (H.center i) (R := LR.self KB) 0) = _
  rw [translate_apply, zero_add]
  change H.sec j (value (H.center i)) = _
  rw [center, value_ofValue]
  rfl

def table (z : Fin g → Path E) : Matrix (Fin r.b) (Fin r.b) AR :=
  Matrix.of fun i j => rd (H.move J z i) (H.sec j)

private lemma table_det (z : Fin g → Path E) :
    rd (act J.mat z) H.mat.det = (H.table J z).det := by
  rw [AlgHom.map_det]
  rfl

variable [BandBasis] [BandAPI] [WidthRank] [Unary] [JetDivision]
  [CubeLaw] [JetRowThm]

lemma low_table {z : Fin g → Path E} {p : Fin g → Site E} {S} {D}
    (hz : Spins z S p D) (hd : H.degree ≤ D) :
    Low (H.table J z).det (g * (H.degree : ℝ)) := by
  let f := beam E J.mat
  let L := (r.b • header E r H.m).pull f
  let M := sheet E (fun _ : Fin g => H.degree)
  have hL : Tracks L (H.degree • 1) := by
    have ht := ((tracks_header E J.valid H.m).nsmul r.b).pull J.int
    rw [width_nsmul_pull, width_nsmul_pull, J.width_scale, ←mul_smul (8 * H.m) r.b,
      ←mul_smul r.b] at ht
    exact ht
  have he : Even H.degree :=
    (((show Even 8 from ⟨4,rfl⟩).mul_right H.m).mul_right _).mul_left _
  have hr : (M-L).Ready 0 := hL.ready (tracks_flat E he)
  let s := f.comap H.mat.det
  have hs : s ∈ L.sects := Line.comap_mem _ _ (det_mem _ H.mat_mem)
  have hne : s ≠ 0 := by
    have : (Fn.eval (0 : Box E (Fin g) (LR.self KB))) s ≠ 0 := by
      change H.mat.det (f 0) ≠ 0
      rw [show f (0 : Box E (Fin g) (LR.self KB)) = 0 by
        unfold f; rw [beam_apply]; exact map_zero _]
      exact H.eval_ne
    exact fun h => this (by rw [h,map_zero])
  have hm := hr.canon_mul_mem_iff.mpr hs
  have ha : Associated s ((M-L).canon 0 * s) :=
    ⟨((M-L).canon_isUnit 0).unit, mul_comm ..⟩
  have hp : 0 < H.degree := by
    have := H.pos
    have := J.valid.bpos
    unfold degree; positivity
  have hb := hz.low_any (fun _ => hp) (fun _ => hd) hm (ha.symm.eq_zero_iff.not.mpr hne)
  rw [←table_det, ←rd_comap]
  simpa using hb.assoc (ha.symm.map (rd z))

end Header
end OAI.NumberTheory.BSD.RADCOM.Sand
