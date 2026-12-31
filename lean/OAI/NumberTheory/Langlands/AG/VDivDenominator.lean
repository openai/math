module

public import OAI.NumberTheory.Langlands.AG.VDivR.BoundedBy
public import OAI.NumberTheory.Langlands.AG.RowsAPI
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# Tube bound by clearing denominators
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] {X : Space k} {G : GD X} {t : Parameter G}
variable {R : CommAlgCat.{0} k}

lemma QC.denominator_away (M : QC X) {x : X R} (f : R)
    {x' : X (AwayAlg f)} (e : X.map (toAway f) x = x') (v : M.obj x') :
    ∃ (n : ℕ) (w : M.obj x), M.map (toAway f) e w = (toAway f f ^ n) • v := by
  induction v using (M.isBC (toAway f) e).inductionOn with
  | mem w => exact ⟨0,w,by rw [pow_zero,one_smul]; rfl⟩
  | add v v' a b =>
    obtain ⟨n,w,h⟩ := a
    obtain ⟨m,w',h'⟩ := b
    refine ⟨n+m,(f ^ m) • w + (f ^ n) • w', ?_⟩
    rw [M.map_add', M.map_smul', M.map_smul', h,h',pow_add, smul_add,
        ← mul_smul, ← mul_smul,toAway_apply _ (f ^ m), toAway_apply _ (f ^ n),
        map_pow,map_pow,mul_comm]
    rfl
  | smul a v hv =>
    obtain ⟨n,w,h⟩ := hv
    obtain ⟨m,b,r⟩ := IsLocalization.Away.surj f a
    refine ⟨m+n,b • w, ?_⟩
    rw [M.map_smul',h,toAway_apply _ b, ← r,pow_add,smul_comm _ a, ← mul_smul, mul_assoc,
        ← mul_smul]
    rfl


private lemma pow_val (A : ValEnv k) {a} (ha : a ≠ 0) (n : ℕ) :
    A.val (a ^ n) = n * A.val a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, A.val_mul (pow_ne_zero n ha) ha, ih]; simp [add_mul]

private lemma VLine.by_vector (L : VLine t) (A : ValEnv k)
    {y : X A.R} (hy : t.val y ≠ 0) {z} (hz : X.map A.ι y = z)
    (w : L.line.sheaf.val.obj y) {a} (ha : a ≠ 0)
    (hw : L.line.sheaf.val.map A.ι hz w = a • (L.frame z (t.unit A hz hy)).vec) :
    - L.height A y hy ≤ A.val a := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.line.val y
  rw [L.height_eq A hy e hz, neg_le_iff_add_nonneg]
  let c := L.frame z (t.unit A hz hy)
  have hn : (e.map A.ι hz).coeff c.vec ≠ 0 := ((e.map A.ι hz).ratio c).ne_zero
  rw [← A.val_mul ha hn]
  exact (A.mem (mul_ne_zero ha hn)).mpr ⟨e.coeff w, by
    rw [← e.coeff_map A.ι hz]
    exact (congrArg _ hw).trans (QC.Line.Frame.coeff_smul ..)⟩

private lemma through_square (M : QC X)
    {x : X R} (f : R) {x'} (e : X.map (toAway f) x = x')
    {n : ℕ} {w : M.obj x} {v : M.obj x'}
    (he : M.map (toAway f) e w = (toAway f f ^ n) • v)
    (A : ValEnv k) (g : R ⟶ A.R) {y} (hy : X.map g x = y)
    {φ : AwayAlg f ⟶ A.K} (hφ : toAway f ≫ φ = g ≫ A.ι)
    {z} (hz : X.map A.ι y = z) (hz' : X.map φ x' = z) :
    M.map A.ι hz (M.map g hy w) = (A.ι (g f) ^ n) • M.map φ hz' v := by
  have move (ψ ψ' : R ⟶ A.K) (e : ψ = ψ') (hz : X.map ψ x = z) :
      M.map ψ hz w = M.map ψ' (e ▸ hz) w := by cases e; rfl
  rw [M.map_map, move _ _ hφ.symm, ← M.map_map _ _ e hz', he, M.map_smul']
  rw [show φ (toAway f f ^ n) = φ (toAway f f) ^ n from map_pow φ.hom _ _,
    show φ (toAway f f) = A.ι (g f) from congrArg (fun ψ => ψ f) hφ]

lemma VDivR.BoundedBy.of_effective {s : Set X.Pt} {d : VDiv t}
    (h : (VDiv.onSet sᶜ d).Effective) :
    VDivR.BoundedBy (-RealCoeff.of d) s := by
  induction d with | div L =>
  intro R x f hf
  let U := X.onSet sᶜ
  let F := L.pull (GD.fromDiscrete _ _) (t.over_away U.ι)
  obtain ⟨σ,hs⟩ := VDiv.effective_div (L := F) |>.mp h
  let x' : U.space (AwayAlg f) :=
    ⟨_, show U.mem (X.map (toAway f) x) from fun p hp =>
      ((range_primeMap_toAway f).le ⟨p,rfl⟩) (hf _ (point_map (toAway f) x p ▸ hp))⟩
  obtain ⟨n,w,e⟩ := L.line.sheaf.val.denominator_away f (x := x) rfl (σ.eval x')
  refine ⟨n+1,by positivity, ?_⟩
  intro A g y ne hy ty
  have ha : A.ι (g f) ≠ 0 := mt A.ι_eq_zero.mp ne
  obtain ⟨φ,hφ⟩ := exists_liftAway f (g ≫ A.ι) (isUnit_iff_ne_zero.mpr ha)
  let z := U.space.map φ x'
  have hz : X.map A.ι y = z.val := by
    rw [← hy, ← X.map_comp, ← hφ, X.map_comp]; rfl
  rw [map_neg, VDivR.eval_of, add_mul, one_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (A.val_nonneg ha))
  rw [← pow_val A ha]
  refine L.by_vector A ty hz (L.line.sheaf.val.map g hy w) (pow_ne_zero _ ha) ?_
  rw [through_square L.line.sheaf.val f rfl e A g hy hφ hz rfl]
  exact congrArg _ ((σ.naturality φ rfl).trans (hs z (t.unit A hz ty)))

end OAI.NumberTheory.Langlands.AG
