module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift.Weight
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Koszul
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift.Turn
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Integrality
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.StackMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.SymSpan

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open AG C11EC Energy Sheet Lift

variable {I : Type} {C : Sheet} [C.Linear KB] {W : C.Ob}
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {P : Op W (mp I)}
variable {U : Bundle (mp I) ι} {V : Bundle (mp I) κ} {Z : Bundle (mp I) τ}
variable {f : Matrix κ ι (mp I).Fn} {g : Matrix τ κ (mp I).Fn}

namespace Lift

/-- Coordinates on an evaluation object. -/
structure Stage (P : Op W (mp I)) (U : Bundle (mp I) ι) where
  s : C.Stack ι
  part : ∀ i, s.part i = W
  mat : Matrix ι ι P.aff.Fn
  frame : P.Frame U mat

namespace Stage

abbrev ob (a : Stage P U) := a.s.total

def arr (a : Stage P U) (b : Stage P V) (f : Matrix κ ι (mp I).Fn) :=
  P.arr a.s b.s a.mat b.mat f

variable (a : Stage P U) (b : Stage P V) (d : Stage P Z)

@[simp] lemma src : (a.arr b f).src = a.ob := rfl
@[simp] lemma tgt : (a.arr b f).tgt = b.ob := rfl

lemma one : a.arr a 1 = a.ob.id := P.arr_one a.part a.frame

lemma mul (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) :
    a.arr d (g * f) = b.arr d g ⊚ a.arr b f :=
  P.arr_mul a.part b.part d.part a.frame b.frame d.frame hf hg

lemma add (hf : f ∈ U.hom V) {g : Matrix κ ι (mp I).Fn} (hg : g ∈ U.hom V) :
    a.arr b (f+g) = a.arr b f + a.arr b g :=
  P.arr_add a.frame b.frame hf hg

lemma mono (hf : f ∈ U.hom V) (hm : Mat.SplitMono f) : (a.arr b f).Mono :=
  P.arr_mono a.part b.part a.frame b.frame hf hm

lemma epi (hf : f ∈ U.hom V) (hp : Mat.SplitEpi f) : (a.arr b f).Epi :=
  P.arr_epi a.part b.part a.frame b.frame hf hp

lemma exact (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) (hex : Mat.Split f g) :
    Sheet.Exact (a.arr b f) (b.arr d g) :=
  P.arr_exact a.part b.part d.part a.frame b.frame d.frame hf hg hex

lemma iso {V : Bundle (mp I) ι} (b : Stage P V) {f : Matrix ι ι (mp I).Fn}
    (hf : f ∈ U.hom V) (hu : IsUnit f) :
    (a.arr b f).Iso :=
  ⟨a.mono b hf (.of_unit hu), a.epi b hf (.of_unit hu)⟩

end Stage
end Lift

variable [C.Ab]

namespace Lift

def base (P : Op W (mp I)) (U : Bundle (mp I) ι) : Stage P U :=
  ⟨W.colsStack ι, fun _ => rfl, P.frame U, P.frame_spec _⟩

def target (P : Op W (mp I)) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Stage P (.free (mp I) ι) :=
  ⟨W.colsStack ι, fun _ => rfl, 1, Bundle.Frame.one⟩

end Lift

variable [Fintype I] [DecidableEq I] {S : Shell C} {c : (I → ℝ) → Chart S ℝ} {q : S.Shapes} {F : S.F}

namespace Op.Liftable

variable (h : P.Liftable c q F) (z : I → ℝ)
variable (a : Stage P U) (b : Stage P V) (A : Embed U) (B : Embed V)

def met (_h : P.Liftable c q F) (a : Stage P U) (A : Embed U) :=
  P.objModel q F a.s A.j a.mat

theorem eta_met : S.η (h.met a A) = a.ob :=
  P.eta_objModel _ _ h.strict ..

theorem tight_met :
    (c z).Tight (h.met a A) (q.amp F (W.colsStack A.α)) (a.arr (target P A.α) A.j) :=
  (h.rational z).tight_objModel (h.law z) (h.full z) a.part a.frame ⟨A.mem, A.mono⟩

theorem ok_met : S.Ok (h.met a A) := (h.tight_met 0 a A).ok_src

private theorem factor_aux (N : Matrix B.α A.α P.A)
    (hint : ∀ i j, (c z).Integral F F (P.act (N i j)).arr) (m : C.Arr)
    (ht : m.tgt = b.ob)
    (heq : b.arr (target P B.α) B.j ⊚ m =
      P.actArr (W.colsStack A.α) (W.colsStack B.α) N ⊚ a.arr (target P A.α) A.j) :
    (c z).Integral (h.met a A) (h.met b B) m := by
  apply ((h.tight_met z b B).integral_post (h.law z)
    (b.mono _ B.mem B.mono) (ht.trans (h.eta_met b B).symm)).mp
  rw [heq]
  have i : (c z).Integral (q.amp F (W.colsStack A.α)) (q.amp F (W.colsStack B.α))
      (P.actArr (W.colsStack A.α) (W.colsStack B.α) N) :=
    ((h.rational z).amp (h.law z) (h.full z) (fun _ => rfl)).integral_mat (h.law z)
      ((h.rational z).amp (h.law z) (h.full z) (fun _ => rfl)) hint
  exact i.comp (h.law z) (h.tight_met z a A).toIntegral

include h in
private theorem scalar_entry (x : KB) :
    (c z).Integral F F (P.act (algebraMap KB P.A x)).arr := by
  rw [AlgHom.commutes, Ob.Hom.arr_algebraMap, ← h.eta]
  exact h.scalar z h.ok x

/-- Scalar factorization suffices for integrality. -/
theorem factor (hf : f ∈ U.hom V)
    (he : ∃ N : Matrix B.α A.α KB, B.j * f = Lift.scalar (mp I) N * A.j) :
    (c z).Integral (h.met a A) (h.met b B) (a.arr b f) := by
  obtain ⟨N,he⟩ := he
  refine h.factor_aux z a b A B (N.map (algebraMap KB P.A)) (fun _ _ => h.scalar_entry z _) _ rfl ?_
  rw [← a.mul b _ hf B.mem, he, a.mul (target P A.α) _ A.mem (scalar_mem N),
    ← P.toSpot.readMat_scalar N]
  rfl

private theorem d_change (b : Stage P U) :
    (c z).d (h.met a A) = (c z).d (h.met b A) := by
  have hi (a b : Stage P U) : (c z).d (h.met a A) ≤ (c z).d (h.met b A) := by
    refine (h.factor z a b A A U.one_mem ⟨1,?_⟩).d_le (h.law z) (a.iso b U.one_mem isUnit_one)
    rw [Matrix.mul_one, Lift.scalar, Mat.map_one, Matrix.one_mul]
  exact le_antisymm (hi _ _) (hi _ _)

def degree (h : P.Liftable c q F) (A : Embed U) :=
  (h.quad (h.ok_met (base P U) A)).choose

theorem eval_degree :
    (c z).d (h.met a A) = (h.degree A).ev z z :=
  (h.d_change z a A (base P U)).trans ((h.quad (h.ok_met (base P U) A)).choose_spec z)

theorem compare {V : Bundle (mp I) ι} (B : Embed V) {f : Matrix ι ι (mp I).Fn}
    (hf : f ∈ U.hom V) (hu : IsUnit f)
    (he : ∃ N : Matrix B.α A.α KB, B.j * f = Lift.scalar (mp I) N * A.j) :
    h.degree A ≤ h.degree B := by
  refine SymMat.le_iff.mpr (fun z => ?_)
  rw [← h.eval_degree z (base P U), ← h.eval_degree z (base P V)]
  exact (h.factor z _ _ _ _ hf he).d_le (h.law z) (Stage.iso _ _ hf hu)

private theorem factor_read {V : Bundle (mp I) ι} (b : Stage P V) (B : Embed V)
    (hs : b.s = a.s) (N : Matrix B.α A.α P.A)
    (he : P.readMat b.mat 1 B.j = N * P.readMat a.mat 1 A.j)
    (hint : ∀ i j, (c z).Integral F F (P.act (N i j)).arr) :
    (h.degree A).ev z z ≤ (h.degree B).ev z z := by
  rw [← h.eval_degree z a, ← h.eval_degree z b]
  refine (h.factor_aux z a b A B N hint b.ob.id rfl ?_).d_le (h.law z) b.ob.iso_id
  rw [Arr.comp_id (b.src _)]
  change P.actArr b.s (W.colsStack B.α) (P.readMat b.mat 1 B.j) = _
  rw [hs, he, P.actArr_mul a.part (t := W.colsStack A.α) (fun _ => rfl) (fun _ => rfl)]
  rfl

theorem turn {n : ℕ} (r : Powers n) {v : I → ℤ} (hv : P.Directed c F v) :
    h.degree A - h.degree (r.twist (row 0 v) A) ∈ ℝ ∙ Lift.sq v := by
  obtain ⟨edge,hedge,hpure⟩ := hv
  let a := base P U
  obtain ⟨mat,hmat,⟨N,hN⟩,J,hJ⟩ := turned P.toSpot r edge hedge A a.frame
  let b : Stage P (U.twist (-L n v)) := ⟨a.s,a.part,mat,hmat⟩
  have hle (z) := h.factor_read z b (r.twist _ A) a A rfl _ hJ (fun _ _ => h.scalar_entry z _)
  apply SymMat.mem_span_sq_of_vanish (sub_nonneg.mpr (SymMat.le_iff.mpr hle))
  intro z hz
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero]
  exact le_antisymm (h.factor_read z a A b _ rfl _ hN (fun _ _ => hpure z hz _)) (hle z)

def weight (h : P.Liftable c q F) : Weight I where
  D := h.degree
  dir := P.Directed c F
  basis := h.axes
  shear := h.shears
  compare A B := h.compare A B
  change := h.turn

variable [AmpleFacts]

theorem d_met :
    (c z).d (h.met a A) = (h.weight.val U).ev z z := by
  rw [h.weight.val_eq A]
  exact h.eval_degree z a A

/-- All arrows between models are integral. -/
theorem integral (hf : f ∈ U.hom V) :
    (c z).Integral (h.met a A) (h.met b B) (a.arr b f) := by
  let L := A.enlarge (Bundle.mul_mem B.mem hf)
  have hi : (c z).Integral (h.met a L) (h.met a A) a.ob.id := by
    rw [← a.one]
    refine h.factor z a a L A U.one_mem ⟨(Matrix.fromCols 1 0 : Matrix A.α (_ ⊕ _) KB), ?_⟩
    rw [Matrix.mul_one]
    suffices A.j = Lift.scalar (mp I) (Matrix.fromCols 1 0) * A.j.fromRows (B.j * f) from this
    rw [Lift.scalar, Matrix.fromCols_map, Mat.map_one, Mat.map_zero,
      Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have his := hi.isom (h.law z) a.ob.iso_id (by rw [h.d_met, h.d_met])
  refine (h.factor z a b L B hf ⟨(Matrix.fromCols 0 1 : Matrix B.α (_ ⊕ _) KB), ?_⟩).change_src
    (h.law z) his
  suffices B.j * f = Lift.scalar (mp I) (Matrix.fromCols 0 1) * A.j.fromRows (B.j * f) from this
  rw [Lift.scalar, Matrix.fromCols_map, Mat.map_one, Mat.map_zero,
    Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, zero_add]

theorem isom_models (A' : Embed U) :
    (c z).Isom (h.met a A) (h.met a A') a.ob.id := by
  have hi := h.integral z a a A A' U.one_mem
  rw [a.one] at hi
  exact hi.isom (h.law z) a.ob.iso_id (by rw [h.d_met, h.d_met])

theorem tight_mono (hf : f ∈ U.hom V) (hm : Mat.SplitMono f) :
    (c z).Tight (h.met a A) (h.met b B) (a.arr b f) := by
  apply ((h.tight_met z b B).tight_post (h.law z)
    (b.mono _ B.mem B.mono) (h.eta_met b B).symm).mp
  rw [← a.mul b _ hf B.mem]
  exact (h.tight_met z a (B.pre hf hm)).change_src (h.law z) (h.isom_models z a _ A)

private theorem tight_iff (d : Stage P Z) (D : Embed Z)
    (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) (hex : Mat.Split f g) :
    (c z).Tight (h.met b B) (h.met d D) (b.arr d g) ↔
    (c z).d (h.met b B) = (c z).d (h.met a A) + (c z).d (h.met d D) := by
  rw [← (h.tight_mono z a b A B hf hex.mono).deg_im_mono (h.law z) (a.mono b hf hex.mono),
    (a.exact b d hf hg hex).eq]
  have epi := b.epi d hg hex.epi
  constructor
  · intro ht
    rw [ht.deg_ker_epi epi, sub_add_cancel]
  · intro he
    exact (h.integral z b d B D hg).tight_epi (h.law z) epi he.ge

private theorem biprod (d : Stage P (U.biprod V)) :
    (c z).d (h.met d (A.biprod B)) = (c z).d (h.met a A) + (c z).d (h.met b B) := by
  apply (h.tight_iff z a d A _ b B (U.inl_mem V) (U.snd_mem V) Mat.split_inl).mp
  apply (h.integral z d b _ B (U.snd_mem V)).tight_retraction (h.law z)
    (h.integral z b d B _ (U.inr_mem V))
  rw [← b.mul d b (U.inr_mem V) (U.snd_mem V), Matrix.fromCols_mul_fromRows,
    Matrix.zero_mul, zero_add, Matrix.one_mul, b.one, h.eta_met]

/-- A tight pencil epi along a standard axis. -/
theorem pencil (n : ℕ) (i : I) :
    let U' := U.twist (-L n (e i))
    let d := base P (U'.biprod U')
    ∃ B : Embed U', ∃ f ∈ (U'.biprod U').hom U, Mat.SplitEpi f ∧
      (c z).Tight (h.met d (B.biprod B)) (h.met a A) (d.arr a f) := by
  intro U' d
  obtain ⟨r⟩ := powers_exists n
  let x := row 0 (e i)
  let B : Embed U' := r.twist x A
  let D := r.twist x B
  have hp := r.pulled_mem x r.i
  have hq := r.pulled_mem x r.j
  have hl := U'.koszul_left hp hq
  have hr := U'.koszul_right hp hq
  have hU : U'.twist ((curveL n).pull x) = U := by
    suffices U'.twist (L n (e i)) = U from this
    rw [show U' = U.twist (-L n (e i)) by rfl,
      Bundle.twist_twist, neg_add_cancel, Bundle.twist_zero]
  rw [hU] at hr
  have he := Mat.koszul_split ι (r.pulled_coprime x)
  refine ⟨B, _, hr, he.epi, (h.tight_iff z (base P _) d D _ a A hl hr he).mpr ?_⟩
  rw [h.biprod z (base P _) (base P _), h.d_met, h.d_met, h.d_met]
  have hh := congrArg (fun D : SymMat I => D.ev z z) (h.weight.pencil A n i)
  simp only [map_add, LinearMap.add_apply] at hh
  exact hh

end Op.Liftable
end OAI.NumberTheory.BSD.RADCOM.C11
