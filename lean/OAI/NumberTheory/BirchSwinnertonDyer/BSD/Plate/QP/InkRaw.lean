module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgebraicSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spelling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Period

/-!
# Differential expressions in algebraic de Rham

Their periods and the image on affines.
-/

@[expose] public noncomputable section

/-! ## Regular forms -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.QP

open BSD.Common CategoryTheory AlgebraicGeometry
open scoped BSD.Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S] {n m : ℕ}
variable (X : QP R) (r : R →+* ℂ)

def inkAllFn (f : X.space.Func) (x : X.space.All) : ℂ :=
  X.space.eval x.pt f

lemma inkAllFn_reg (f : X.space.Func) (x : X.space.All) :
    View.alg.Reg (X.inkAllFn f) x :=
  let ⟨c, hc⟩ := X.space.exists_affChart_contains x.pt
  show Sch.AlgAt _ x from
  ⟨c, X.space.eval c.pt f, hc, (c.region_mem (show x ∈ _ from hc)).mono
     fun _ hy => (c.coord_eval hy f).symm⟩

def inkAllMark (p : X.space.Func × (Fin n → X.space.Func)) : X.Raw :=
  X.fn (X.inkAllFn p.1) * (List.ofFn fun i => X.df (X.inkAllFn (p.2 i))).prod

def inkAll (e : X.space.DExpr n) : X.Raw :=
  (e.map X.inkAllMark).sum

@[simp] lemma inkAll_nil : X.inkAll (n := n) [] = 0 := rfl

lemma inkAll_cons (p) (e : X.space.DExpr n) :
    X.inkAll (p :: e) = X.inkAllMark p + X.inkAll e := by
  simp [inkAll]

lemma inkAll_valid (e : X.space.DExpr n) (x : X.space.All) :
    (Boundary.none X).Valid .alg (X.inkAll e) x := by
  have h (k : ℕ) (u : Fin k → X.space.Func) :
      (Boundary.none X).Valid .alg ((List.ofFn fun i => X.df (X.inkAllFn (u i))).prod) x := by
    induction k with
    | zero => rw [List.ofFn_zero, List.prod_nil]; exact .one
    | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons]
      exact .mul (.df (X.inkAllFn_reg _ _)) (ih (fun i => u i.succ))
  induction e with
  | nil => rw [inkAll_nil]; exact .zero
  | cons p e ih =>
    rw [inkAll_cons]
    exact .add (.mul (.fn (X.inkAllFn_reg _ _)) (h _ _)) ih

lemma slice_inkAllMark (p : X.space.Func × (Fin n → X.space.Func)) :
    X.slice r (X.inkAllMark p) = X.inkMark r p := by
  rw [inkAllMark, inkMark, strokes, pword_fin, map_mul, slice_fn, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, slice_df]
  rfl

lemma slice_inkAll (e : X.space.DExpr n) :
    X.slice r (X.inkAll e) = X.ink r e := by
  induction e with
  | nil => simp
  | cons p e ih => rw [inkAll_cons, ink_cons, map_add, ih, slice_inkAllMark]

private lemma slice_ext_iff (u v : X.Raw) :
    u = v ↔ ∀ s, X.slice s u = X.slice s v :=
  ⟨fun h => by rw [h]; exact fun _ => rfl,
    fun h => funext fun x => congrFun (h x.r) x.pt⟩

lemma deg_inkAll (e : X.space.DExpr n) : X.Deg n (X.inkAll e) := by
  change X.part _ _ = _
  rw [slice_ext_iff]
  intro s
  rw [slice_part, slice_inkAll]
  exact X.deg_ink s e

lemma d_inkAll (e : X.space.DExpr n) : X.d (X.inkAll e) = X.inkAll e.d := by
  rw [slice_ext_iff]
  intro s
  rw [slice_d, slice_inkAll, slice_inkAll]
  exact X.d_ink s e

lemma inkAll_eq_iff (e g : X.space.DExpr n) :
    X.inkAll e = X.inkAll g ↔
      ∀ (s : R →+* ℂ) (x : X.space.pt s), e.alt x = g.alt x := by
  rw [slice_ext_iff]
  simp only [slice_inkAll, ink_eq_iff]

lemma inkAll_zero_iff (e : X.space.DExpr n) : X.inkAll e = 0 ↔ e.Vanish := by
  rw [slice_ext_iff]
  simp only [map_zero, slice_inkAll, ink_zero_iff]
  rfl

lemma inkAll_append (e g : X.space.DExpr n) :
    X.inkAll (e ++ g) = X.inkAll e + X.inkAll g := by
  simp [inkAll]

lemma inkAll_coef (e : X.space.DExpr n) (c : R) :
    X.inkAll (e.coef c) = View.alg.val X c • X.inkAll e := by
  rw [slice_ext_iff]
  intro s
  change X.slice s _ = s c • X.slice s (X.inkAll e)
  rw [slice_inkAll, slice_inkAll]
  exact X.ink_coef s e c

lemma inkAll_wedge (e : X.space.DExpr n) (g : X.space.DExpr m) :
    X.inkAll (e.wedge g) = X.inkAll e * X.inkAll g := by
  rw [slice_ext_iff]
  intro s
  rw [map_mul, slice_inkAll, slice_inkAll, slice_inkAll, ink_wedge]

lemma pull_inkAll {Y : QP R} (u : X ⟶ Y) (e : Y.space.DExpr n) :
    u.raw (Y.inkAll e) = X.inkAll (e.pull u.hom) := by
  rw [slice_ext_iff]
  intro s
  rw [slice_raw, slice_inkAll, slice_inkAll]
  exact X.pull_ink s u e

lemma inkAll_bc (e : X.space.DExpr n) (a : R →+* S) :
    X.rawBC a (X.inkAll e) = (X.bc a).inkAll (e.bc a) := by
  rw [slice_ext_iff]
  intro s
  rw [slice_rawBC, slice_inkAll, slice_inkAll]
  exact (X.ink_bc a s e).symm

/-- As global section of the algebraic forms sheaf. -/
def inkSection (e : X.space.DExpr n) : ((Boundary.none X).forms .alg).Γ :=
  (Boundary.none X).sec .alg _ (X.inkAll_valid e)

private lemma sec_eq_iff {α β : X.Raw} {h k} :
    (Boundary.none X).sec .alg α h = (Boundary.none X).sec .alg β k ↔ α = β := by
  rw [Boundary.sec_eq]
  exact ⟨fun hh => funext fun x => hh x (Boundary.mem_inner_none _),
    fun hh _ _ => congrFun hh _⟩

lemma deg_inkSection (e : X.space.DExpr n) :
    ((Boundary.none X).forms .alg).Γ.Deg n (X.inkSection e) :=
  Boundary.deg_sec _ _ _ (X.deg_inkAll e)

lemma d_inkSection (e : X.space.DExpr n) :
    ((Boundary.none X).forms .alg).Γ.d (X.inkSection e) = X.inkSection e.d := by
  unfold inkSection
  rw [Boundary.d_sec, sec_eq_iff, d_inkAll]

lemma inkSection_eq_iff (e g : X.space.DExpr n) :
    X.inkSection e = X.inkSection g ↔
      ∀ (s : R →+* ℂ) (x : X.space.pt s), e.alt x = g.alt x :=
  (X.sec_eq_iff).trans (X.inkAll_eq_iff e g)

lemma inkSection_zero_iff (e : X.space.DExpr n) :
    X.inkSection e = 0 ↔ e.Vanish := by
  rw [inkSection, ← Boundary.sec_zero, sec_eq_iff, inkAll_zero_iff]

lemma cycle_inkSection (e : X.space.DExpr n) :
    ((Boundary.none X).forms .alg).Γ.Cycle (X.inkSection e) ↔ e.Closed := by
  rw [DG.cycle_iff, d_inkSection, inkSection_zero_iff]
  rfl

lemma inkSection_append (e g : X.space.DExpr n) :
    X.inkSection (e ++ g) = X.inkSection e + X.inkSection g := by
  unfold inkSection
  rw [Boundary.sec_add, sec_eq_iff, inkAll_append]

lemma inkSection_coef (e : X.space.DExpr n) (c : R) :
    X.inkSection (e.coef c) = c • X.inkSection e := by
  unfold inkSection
  refine Eq.trans ?_ (Boundary.smul_sec _ .alg _ c).symm
  exact X.sec_eq_iff.mpr (X.inkAll_coef _ _)

lemma inkSection_wedge (e : X.space.DExpr n) (g : X.space.DExpr m) :
    X.inkSection (e.wedge g) =
      ((Boundary.none X).mul .alg).Γ (X.inkSection e) (X.inkSection g) := by
  unfold inkSection
  rw [Boundary.mul_sec, sec_eq_iff, inkAll_wedge]

lemma pull_inkSection {Y : QP R} (u : X ⟶ Y) (e : Y.space.DExpr n) (h) :
    ((Boundary.none X).formsPull (Boundary.none Y) .alg u h).Γ (Y.inkSection e) =
      X.inkSection (e.pull u.hom) := by
  unfold inkSection
  rw [(Boundary.actsPull ..).sec, sec_eq_iff, pull_inkAll]

lemma inkSection_bc (e : X.space.DExpr n) (a : R →+* S) :
    ((Boundary.none X).formsBC a).Γ (X.inkSection e) = (X.bc a).inkSection (e.bc a) := by
  unfold inkSection
  rw [(Boundary.actsBC ..).sec]
  exact ((X.bc a).sec_eq_iff).mpr (X.inkAll_bc e a)

lemma algSmooth_inkSection (e : X.space.DExpr n) :
    (X.algSmooth r).Γ (X.inkSection e) =
      (X.scene r).dRToΓ ⟨X.ink r e, X.good_ink r e⟩ := by
  rw [inkSection, algSmooth_sec]
  exact congrArg (X.scene r).dRToΓ (Subtype.ext (X.slice_inkAll r e))

end BSD.Plate.QP

/-! ## Algebraic de Rham -/

namespace BSD.Plate.QP

open AlgebraicGeometry Sing Common
open scoped BSD.Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
variable (X : QP R)

/-- Cochain from a differential expression. -/
def imprint (e : X.space.DExpr d) : (Alg R).obj X :=
  ((Boundary.none X).forms .alg).η.Γ (X.inkSection e)

lemma cycle_imprint {e : X.space.DExpr d} (h : e.Closed) :
    ((Alg R).obj X).Cycle (X.imprint e) :=
  ((Boundary.none X).forms .alg).η.Γ.cycle ((X.cycle_inkSection _).mpr h)

/-- Class of a closed expression. -/
def written {e : X.space.DExpr d} (h : e.Closed) : X.dR :=
  ((Alg R).obj X).cl (X.imprint e) (X.cycle_imprint h)

lemma degree_written {e : X.space.DExpr d} (h : e.Closed) :
    X.dR.Deg d (X.written h) :=
  (((Boundary.none X).forms .alg).η.Γ.deg₀ (X.deg_inkSection e)).cl _

lemma extDR_written {e : X.space.DExpr d} (h : e.Closed) (a : R →+* S) :
    X.extDR a (X.written h) = (X.bc a).written (h.bc a) := by
  unfold written
  rw [extDR_cl]
  apply DG.cl_congr
  rw [Alg.bc_app, imprint]
  exact (Sheaf.Map.RΓ_η ..).trans (congrArg _ (X.inkSection_bc e a))

private lemma sm_imprint (X : QP ℂ) (e : X.space.DExpr d) :
    (Alg.toSmooth (.id ℂ)).app X (X.imprint e) =
      (X.scene (.id ℂ)).dRToRΓ ⟨X.ink (.id ℂ) e, X.good_ink _ e⟩ := by
  rw [Alg.toSmooth_id_app]
  exact ((X.algSmooth (.id ℂ)).RΓ_η _).trans (congrArg _ (X.algSmooth_inkSection (.id ℂ) e))

private lemma per_written_id (X : QP ℂ) {e : X.space.DExpr d} (h : e.Closed) :
    X.per (.id ℂ) (X.written h) = (X.scene (.id ℂ)).period (X.ink (.id ℂ) e) := by
  have hh : (X.scene (.id ℂ)).Holds (X.ink (.id ℂ) e) :=
    ⟨X.good_ink _ _, X.d_ink_zero _ h⟩
  rw [Stage.period_cl _ hh]
  exact X.per_glob (.id ℂ) (X.cycle_imprint h) hh.cycle (X.sm_imprint e)

/-- Period via the smooth form. -/
theorem per_written (r : R →+* ℂ) {e : X.space.DExpr d} (h : e.Closed) :
    X.per r (X.written h) = (X.scene r).period (X.ink r e) := by
  have p := X.per_extDR r (.id ℂ) (X.written h)
  rw [extDR_written, per_written_id, ink_bc] at p
  exact p.symm

section

variable [GoodBase R] [X.space.Aff]

lemma exists_inkSection {s : ((Boundary.none X).forms .alg).Γ}
    (hs : ((Boundary.none X).forms .alg).Γ.Deg d s) :
    ∃ e : X.space.DExpr d, X.inkSection e = s := by
  have : IsAffine X.space.scheme.left := Sch.Aff.scheme X.space
  obtain ⟨a, ha, hda, rfl⟩ := (Boundary.none X).exists_sec_deg _ hs
  obtain ⟨e, rfl⟩ := X.exists_spelling ha hda
  exact ⟨e, rfl⟩

/-- Differential expressions suffice on affines. -/
theorem exists_written {z : X.dR} (hz : X.dR.Deg d z) :
    ∃ (e : X.space.DExpr d) (h : e.Closed), X.written h = z := by
  have : IsAffine X.space.scheme.left := Sch.Aff.scheme X.space
  obtain ⟨_, hw, rfl⟩ :=
    ((Boundary.none X).forms .alg).η.Γ.H.lift_deg₀ hz
      ((Boundary.none X).qi_η.surjective z)
  obtain ⟨_, hs, hds, rfl⟩ := hw.exists_cl
  obtain ⟨e, rfl⟩ := X.exists_inkSection hds
  refine ⟨e, (X.cycle_inkSection e).mp hs, ?_⟩
  rw [DG.Hom.H_cl]; rfl

/-- Over a good base, periods of differential expressions on an affine
are exactly the elements in the range of the period comparison in their degree. -/
theorem ink_period_iff (r : R →+* ℂ) (w : Betti (X.pt r) ℂ) :
    (∃ e : X.space.DExpr d, e.Closed ∧ (X.scene r).period (X.ink r e) = w) ↔
      (Betti (X.pt r) ℂ).Deg d w ∧ w ∈ Set.range (X.per r) := by
  constructor
  · rintro ⟨e, h, rfl⟩
    rw [← X.per_written r h]
    exact ⟨(X.per r).deg₀ (X.degree_written h), ⟨_, rfl⟩⟩
  · rintro ⟨hd, hw⟩
    obtain ⟨_, hz, rfl⟩ := (X.per r).lift_deg₀ hd hw
    obtain ⟨e, h, rfl⟩ := X.exists_written hz
    exact ⟨e, h, (X.per_written r h).symm⟩

end

local notation "q" => qbarComplex.toRingHom

/-- Every Betti class is a period, over ℂ. -/
theorem exists_period_ink' (X : QP ℂ) [X.space.Aff]
    (w : Betti (X.pt (.id ℂ)) ℂ) (hw : (Betti (X.pt (.id ℂ)) ℂ).Deg d w) :
    ∃ e : X.space.DExpr d, e.Closed ∧
      (X.scene (.id ℂ)).period (X.ink (.id ℂ) e) = w := by
  rw [ink_period_iff]
  exact ⟨hw, (X.per_bijective (.id ℂ) Function.bijective_id).surjective w⟩

/-- For a variety over algebraic numbers, the classes defined over algebraic numbers
on the de Rham side of the comparison: exactly periods of regular forms.  -/
theorem period_ink_Qbar' (X : QP Qbar) [X.space.Aff]
    (w : Betti (X.pt q) ℂ) :
    (∃ e : X.space.DExpr d, e.Closed ∧ (X.scene q).period (X.ink q e) = w) ↔
      ∃ x ∈ (X.realizeN (.id Qbar) d).D, (Sing.inflateN (X.pt q) ℂ d x).val = w := by
  have := GoodBase.of_field q
  rw [ink_period_iff]
  constructor
  · rintro ⟨hd, hw⟩
    obtain ⟨x, hx⟩ := (X.inflateN_bijective ℂ q d).surjective ⟨w, hd⟩
    exact ⟨x, (X.mem_realizeN_D_id d x).mpr (by rw [hx]; exact hw),
      congrArg Subtype.val hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Subtype.property _, (X.mem_realizeN_D_id d x).mp hx⟩

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
