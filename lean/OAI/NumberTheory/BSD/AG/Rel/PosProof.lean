module
public import OAI.NumberTheory.BSD.AG.Rel.Serre
public import OAI.NumberTheory.BSD.AG.Rel.XP
public import OAI.NumberTheory.BSD.AG.Rel.Relative
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.Nary.Kunneth
public import OAI.NumberTheory.BSD.AG.Curve.Acyclic
import OAI.NumberTheory.BSD.AG.Rel.Linear
import OAI.NumberTheory.BSD.AG.Rel.BasicProof
import OAI.NumberTheory.BSD.AG.Rel.FibProof
import OAI.NumberTheory.BSD.AG.Pos.Good
import OAI.NumberTheory.BSD.AG.Pos.Embed
import OAI.NumberTheory.BSD.AG.Pos.Serre
import OAI.NumberTheory.BSD.AG.Stage.Clean
import OAI.NumberTheory.BSD.AG.Coh.CBC

/-!
# Positivity on auxiliary powers

We produce ample lines with all positive powers clean. We also work
with a setup of pencils with such a total line (further strict
rigidity). Take the standard degree-two pencil on the curve; then
combine setups on factors on finite products.

* `Basic`: section finiteness for all lines via CBC.
* `Serre`: general theory applied to such ample lines; Künneth.
* `XPGeom`: setups combine, stay good; Künneth.
* `Relative`: enough embeddings into exterior-product lines (via
  ampleness), thus evaluation method applies.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom.PosImpl

open AG Filter
open scoped AuxFast
local notation "k" => Kalg

variable {X Y : Shape} {U V : Space} [Over k U] [Over k V] {L L' : Line U}

/-- Ample and all positive powers clean. -/
structure Pos (L : Line U) : Prop where
  ample : L.Ample
  clean_pow (n : ℕ) (hn : 0 < n) : (n • L).Clean k

variable {ι : Type} [Fintype ι]

theorem Pos.eventually_clean (h : Pos L) :
    ∀ᶠ n : ℕ in atTop, (n • L).Clean k :=
  (eventually_gt_atTop 0).mono (fun _ hn => h.clean_pow _ hn)

theorem Pos.eventually_acyclic (h : Pos L) :
    ∀ᶠ n : ℕ in atTop, (n • L).Acyclic :=
  h.eventually_clean.mono (fun _ hc => hc.acyclic)

theorem Pos.power (h : Pos L) {n : ℕ} (hn : 0 < n) : Pos (n • L) where
  ample := h.ample.nsmul hn
  clean_pow m hm := by rw [← mul_smul]; exact h.clean_pow _ (mul_pos hm hn)

theorem Pos.iso (h : Pos L) (e : L.Iso L') : Pos L' where
  ample := h.ample.iso e
  clean_pow m hm := (h.clean_pow m hm).iso (e.nsmul m)

theorem Pos.pull (h : Pos L) {f : Hom V U} (hf : f.IsIso) (ho : f.IsOver k) :
    Pos (L.pull f) where
  ample := h.ample.pull hf.isAff
  clean_pow m hm := by
    rw [← Line.nsmul_pull]
    exact (h.clean_pow m hm).pull (Hom.cartOver_id.mpr ⟨ho,hf⟩)

def total (s : Line.Setup U ι) : Line U := ∑ i, s.d i

variable {Z : ι → Space} {p : ∀ i, Hom U (Z i)}
  {P : ι → Type} [∀ i, Fintype (P i)]

omit [Over k U] in
theorem total_combine (s : ∀ i, Line.Setup (Z i) (P i)) :
    total (.combine p s) = ∑ i, (total (s i)).pull (p i) := by
  rw [total,Fintype.sum_sigma]
  simp only [total, Line.sum_pull]
  rfl

def Ready (X : Shape) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : Line.Setup X.sp I),
    Pos (total s) ∧ Rigid (total s)

theorem Ready.qcs (h : Ready X) : QCS X.sp := by
  obtain ⟨_,_,_,hp,-⟩ := h
  exact hp.ample.qcs

def unary : Line.Setup M.sp Unit where
  d _ := ((2:ℕ) • Curve.θ auxCurve).pull (Hom.snd _ _)
  pen _ := (Curve.pencil auxCurve).pull _

theorem Pos.pi [∀ i, Over k (Z i)] (e : IsPi k p) {H : ∀ i, Line (Z i)}
    (h : ∀ i, Pos (H i)) : Pos (∑ i, (H i).pull (p i)) where
  ample := e.ample (fun i => (h i).ample)
  clean_pow n hn := by
    have : ∀ i, QCS (Z i) := fun i => (h i).ample.qcs
    simp only [Finset.smul_sum, ← Line.nsmul_pull]
    exact e.clean_line (fun i => (h i).clean_pow n hn)

theorem Pos.combine [∀ i, Over k (Z i)] (e : IsPi k p)
    (s : ∀ i, Line.Setup (Z i) (P i)) (h : ∀ i, Pos (total (s i))) :
    Pos (total (.combine p s)) := by
  rw [total_combine]
  exact Pos.pi e h

theorem Pos.good {s : Line.Setup U ι} (h : Pos (total s)) : s.Good :=
  s.good h.ample h.eventually_acyclic

theorem Pos.serre {H : Line X.sp} (h : Pos H) : SerreOK H where
  ample := h.ample
  generated := h.ample.generated
  embed := h.ample.embed
  cover := h.ample.cover
  sections := h.ample.sections h.eventually_acyclic
  extend := h.ample.extend h.eventually_acyclic
  lift := h.ample.lift h.eventually_acyclic

theorem Ready.finite (h : Ready X) (H : Line X.sp) : Module.Finite k H.Γ := by
  have := h.qcs
  obtain ⟨_,_,_,hp,-⟩ := h
  exact (hp.ample.cbc hp.eventually_clean).finite_Γ_line H

theorem Ready.prepared [Basic] [Good X] (hy : Ready Y) (hx : Ready X) :
    Direct.Prepared Y X := by
  obtain ⟨_,_,_,hp,hr⟩ := hy
  obtain ⟨_,_,s,hq,-⟩ := hx
  apply Direct.prepared_of_box hr (L := total s)
  have ha := (isProd Y X).ample hp.ample hq.ample
  exact fun V => (ha.embed V).exists

theorem Ready.pi {S : ι → Shape} (g : ∀ i, Map X (S i))
    (e : IsPi k (fun i => (g i).hom))
    (h : ∀ i, Ready (S i)) : Ready X := by
  choose I hI s hp hr using h
  refine ⟨_,inferInstance,_, Pos.combine e s hp,?_⟩
  rw [total_combine]
  exact Rigid.sum _ fun i _ => (hr i).pull _

theorem Ready.pair {S : Bool → Shape} (g : ∀ i, Map X (S i))
    (e : IsProd k (g false).hom (g true).hom) :
    IsPi k (fun i => (g i).hom) := (isPi_bool_iff _).mpr e

theorem Ready.prod (hx : Ready X) (hy : Ready Y) : Ready (X ×ₛ Y) := by
  let S : Bool → Shape := Bool.rec X Y
  let g : ∀ i, Map (X ×ₛ Y) (S i) := Bool.rec .fst .snd
  apply Ready.pi g
  · exact Ready.pair g (isProd X Y)
  · exact Bool.rec hx hy

variable [Curve.RRAPI] [Curve.AcyclicAPI]

theorem Pos.theta : Pos (θ .id) where
  ample := Curve.theta_ample auxCurve k
  clean_pow _ := Curve.theta_clean_nsmul auxCurve k

theorem Ready.curve : Ready M := by
  have : total unary = (2:ℕ) • θ .id := by simp [total,unary]; rfl
  refine ⟨Unit,inferInstance,unary,?_⟩
  rw [this]
  exact ⟨Pos.theta.power (by decide),(rigid_θ _).nsmul 2⟩

theorem ready (X : Shape) [h : Good X] : Ready X := by
  induction h with
  | curve => exact Ready.curve
  | pow I =>
    let := Fintype.ofFinite I
    exact Ready.pi Map.proj (isPi_pow I) (fun _ => Ready.curve)
  | prod _ _ hx hy => exact hx.prod hy

public theorem basic [Curve.GeometryAPI] [Curve.ThetaAPI] [Curve.CoordAPI]
    [Tors.PtAPI] : Basic :=
  Good.basic (fun X _ => (ready X).finite)

public theorem relative [Basic] [FibAPI] : Relative :=
  Direct.relative (fun Y X _ _ => (ready Y).prepared (ready X))

public theorem xp [FiniteKunneth] : XPGeom where
  ok {I} _ _ _ {S} _ _ e := by
    let := Fintype.ofFinite I
    have : ∀ i, QCS (S i).sp := fun i => (ready (S i)).qcs
    choose J hJ s hp hr using fun i => ready (S i)
    exact ⟨e.homKunneth, J, s, fun i => (hp i).good, (Pos.combine e s hp).good⟩

theorem mat_pos [DecidableEq ι] (f g : Map (pow ι) (pow ι))
    (hf : f.comp g = .id) (hg : g.comp f = .id) : Pos (mat 1 f) := by
  have hi : f.hom.IsIso := ⟨g.hom, congrArg Map.hom hg, congrArg Map.hom hf⟩
  have h : Pos (mat 1 (Map.id (X := pow ι))) := by
    rw [mat_one]
    exact Pos.pi (isPi_pow ι) (fun _ => Pos.theta)
  simpa using h.pull hi f.isOver

public theorem serre [FiniteKunneth] : Serre where
  of_mat hn h g hf hg :=
    (((mat_pos _ g hf hg).power hn).iso (Pic.cl_eq.mp h.symm).some).serre
  of_basis {I} _ _ _ hA _ hn := by
    obtain ⟨u,rfl⟩ := hA
    have h := mat_pos (ι := I) (Map.lin u) (Map.lin ↑u⁻¹)
      (by rw [← Map.lin_mul]; simp)
      (by rw [← Map.lin_mul]; simp)
    rw [mat_one] at h
    exact (h.power hn).serre
  kunneth {I} _ L _ hs := by
    have := (ready M).qcs
    rw [(isPi_pow I).lineKunneth.section_iff] at hs
    apply Submodule.span_mono _ hs
    rintro _ ⟨t,rfl⟩
    exact ⟨_,fun i => (t i).isSection,rfl⟩

end OAI.NumberTheory.BSD.C11.AuxGeom.PosImpl
