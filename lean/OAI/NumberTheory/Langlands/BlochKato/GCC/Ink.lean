module

public import OAI.ArithmeticGeometry.Langlands.AvatarAPI.GlobalAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Absolute
public import OAI.NumberTheory.Langlands.BlochKato.GCC.PALift
public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.Plaid
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sable
import OAI.NumberTheory.Langlands.BlochKato.GCC.Spout
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.BlochKato.GCC.Eligible
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-!
Books from the arc-equivariant identification of lines.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Ink

open ArithmeticGeometry.Langlands

open TopologicalSpace FRep

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [SecondCountableTopology G]
variable {H : Type} [Group H] [TopologicalSpace H] (j : H ≃ₜ* (roof G).ker)
variable {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)

open Spout

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

variable (p) in
@[expose] public def Quiet : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : FRep (QpBar p) (AbsGal F)),
    X.Geometric → X.dim = 1 → (∀ τ, X.ht τ = {0}) → X.OpenKer

variable (A : Label p G)
variable {ι : QpBar p ≃+* ℂ}

def cc (χ : KF G e →ₜ* Circle) : KF G e →* ℂ := Circle.coeHom.comp χ.toMonoidHom

def Pair (χ : KF G e →ₜ* Circle) (z : (F →+* QpBar p) → ℤ) : Prop :=
  ∃ X : FRep (QpBar p) (AbsGal F), Eligible X ∧ X.dim = 1 ∧ (∀ τ, X.ht τ = {z τ}) ∧
    (A.row e X).Iso (line (cc e χ))

def Rel (χ : H →ₜ* Circle) (z : (F →+* QpBar p) → ℤ) : Prop :=
  ∃ ψ, Pair e A ψ z ∧ ψ.comp (incl j e) = χ

omit [SecondCountableTopology G] [PeriodRings] in
lemma circle {f : KF G e →* ℂ} (hc : Continuous f) :
    ∃ χ, cc e χ = f := by
  obtain ⟨g, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have pos : 0 < ‖f g‖ := lt_of_lt_of_le (by simp) (m (Set.mem_univ 1))
  have unit x : ‖f x‖ = 1 := by
    apply le_antisymm
    · apply le_of_mul_le_mul_right _ pos
      rw [← norm_mul, ← map_mul, one_mul]
      exact m (Set.mem_univ _)
    · have n := mul_le_mul_of_nonneg_left (m (Set.mem_univ (x⁻¹ * g))) (norm_nonneg (f x))
      rw [← norm_mul, ← map_mul, mul_inv_cancel_left] at n
      exact le_of_mul_le_mul_right (by rwa [one_mul]) pos
  let χ : KF G e →ₜ* Circle := {
    toFun := fun x => ⟨f x, by change dist (f x) 0 = 1; simpa using unit x⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun x y => Subtype.ext (map_mul f x y)
    continuous_toFun := continuous_induced_rng.mpr hc}
  exact ⟨χ, MonoidHom.ext fun _ => rfl⟩

variable {A} {e j} [GeoAPI] (acc : Accurate ι A)

include acc
omit [SecondCountableTopology G] in
lemma hit (full : Full A) (ψ : KF G e →ₜ* Circle) : ∃ z, Pair e A ψ z := by
  obtain ⟨X, t, s, i⟩ := full.exists_iso e (line (cc e ψ))
    ((isContinuous_line_iff _).mpr (continuous_subtype_val.comp ψ.continuous)) (simple_line _)
  have h : Eligible X := ⟨t, s.semisimple⟩
  have d : X.dim = 1 := by rw [← acc.dim e h, i.dim, dim_line]
  choose z hz using fun τ => Multiset.card_eq_one.mp ((t.ht_card τ).trans d)
  exact ⟨z, X, h, d, hz, i⟩

omit [GeoAPI] in
lemma fill [LocalWDData] [AvatarAPI] {z : (F →+* QpBar p) → ℤ} {w : ℤ}
    (b : LabelBalanced z w) : ∃ χ, Rel j e A χ z := by
  obtain ⟨X, t, d, hz⟩ := AvatarAPI.exists_line b
  have h : Eligible X := ⟨t, (simple_of_dim_one d).semisimple⟩
  obtain ⟨ψ, p⟩ := circle e ((acc.continuous e h).continuous_det)
  exact ⟨_, ψ, ⟨X, h, d, hz, by rw [p]; exact iso_line ((acc.dim e h).trans d)⟩, rfl⟩

variable {χ ψ : H →ₜ* Circle} {z w : (F →+* QpBar p) → ℤ}

omit [GeoAPI] acc in
lemma balance [LocalWDData] [AvatarAPI] (h : Rel j e A χ z) : ∃ k, LabelBalanced z k := by
  obtain ⟨_, ⟨X, t, d, hz, _⟩, _⟩ := h
  obtain ⟨k, b, -⟩ := AvatarAPI.balanced t.1 d
  exact ⟨k, by simpa [hz] using b⟩

lemma mul (h : Rel j e A χ z) (k : Rel j e A ψ w) : Rel j e A (χ * ψ) (z + w) := by
  obtain ⟨r, ⟨X, t, d, hz, i⟩, rfl⟩ := h
  obtain ⟨s, ⟨Y, u, d', hw, i'⟩, rfl⟩ := k
  refine ⟨r * s, ⟨X.tensor Y, t.tensor u, by simp [d, d'],
    fun τ => by simp [t.1.ht_tensor u.1, hz, hw], ?_⟩, rfl⟩
  exact (acc.tensor e t u).trans ((i.tensor i').trans (line_tensor_line _ _))

omit [SecondCountableTopology G] in
lemma move {φ : KF G e →ₜ* Circle} {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}
    (a : MotionArc G e e') (h : Pair e A φ z) :
    Pair e' A (φ.comp a.mapK) (fun τ => z (τ.comp a.f.base)) := by
  obtain ⟨X, t, d, hz, i⟩ := h
  exact ⟨_, t.galRes a.f, d, fun τ => by rw [t.1.ht_galRes, hz], (acc.arc t a).trans (i.comp _)⟩

omit [SecondCountableTopology G] in
lemma unique {φ : KF G e →ₜ* Circle} (h : Pair e A φ z) (k : Pair e A φ w) : z = w := by
  obtain ⟨X, t, -, hz, i⟩ := h
  obtain ⟨Y, u, -, hw, i'⟩ := k
  have q := (acc.iso_iff e t u).mp (i.trans i'.symm)
  funext τ
  simpa [hz, hw] using congrFun q.ht τ

lemma force (h : Rel j e A χ z) (k : Rel j e A χ w) : z = w := by
  obtain ⟨r, t, b⟩ := h
  obtain ⟨s, u, b'⟩ := k
  obtain ⟨E, _, _, f, hf⟩ := agree j e r s (fun x => DFunLike.congr_fun (b.trans b'.symm) x)
  let a := MotionArc.incl (ι := e) G f rfl
  have eq : r.comp a.mapK = s.comp a.mapK := DFunLike.ext _ _ hf
  have t' := move acc a t
  rw [eq] at t'
  have q := unique acc t' (move acc a u)
  funext τ
  let := f.base.toAlgebra
  let := τ.toAlgebra
  have : Module.Finite F E := f.finite
  let υ : E →ₐ[F] QpBar p := IsAlgClosed.lift
  have lift : υ.toRingHom.comp f.base = τ := RingHom.ext (fun x => υ.commutes x)
  rw [← lift]; exact congrFun q υ.toRingHom

omit [GeoAPI] in
lemma zero (quiet : Quiet p) (h : Rel j e A χ 0) : χ = 1 := by
  obtain ⟨r, ⟨X, t, d, hz, i⟩, rfl⟩ := h
  have h := (i.symm.trans (acc.mark e t (quiet X t.1 d hz))).det
  rw [det_line, det_comp] at h
  refine DFunLike.ext _ _ fun x => Circle.coe_injective ?_
  change cc e r (incl j e x) = 1
  rw [h]
  change (X.map ι.toRingHom).det (KF.gal G e (incl j e x)) = 1
  rw [incl_gal, map_one]

lemma sep [LocalWDData] [AvatarAPI] (quiet : Quiet p)
    (h : Rel j e A χ z) (k : Rel j e A ψ w) : χ = ψ ↔ z = w := by
  constructor
  · rintro rfl; exact force acc h k
  rintro rfl
  obtain ⟨m, b⟩ := balance h
  have n : LabelBalanced (-z) (-m) := fun i τ υ c => by
    simp only [Pi.neg_apply, ← neg_add, b i τ υ c]
  obtain ⟨η, l⟩ := fill (e := e) (j := j) acc n
  have r := mul acc h l
  have s := mul acc k l
  rw [add_neg_cancel] at r s
  exact mul_right_cancel ((zero acc quiet r).trans (zero acc quiet s).symm)

variable {n : ℕ}

section
omit [PeriodRings] [GeoAPI] [SecondCountableTopology G] acc
variable (ι) (hn : 0 < n) (x : Sable n F) (y : Sable n (QpBar p))

def graph (ι : QpBar p ≃+* ℂ) (hn : 0 < n) (x : Sable n F) (y : Sable n (QpBar p)) :
    Plaid (F →+* QpBar p) where
  edge τ υ := ∃ i : QpBar p →+* ℂ, ∀ v, i (υ v) = star (i (τ v))
  pos := x.Pos y
  opp := fun ⟨i, h⟩ => x.opposite y hn i h
  exists' := by
    let r : F→ₐ[ℚ] ℂ := IsAlgClosed.lift
    exact ⟨ι.symm.toRingHom.comp r.toRingHom,
      ι.symm.toRingHom.comp ((starRingEnd ℂ).comp r.toRingHom), ι.toRingHom, fun v => by simp⟩

lemma graph_fits : (graph ι hn x y).Fits z ↔ ∃ m, LabelBalanced z m :=
  ⟨fun ⟨m, h⟩ => ⟨m, fun i τ υ c => h τ υ ⟨i, c⟩⟩, fun ⟨m, h⟩ => ⟨m, fun τ υ ⟨i, c⟩ => h i τ υ c⟩⟩

lemma pres (f : F →+* F) (h : f x.root = x.root) :
    ∃ σ, (graph ι hn x y).Pres σ ∧ ∀ τ, σ τ = τ.comp f := by
  have surj : Function.Surjective f := LinearMap.surjective_of_injective
    (f := f.toRatAlgHom.toLinearMap) f.injective
  let g (τ : F →+* QpBar p) := τ.comp f
  have inj : Function.Injective g := by
    intro τ υ a
    refine RingHom.ext (fun v => ?_)
    obtain ⟨v, rfl⟩ := surj v
    exact DFunLike.congr_fun a v
  refine ⟨Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩,
    ⟨fun τ υ => ?_, fun τ => ?_⟩, fun _ => rfl⟩
  · refine ⟨fun ⟨i, c⟩ => ⟨i, fun v => ?_⟩, fun ⟨i, c⟩ => ⟨i, fun v => c (f v)⟩⟩
    obtain ⟨v, rfl⟩ := surj v
    exact c v
  · change (τ (f x.root) = _) ↔ τ x.root = _
    rw [h]

lemma arc (t : Sable n (AlgClosure ℚ)) (lift : e.bar t.root = algebraMap F _ x.root)
    (no : e.range.Normal) (g : G) (hg : GalCompact.gal G g ∈ t.field) :
    ∃ a : MotionArc G e e, a.k = g⁻¹ ∧ a.f.base x.root = x.root := by
  let r := GalCompact.gal G g
  obtain ⟨f, h⟩ := e.exists_factor e.finite (e.comp (.auto r)) (by
    rintro _ ⟨σ, rfl⟩
    change (e.comp (.auto r)).galMap σ ∈ e.range
    rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply]
    simpa using no.conj_mem (e.galMap σ) ⟨_, rfl⟩ r⁻¹)
  refine ⟨⟨f, g⁻¹, ?_⟩, rfl, ?_⟩
  · rw [h, map_inv, ClosureHom.comp_assoc, ← ClosureHom.auto_mul,
      show r = GalCompact.gal G g from rfl, mul_inv_cancel,
      ClosureHom.auto_one, ClosureHom.comp_id]
  · apply (algebraMap F (AlgClosure F)).injective
    change algebraMap F _ (f.base x.root) = _
    rw [← f.commutes, ← lift]
    change (f.comp e).bar _ = _
    rw [h]
    exact congrArg e.bar (show r t.root = t.root from hg)

end

variable [LocalWDData] [AvatarAPI]

lemma one (full : Full A) (quiet : Quiet p) (hp : TabProjective G)
    (hn : 0 < n) (t : Sable n (AlgClosure ℚ)) :
    Tilt ((roof G).sub t.field t.isOpen).ker := by
  let j := lens (G := G) t.field t.isOpen
  refine ⟨projective j hp, Plaid.filtered (fun s fin => ?_)⟩
  obtain ⟨F, _, _, e, no, le, ext⟩ := extend_chars j s fin t.field t.isOpen
  obtain ⟨x, lift⟩ := t.below e le
  obtain ⟨y⟩ := (inferInstance : Nonempty (Sable n (QpBar p)))
  refine ⟨_, inferInstance, graph ι hn x y, ⟨⟨Rel j e A, ?_, ?_, sep acc quiet, mul acc, ?_⟩⟩⟩
  · intro χ h
    obtain ⟨ψ, k⟩ := ext χ h
    obtain ⟨z, r⟩ := hit acc full ψ
    have r' : Rel j e A χ z := ⟨ψ, r, DFunLike.ext _ _ k⟩
    exact ⟨z, r', (graph_fits ..).mpr (balance r')⟩
  · intro z h
    obtain ⟨_, b⟩ := (graph_fits ..).mp h
    exact fill acc b
  · intro g
    let b : G := g.1
    obtain ⟨a, k, u⟩ := arc x t lift no b g.2
    obtain ⟨σ, v, q⟩ := pres ι hn x y _ u
    refine ⟨σ, v, ?_⟩
    rintro χ z ⟨φ, r, rfl⟩
    let ψ := φ.comp a.mapK
    have m : Pair e A ψ (z ∘ σ) := by
      simpa only [Function.comp_def, q] using move acc a r
    refine ⟨_, ⟨_, m, rfl⟩, fun h l eq =>
      congrArg φ (show a.mapK (incl j e l) = incl j e h from Subtype.ext ?_)⟩
    rw [MotionArc.coe_mapK, k, inv_inv]
    have eq' : (incl j e l : G) = b * (incl j e h : G) * b⁻¹ :=
      congrArg (fun w : ((roof G).tab t.field) => w.1) eq
    rw [eq']; group

public theorem manyTilt_of_hyp (full : Full A) (quiet : Quiet p) (hp : TabProjective G) :
    Set.Infinite {U : Subgroup (AbsGal ℚ) | ∃ h : IsOpen (U : Set (AbsGal ℚ)),
      U.index = 2 ∧ Tilt ((roof G).sub U h).ker} :=
  Sable.many (fun _ n t => ⟨t.isOpen, t.index_two n, one acc full quiet hp n t⟩)

end Ink
end OAI.NumberTheory.Langlands.BlochKato.GCC
