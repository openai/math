module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Monitor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist.Recognition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonWeilTate

/-!
# Coloring an observation; inclusions and conjugation
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open scoped Classical RepNotation
open _root_.Representation Representation Function Module

open BSD BSD.Common Abelian Filter
def port (K : Base) : GalAbs K →* GalAbs ℚ :=
  (GalAbs.restrict ((axis K).restrictScalars ℚ).toAlgHom).toMonoidHom

variable {K L : Base}

lemma port_apply (g : GalAbs K) : port K g = ((galAxis K).symm g : G) := by
  apply AlgEquiv.ext
  intro x
  apply (axis K).injective
  rw [← galAxis_axis, MulEquiv.apply_symm_apply]
  exact GalAbs.restrict_apply ((axis K).restrictScalars ℚ).toAlgHom g x

lemma port_on (h : K.fixingSubgroup) : port K (galAxis K h) = h := by
  rw [port_apply, MulEquiv.symm_apply_apply]

lemma port_range : (port K).range = K.fixingSubgroup :=
  le_antisymm (by rintro _ ⟨g,rfl⟩; rw [port_apply]; exact Subtype.property _)
    (fun g hg => ⟨_, port_on ⟨g,hg⟩⟩)

lemma port_inj : Injective (port K) := fun g h e =>
  (galAxis K).symm.injective (Subtype.ext (by rwa [port_apply, port_apply] at e))

instance [NumberField K] : (port K).range.FiniteIndex := by
  unfold port
  infer_instance

lemma port_cont : Continuous (port K) := (GalAbs.restrict _).continuous

lemma unpack_cont : Continuous (galAxis K).symm :=
  Continuous.subtype_mk (port_cont.congr (fun g => port_apply g)) _

lemma wt_on (χ : ArtChar K) (h) : χ.localWt (galAxis K h) = χ.wt h := by
  simp [ArtChar.localWt]

lemma wt_open (χ : ArtChar K) : IsOpen (χ.localWt.ker : Set (GalAbs K)) :=
  χ.finite.preimage unpack_cont

variable {c : G}

lemma conjugated_fix (g : G) :
    c * g * c⁻¹ ∈ (conjugated c K).fixingSubgroup ↔ g ∈ K.fixingSubgroup := by
  simp only [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have : c x ∈ conjugated c K := ⟨_, hx, rfl⟩
    simpa using h _ this
  · rintro h _ ⟨x,hx,rfl⟩
    change c (g (c.symm (c x))) = c x
    rw [AlgEquiv.symm_apply_apply, h x hx]

lemma lies_in (h : (shift (port L) c).range ≤ (port K).range) : K ≤ conjugated c L := by
  apply sup_eq_right.mp
  apply fix_inj
  change (K ⊔ _).fixingSubgroup = _
  rw [IntermediateField.fixingSubgroup_sup, inf_eq_right]
  intro g hg
  obtain ⟨g,rfl⟩ := (MulAut.conj c).surjective g
  obtain ⟨g,rfl⟩ := show g ∈ (port L).range by rw [port_range]; exact (conjugated_fix _).mp hg
  rw [port_range] at h
  exact h ⟨g, rfl⟩

lemma inclusion (h : K ≤ conjugated c L) : ∃ _ : Algebra K L, Along K L c := by
  have mem (x : K) : c.symm x ∈ L := by
    obtain ⟨y,hy,e⟩ := h x.property
    rw [show c.symm x = y from c.symm_apply_eq.mpr e.symm]
    exact hy
  exact ⟨((c.symm.toRingHom.comp (algebraMap K Ω)).codRestrict L mem).toAlgebra,
    fun x => c.apply_symm_apply _⟩

section
variable [Algebra K L]

abbrev path (p : Along K L c) : GalAbs L →* GalAbs K :=
  (GalAbs.restrict p.route).toMonoidHom

lemma path_eq (p : Along K L c) :
    (port K).comp (path p) = shift (port L) c := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨g,rfl⟩ := (galAxis L).surjective g
  rw [MonoidHom.comp_apply, shift_apply, port_on, port_apply]
  exact p.restrict _

abbrev restrict (χ : ArtChar K) (p : Along K L c) :=
  χ.localWt.comp (path p)

lemma restrict_eq (χ : ArtChar K) (p : Along K L c) (h : L.fixingSubgroup) :
    ∃ g : K.fixingSubgroup, (g : G) = c * (h : G) * c⁻¹ ∧
      restrict χ p (galAxis L h) = χ.wt g :=
  ⟨_, p.restrict h, rfl⟩

lemma along_left (p : Along K L c) (u : K.fixingSubgroup) :
    Along K L ((u:G)*c) := by
  intro x
  rw [AlgEquiv.mul_apply, p]
  exact u.property x

lemma restrict_same (χ : ArtChar K) (p : Along K L c) {c' : G} (p' : Along K L c') :
    restrict χ p = restrict χ p' := by
  have u_mem : c*c'⁻¹ ∈ K.fixingSubgroup := by
    intro x
    change c (c'.symm (algebraMap K Ω x)) = _
    rw [← p', AlgEquiv.symm_apply_apply, p]
    rfl
  let u : K.fixingSubgroup := ⟨_,u_mem⟩
  refine MonoidHom.ext fun h => ?_
  obtain ⟨h,rfl⟩ := (galAxis L).surjective h
  obtain ⟨g,e,he⟩ := restrict_eq χ p h
  obtain ⟨g',e',he'⟩ := restrict_eq χ p' h
  have : g*u = u*g' := Subtype.ext (by
    change (g:G) * (c*c'⁻¹) = (c*c'⁻¹) * g'
    rw [e,e']; group)
  rw [he,he']
  apply mul_right_cancel₀ (Color.nz χ.wt u)
  rw [← map_mul, this, map_mul, mul_comm]

end

variable {ℓ : Nat.Primes} {m : Mode}
variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F']
variable [NumberField K] [NumberField L]

def ensemble (A : AV K) (C : Color ℓ m (GalAbs K)) : Family :=
  fun q _ => Rep.of (X := coindV (port K) (C.amp (A.ρVC q))) (coind (port K) (C.amp (A.ρVC q)))

structure Track (A : AV K) (C : Color ℓ m (GalAbs K)) (D : EulerProduct F) : Prop where
  mon : Monitor D (ensemble A C)
  perm : IsOpen (SetLike.coe C.perm.ker)
  weight : IsOpen (SetLike.coe C.weight.ker)

variable {A : AV K} {B : AV L}
  {C : Color ℓ m (GalAbs K)} {C' : Color ℓ m (GalAbs L)}
  {D : EulerProduct F} {D' : EulerProduct F'}
  {χ : ArtChar K}

lemma ensemble_dim (q : Nat.Primes) [Algebra ℚ_[q] ℂ] :
    finrank ℂ (ensemble A C q) = (port K).range.index * (degree ℓ m * (2 * A.dim)) :=
  (finrank_coindV (port K) (C.amp (A.ρVC q)) port_inj).trans (by
    rw [Color.finrank_arr, GS.finrank_VpC])

lemma Track.zero (a : Track A C D) :
    A.dim = 0 ↔ ∀ s : ℂ, 3/2 < s.re → D.L s = 1 := by
  rw [a.mon.silent_iff]
  have e := (inferInstance : (port K).range.FiniteIndex).1
  refine ⟨fun h => Eventually.of_forall fun _ _ => by simp [ensemble_dim,h], fun h => ?_⟩
  obtain ⟨q,z⟩ := h.exists
  let := padicComplex q
  simpa [ensemble_dim,e,(degree_pos ℓ m).ne'] using (@z _)

/-- Common answer predicate. -/
def Via (A : AV K) (B : AV L) (χ : ArtChar K) (C' : Color ℓ m (GalAbs L)) (c : G) : Prop :=
  ∃ (_ : Algebra K L) (p : Along K L c),
    A.Isogenous (B.res K) ∧ C'.Realizes (restrict χ p)

lemma via_unwrap :
    Via A B χ C' c ↔ ∃ (_ : Algebra K L) (p : Along K L c),
      A.spec.Isogenous (B.spec.res K) ∧ C'.Realizes (restrict χ p) :=
  exists_congr fun _ => exists_congr fun _ => and_congr_left' (Points.spec_isogenous_iff _ _).symm

lemma via_iff {P : Prop}
    (h : ∀ [_al : Algebra K L] (p : Along K L c), C'.Realizes (restrict χ p) ↔ P) :
    Via A B χ C' c ↔ Related A.spec B.spec c ∧ P := by
  rw [via_unwrap, Related, exists_and_right.symm]
  refine exists_congr fun _ => ?_
  rw [and_assoc]
  exact ⟨fun ⟨p,i,r⟩ => ⟨p,i,(h p).mp r⟩, fun ⟨p,i,r⟩ => ⟨p,i,(h p).mpr r⟩⟩

lemma Track.sound (a : Track A C D) (b : Track B C' D') (r : C.Realizes χ.localWt)
    (v : Via A B χ C' c) : Coincide D D' := by
  obtain ⟨al,p,⟨f,hf⟩,r'⟩ := v
  apply a.mon.sync b.mon (Eventually.of_forall (fun q inst => ?_))
  let u : A.ρVC q ≃ᵣ coind (path p) (B.ρVC q) :=
    (hf.equivVpC q).trans (B.resCoindVpC q p.route)
  exact roundtrip (GalAbs.restrict_injective p.route) u r r' c (path_eq p)

lemma realizes_ker {H : Type} [Group H] {C : Color ℓ m H} {x y : H →* ℂ}
    (a : C.Realizes x) (b : C.Realizes y) (g : H) : x g = 1 ↔ y g = 1 := by
  by_cases e : m = .line
  · rw [← a.line e, ← b.line e]
  · rw [← a.cut e, ← b.cut e]

variable {w : Mark} {ψ : ArtChar L}

lemma Via.fixes (X : Prescription ℓ w χ) (Y : Prescription ℓ w ψ)
    (r : C'.Realizes ψ.localWt) (v : Via A B χ C' c) :
    c ∈ L.fixingSubgroup := by
  obtain ⟨al,p,-,r'⟩ := v
  obtain ⟨t,it,n⟩ := X.active
  let h : L.fixingSubgroup := ⟨_, Y.split c t it.1⟩
  have e : c * (h:G) * c⁻¹ = t := by simp [h, ← mul_assoc]
  by_contra hn
  have triv : ψ.wt h = 1 := Y.quiet c hn h (e.symm ▸ it)
  obtain ⟨g,eg,he⟩ := restrict_eq χ p h
  apply n
  rw [← show g = t from Subtype.ext (eg.trans e), ← he, realizes_ker r' r, wt_on, triv]

lemma Via.marked (X : Prescription ℓ w χ) (Y : Prescription ℓ w ψ)
    (r : C'.Realizes ψ.localWt) (v : Via A B χ C' c) :
    K = L ∧ Via A B χ C' 1 := by
  have hc := v.fixes X Y r
  obtain ⟨al,p,i,r'⟩ := v
  have via {d} (t : Along K L d) : Via A B χ C' d :=
    ⟨al,t,i,restrict_same χ p t ▸ r'⟩

  have t : Along K L 1 := fun x => (hc _).symm.trans (p x)
  have le : K ≤ L := by
    intro x hx
    rw [← show (algebraMap K L ⟨x,hx⟩ : Ω) = x from t ⟨x,hx⟩]
    exact Subtype.property _
  refine ⟨fix_inj (le_antisymm ?_ (IntermediateField.fixingSubgroup_antitone le)), via t⟩
  intro g hg
  have k : g * 1 ∈ L.fixingSubgroup :=
    (via (along_left t ⟨g,hg⟩)).fixes X Y r
  simpa using k

lemma Track.criterion (a : Track A C D) (b : Track B C' D') (X : Prescription ℓ w χ)
    (r : C.Realizes χ.localWt)
    (complete : Coincide D D' → ∃ c, Via A B χ C' c)
    {answer : G → Prop} (ans : ∀ c, Via A B χ C' c ↔ answer c)
    {same : Prop} (mark : same → ∃ ψ, Prescription ℓ w ψ ∧ C'.Realizes ψ.localWt) :
    Criterion K L D D' answer same where
  coincidences := Iff.trans ⟨complete, fun ⟨_,v⟩ => a.sound b r v⟩ (exists_congr ans)
  dense := a.mon.dense b.mon
  same_mark h s := by
    obtain ⟨c,v⟩ := complete h
    obtain ⟨ψ,Y,r'⟩ := mark s
    exact (v.marked X Y r').imp_right (ans _).mp

/-- Character criterion for A vs restriction of B, uniform in the field embedding. -/
def Rigid (A : AV K) (B : AV L) (q : Nat.Primes) : Prop :=
  ∀ [Algebra K L] [Algebra ℚ_[q] ℂ],
    (A.ρVC q).character = ((B.res K).ρVC q).character → A.Isogenous (B.res K)

lemma large (A : AV K) (B : AV L) :
    ∀ᶠ q in cofinite, Rigid A B q := by
  let f : Algebra K L → (K →ₐ[ℚ] L) := fun _ => IsScalarTower.toAlgHom ℚ K L
  have : Finite (Algebra K L) :=
    Finite.of_injective f (fun a b e => Algebra.algebra_ext a b (fun x => congr($e x)))
  unfold Rigid
  exact eventually_all.mpr fun _ => A.large_rigidity_character (B.res K).toGS

lemma Rigid.via {q : Nat.Primes} [Algebra ℚ_[q] ℂ]
    (h : Rigid A B q) [al : Algebra K L] (p : Along K L c)
    (r : C'.Realizes (restrict χ p))
    (e : (A.ρVC q).twist χ.localWt ≃ᵣ coind (path p) ((B.ρVC q).twist (restrict χ p))) :
    Via A B χ C' c := by
  obtain ⟨u⟩ := cancel (GalAbs.restrict_injective _) e
  exact ⟨al,p,h (char_iso (u.trans (B.resCoindVpC q p.route).symm)),r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.OneTwist
