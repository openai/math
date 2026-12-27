module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange
public import Mathlib.RingTheory.Unramified.Field

/-!
# Inclusion into a Weil restriction

For an unramified extension K → L, the evaluation projection
`Res(X) × L → X` has a canonical section, inclusion of the diagonal factor.
The construction uses the clopen diagonal; it is functorial and has the
expected compatibility with split coordinates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open scoped TensorProduct

namespace BSD.Common

section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

lemma Sch.map_bijective_equiv (X : Sch R) {f : R →+* S} {g : R →+* T}
    (e : S ≃+* T) (h : e.toRingHom.comp f = g) : Bijective (X.map _ h) := by
  have h' : e.symm.toRingHom.comp g = f := by
    subst g
    ext
    exact e.symm_apply_apply _
  exact bijective_iff_has_inverse.mpr ⟨X.map _ h',
    fun x => (X.map_map_eq e.symm_comp x).trans (X.map_id x),
    fun y => (X.map_map_eq e.comp_symm y).trans (X.map_id y)⟩

lemma Sch.pair_bijective (X : Sch R) {U : Type} [CommRing U]
    (f : R →+* S) (e : S ≃+* T × U) :
    Bijective fun x : X.pt f =>
      (X.map (g := _) ((RingHom.fst _ _).comp e.toRingHom) rfl x,
        X.map (g := _) ((RingHom.snd _ _).comp e.toRingHom) rfl x) := by
  let V : Fin 2 → CommRingCat := ![.of T, .of U]
  let d : S ≃+* ∀ i, V i := e.trans (RingEquiv.piFinTwo (fun i => V i)).symm
  let p (i : Fin 2) := Pi.evalRingHom (fun j => (V j : Type)) i
  let q i := (p i).comp (d.toRingHom.comp f)
  have := (piFinTwoEquiv (fun i => X.pt (q i))).bijective.comp
    ((X.ptPi q).bijective.comp (X.map_bijective_equiv (f := f) d rfl))
  convert! this using 1
  funext x
  exact Prod.ext
    (X.map_map d.toRingHom rfl (p 0) rfl x).symm
    (X.map_map d.toRingHom rfl (p 1) rfl x).symm

end

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
  [Algebra.EssFiniteType K L] [Algebra.FormallyUnramified K L]
variable {S T : Type} [CommRing S] [CommRing T]

local notation "η" => algebraMap K L

namespace Weil

variable (K L) in
private lemma exists_diag :
    ∃ e, IsIdempotentElem e ∧ KaehlerDifferential.ideal K L = Ideal.span {e} := by
  -- As in mathlib FormallyUnramified.exists_algEquiv_prod
  apply (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg K L)).mp
  exact (Ideal.cotangent_subsingleton_iff _).mp
    (inferInstanceAs <| Subsingleton (KaehlerDifferential K L))

local notation "P" => RingPushout.tensorProduct K L L

/-- The idempotent cutting out the clopen diagonal (`offDiag` vanishes there). -/
def offDiag {i j : L →+* S} (h : i.comp η = j.comp η) : S :=
  (P).desc i j h (exists_diag K L).choose

lemma isIdempotentElem_offDiag {i j : L →+* S} (h : i.comp η = j.comp η) :
    IsIdempotentElem (offDiag h) :=
  (exists_diag K L).choose_spec.1.map ((P).desc i j h)

lemma map_offDiag {i j : L →+* S} {i' j' : L →+* T}
    {h : i.comp η = j.comp η} {h' : i'.comp η = j'.comp η}
    (k : S →+* T) (hi : k.comp i = i') (hj : k.comp j = j') :
    k (offDiag h) = offDiag h' := by
  have : k.comp ((P).desc i j h) = (P).desc i' j' h' := by
    apply (P).ext <;> simp [RingHom.comp_assoc, hi, hj]
  exact DFunLike.congr_fun this _

lemma offDiag_eq_zero_iff {i j : L →+* S} (h : i.comp η = j.comp η) :
    offDiag h = 0 ↔ i = j := by
  let d := (P).desc i j h
  have hh (x : L) : (1 ⊗ₜ[K] x - x ⊗ₜ[K] 1 : L ⊗[K] L) ∈ RingHom.ker d ↔ i x = j x := by
    have h₁ : d (1 ⊗ₜ x) = j x := DFunLike.congr_fun ((P).desc_right (w := h)) x
    have h₂ : d (x ⊗ₜ 1) = i x := DFunLike.congr_fun ((P).desc_left (w := h)) x
    rw [RingHom.mem_ker, map_sub, h₁, h₂, sub_eq_zero, eq_comm]
  change (exists_diag K L).choose ∈ RingHom.ker d ↔ _
  rw [← Ideal.span_singleton_le_iff_mem, ← (exists_diag K L).choose_spec.2,
    ← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
  exact ⟨fun h' => RingHom.ext (fun x => (hh x).mp (h' ⟨x, rfl⟩)), fun e _ ⟨x, hx⟩ => by
    subst hx; exact (hh x).mpr (by rw [e])⟩

lemma map_offDiag_eq_zero_iff {i j : L →+* S} (h : i.comp η = j.comp η) (k : S →+* T) :
    k (offDiag h) = 0 ↔ k.comp i = k.comp j := by
  have h' : (k.comp i).comp η = (k.comp j).comp η := congrArg k.comp h
  rw [map_offDiag (h := h) (h' := h') k rfl rfl, offDiag_eq_zero_iff]

end Weil

namespace GS

open Weil

variable (X : GS L) {i j : L →+* S}

section

private abbrev q (e : S) := Ideal.Quotient.mk (Ideal.span {e})

private lemma q_self (e : S) : q e e = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private lemma q_of_zero {e : S} (k : S →+* T) (h : k e = 0) :
    ∃ g, RingHom.comp g (q e) = k := by
  have : Ideal.span {e} ≤ RingHom.ker k := (Ideal.span_singleton_le_iff_mem _).mpr h
  exact ⟨Ideal.Quotient.lift _ k (fun _ ha => this ha), rfl⟩

private lemma bijective_q (j : L →+* S) {e : S} (he : IsIdempotentElem e) :
    Bijective fun x : X.pt j =>
      (X.map (q e) rfl x, X.map (q (1 - e)) rfl x) :=
  X.space.pair_bijective _ (AlgEquiv.prodQuotientOfIsIdempotentElem S he he.one_sub
    (by simp) (by simp [he])).toRingEquiv

structure IsDiagProj (h : i.comp η = j.comp η) (x : X.pt i) (y : X.pt j) : Prop where
  eq {T : Type} [CommRing T] (k : S →+* T) (hk : k.comp i = k.comp j) :
    X.map k rfl y = X.map k hk x
  zero {T : Type} [CommRing T] (k : S →+* T) (hk : k (offDiag h) = 1) :
    X.map k rfl y = 0

lemma exists_diagProj (h : i.comp η = j.comp η) (x : X.pt i) :
    ∃! y, X.IsDiagProj h x y := by
  let e := offDiag h
  have h₀ := (map_offDiag_eq_zero_iff h _).mp (q_self e)
  have h₁ : q (1 - e) e = 1 := by
    have := q_self (1 - e)
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this.symm
  have hb := X.bijective_q j (isIdempotentElem_offDiag h)
  obtain ⟨y, hy⟩ := hb.2 (X.map _ h₀ x, 0)
  obtain ⟨hy₀, hy₁⟩ := Prod.mk.inj hy
  refine ⟨y, ⟨?_, ?_⟩, fun z hz => hb.1 (Eq.trans ?_ hy.symm)⟩
  · intro T _ k hk
    obtain ⟨g, rfl⟩ := q_of_zero k ((map_offDiag_eq_zero_iff h k).mpr hk)
    exact (X.map_map _ rfl g rfl y).symm.trans (by rw [hy₀, map_map]; rfl)
  · intro T _ k hk
    obtain ⟨g, rfl⟩ := q_of_zero (e := 1 - e) k (by rw [map_sub, map_one, hk, sub_self])
    exact (X.map_map _ rfl g rfl y).symm.trans (by rw [hy₁, map_zero])
  · exact Prod.ext (hz.eq _ h₀) (hz.zero _ h₁)

end

/-- Copy on the clopen equalizer, zero elsewhere. -/
def diagProj (h : i.comp η = j.comp η) : X.pt i →+ X.pt j where
  toFun x := (X.exists_diagProj h x).choose
  map_zero' := by
    apply ((X.exists_diagProj h 0).choose_spec.2 _ ?_).symm
    constructor <;> intros <;> simp
  map_add' x x' := by
    apply ((X.exists_diagProj h _).choose_spec.2 _ ?_).symm
    have hx := (X.exists_diagProj h x).choose_spec.1
    have hx' := (X.exists_diagProj h x').choose_spec.1
    exact ⟨fun k hk => by rw [map_add, map_add, hx.eq k hk, hx'.eq k hk],
      fun k hk => by rw [map_add, hx.zero k hk, hx'.zero k hk, add_zero]⟩

lemma isDiagProj_diagProj (h : i.comp η = j.comp η) (x : X.pt i) :
    X.IsDiagProj h x (X.diagProj h x) :=
  (X.exists_diagProj h x).choose_spec.1

lemma eq_diagProj {h : i.comp η = j.comp η} {x : X.pt i} {y : X.pt j}
    (hy : X.IsDiagProj h x y) : y = X.diagProj h x :=
  (X.exists_diagProj h x).choose_spec.2 y hy

lemma diagProj_self (x : X.pt i) :
    X.diagProj (show i.comp η = i.comp η from rfl) x = x := by
  have h := (X.isDiagProj_diagProj (K := K) rfl x).eq (.id S) rfl
  exact (X.map_id _).symm.trans (h.trans (X.map_id x))

lemma diagProj_zero {h : i.comp η = j.comp η} (he : offDiag h = 1) (x : X.pt i) :
    X.diagProj h x = 0 := by
  exact (X.map_id _).symm.trans ((X.isDiagProj_diagProj h x).zero (.id S) he)

lemma map_diagProj {i' j' : L →+* T} {h : i.comp η = j.comp η} {h' : i'.comp η = j'.comp η}
    (k : S →+* T) (hi : k.comp i = i') (hj : k.comp j = j') (x : X.pt i) :
    X.map k hj (X.diagProj h x) = X.diagProj h' (X.map k hi x) := by
  subst i' j'
  apply X.eq_diagProj
  constructor
  · intro U _ g hg
    rw [map_map, map_map]
    exact (X.isDiagProj_diagProj h x).eq (g.comp k) hg
  · intro U _ g hg
    rw [map_map]
    exact (X.isDiagProj_diagProj h x).zero (g.comp k)
      ((congrArg g (map_offDiag (h' := h') k rfl rfl)).trans hg)

lemma app_diagProj {X Y : GS L} (u : X ⟶ Y) (h : i.comp η = j.comp η) (x : X.pt i) :
    u.app j (X.diagProj h x) = Y.diagProj h (u.app i x) := by
  apply Y.eq_diagProj
  constructor
  · intro U _ g hg
    rw [← u.naturality, ← u.naturality, (X.isDiagProj_diagProj h x).eq g hg]
  · intro U _ g hg
    rw [← u.naturality, (X.isDiagProj_diagProj h x).zero g hg, map_zero]

omit [Algebra.EssFiniteType K L] [Algebra.FormallyUnramified K L] in
private lemma incl_w (i : L →+* S) :
    ((BC.right L (i.comp η)).comp i).comp η = (BC.left L (i.comp η)).comp η :=
  (BC.push L _).comm.symm

variable [HasRes K X]

variable (K) in
/-- Inclusion into the diagonal factor. -/
def resIncl : X ⟶ (X.res K).bc η where
  app i := (X.diagProj (incl_w (K := K) i)).comp (X.map _ rfl)
  naturality {S T} _ _ {i j} k hk x := by
    subst j
    have hw : k.comp (i.comp η) = (k.comp i).comp η := rfl
    have hp := BC.map_right L (h := hw)
    change X.diagProj _ (X.map _ _ _) = X.map (BC.map L k hw) _ (X.diagProj _ _)
    refine Eq.trans ?_ (X.map_diagProj (h' := incl_w _) (BC.map L k hw)
      (congrArg (·.comp i) hp) (BC.map_left L) _).symm
    congr 1
    rw [map_map, map_map]
    exact X.map_congr hp.symm _

lemma resIncl_resMap {X Y : GS L} [HasRes K X] [HasRes K Y] (u : X ⟶ Y) :
    X.resIncl K ≫ (resMap K u).bc η = u ≫ Y.resIncl K := by
  ext S _ i x
  change u.app _ (X.diagProj _ (X.map _ _ x)) = Y.diagProj _ (Y.map _ _ (u.app i x))
  rw [app_diagProj, u.naturality]

lemma resPt_resIncl {j : L →+* T} (k : S →+* T) (h : (k.comp i).comp η = j.comp η)
    (x : X.pt i) :
    X.resPt (f := i.comp η) k h.symm ((X.resIncl K).app i x) =
      X.diagProj h (X.map k rfl x) := by
  rw [resPt_eq_map]
  have hw : j.comp η = k.comp (i.comp η) := h.symm
  have hp := (BC.push L _).desc_right (w := hw)
  refine (X.map_diagProj (h := incl_w i) (h' := h) _ (congrArg (·.comp i) hp)
    (BC.push L _).desc_left _).trans ?_
  congr 1
  exact X.map_map_eq hp _

lemma resIncl_resEval :
    X.resIncl K ≫ X.resEval K = 𝟙 X := by
  rw [← X.resCoord_id]
  ext S _ i x
  exact (X.resPt_resIncl (K := K) (.id S) rfl x).trans
    ((X.diagProj_self (K := K) _).trans (X.map_id x))

section Coordinate

variable {f : K →+* S}

/-- Inclusion of the `i`-coordinate. -/
@[expose, instance_reducible]
def resIns (f : K →+* S) (i : L →+* S) (h : i.comp η = f) :
    X.bc i ⟶ (X.res K).bc f :=
  (X.resIncl K).bc i ≫ ((X.res K).bcEq h).hom

lemma resIns_resCoord (h : i.comp η = f) :
    X.resIns f i h ≫ X.resCoord f i h = 𝟙 _ := by
  subst f
  rw [resCoord_eq]
  change (X.resIncl K ≫ X.resEval K).bc i = _
  rw [resIncl_resEval]
  rfl

lemma resIns_resCoord_zero (hi : i.comp η = f) (hj : j.comp η = f)
    (h : offDiag (hi.trans hj.symm) = 1) :
    X.resIns f i hi ≫ X.resCoord f j hj = 0 := by
  subst f
  ext T _ k x
  have h' : (k.comp i).comp η = (k.comp j).comp η := congrArg k.comp hj.symm
  have he : offDiag h' = 1 := by
    rw [← map_offDiag (h := hj.symm) k rfl rfl, h, map_one]
  rw [comp_app, zero_app]
  have hx : (X.resIns _ i (K := K) rfl).app k x = (X.resIncl K).app (k.comp i) x := rfl
  rw [hx]
  exact (X.resPt_resIncl (i := k.comp i) (.id T) h' x).trans (X.diagProj_zero he _)

lemma resIns_resCoord_of_ne [IsDomain S] (hi : i.comp η = f) (hj : j.comp η = f)
    (h : i ≠ j) : X.resIns f i hi ≫ X.resCoord f j hj = 0 := by
  apply X.resIns_resCoord_zero
  apply mul_left_cancel₀ (mt (offDiag_eq_zero_iff (hi.trans hj.symm)).mp h)
  rw [mul_one]
  exact isIdempotentElem_offDiag _

lemma resIns_bc (hi : i.comp η = f) (k : S →+* T) :
    (X.resIns f i hi).bc k =
      X.resIns (k.comp f) (k.comp i) (by rw [RingHom.comp_assoc, hi]) := by
  subst f; rfl

lemma resIns_resMap {X Y : GS L} [HasRes K X] [HasRes K Y] (u : X ⟶ Y) (hi : i.comp η = f) :
    X.resIns f i hi ≫ (resMap K u).bc f = u.bc i ≫ Y.resIns f i hi := by
  subst f
  exact congrArg (NatHom.bc · i) (resIncl_resMap u)

end Coordinate

variable {ι : Type} {f : K →+* S} {a : ι → L →+* S}

lemma offDiag_eq_one_of_split (h : RingPushout η f (.pi a) (.pi fun _ => .id S))
    {m n : ι} (hne : m ≠ n) :
    offDiag ((h.pi_comm m).trans (h.pi_comm n).symm) = 1 := by
  classical
  let e := offDiag ((h.pi_comm m).trans (h.pi_comm n).symm)
  have h₁ := (map_offDiag_eq_zero_iff _ _).mp (q_self e)
  let p (n : ι) := (q e).comp (Pi.evalRingHom (fun _ => S) n)
  have hp : p m = p n := h.ext h₁ rfl
  have h₂ : q e 0 = q e 1 := by
    have := DFunLike.congr_fun hp (Pi.single n 1)
    change q e ((Pi.single n 1 : ι → S) m) = q e ((Pi.single n 1 : ι → S) n) at this
    simpa [hne] using this
  have : 1 ∈ (Ideal.span {e} : Ideal S) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (h₂.symm.trans (map_zero _))
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp this
  calc e = e * 1 := (mul_one _).symm
       _ = e * (e * x) := congrArg (e * ·) hx
       _ = e * x := by rw [← mul_assoc, (isIdempotentElem_offDiag _).eq]
       _ = 1 := hx.symm

lemma resIns_resSplit [Finite ι] (h : RingPushout η f (.pi a) (.pi fun _ => .id S)) (m : ι) :
    X.resIns f _ (h.pi_comm m) ≫ (X.resSplit h).hom = piι (fun k => X.bc (a k)) m := by
  apply pi_ext
  intro n
  rw [Category.assoc, resSplit_π]
  by_cases hm : m = n
  · subst hm; rw [resIns_resCoord, piι_π_same]
  · rw [piι_π_ne _ hm, resIns_resCoord_zero _ _ _ (offDiag_eq_one_of_split h hm)]

lemma sum_resCoord_resIns [Fintype ι] (h : RingPushout η f (.pi a) (.pi fun _ => .id S)) :
    ∑ m, X.resCoord f _ (h.pi_comm m) ≫ X.resIns f _ (h.pi_comm m) =
      𝟙 ((X.res K).bc f) := by
  apply X.resCoord_ext h
  intro n
  rw [Preadditive.sum_comp, Finset.sum_eq_single n, Category.assoc, resIns_resCoord,
    Category.comp_id, Category.id_comp]
  · intro m _ hm
    rw [Category.assoc, resIns_resCoord_zero _ _ _ (offDiag_eq_one_of_split h hm)]
    simp
  · simp

lemma resIns_ext [Finite ι] (h : RingPushout η f (.pi a) (.pi fun _ => .id S))
    {Y : GS S} {u v : (X.res K).bc f ⟶ Y}
    (huv : ∀ m, X.resIns f _ (h.pi_comm m) ≫ u = X.resIns f _ (h.pi_comm m) ≫ v) : u = v := by
  let := Fintype.ofFinite ι
  rw [← Category.id_comp u, ← Category.id_comp v, ← X.sum_resCoord_resIns h]
  simp only [Preadditive.sum_comp, Category.assoc, huv]

lemma res_decomp_app_map (hi : i.comp η = f) (x : (X.res K).pts K) :
    (X.resCoord f i hi ≫ X.resIns f i hi).app (.id S)
        ((X.res K).map (g := f) f rfl x) =
      (X.res K).map i hi ((X.resIncl K).onPts L (X.resPts K x)) := by
  subst f
  rw [comp_app]
  have hv := (X.resCoord_app_map (g := .id K) i rfl (.id S) _ rfl x).trans
    (X.map_resPt (i := .id L) i rfl η rfl x).symm
  exact (congrArg ((X.resIns (i.comp η) i rfl).app (.id S)) hv).trans
    ((X.resIncl K).naturality (f := .id L) (g := i) i rfl (X.resPts K x))

lemma sum_map_resIncl [Fintype ι] (h : RingPushout η f (.pi a) (.pi fun _ => .id S))
    (x : (X.res K).pts K) :
    ∑ m, (X.res K).map (a m) (h.pi_comm m) ((X.resIncl K).onPts L (X.resPts K x)) =
      (X.res K).map f rfl x := by
  have e := congrArg (fun u => NatHom.app u (.id S) ((X.res K).map (g := f) f rfl x))
    (X.sum_resCoord_resIns h)
  rw [sum_app] at e
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) e
  exact (X.res_decomp_app_map (h.pi_comm m) x).symm

end GS

-- Convenient for separable field extensions. Activate via
-- `open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilSep`.
namespace WeilSep

attribute [scoped instance] Algebra.FormallyUnramified.of_isSeparable

end WeilSep

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
