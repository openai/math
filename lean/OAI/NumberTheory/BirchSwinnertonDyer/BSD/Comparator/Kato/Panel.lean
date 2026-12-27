module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Coil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1

/-!
# Presentation by absolute unramified cocycles

Used twice for H¹: with compact étale cohomology and with Galois cohomology
under full unramifiedness. Functoriality in coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common Cabinet _root_.CategoryTheory CategoryTheory Function CRep
open BSDSpec.Kato (Γ Shelf)
open Nat (Primes)

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Absolute cocycles unramified as classes away from p. -/
def calls (p : Primes) (M : CRep R Γ) : Submodule R (Γ → M) where
  carrier := {z | z ∈ M.cocycles ∧
    ∀ q, q ≠ p → ∃ x, ∀ g ∈ inertia q, z (loc q g) = M.ρ (loc q g) x - x}
  zero_mem' := ⟨M.cocycles.zero_mem, fun _ _ => ⟨0, by simp⟩⟩
  add_mem' ha hb := ⟨M.cocycles.add_mem ha.1 hb.1, fun q h => by
    obtain ⟨x,hx⟩ := ha.2 q h
    obtain ⟨y,hy⟩ := hb.2 q h
    exact ⟨x+y, fun g hg => by rw [Pi.add_apply, hx g hg, hy g hg, map_add]; abel⟩⟩
  smul_mem' r _ ha := ⟨M.cocycles.smul_mem r ha.1, fun q h => by
    obtain ⟨x,hx⟩ := ha.2 q h
    exact ⟨r • x, fun g hg => by rw [Pi.smul_apply, hx g hg, smul_sub, map_smul]⟩⟩

/-- A module presented as H¹. -/
structure Panel (p : Primes) (M : CRep R Γ) (X : Type)
    [AddCommGroup X] [Module R X] where
  cls : calls p M →ₗ[R] X
  onto : Surjective cls
  zero (z) : cls z = 0 ↔ ∃ x, ∀ g, z.val g = M.ρ g x - x

variable {p : Primes} {M : CRep R Γ} {N : CRep S Γ} {O : CRep T Γ}

def cob (p : Primes) (M : CRep R Γ) (x : M) : calls p M :=
  ⟨M.coboundary x, (M.coboundary x).property, fun _ _ => ⟨x, fun _ _ => rfl⟩⟩

def Wire.call (f : Wire M N) : calls p M →+ calls p N where
  toFun z := ⟨fun g => f.add (z.val g), by
    refine ⟨⟨f.cont.comp z.property.1.1, fun g h => ?_⟩, fun q h => ?_⟩
    · beta_reduce; rw [z.property.1.2 g h, map_add, f.comm]
    · obtain ⟨x,hx⟩ := z.property.2 q h
      exact ⟨f.add x, fun g hg => by beta_reduce; rw [hx g hg, map_sub, f.comm]⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f.add _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero f.add)

def callL {M' : CRep R Γ} (f : M ⟶ M') :
    calls p M →ₗ[R] calls p M' where
  __ := (Wire.of f).call
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul f.hom _ _)

namespace Panel

variable {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module T Z]
    (C : Panel p M X) (D : Panel p N Y) (E : Panel p O Z)

def map (f : Wire M N) : X →+ Y :=
  C.cls.toAddMonoidHom.liftOfSurjective C.onto
    ⟨D.cls.toAddMonoidHom.comp f.call, fun z hz => by
      obtain ⟨x,hx⟩ := (C.zero z).mp hz
      apply (D.zero (f.call z)).mpr
      refine ⟨f.add x, fun g => ?_⟩
      change f.add (z.val g) = _
      rw [hx, map_sub, f.comm]⟩

lemma map_cls (f : Wire M N) (z) :
    C.map D f (C.cls z) = D.cls (f.call z) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

lemma map_comp (g : Wire N O) (f : Wire M N) (x) :
    D.map E g (C.map D f x) = C.map E (g.comp f) x := by
  obtain ⟨z,rfl⟩ := C.onto x
  rw [map_cls, map_cls, map_cls]
  rfl

lemma map_scale (r : R) (x) : C.map C (.scale r) x = r • x := by
  obtain ⟨z,rfl⟩ := C.onto x
  rw [map_cls, ← map_smul]
  rfl

lemma map_smul' (f : Wire M N) (r : R) (t : S)
    (h : ∀ x, f.add (r • x) = t • f.add x) (x) :
    C.map D f (r • x) = t • C.map D f x := by
  rw [← C.map_scale, ← D.map_scale, map_comp, map_comp]
  exact congrArg (fun z => C.map D z x) (Wire.ext h)

def linear {M' : CRep R Γ} {X' : Type} [AddCommGroup X'] [Module R X']
    (D : Panel p M' X') (f : M ⟶ M') : X →ₗ[R] X' where
  __ := C.map D (.of f)
  map_smul' r x := C.map_smul' D (.of f) r r (map_smul f.hom r) x

end Panel

namespace Cabinet.Reading

def asVisit : calls p M →ₗ[R] Visits p M where
  toFun z := ⟨⟨fun x => z.val (x 0), z.property.1.1.comp
    (continuous_apply (T := fun _ => inferInstance) 0)⟩,
    by
      refine ⟨ContinuousMap.ext fun x => ?_, z.property.2⟩
      rw [d_one]
      change M.ρ (x 0) (z.val (x 1)) - z.val (x 0 * x 1) + z.val (x 0) = 0
      rw [z.property.1.2]
      abel⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma asVisit_onto : Surjective (asVisit (p := p) (M := M)) := by
  rintro ⟨z,hz,h⟩
  refine ⟨⟨fun g => z (fun _ => g), ⟨z.continuous.comp
    (continuous_pi (T := fun _ => inferInstance) fun _ => continuous_id), fun g h => ?_⟩, h⟩, ?_⟩
  · have e := d_one z ![g,h]
    rw [hz] at e
    change 0 = M.ρ g (z fun _ => h) - z (fun _ => g*h) + z (fun _ => g) at e
    beta_reduce
    rw [← add_zero (z fun _ => g*h), e]
    abel
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    exact congrArg z (funext fun i => congrArg x (Subsingleton.elim (0 : Fin 1) i))

variable {s : Shelf p} (r : Reading R s)

variable (M) in
def panel [Finite M] [DiscreteTopology M] : Panel p M (Et s M 1) where
  cls := (r.one M).comp asVisit
  onto := (r.one_onto M).comp asVisit_onto
  zero z := by
    rw [LinearMap.comp_apply, r.one_zero]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c Fin.elim0, fun g =>
        (DFunLike.congr_fun hc.symm (fun _ => g)).trans (d_zero _ _)⟩
    · rintro ⟨x,hx⟩
      exact ⟨.const _ x, ContinuousMap.ext fun g => (d_zero _ _).trans (hx (g 0)).symm⟩

theorem panel_transfer {M' : CRep R Γ}
    [Finite M] [DiscreteTopology M] [Finite M'] [DiscreteTopology M']
    (f : M ⟶ M') (z) :
    transfer s 1 f ((r.panel M).cls z) = (r.panel M').cls (callL f z) :=
  r.one_transfer f (asVisit z)

theorem panel_records [Finite M] [DiscreteTopology M] (z) :
    s.Records (act M) z.val ((r.panel M).cls z) :=
  r.records (asVisit z)

end Cabinet.Reading

theorem Panel.fiber_finite {X : Type} [AddCommGroup X] [Module R X]
    (C : Panel p M X) [Finite M] (x) : Finite {z // C.cls z = x} := by
  obtain ⟨z,rfl⟩ := C.onto x
  have : {w | C.cls w = C.cls z} ⊆ Set.range (fun v => cob p M v + z) := by
    intro w hw
    change C.cls w = C.cls z at hw
    obtain ⟨v,hv⟩ := (C.zero (w-z)).mp (by rw [map_sub, hw, sub_self])
    exact ⟨v, sub_eq_iff_eq_add.mp (show w - z = cob p M v from Subtype.ext (funext hv)) |>.symm⟩
  exact (Set.finite_range _).subset this

attribute [local instance] CRep.Spool.finite CRep.Spool.disc

variable [CompactSpace M] (sp : M.Spool)

private lemma lift_principal (z : Γ → M) (A : Set Γ)
    (h : ∀ n, ∃ x, ∀ g ∈ A, sp.f n (z g) = (sp.obj n).ρ g x - x) :
    ∃ x, ∀ g ∈ A, z g = M.ρ g x - x := by
  let X (n : ℕ) := {x // ∀ g ∈ A, sp.f n (z g) = (sp.obj n).ρ g x - x}
  let t (n) (x : X (n+1)) : X n :=
    ⟨sp.t n x.val, fun g hg => by
      rw [← sp.step, x.property g hg, map_sub, (sp.t n).comm]⟩
  have : ∀ n, Nonempty (X n) := fun n => ⟨(h n).choose, (h n).choose_spec⟩
  obtain ⟨x,hx⟩ := exists_thread_finite t
  obtain ⟨v,hv⟩ := sp.limit.exists_lift (fun n => (x n).val)
    (fun n => congrArg Subtype.val (hx n))
  exact ⟨v, fun g hg => sp.sep fun n => by rw [map_sub, (sp.f n).comm, hv, (x n).property g hg]⟩

private lemma lift_calls (z : ∀ n, calls p (sp.obj n))
    (h : ∀ n, callL (sp.t n) (z (n+1)) = z n) :
    ∃ w : calls p M, ∀ n, callL (sp.f n) w = z n := by
  choose w hw using fun g =>
    sp.limit.exists_lift (fun n => (z n).val g) (fun n =>
      congrFun (congrArg Subtype.val (h n)) g)
  refine ⟨⟨w, ⟨?_, fun g g' => ?_⟩, fun q hq => ?_⟩,
    fun n => Subtype.ext (funext fun g => hw g n)⟩
  · apply (sp.limit.continuous_iff (fun n => (sp.f n).cont) w).mpr
    intro n
    exact (z n).property.1.1.congr (fun g => (hw g n).symm)
  · exact sp.sep fun n => by rw [map_add, (sp.f n).comm, hw, hw, hw, (z n).property.1.2]
  · obtain ⟨x,hx⟩ := lift_principal sp w (Cabinet.loc q '' (inertia q)) (fun n => by
      obtain ⟨x,hx⟩ := (z n).property.2 q hq
      exact ⟨x, by rintro _ ⟨g,hg,rfl⟩; rw [hw, hx g hg]⟩)
    exact ⟨x, fun g hg => hx _ ⟨g,hg,rfl⟩⟩

variable {sp} {s : Shelf p} {X : Type} [AddCommGroup X] [Module R X]

namespace Coil

theorem exists_panel (C : Coil s sp 1 X) (r : Reading R s) :
    ∃ P : Panel p M X, ∀ n z,
      C.proj n (P.cls z) = (r.panel _).cls (callL (sp.f n) z) := by
  let f (n) := (r.panel _).cls.comp (callL (sp.f n))
  choose c hc using fun z =>
    C.limit.exists_lift (fun n => f n z) (fun n => by
      simpa only [f, LinearMap.comp_apply, r.panel_transfer] using
        congrArg (r.panel (sp.obj n)).cls
          (show callL (sp.t n) (callL (sp.f (n+1)) z) = callL (sp.f n) z
            from Subtype.ext (funext fun _ => sp.step _ _)))
  let cls : calls p M →ₗ[R] X := {
    toFun := c
    map_add' := fun _ _ => C.limit.ext fun _ => by rw [map_add, hc, hc, hc, map_add]
    map_smul' := fun _ _ => C.limit.ext fun _ => by
      rw [RingHom.id_apply, _root_.map_smul, hc, hc, _root_.map_smul]
  }
  refine ⟨⟨cls, ?_, ?_⟩, fun n z => hc z n⟩
  · intro x
    let Y (n) := {z // (r.panel _).cls z = C.proj n x}
    let t (n) (z : Y (n+1)) : Y n :=
      ⟨callL (sp.t n) z.val, by rw [← r.panel_transfer, z.property, C.limit.comm]⟩
    have : ∀ n, Finite (Y n) := fun _ => Panel.fiber_finite ..
    have : ∀ n, Nonempty (Y n) := fun n => by
      obtain ⟨z,hz⟩ := (r.panel _).onto (C.proj n x)
      exact ⟨z,hz⟩
    obtain ⟨z,hz⟩ := exists_thread_finite t
    obtain ⟨w,hw⟩ := lift_calls sp (fun n => (z n).val) (fun n => congrArg Subtype.val (hz n))
    refine ⟨w, C.limit.ext fun n => (hc w n).trans ?_⟩
    simp only [f, LinearMap.comp_apply, hw, (z n).property]
  · intro z
    constructor
    · intro hz
      obtain ⟨x,hx⟩ := lift_principal sp z.val Set.univ (fun n => by
        obtain ⟨x,hx⟩ := ((r.panel _).zero (callL (sp.f n) z)).mp
          ((hc z n).symm.trans ((congrArg (C.proj n) hz).trans (map_zero _)))
        exact ⟨x, fun g _ => hx g⟩)
      exact ⟨x, fun g => hx g trivial⟩
    · rintro ⟨x,hx⟩
      refine C.limit.ext fun n => (hc z n).trans (Eq.trans ?_ (map_zero _).symm)
      apply ((r.panel _).zero (callL (sp.f n) z)).mpr
      refine ⟨sp.f n x, fun g => ?_⟩
      change sp.f n (z.val g) = _
      rw [hx, map_sub, (sp.f n).comm]

variable (C : Coil s sp 1 X) (r : Reading R s)

/-- H¹ has the asserted cocycle presentation. -/
def panel : Panel p M X := (C.exists_panel r).choose

lemma panel_cls (n) (z) :
    C.proj n ((C.panel r).cls z) = (r.panel _).cls (callL (sp.f n) z) :=
  (C.exists_panel r).choose_spec n z

lemma panel_linear {M' : CRep R Γ} [CompactSpace M'] {sq : M'.Spool}
    {Y : Type} [AddCommGroup Y] [Module R Y] (D : Coil s sq 1 Y)
    (f : M ⟶ M') {n} (g : sp.obj n ⟶ sq.obj n)
    (h : ∀ v, g (sp.f n v) = sq.f n (f v)) (x) :
    transfer s 1 g (C.proj n x) =
      D.proj n ((C.panel r).linear (D.panel r) f x) := by
  obtain ⟨z,rfl⟩ := (C.panel r).onto x
  change _ = D.proj n ((C.panel r).map (D.panel r) (.of f) _)
  rw [Panel.map_cls, panel_cls, panel_cls, r.panel_transfer]
  exact congrArg (r.panel _).cls (Subtype.ext (funext fun _ => h _))

end Coil
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
