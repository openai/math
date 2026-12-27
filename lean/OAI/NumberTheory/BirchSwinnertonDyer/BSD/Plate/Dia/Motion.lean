module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.TotalDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.MotionT

/-!
# Betti cohomology motion (algebraic families)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

open TopologicalSpace

namespace Dia

variable {k l : Type} [CommRing k] [CommRing l]
  {D E : Dia (QP k)} {n : ℤ}
  {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
  {σ : Param k A} {τ : Param k C}
  (h : D.Threaded σ) (h' : E.Threaded σ)
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {R R' : Type} [CommRing R] [CommRing R']
  {a b c : A} {r s : k →+* ℂ}

variable (D σ M)

/-- Restriction of Betti cohomology to a fiber. -/
abbrev toFiber (a : A) : ((D.total σ).B M).Hom ((D.pt (σ a)).B M) :=
  (D.ptIncl σ a).B M

/-- Restriction, with explicit endpoint. -/
abbrev toFiber' (a : A) (e : r = σ a) : ((D.total σ).B M).Hom ((D.pt r).B M) :=
  (D.ptIncl' σ a e).B M

/-! For performance of strict base change, define motion on algebraic families
via a single universal path. The ring is simply the ring of continuous functions
on the interval, storing endpoint values separately. This gives definitionally
the same motion as the topological construction. -/

namespace PathModel

def ring : Subring (C(unitInterval, ℂ) × ℂ × ℂ) where
  carrier := {x | x.1 0 = x.2.1 ∧ x.1 1 = x.2.2}
  zero_mem' := ⟨rfl, rfl⟩
  one_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨congrArg₂ (·+·) hx.1 hy.1, congrArg₂ (·+·) hx.2 hy.2⟩
  neg_mem' hx := ⟨congrArg (-·) hx.1, congrArg (-·) hx.2⟩
  mul_mem' hx hy := ⟨congrArg₂ (·*·) hx.1 hy.1, congrArg₂ (·*·) hx.2 hy.2⟩

def src : ring →+* ℂ :=
  (RingHom.fst _ _).comp ((RingHom.snd _ _).comp ring.subtype)

def dst : ring →+* ℂ :=
  (RingHom.snd _ _).comp ((RingHom.snd _ _).comp ring.subtype)

def param : Param ring unitInterval :=
  Param.of (fun t => (Common.Sch.plotEv ℂ t).comp
    ((RingHom.fst _ _).comp ring.subtype)) (fun x => x.val.1.continuous)

def toPath (p : Path a b) : k →+* ring :=
  RingHom.codRestrict ((Common.Sch.curveHom (fun t => σ (p t))
    (fun x => (σ.continuous x).comp p.continuous)).prod ((σ a).prod (σ b))) ring (fun x =>
      ⟨congrArg (fun c => σ c x) p.source, congrArg (fun c => σ c x) p.target⟩)

def universal (D : Dia (QP ring)) (M : Type) [AddCommGroup M] :
    ((D.pt src).B M).Hom ((D.pt dst).B M) :=
  motionBridge M
    (D.ptIncl' param 0 (RingHom.ext fun x => x.property.1.symm))
    (D.ptIncl' param 1 (RingHom.ext fun x => x.property.2.symm))

end PathModel

/-- Motion of Betti cohomology along a path. -/
def motion (p : Path a b) :
    ((D.pt (σ a)).B M).Hom ((D.pt (σ b)).B M) :=
  PathModel.universal (D.bc (PathModel.toPath σ p)) M

lemma motion_family (p : Path a b) :
    D.motion σ M p = (D.family σ).motionT M p :=
  rfl

namespace Threaded

variable {D σ}
include h

lemma motion_homotopic (p q : Path a b) (e : p.Homotopic q) :
    D.motion σ M p = D.motion σ M q := by
  rw [motion_family, motion_family]
  exact h.family.motionT_homotopic M p q e

abbrev motionQ (p : PathQ a b) :
    ((D.pt (σ a)).B M).Hom ((D.pt (σ b)).B M) :=
  Quotient.lift (D.motion σ M) (@TopFam.memo _ (h.motion_homotopic M)) p

lemma motionQ_mk (p : Path a b) :
    h.motionQ M (.mk p) = D.motion σ M p :=
  rfl

lemma motionQ_family (p : PathQ a b) :
    h.motionQ M p = h.family.motionQ M p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [motionQ_mk, ThreadedT.motionQ_mk, motion_family]

lemma motionQ_refl (a : A) :
    h.motionQ M (.refl a) = ((D.pt (σ a)).B M).id := by
  rw [motionQ_family]
  exact h.family.motionQ_refl M a

lemma motionQ_trans (p : PathQ a b) (q : PathQ b c) :
    h.motionQ M (p.trans q) = (h.motionQ M q).comp (h.motionQ M p) := by
  rw [motionQ_family, motionQ_family, motionQ_family]
  exact h.family.motionQ_trans M p q

abbrev transport : PathSys (fun a => (D.pt (σ a)).B M) where
  along p := h.motionQ M p
  along_refl := @TopFam.memo _ (by intro _ _; rw [motionQ_refl]; rfl)
  along_trans := @TopFam.memo _ (by intros; rw [motionQ_trans]; rfl)

end Threaded

lemma toFiber'_rfl (a : A) : D.toFiber' σ M a rfl = D.toFiber σ M a := by
  rw [toFiber', ptIncl'_rfl]

lemma toFiber'_apply (a : A) (e : r = σ a) (x) :
    D.toFiber' σ M a e x = (D.ptTransport e).hom.B M (D.toFiber σ M a x) := by
  unfold toFiber' toFiber Hom.B
  rw [ptIncl'_eq, Hom.ev_post]
  rfl

lemma toFiber_linear (R : Type) [CommRing R] [Module R M] (a : A) :
    (D.toFiber σ M a).Linear R :=
  (D.ptIncl σ a).B_linear M R

lemma toFiber_pull (g : C → A) (hg : Continuous g) (c : C) (x) :
    D.toFiber (σ.pull g hg) M c ((D.pullTotal σ g hg).B M x) = D.toFiber σ M (g c) x := by
  unfold toFiber Hom.B
  rw [← DG.Hom.composeRight_apply, ← Hom.ev_post]
  rfl

variable {M} in
lemma coeff_toFiber (u : M →+ N) (a : A) (x) :
    (D.pt (σ a)).coeff u (D.toFiber σ M a x) = D.toFiber σ N a ((D.total σ).coeff u x) :=
  coeff_B ..

variable {D} in
lemma toFiber_natural (f : D.Hom E n) (a : A) (x) :
    (f.pt (σ a)).B M (E.toFiber σ M a x) = D.toFiber σ M a ((f.total σ).B M x) :=
  B_square M _ _ _ _ (ptIncl_natural ..) _

variable {D} in
lemma toFiber'_natural (f : D.Hom E n) (a : A) (e : r = σ a) (x) :
    (f.pt r).B M (E.toFiber' σ M a e x) = D.toFiber' σ M a e ((f.total σ).B M x) :=
  B_square M _ _ _ _ (ptIncl'_natural ..) _

variable {σ} in
lemma toFiber_mapTotal (g : A → C) (i : ℂ →+* ℂ)
    (w : ∀ a, i.comp (σ a) = τ (g a)) (hg : Continuous g) (hi : Continuous i) (a : A) (x) :
    D.toFiber σ M a ((D.mapTotal g i w hg hi).B M x) =
      (D.ptMap i (w a) hi).B M (D.toFiber τ M (g a) x) := by
  unfold toFiber Hom.B
  rw [← DG.Hom.composeRight_apply, ← Hom.ev_post, ptIncl_mapTotal, Hom.ev_post]
  rfl

lemma motion_linear (R : Type) [CommRing R] [Module R M] (p : Path a b) :
    (D.motion σ M p).Linear R := by
  rw [motion_family]
  exact (D.family σ).motionT_linear M R p

lemma motion_pull (g : C → A) (hg : Continuous g) {x y : C} (p : Path x y) :
    D.motion (σ.pull g hg) M p = D.motion σ M (p.map hg) :=
  rfl

namespace Threaded
variable {D σ}
include h

lemma toFiber_bijective [MetrizableSpace A] [ContractibleSpace A] (a : A) :
    Function.Bijective (D.toFiber σ M a) :=
  h.family.toFiberT_bijective M a

lemma toFiber'_bijective [MetrizableSpace A] [ContractibleSpace A] (a : A) (e : r = σ a) :
    Function.Bijective (D.toFiber' σ M a e) := by
  subst r
  rw [toFiber'_rfl]
  exact h.toFiber_bijective M a

lemma transport_along (p : PathQ a b) : (h.transport M).along p = h.motionQ M p := rfl

lemma transport_family : h.transport M = h.family.transport M := by
  refine PathSys.ext fun p x => ?_
  rw [transport_along, motionQ_family]
  rfl

lemma motionQ_bijective (p : PathQ a b) : Function.Bijective (h.motionQ M p) :=
  (h.transport M).along_bijective p

lemma motionQ_symm_motionQ (p : PathQ a b) (x) :
    h.motionQ M p.symm (h.motionQ M p x) = x :=
  (h.transport M).along_symm_along ..

lemma motionQ_motionQ_symm (p : PathQ a b) (x) :
    h.motionQ M p (h.motionQ M p.symm x) = x :=
  (h.transport M).along_along_symm ..

lemma motionQ_linear (R : Type) [CommRing R] [Module R M] (p : PathQ a b) :
    (h.motionQ M p).Linear R := by
  rw [motionQ_family]
  exact h.family.motionQ_linear M R p

lemma transport_linear (R : Type) [CommRing R] [Module R M] :
    (h.transport M).IsLinear R := by
  rw [transport_family]
  exact h.family.transport_linear M R

lemma motionQ_push {g : C → A} (hg : Continuous g) {x y : C} (p : PathQ x y) :
    h.motionQ M (p.push hg) = (h.pull g hg).motionQ M p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

lemma transport_comap {g : C → A} (hg : Continuous g) :
    (h.transport M).comap hg = (h.pull g hg).transport M := by
  refine PathSys.ext fun p x => ?_
  rw [PathSys.comap_along, transport_along, motionQ_push]

lemma flat_toFiber (x) : (h.transport M).Flat (fun a => D.toFiber σ M a x) := by
  rw [transport_family]
  exact h.family.flat_toFiberT M x

lemma motionQ_toFiber (p : PathQ a b) (x) :
    h.motionQ M p (D.toFiber σ M a x) = D.toFiber σ M b x :=
  h.flat_toFiber M x p

lemma motionQ_restrict {g : C → A} (hg : Continuous g) {x y : C} (p : PathQ x y) (z) :
    h.motionQ M (p.push hg) (D.toFiber (σ.pull g hg) M x z) =
      D.toFiber (σ.pull g hg) M y z := by
  rw [motionQ_push, motionQ_toFiber]

@[elab_as_elim] lemma motionQ_induction
    {motive : ∀ {a b : A}, PathQ a b → (D.pt (σ a)).B M → Prop}
    (step : ∀ (p : unitInterval → A) (hp : Continuous p) (x),
      motive (PathSys.unitPath.push hp) (D.toFiber (σ.pull p hp) M 0 x))
    {a b : A} (q : PathQ a b) (y) : motive q y :=
  h.family.motionQ_induction M step q y

lemma motion_left (p : Path a b) (x) :
    D.motion σ M p
      (D.toFiber' (σ.pull p p.continuous) M 0 (congrArg σ p.source.symm) x) =
      D.toFiber' (σ.pull p p.continuous) M 1 (congrArg σ p.target.symm) x := by
  rw [motion_family]
  exact h.family.motionT_left M p x

include h' in
lemma motionQ_natural (f : D.Hom E n) (p : PathQ a b) (x) :
    h.motionQ M p ((f.pt (σ a)).B M x) = (f.pt (σ b)).B M (h'.motionQ M p x) := by
  rw [motionQ_family, motionQ_family]
  exact h.family.motionQ_natural h'.family M (f.family σ) p x

include h' in
lemma maps_natural (f : D.Hom E n) :
    (h'.transport M).Maps (h.transport M) (fun a => (f.pt (σ a)).B M) :=
  fun _ _ p x => (h.motionQ_natural h' M f p x).symm

lemma motionQ_ptMap (hτ : D.Threaded τ)
    (g : A → C) (i : ℂ →+* ℂ) (w : ∀ a, i.comp (σ a) = τ (g a))
    (hg : Continuous g) (hi : Continuous i)
    (p : PathQ a b) (x) :
    h.motionQ M p ((D.ptMap i (w a) hi).B M x) =
      (D.ptMap i (w b) hi).B M (hτ.motionQ M (p.push hg) x) := by
  rw [motionQ_push, motionQ_family, motionQ_family]
  exact h.family.motionQ_natural (hτ.pull g hg).family M
    (D.familyMap (τ := τ.pull g hg) i w hi) p x

lemma motionQ_ptTransport (hτ : D.Threaded τ)
    (g : A → C) (w : ∀ a, σ a = τ (g a)) (hg : Continuous g)
    (p : PathQ a b) (x) :
    h.motionQ M p ((D.ptTransport (w a)).hom.B M x) =
      (D.ptTransport (w b)).hom.B M (hτ.motionQ M (p.push hg) x) :=
  h.motionQ_ptMap M hτ g (.id _) w hg continuous_id p x

lemma motionQ_ptConj (hτ : D.Threaded τ)
    (g : A → C) (w : ∀ a, (starRingEnd ℂ).comp (σ a) = τ (g a)) (hg : Continuous g)
    (p : PathQ a b) (x) :
    h.motionQ M p ((D.ptConj (w a)).hom.B M x) =
      (D.ptConj (w b)).hom.B M (hτ.motionQ M (p.push hg) x) :=
  h.motionQ_ptMap M hτ g _ w hg Complex.continuous_conj p x

lemma motionQ_cast {a' b' : A} (ha : a' = a) (hb : b' = b) (p : PathQ a b) (x) :
    h.motionQ M (p.cast ha hb) ((D.ptTransport (congrArg σ ha)).hom.B M x) =
      (D.ptTransport (congrArg σ hb)).hom.B M (h.motionQ M p x) := by
  subst a' b'
  simp [Hom.B]

variable {M}

lemma motionQ_coeff (u : M →+ N) (p : PathQ a b) (x) :
    h.motionQ N p ((D.pt (σ a)).coeff u x) = (D.pt (σ b)).coeff u (h.motionQ M p x) := by
  rw [motionQ_family, motionQ_family]
  exact h.family.motionQ_coeff u p x

lemma motionQ_extB (j : R →+* R') (p : PathQ a b) (x) :
    h.motionQ R' p ((D.pt (σ a)).extB j x) = (D.pt (σ b)).extB j (h.motionQ R p x) :=
  h.motionQ_coeff ..

lemma maps_coeff (u : M →+ N) :
    (h.transport M).Maps (h.transport N) (fun a => (D.pt (σ a)).coeff u) :=
  fun _ _ p x => (h.motionQ_coeff u p x).symm

end Threaded

lemma fibered_const (r : k →+* ℂ) : D.Fibered (.const A r) :=
  fun i => (D.X i).fibered_const r

lemma toFiber_totalSnd (r : k →+* ℂ) (a : A) (x) :
    D.toFiber (.const A r) M a ((D.totalSnd A r).B M x) = x := by
  unfold toFiber Hom.B
  rw [← DG.Hom.composeRight_apply, ← Hom.ev_post, ptIncl_totalSnd, Hom.ev_id]
  rfl

section Const
variable {D}

lemma Threaded.motionQ_const (h : D.Threaded (.const A r))
    (M : Type) [AddCommGroup M] (p : PathQ a b) :
    h.motionQ M p = ((D.pt r).B M).id := by
  refine DG.Hom.ext fun x => ?_
  have e := h.motionQ_toFiber M p ((D.totalSnd A r).B M x)
  rw [toFiber_totalSnd, toFiber_totalSnd] at e
  exact e

lemma Threaded.transport_const (h : D.Threaded (.const A r))
    (M : Type) [AddCommGroup M] :
    h.transport M = PathSys.const ((D.pt r).B M) := by
  refine PathSys.ext fun p x => ?_
  rw [transport_along, motionQ_const]
  rfl

end Const

lemma motion_const (r : k →+* ℂ) (p : Path a b) :
    D.motion (.const A r) M p = ((D.pt r).B M).id :=
  (D.fibered_const r).threaded.motionQ_const M (.mk p)

lemma motion_universal (p : Path a b) :
    D.motion (.universal k) M (p.map σ.continuous_val) = D.motion σ M p :=
  rfl

namespace Woven

variable {D M}

lemma universal (w : D.Woven) : D.Threaded (.universal k) :=
  w.threaded _

abbrev motionQ (w : D.Woven) (M : Type) [AddCommGroup M] (p : PathQ r s) :
    ((D.pt r).B M).Hom ((D.pt s).B M) :=
  w.universal.motionQ M p

abbrev transport (w : D.Woven) (M : Type) [AddCommGroup M] :
    PathSys (fun r => (D.pt r).B M) :=
  w.universal.transport M

lemma motionQ_push (w : D.Woven) (σ : Param k A)
    (M : Type) [AddCommGroup M] (p : PathQ a b) :
    w.motionQ M (p.push σ.continuous_val) = (w.threaded σ).motionQ M p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

lemma transport_comap (w : D.Woven) (σ : Param k A)
    (M : Type) [AddCommGroup M] :
    (w.transport M).comap σ.continuous_val = (w.threaded σ).transport M := by
  refine PathSys.ext fun p x => ?_
  change w.motionQ M (p.push σ.continuous_val) x = _
  rw [motionQ_push]

end Woven
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
