module

public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.Cat.Mat.KLin

/-!
# Linearity of family transports

Compatibility of a transport with given scalar actions (cf. `AddFun.Linear`).
In the tensor-compatible case (`KLin`), this is detected on the unit;
in particular the target actions always exist and are unique.

Also: ring hom on endomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj}

variable {K : Type*} [Semiring K]

def Link.mapEnd (l : P.Link X x) : (∀ i, (X i).End) →+* x.End where
  toFun := l.map l
  map_zero' := l.map_zero l
  map_one' := l.map_id
  map_add' f g := l.map_add l f g
  map_mul' f g := l.map_comp l l f g

@[simp] theorem Link.mapEnd_apply (l : P.Link X x) (f : ∀ i, (X i).End) :
    l.mapEnd f = l.map l f := rfl

def Link.pushEnd (l : P.Link X x) (ρ : ∀ i, K →+* (X i).End) :
    K →+* x.End :=
  l.mapEnd.comp (RingHom.pi ρ)

@[simp] theorem Link.pushEnd_apply (l : P.Link X x) (ρ : ∀ i, K →+* (X i).End) (r) :
    l.pushEnd ρ r = l.map l (fun i => ρ i r) := rfl

variable (P) in
/-- Compatibility of a transport with scalars. -/
structure Linear (S : ∀ i, (C i).Scalars K) (T : D.Scalars K) : Prop where
  rel_scalar {X : ∀ i, (C i).Obj} {x : D.Obj} (l : P.Link X x) (r) :
    l.relHom l (fun i => (S i).map (X i) r) (T.map x r)

section

variable {S : ∀ i, (C i).Scalars K} {T : D.Scalars K}

namespace Linear

theorem restrict {R : Type*} [Semiring R] (h : P.Linear S T) (φ : R →+* K) :
    P.Linear (fun i => (S i).restrict φ) (T.restrict φ) :=
  ⟨fun l r => h.rel_scalar l (φ r)⟩

theorem map_scalar (h : P.Linear S T) (hX : P.adm X) (r) :
    P.map hX hX (fun i => (S i).map (X i) r) = T.map (P.obj hX) r :=
  (P.root_rel_map hX hX _).unique (h.rel_scalar _ _)

theorem rel_act (h : P.Linear S T) (r : K) {l : P.Link X x} {m : P.Link Y y}
    {f : ∀ i, X i ⟶ₒ Y i} {a} (hf : l.relHom m f a) :
    l.relHom m (fun i => (S i).act r (f i)) (T.act r a) :=
  (h.rel_scalar m r).comp hf

theorem map_act (h : P.Linear S T) (hX : P.adm X) (hY : P.adm Y) (r : K)
    (f : ∀ i, X i ⟶ₒ Y i) :
    P.map hX hY (fun i => (S i).act r (f i)) = T.act r (P.map hX hY f) :=
  (P.root_rel_map hX hY _).unique (h.rel_act r (P.root_rel_map hX hY f))

end Linear

theorem Link.rel_scalar_of_surjective (m : P.Link Y y) {l : P.Link X x} {r}
    (h : l.relHom l (fun i => (S i).map (X i) r) (T.map x r))
    {f : ∀ i, X i ⟶ₒ Y i} {a} (hf : l.relHom m f a) (ha : Function.Surjective a) :
    m.relHom m (fun i => (S i).map (Y i) r) (T.map y r) := by
  apply hf.of_comp_surjective ha
  rw [← T.comm a]
  exact (hf.comp h).congr fun i => (S i).comm _ _

theorem Link.rel_scalar_of_iso (m : P.Link Y y) {l : P.Link X x} {r}
    (h : l.relHom l (fun i => (S i).map (X i) r) (T.map x r))
    (e : ∀ i, X i ≅ₒ Y i) :
    m.relHom m (fun i => (S i).map (Y i) r) (T.map y r) :=
  m.rel_scalar_of_surjective h (l.rel_mapIso m e).hom (l.mapIso m e).surjective

theorem Linear.of_map (h : ∀ {X} (hX : P.adm X) r,
    P.map hX hX (fun i => (S i).map (X i) r) = T.map (P.obj hX) r) :
    P.Linear S T where
  rel_scalar l r := l.rel_scalar_of_iso (l := P.root l.adm)
    (by rw [← h]; exact P.root_rel_map _ _ _) (fun _ => .refl _)

theorem Accompanies.linear {E : Stage}
    {F : AddFun E D} {G : ∀ i, AddFun E (C i)}
    (A : P.Accompanies F G) (h : P.Linear S T) {U : E.Scalars K}
    (hg : ∀ i, (G i).Linear U (S i)) : F.Linear U T :=
  fun Z r => (A.rel_map (U.map Z r)).congr_eq (h.rel_scalar (A.app Z) r)
    (fun i => hg i Z r)

end

theorem linear_rat (P : Transport C D) [∀ i, (C i).Rational] [D.Rational] :
    P.Linear (fun i => (C i).rat) D.rat where
  rel_scalar {X x} l r :=
    DFunLike.congr_fun (Subsingleton.elim
      (l.pushEnd fun i => (C i).rat.map (X i)) (D.rat.map x)) r

theorem linear_int (P : Transport C D) :
    P.Linear (fun i => (C i).int) D.int where
  rel_scalar {X x} l r :=
    DFunLike.congr_fun (Subsingleton.elim
      (l.pushEnd fun i => (C i).int.map (X i)) (D.int.map x)) r

section

variable (P) [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]
variable (S : ∀ i, (C i).KLin K) (T : D.KLin K)

theorem linear_of_unit
    (h : ∀ r, P.unitLink.relHom P.unitLink
      (fun i => (S i).map (C i).unit r) (T.map D.unit r)) :
    P.Linear (fun i => (S i).toScalars) T.toScalars where
  rel_scalar {X x} l r := by
    apply l.rel_scalar_of_iso (l := P.unitLink.tens l) _ (fun i => (X i).unitLeft)
    rw [T.map_tens]
    exact ((h r).tens l.rel_id).congr fun i => ((S i).map_tens ..).symm

def pushKLin : D.KLin K :=
  KLin.ofUnit (P.unitLink.pushEnd fun i => (S i).map (C i).unit)

theorem unit_pushKLin (r : K) :
    (P.pushKLin S).map D.unit r =
      P.unitLink.map P.unitLink (fun i => (S i).map (C i).unit r) := by
  rw [pushKLin, KLin.ofUnit_map, Link.pushEnd_apply]

theorem linear_pushKLin :
    P.Linear (fun i => (S i).toScalars) (P.pushKLin S).toScalars :=
  P.linear_of_unit _ _ fun r => (P.unit_pushKLin S r).symm

theorem pushKLin_eq
    (h : P.Linear (fun i => (S i).toScalars) T.toScalars) :
    P.pushKLin S = T := by
  apply KLin.ext_unit
  apply RingHom.ext
  intro r
  rw [P.unit_pushKLin]
  exact h.rel_scalar P.unitLink r

theorem linear_iff :
    P.Linear (fun i => (S i).toScalars) T.toScalars ↔ P.pushKLin S = T :=
  ⟨P.pushKLin_eq S T, fun e => e ▸ P.linear_pushKLin S⟩

end

variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal] in
theorem Accompanies.transport_linear {E : Stage} [E.Tensor]
    {F : AddFun E D} {G : ∀ i, AddFun E (C i)} [∀ i, (G i).Monoidal]
    (A : P.Accompanies F G)
    {S : ∀ i, (C i).KLin K} {T : D.KLin K} {U : E.Scalars K}
    (hf : F.Linear U T.toScalars) (hg : ∀ i, (G i).Linear U (S i).toScalars) :
    P.Linear (fun i => (S i).toScalars) T.toScalars := by
  apply P.linear_of_unit S
  intro r
  apply P.unitLink.rel_scalar_of_iso (l := A.app E.unit) _ (fun i => (G i).unitIso)
  rw [← hf]
  exact (A.rel_map _).congr (fun i => hg i _ _)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
