module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket.Crowd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Channels.Bridge

/-! Two ways to match a channel. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Delta Log P4 P4.Invariant P3 P3.Vol

attribute [-simp] End.one_def End.mul_def

variable {B : Basin} {p : Nat.Primes}
variable {X Y : SWallet B}
variable {I J κ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open Channels
attribute [local instance] purse

variable {K : Type} [Field K] [NumberField K]

variable {A : Type} [Ring A] [Algebra ℚ A] [Algebra ℚ_[p] ℂ]

/-- Target multiplicity of each embedding in the indicated field. -/
def target (r : K × ℚ →ₐ[ℚ] Mat I ℚ_[p]) : ℝ :=
  (proofprint r (1,0)).rank / (Module.finrank ℚ K : ℝ)

lemma rank_target (r : A →ₐ[ℚ] Mat I ℚ_[p]) (h : MatrixData (proofprint r))
    (τ : K × ℚ →ₐ[ℚ] A) (i : E K) :
    ((ringlet (proofprint (r.comp τ)) i).rank : ℝ) = target (r.comp τ) := by
  exact matrix_weight _ (fun _ => h.trace_rat _) i

lemma uniform_target (r : A →ₐ[ℚ] Mat I ℚ_[p]) (h : MatrixData (proofprint r))
    (τ : K × ℚ →ₐ[ℚ] A) :
    Uniform (r.comp τ) (target (r.comp τ)) := by
  intro i
  rw [Mask.trace_proj ((ringlets _).idem i)]
  exact_mod_cast rank_target r h τ i

variable (d : Datum B)

/-- Correct rank on every field channel. -/
def Accurate (f : A →ₐ[ℚ] End X) (r : A →ₐ[ℚ] Mat I ℚ_[p]) :=
  ∀ {K : Type} [Field K] [NumberField K] (τ : K × ℚ →ₐ[ℚ] A) (i : E K),
    shade (ringlet (view d (f.comp τ)) i) = 2 * d.degree * target (r.comp τ)

lemma map_ringlet {C D : Type*} [Ring C] [Algebra ℚ C] [Algebra ℂ C]
    [Ring D] [Algebra ℚ D] [Algebra ℂ D]
    (f : K × ℚ →ₐ[ℚ] C) (g : K × ℚ →ₐ[ℚ] D) (φ : C →ₐ[ℂ] D)
    (h : ∀ x, φ (f x) = g x) (i : E K) :
    φ (ringlet f i) = ringlet g i := by
  exact Palette.map_split φ h _

variable {f : A →ₐ[ℚ] End X} {r : A →ₐ[ℚ] Mat I ℚ_[p]}

private abbrev watcher := ((watch B).mapEndRingHom X).toRatAlgHom

private abbrev see : Pane (Datum.trivial B) X →ₐ[ℂ] End ((watch B).obj X).arch.complex :=
  (FlagBan.U ..).mapEndAlgHom ℂ _

private lemma eye (x : Pane (Datum.trivial B) X) :
    shade x = (Ban.rk (see x).coeHom).toReal :=
  congrArg (fun z => (Ban.rk z).toReal)
    (FlagBan.minor_triv (S := ((watch B).obj X).arch.complex)
      (T := ((watch B).obj X).arch.complex) x.coeHom)

/-- Unit argument. Only a single pin, but using full archimedean ranks. -/
lemma via_units {n : Needle p (forget X) I} (h : Linked n f r) :
    Accurate (Datum.trivial B) f r := by
  intro K _ _ τ i
  let g := watcher.comp (f.comp τ)
  rw [Datum.trivial_degree, mul_one, mul_comm, ← div_eq_iff two_ne_zero]
  rw [eye, map_ringlet (view _ (f.comp τ)) ((cx _).comp g) see (fun _ => rfl), channel_rank, target]
  congr 1; exact watch_rank n _ _ (h (τ (1,0)))

section
variable {C : Type*} [Category* C] [Preadditive C] {x y : C}

/-- Transport along an iso. -/
def move (e : x ≅ y) : End x →+* End y where
  __ := e.conj.toMonoidHom
  map_zero' := show e.inv ≫ (0 : x ⟶ x) ≫ e.hom = 0 by simp
  map_add' a b := End.coeHom_injective (by
    change e.inv ≫ (a.coeHom + b.coeHom) ≫ e.hom = _
    rw [Preadditive.add_comp,Preadditive.comp_add]; rfl)

lemma move_apply (e : x ≅ y) (a : End x) :
    (move e a).coeHom = e.inv ≫ a.coeHom ≫ e.hom := rfl

def moveC [Linear ℂ C] (e : x ≅ y) : End x →ₐ[ℂ] End y where
  __ := move e
  commutes' _ := End.coeHom_injective <| by simp [move_apply]
end

section
variable {P : Probe} [P.Saturated] {Z W : FlagBan ℂ P}

lemma shade_move (e : Z ≅ W) (a : End Z) :
    shade (moveC e a) = shade a := by
  change (Ban.rk ((FlagBan.Q ..).map (e.inv ≫ a.coeHom ≫ e.hom))).toReal = _
  rw [Functor.map_comp,Functor.map_comp,Ban.rk_iso_comp,Ban.rk_comp_iso]
  rfl
end

abbrev moving (e : X ≅ Y) (f : A →ₐ[ℚ] End X) := (move e).toRatAlgHom.comp f

lemma move_view (e : X ≅ Y) (f : A →ₐ[ℚ] End X) (x) :
    moveC ((turns d).mapIso e) (view d f x) = view d (moving e f) x := by
  apply End.coeHom_injective
  change _ = (turns d).map (e.inv ≫ (f x).coeHom ≫ e.hom)
  rw [Functor.map_comp,Functor.map_comp]
  rfl

/-- Pair argument. Many disjoint occurrences related by moves. -/
lemma via_pairs (h : MatrixData (proofprint r)) {S : Type*} [Uncountable S]
    (U : S → Set ℝ) (apart : Pairwise (fun i j => Disjoint (U i) (U j)))
    (moves : ∀ i, ∃ (Y : SWallet B) (e : X ≅ Y) (n : Needle p (forget Y) I),
      Linked n (moving e f) r ∧ n.Local (U i)) :
    Accurate d f r := by
  choose Y e n l m using moves
  intro K _ _ τ j
  let a (i : S) : Voter B (r.comp τ) :=
    ⟨Y i,n i,moving (e i) (f.comp τ),fun x => l i (τ x),_,m i⟩
  refine transfer_via_pairs (uniform_target r h τ) d a apart j (fun i => ?_)
  rw [← shade_move ((turns d).mapIso (e i)) (ringlet _ j),
    map_ringlet _ _ _ (move_view d (e i) (f.comp τ))]

/-! ## Extension to all idempotents -/

variable {d}
open scoped TensorProduct

abbrev root : A →ₐ[ℚ] ℂ ⊗[ℚ] A := Algebra.TensorProduct.includeRight

abbrev extend {D : Type*} [Ring D] [Algebra ℚ D] [Algebra ℂ D] :=
  AlgHom.liftEquiv ℚ ℂ A D

lemma extend_root {D : Type*} [Ring D] [Algebra ℚ D] [Algebra ℂ D]
    (f : A →ₐ[ℚ] D) (x) : extend f (root x) = f x := by
  change extend f (1 ⊗ₜ x) = _
  rw [extend,AlgHom.liftEquiv_tmul,one_smul]

abbrev lamp (d : Datum B) (f : A →ₐ[ℚ] End X) := extend (view d f)
abbrev sign (r : A →ₐ[ℚ] Mat I ℚ_[p]) := extend (proofprint r)

def Agrees (d : Datum B) (f : A →ₐ[ℚ] End X) (r : A →ₐ[ℚ] Mat I ℚ_[p]) (x) :=
  (shade (lamp d f x) : ℂ) = 2 * d.degree * Matrix.trace (sign r x)

lemma shade_mul {P : Probe} [P.Saturated] {Z : FlagBan ℂ P}
    {x y u : End Z} (hu : IsUnit u) (h : u*x = y*u) :
    shade x = shade y := by
  let q := FlagBan.Q ℂ P
  have h := congrArg (fun z => Ban.rk (q.map (End.coeHom z))) h
  have := (End.isUnit_iff _).mp hu
  simp only [End.coeHom_mul,Functor.map_comp,Ban.rk_iso_comp,Ban.rk_comp_iso] at h
  exact congrArg ENNReal.toReal h

lemma trace_mul {x y u : Mat I ℂ} (hu : IsUnit u) (h : u*x = y*u) :
    x.trace = y.trace := by
  obtain ⟨u,rfl⟩ := hu
  rw [← u.inv_mul_cancel_left x,Matrix.trace_mul_comm,h,mul_assoc,Units.mul_inv,mul_one]

lemma Agrees.conj {x y} (hx : Agrees d f r y) (h : IsConj x y) :
    Agrees d f r x := by
  obtain ⟨u,h⟩ := h
  rw [Agrees,shade_mul (u.isUnit.map (lamp d f)) (h.map _),
    trace_mul (u.isUnit.map (sign r)) (h.map _)]
  exact hx

lemma Agrees.sum {S : Type} (s : Finset S) {x : S → ℂ ⊗[ℚ] A}
    (hx : OrthogonalIdempotents x) (h : ∀ i, Agrees d f r (x i)) :
    Agrees d f r (∑ i ∈ s, x i) := by
  have o : OrthogonalIdempotents (fun i => lamp d f (x i)) :=
    hx.map (lamp d f).toRingHom
  rw [Agrees,map_sum,(weight_shade (turns_finite ..)).sum o,map_sum,
    Matrix.trace_sum,Finset.mul_sum,Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

lemma Accurate.channel (a : Accurate d f r) (h : MatrixData (proofprint r))
    (τ : K × ℚ →ₐ[ℚ] A) (i : E K) :
    Agrees d f r (ringlet (root.comp τ) i) := by
  rw [Agrees,map_ringlet (root.comp τ) (view d (f.comp τ)) (lamp d f)
      (fun x => extend_root _ (τ x)),a τ i,
    map_ringlet (root.comp τ) (proofprint (r.comp τ)) (sign r)
      (fun x => extend_root _ (τ x)),uniform_target r h τ i]
  push_cast; rfl

lemma Accurate.agrees (a : Accurate d f r) (h : MatrixData (proofprint r))
    {x} (hx : IsIdempotentElem x) :
    Agrees d f r x := by
  -- Any channel decomposition accepts the channel argument.
  suffices ∃ (P : Palette A) (s : Finset P.Color),
      IsConj x (∑ i ∈ s, P.channel root i) by
    obtain ⟨P,s,e⟩ := this
    exact (Agrees.sum s (P.complete _).toOrthogonalIdempotents
      (fun c => a.channel h (P.corner c.1) c.2)).conj e
  obtain ⟨P,m⟩ := Palette.exists_maximal h
  have surj : Function.Surjective (extend (root (A := A))) := by
    intro x
    refine ⟨x,?_⟩
    induction x with
    | add _ _ i j => rw [map_add,i,j]
    | tmul z y =>
      rw [extend,AlgHom.liftEquiv_tmul]
      exact (TensorProduct.smul_tmul' z 1 y).trans (by rw [smul_eq_mul,mul_one])
  exact ⟨P,P.spans root h m surj x hx⟩

lemma Accurate.rank (a : Accurate d f r) (h : MatrixData (proofprint r))
    {x} (hx : IsIdempotentElem x) :
    shade (lamp d f x) = 2 * d.degree * (sign r x).rank := by
  have e := a.agrees h hx
  rw [Agrees,Mask.trace_proj (hx.map _)] at e
  exact_mod_cast e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket
