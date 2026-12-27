module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Beat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic

/-!
# Detecting traces with a cyclic system

The composition of its backward shift with Frobenius is identity.
For a nontrivial extension of finite fields we can arrange additionally
that after pullback the shift passes through a cycle of summands
(with no fixed summand).

Also: the general mechanism of recording traces by a single
cohomology object, interfacing with the exact functor theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon.Echo
open CategoryTheory Plate Box Modular.Auto
variable {k L : Type} [Field k] [Finite k] [Field L] [Finite L] {p : Nat.Primes} {X : Land}

theorem Voice.primary (V : Voice p X) : RawPrimary p V.box := fun x => (V.fin x).primary

theorem Voice.adic (V : Voice p X) : Adic p V.box :=
  ⟨fun x => (V.fin x).of_surjective
    (DG.bijective_classIso _ (fun y => (V.single x).d y)).2,
    V.lives.lisse.strat⟩

namespace Beat.Tempo

variable {b : Beat k} {w : Pin k} (u : Tempo p b w)

def pulse : u.V.box ⟶ u.V.box := dcl u.move

theorem closed_move : u.move.Closed 0 := u.V.closed u.V u.move

theorem deg : Deg 0 u.pulse := u.closed_move.deg_dcl

theorem pulse_fr : u.pulse ≫ frEnd u.V.box = 𝟙 _ := by
  have h : (frEndRaw u.V.box).comp u.move = rid u.V.box :=
    (field_focus w.pt).detects u.V.lives <| DG.iHom.ext fun x =>
      u.c.injective <| funext fun i => by
        change u.c (frEndRaw _ w.pt (u.move w.pt x)) i = u.c x i
        rw [frEndRaw_apply, u.gal, u.step]
        rw [b.commute _ i, mul_assoc]
        simp [tick]
  rw [pulse, frEnd, ← (closed_frEndRaw _).dcl_comp u.closed_move, h, dcl_rid]

theorem divisible : IsDivisible u.V.box := by
  have d : Divisible (b.H → PMod p) := by
    intro n hn x
    choose y e using fun i => divisible_pmod n hn (x i)
    exact ⟨y, funext e⟩
  intro x
  obtain ⟨t⟩ := field_focus x w.pt
  exact (d.of_surjective u.c.symm.surjective).of_surjective (u.V.lives t).2

end Beat.Tempo

/-- An off-diagonal arrow. -/
def Sidestep {A : Box X} (s : A ⟶ A) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → (A ⟶ A)),
    (∀ i, Deg 0 (p i)) ∧ (∑ i, p i) = 𝟙 _ ∧ (∀ i, p i ≫ p i = p i) ∧
      (∀ i, p i ≫ s ≫ p i = 0)

private theorem sidestep {G : Type} [Group G] [Fintype G] {tick : G} (nt : tick ≠ 1)
    {A : Box (spec L)} (a : A.RawSingle 0) (q : Pin L)
    (h : ∀ σ x, A.gal q σ x = x) (c : A.stalk q.pt ≃+ (G → PMod p))
    {s : A.raw A} (step : ∀ x i, c (s q.pt x) i = c x (i * tick)) :
    Sidestep (dcl s) := by
  classical
  have : ∀ i : G, ∃ v : A.raw A, ∀ x j, c (v q.pt x) j = if i = j then c x j else 0 := by
    intro i
    let u : A.stalk q.pt →+ A.stalk q.pt :=
      .mk' (fun x => c.symm (fun j => if i = j then c x j else 0)) (fun x y => by
        rw [← map_add, map_add c]
        exact congrArg c.symm (funext fun j => by by_cases e : i = j <;> simp [e]))
    obtain ⟨v, e⟩ := field_full q
      (DG.iHom.ofDeg u (single_ofDeg (a _) (a _) _)) (fun σ x => by rw [h, h])
    exact ⟨v, fun x j => by rw [e, DG.iHom.ofDeg_apply]; exact congrFun (c.apply_symm_apply _) j⟩
  choose v e using this

  have d (i) := single_closed a a (v i)
  have ds := single_closed a a s
  have ext {r t : A.raw A} (h : ∀ x j, c (r q.pt x) j = c (t q.pt x) j) : r = t :=
    (field_focus q.pt).detects A.lives_field <| DG.iHom.ext fun x =>
      c.injective (funext (h x))

  refine ⟨G, inferInstance, fun i => dcl (v i), fun i => (d i).deg_dcl, ?_, fun i => ?_, fun i => ?_⟩
  · rw [← dcl_sum _ _ (fun i => (d i).cyc), ← dcl_rid]
    apply congrArg dcl
    refine ext (fun x j => ?_)
    change _ = c x j
    rw [raw.sum_apply, DG.iHom.sum_apply, map_sum, Finset.sum_apply]
    simp [e]
  · rw [← (d i).dcl_comp (d i)]
    exact congrArg dcl (ext fun x j => by
      change c (v i q.pt (v i q.pt x)) j = _
      rw [e, e]; split <;> rfl)
  · rw [← (d i).dcl_comp ds, ← ((d i).comp ds).dcl_comp (d i), ← dcl_zero]
    apply congrArg dcl
    refine ext fun x j => ?_
    change c (v i _ (s _ (v i _ x))) j = c 0 j
    rw [e, step, e, map_zero, Pi.zero_apply]
    by_cases eq : i = j
    · subst j
      simp [nt]
    · rw [_root_.ite_eq_right eq]

/-- For a nontrivial extension. -/
theorem Beat.syncopate (p : Nat.Primes) (f : spec L ⟶ spec k)
    (nf : ¬ Function.Bijective f.ring) :
    ∃ (b : Beat k) (w : Pin k) (u : Tempo p b w), Sidestep (pb f u.pulse) := by
  let q := Pin.std L
  obtain ⟨b, nt, w, u, e, h⟩ := Beat.split p f nf q
  have : ∃ c : u.V.box.stalk (f q.pt) ≃+ (b.H → PMod p),
      ∀ x j, c (u.move (f q.pt) x) j = c x (j * b.tick) := by
    rw [← e]
    exact ⟨_, u.step⟩
  obtain ⟨c, step⟩ := this
  refine ⟨b, w, u, ?_⟩
  rw [Tempo.pulse, pb_dcl f u.closed_move.cyc]
  exact sidestep (A := pull f u.V.box) nt (fun x => u.V.single (f x)) q h c step

variable {A : Box X} {s : A ⟶ A}

/-- Functoriality of the criterion. -/
theorem Sidestep.map (h : Sidestep s) {Y : Land} {B : Box Y}
    (F : (A ⟶ A) →+ (B ⟶ B)) (d : ∀ a, Deg 0 a → Deg 0 (F a))
    (id : F (𝟙 _) = 𝟙 _) (comp : ∀ a b, F (a ≫ b) = F a ≫ F b)
    (t : B ⟶ B) (com : ∀ a, Deg 0 a → t ≫ F a = F a ≫ t) :
    Sidestep (F s ≫ t) := by
  obtain ⟨I,_,p,dp,e,idm,z⟩ := h
  refine ⟨I, inferInstance, fun i => F (p i), fun i => d _ (dp i), ?_, fun i => ?_, fun i => ?_⟩
  · rw [← map_sum, e, id]
  · rw [← comp, idm]
  · rw [Category.assoc, com _ (dp i), ← Category.assoc (F s),
      ← Category.assoc (F (p i)), ← comp, ← comp, z, map_zero, Limits.zero_comp]

theorem Sidestep.tr (h : Sidestep s) {R : Type} [AddCommGroup R] (tr : (A ⟶ A) →+ R)
    (cyc : ∀ a b, Deg 0 a → tr (a ≫ b) = tr (b ≫ a)) : tr s = 0 := by
  obtain ⟨I,_,p,d,e,idm,z⟩ := h
  rw [← Category.id_comp s, ← e, Preadditive.sum_comp, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← idm, Category.assoc, cyc _ _ (d i), Category.assoc, z, map_zero]

theorem Sidestep.chi {B : Box (spec k)} {t : B ⟶ B} (h : Sidestep t) (b : Adic p B) :
    Box.chi p t = 0 :=
  h.tr (Box.chi p) (fun _ _ d => chi_cycle (b.cofin (pt k)) (b.cofin _) d _)

open Modular.Auto in
theorem Beat.Tempo.audible {b : Beat k} {w : Pin k} (u : Tempo p b w) :
    chi p u.pulse ≠ 0 := by
  have := (u.V.adic.cofin w.pt).v_finite
  have s := u.V.single w.pt
  have : Nontrivial (Box.V p w.pt u.V.box) := by
    let f : PMod p →+ u.V.box.stalk w.pt :=
      u.c.symm.toAddMonoidHom.comp (.mk' (fun x _ => x) (fun _ _ => rfl))
    have hi := Vrat.map_injective p f (fun _ _ e => congrFun (u.c.symm.injective e) 1)
    exact (((Vdg.pure p s).injective.comp hi).comp (Vrat.line p).injective).nontrivial
  rw [chi_schi p w.pt, u.pulse_fr, schi_eq, vm_id,
    DG.supertrace_single (Vdg.single p _ _), tw_zero_apply, LinearMap.trace_id]
  · exact_mod_cast (Module.finrank_pos (R := ℚ_[p]) (M := Box.V p w.pt u.V.box)).ne'
  · exact (s.of_surjective _ (DG.bijective_classIso _ s.d).2)

end BSD.Moon.Echo

/-!
# Making an ear from a concentrated functor

Into the category of boxes over a finite field; concentrated
in a single cohomological degree on inputs of interest.
-/

namespace BSD.Moon.Echo
open Box CategoryTheory Plate

structure ConeEar (p : Nat.Primes) (X : Land) (k : Type) [Field k] [Finite k] where
  F : Box X → Box (spec k)
  m {A B} : (A ⟶ B) →+ (F A ⟶ F B)
  id (A) : m (𝟙 A) = 𝟙 _
  comp {A B C} (f : A ⟶ B) (g : B ⟶ C) : m (f ≫ g) = m f ≫ m g
  triangle {A B C} {f : A ⟶ B} {g : B ⟶ C} {h} :
    Triangle f g h → Triangle (m f) (m g) (m h)
  i : ℤ
  single (A : Voice p X) : Single (F A.box) i
  adic (A : Voice p X) : Adic p (F A.box)

namespace ConeEar

variable {p : Nat.Primes} {X : Land} {k : Type} [Field k] [Finite k]

abbrev earMap {A B : Box (spec k)} (u : A ⟶ B) :
    (A.stalk (pt k)).H →+ (B.stalk (pt k)).H :=
  (Hmap u (pt k)).val

theorem earMap_comp {A B C : Box (spec k)} (u : A ⟶ B) (v : B ⟶ C) :
    earMap (u ≫ v) = (earMap v).comp (earMap u) := by
  unfold earMap
  rw [Hmap_comp]; rfl

theorem earMap_ses {A B C : Box (spec k)}
    {f : A ⟶ B} {g : B ⟶ C} {h} (t : Triangle f g h) {i}
    (a : Single A i) (c : Single C i) :
    Function.Injective (earMap f) ∧ Function.Exact (earMap f) (earMap g) ∧
    Function.Surjective (earMap g) := by
  have z (x) : Hmap h (pt k) x = 0 := by
    have d := (t.dh.hAt (pt k)).deg (c _ x)
    exact ((a _).deg_eq_or_zero d).resolve_left (by omega)
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, t.middle.hmap t.df _, fun x =>
    (t.right.hmap t.dg _ x).mp (z x)⟩
  obtain ⟨y,rfl⟩ := (t.left.hmap t.dh _ x).mp hx
  exact z y

variable (s : ConeEar p X k)

def ear : Ear p X where
  E A := ((s.F A.box).stalk (pt k)).H
  fin A := (s.adic A).cofin (pt k)
  φ A := earMap (frEnd (s.F A.box))
  m _ _ u := earMap (s.m (dcl u))
  nat {A B} u := by rw [← earMap_comp, ← earMap_comp, frEnd_nat]
  id A := by rw [dcl_rid, s.id, earMap, Hmap_id]; rfl
  comp {A B C} v u := by rw [(B.closed C v).dcl_comp (A.closed B u), s.comp, earMap_comp]
  add {A B} u v := by
    rw [dcl_add (A.closed B u).cyc (A.closed B v).cyc, map_add, earMap, map_add]
    rfl
  ses {A B C} _ _ t := earMap_ses (s.triangle t.triangle) (s.single A) (s.single C)

theorem chi_zero_iff (A : Voice p X) (u : A.Raw A) :
    chi p (s.m (dcl u)) = 0 ↔ s.ear.loudness A u = 0 := by
  let t := s.m (dcl u) ≫ frEnd _
  have l : s.ear.loudness A u = ink p (earMap t) := by
    unfold t
    rw [earMap_comp]; rfl
  have c := (s.adic A).cofin (pt k)
  let e := LinearEquiv.ofBijective _ c.val_bijective
  have g : e.conj (vm p (pt k) t) = Vrat.map p (earMap t) :=
    DFunLike.ext _ _ (fun y => by
      obtain ⟨x,rfl⟩ := e.surjective y
      change e (vm p _ t (e.symm (e x))) = _
      rw [LinearEquiv.symm_apply_apply]
      exact val_vm p _ _ _)

  rw [l, chi_schi p (pt k), schi_eq, DG.supertrace_single (Vdg.single p _ (s.single A _)),
    tw_eq_zero, ← LinearMap.trace_conj' _ e, g, read_ink c]
  exact PadicInt.coe_eq_zero

variable {R K : Type} [CommRing R] [IsNoetherianRing R] [Countable R]
  [IsIntegrallyClosed R] [Field K] [Countable K] [Algebra R K] [IsFractionRing R K]

/-- Applied over a normal base: reduction to regular systems. -/
theorem silent (s : ConeEar p (spec R) k) (w : Pin K)
    (h : ∀ (q : Radio (Inertial R (K := K))) (g : q.H) (a : Reed w (q.reg p))
      (u : a.v.Raw a.v), a.Chimes a u (q.rt p g) → chi p (s.m (dcl u)) = 0)
    (A : Voice p (spec R)) (t : A.Raw A) :
    chi p (s.m (dcl t)) = 0 :=
  (s.chi_zero_iff A t).mpr (s.ear.silent w
    (fun q g a u d => (s.chi_zero_iff _ _).mp (h q g a u d)) A t)

end ConeEar
end BSD.Moon.Echo

end OAI.NumberTheory.BirchSwinnertonDyer
