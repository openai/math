module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseGalois

/-!
# Bridge to lisse systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
open Box Function Plate Common

/-- An ordinary lisse system. -/
structure Voice (p : Nat.Primes) (X : Land) where
  box : Box X
  single : box.RawSingle 0
  lives : box.Lives
  fin (x) : Cofin p (box.stalk x)

variable {p : Nat.Primes} {X : Land}

abbrev Voice.Raw (A B : Voice p X) := A.box.raw B.box

/-- An exact functor with endomorphism. -/
structure Ear (p : Nat.Primes) (X : Land) where
  E (A : Voice p X) : Type
  [group (A : Voice p X) : AddCommGroup (E A)]
  fin (A : Voice p X) : Cofin p (E A)
  φ (A : Voice p X) : E A →+ E A
  m (A B : Voice p X) (u : A.Raw B) : E A →+ E B
  nat {A B} (u) : (m A B u).comp (φ A) = (φ B).comp (m A B u)
  id (A) : m A A (rid _) = AddMonoidHom.id _
  comp {A B C} (v u) : m A C (RawMap.comp v u) = (m B C v).comp (m A B u)
  add {A B} (u v) : m A B (u+v) = m A B u + m A B v
  ses {A B C} {u v} : RawMap.SES u v →
    Injective (m A B u) ∧ Exact (m A B u) (m B C v) ∧ Surjective (m B C v)

attribute [instance] Ear.group

theorem single_ofDeg {A B : DG} (a : A.Single 0) (b : B.Single 0)
    (f : A →+ B) : DG.OfDeg A B 0 f := by
  rw [DG.ofDeg_zero]
  intro j x dx
  obtain rfl | rfl := a.deg_eq_or_zero dx
  · exact b _
  · rw [map_zero]; exact DG.deg_zero ..

theorem single_closed {A B : Box X} (a : A.RawSingle 0) (b : B.RawSingle 0)
    (u : A.raw B) : u.Closed 0 := by
  constructor
  · exact raw.deg_iff.mpr fun x => DG.iHom.deg_iff.mpr (single_ofDeg (a x) (b x) _)
  · exact raw.cycle_iff.mpr fun x => DG.iHom.cycle_iff.mpr fun y => by
      rw [(b x).d, (a x).d, map_zero]

theorem Voice.closed (A B : Voice p X) (u : A.Raw B) : u.Closed 0 :=
  single_closed A.single B.single u

variable {R K : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [Field K] [Countable K] [Algebra R K]

local notation "i" => Inertial R (K := K)
local notation "η" => germPt R K

/-- Frame on the generic fiber. -/
structure Reed (w : Pin K) (A : Air p i) where
  v : Voice p (spec R)
  c : v.box.stalk (η w.pt) ≃+ A
  gal (σ x) : c ((pull η v.box).gal w σ x) = A.r σ (c x)

namespace Reed
variable [IsFractionRing R K] [IsIntegrallyClosed R] {w : Pin K}

omit [IsIntegrallyClosed R] in
theorem exists_self (w : Pin K) (V : Voice p (spec R)) :
    ∃ (A : Air p i) (a : Reed w A), a.v = V := by
  let A : Air p i := {
    carrier := V.box.stalk (η w.pt)
    fin := V.fin _
    r := (pull η V.box).galEnd w
    lc := gal_lc (pull η V.box) w
    inertia := fun {σ} => V.lives.inertial w σ }
  exact ⟨A, ⟨V, .refl _, fun _ _ => rfl⟩, rfl⟩

theorem nonempty (A : Air p i) : Nonempty (Reed w A) := by
  obtain ⟨B, l, s, c, r⟩ := normal_rep R w A.r A.lc (fun _ h => A.inertia h)
  exact ⟨⟨⟨B, s, l, fun x => by
    obtain ⟨t⟩ := germ_focus R w x
    exact (A.fin.of_injective c.injective).of_injective (l t).1⟩, c, r⟩⟩

variable {A B C : Air p (Inertial R (K := K))} (a : Reed w A) (b : Reed w B)

def Chimes (u : a.v.Raw b.v) (f : A →+ B) : Prop :=
  ∀ x, b.c (u (η w.pt) x) = f (a.c x)

theorem exists_raw (f : A →+ B) :
    ∃ u, Equivar A B f → a.Chimes b u f := by
  by_cases h : Equivar A B f
  · let v := b.c.symm.toAddMonoidHom.comp (f.comp a.c.toAddMonoidHom)
    have cv (x) : b.c (v x) = f (a.c x) := b.c.apply_symm_apply _

    obtain ⟨u, e⟩ := normal_full w b.v.lives
      (DG.iHom.ofDeg v (single_ofDeg (a.v.single _) (b.v.single _) _))
      (fun σ x => b.c.injective (by rw [DG.iHom.ofDeg_apply, DG.iHom.ofDeg_apply, b.gal,
        cv, cv, a.gal, h]))
    exact ⟨u, fun _ x => by rw [e]; exact cv _⟩
  · exact ⟨0, fun q => False.elim (h q)⟩

def raw (f : A →+ B) := (a.exists_raw b f).choose

theorem raw_chimes {f} (h : Equivar A B f) : a.Chimes b (a.raw b f) f :=
  (a.exists_raw b f).choose_spec h

theorem raw_eq {f} (h : Equivar A B f) {u} (e : a.Chimes b u f) : a.raw b f = u :=
  (germ_focus R w).detects b.v.lives (DG.iHom.ext fun x =>
    b.c.injective ((a.raw_chimes b h x).trans (e x).symm))

theorem raw_surj (u : a.v.Raw b.v) : ∃ f, Equivar A B f ∧ a.raw b f = u := by
  let f := b.c.toAddMonoidHom.comp ((u (η w.pt)).val.comp a.c.symm.toAddMonoidHom)
  have c : a.Chimes b u f := fun x => by
    change _ = b.c (u _ (a.c.symm _))
    rw [AddEquiv.symm_apply_apply]
  have q : Equivar A B f := fun σ x => by
    obtain ⟨x, rfl⟩ := a.c.surjective x
    rw [← a.gal, ← c, ← c, ← b.gal]
    exact congrArg b.c ((rp η u).fly (w.jet w σ) x).symm
  exact ⟨f, q, a.raw_eq b q c⟩

variable (c' : Reed w C)

theorem raw_id : a.raw a (AddMonoidHom.id _) = rid _ :=
  a.raw_eq a .id fun _ => rfl

theorem raw_comp {g f} (hg : Equivar B C g) (hf : Equivar A B f) :
    a.raw c' (g.comp f) = (b.raw c' g).comp (a.raw b f) :=
  a.raw_eq c' (hg.comp hf) fun x =>
    (b.raw_chimes c' hg _).trans (congrArg g (a.raw_chimes b hf x))

theorem raw_add {f g} (hf : Equivar A B f) (hg : Equivar A B g) :
    a.raw b (f+g) = a.raw b f + a.raw b g :=
  a.raw_eq b (hf.add hg) fun x => by
    change b.c (a.raw b f _ x + a.raw b g _ x) = f _ + g _
    rw [map_add, a.raw_chimes b hf, a.raw_chimes b hg]

variable {y : (spec R).Pt}

def loop (t : Jet y (η w.pt)) : a.v.box.stalk y ≃+ A :=
  (AddEquiv.ofBijective _ (a.v.lives t)).trans a.c

theorem loop_raw (t : Jet y (η w.pt)) {f} (h : Equivar A B f) (x) :
    b.loop t (a.raw b f y x) = f (a.loop t x) :=
  (congrArg b.c ((a.raw b f).fly t x)).trans (a.raw_chimes b h _)

theorem ses {f g} (hf : Equivar A B f) (hg : Equivar B C g)
    (inj : Injective f) (ex : Exact f g) (sur : Surjective g) :
    (a.raw b f).SES (b.raw c' g) := by
  refine ⟨a.v.closed b.v _, b.v.closed c'.v _, ?_, ?_, ?_⟩

  · intro y x z e
    obtain ⟨t⟩ := germ_focus R w y
    apply (a.loop t).injective
    apply inj
    rw [← a.loop_raw b t hf, ← a.loop_raw b t hf, e]
  · intro y x
    obtain ⟨t⟩ := germ_focus R w y
    rw [← (c'.loop t).injective.eq_iff, map_zero, b.loop_raw c' t hg, ex]
    constructor
    · rintro ⟨z, e⟩
      obtain ⟨u, rfl⟩ := (a.loop t).surjective z
      exact ⟨u, (b.loop t).injective ((a.loop_raw b t hf u).trans e)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, (a.loop_raw b t hf u).symm⟩
  · intro y z
    obtain ⟨t⟩ := germ_focus R w y
    obtain ⟨x, hx⟩ := sur (c'.loop t z)
    obtain ⟨u, rfl⟩ := (b.loop t).surjective x
    exact ⟨u, (c'.loop t).injective ((b.loop_raw c' t hg u).trans hx)⟩

end Reed

namespace Ear

def loudness (e : Ear p X) (V : Voice p X) (u : V.Raw V) : ℤ_[p.val] :=
  ink p ((e.φ V).comp (e.m V V u))

variable [IsFractionRing R K] [IsIntegrallyClosed R] (e : Ear p (spec R)) {w : Pin K}

def sound (a : ∀ A : Air p i, Reed w A) : Sound p i where
  E A := e.E (a A).v
  fin A := e.fin (a A).v
  φ A := e.φ (a A).v
  m A B f := e.m (a A).v (a B).v ((a A).raw (a B) f)
  nat _ := e.nat _
  id A := by rw [Reed.raw_id, e.id]
  comp {A B C} _ _ hg hf := by rw [(a A).raw_comp (a B) (a C) hg hf, e.comp]
  add {A B} _ _ hf hg := by rw [(a A).raw_add (a B) hf hg, e.add]
  ses hf hg i' ex s := e.ses (Reed.ses _ _ _ hf hg i' ex s)

/-- To prove vanishing for all ordinary lisse systems, it suffices to prove
it for regular systems with right translations. -/
theorem silent (w : Pin K)
    (h : ∀ (q : Radio i) (g : q.H) (a : Reed w (q.reg p)) (u : a.v.Raw a.v),
      a.Chimes a u (q.rt p g) → e.loudness a.v u = 0)
    (V : Voice p (spec R)) (v : V.Raw V) : e.loudness V v = 0 := by
  classical
  obtain ⟨A, a, rfl⟩ := Reed.exists_self w V

  obtain ⟨b, rfl⟩ : ∃ b : ∀ A : Air p i, Reed w A, b A = a :=
    ⟨Function.update (fun M => (Reed.nonempty M).some) A a, Function.update_self ..⟩
  obtain ⟨f, hf, rfl⟩ := (b A).raw_surj (b A) v
  let s := e.sound b
  refine s.signal (fun q g => ?_) hf
  change ink p ((s.m _ _ (q.rt p g)).comp _) = 0
  rw [s.nat (q.eq_rt p g)]
  exact h q g (b _) _ ((b _).raw_chimes (b _) (q.eq_rt p g))

end Ear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
