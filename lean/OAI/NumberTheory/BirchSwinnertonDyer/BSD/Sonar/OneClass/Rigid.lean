module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Image
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Rigidity

In characteristic zero, suppose X looks like a tensor product of E
by a lattice (on torsion).
The lattice has a PID action; so does X. With matrix algebra spanning
for E, we show every isogeny kernel in X is cut out by a scalar (from
that ring). Thus X is determined up to isomorphism by its isogeny class.

We use a generator version: for example, we don't even need injectivity
of the tensor product into X on torsion. See Band for the hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open Common CategoryTheory

variable {K G : Type} [Field K] [CommGroup G]

local notation "Ω" => AlgebraicClosure K

structure Band (E X : AV K) (π : GalAbs K →* G) (R : Type) [CommRing R] where
  /-- Ring acts by endomorphisms over the base field. -/
  act : R →+* End X.toGS
  /-- An additive map on geometric points. -/
  link : E.pts Ω →+ X.pts Ω
  /-- Equivariant over the kernel of π. -/
  fixed : ∀ σ ∈ π.ker, ∀ y, σ • link y = link (σ • y)
  /-- Other conjugates are scalar multiples. -/
  multiples : ∀ σ : GalAbs K, ∃ r, ∀ y, σ • link y = (act r).onPts Ω (link (σ • y))
  /-- The conjugates span at each level. -/
  orbit (m : ℕ) [NeZero m] (S : AddSubgroup (X.pts Ω)) :
    (∀ (σ : GalAbs K) (y : E.Short m), σ • link y.val ∈ S) →
    ∀ x : X.Short m, x.val ∈ S

namespace Band

variable {E X : AV K} {π : GalAbs K →* G} {R : Type} [CommRing R]
    (b : Band E X π R)

def op : R →+* AddMonoid.End (X.pts Ω) where
  toFun r := (b.act r).onPts Ω
  map_one' := by rw [map_one]; rfl
  map_mul' := by intros; rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' := by intros; rw [map_add]; rfl

lemma op_gal (r : R) (σ : GalAbs K) (x) : b.op r (σ • x) = σ • b.op r x :=
  (b.act r).onPts_smul σ x

variable {m : ℕ}

def put (r : R) (y : E.Short m) := b.op r (b.link y.val)

lemma op_add (r s : R) (x) : b.op (r+s) x = b.op r x + b.op s x := by
  rw [map_add]; rfl

lemma coordinates [NeZero m] (t : Table E π m) (x : X.Short m) :
    ∃ r s, b.put r (t.b 0) + b.put s (t.b 1) = x.val := by
  let f : R × R →+ X.pts Ω :=
    AddMonoidHom.mk' (fun z => b.put z.1 (t.b 0) + b.put z.2 (t.b 1)) (by
      intros
      simp only [Prod.fst_add, Prod.snd_add, put, op_add]
      abel)
  suffices x.val ∈ f.range by obtain ⟨⟨r,s⟩,e⟩ := this; exact ⟨r,s,e⟩
  refine b.orbit m f.range ?_ x
  intro σ y
  obtain ⟨r,h⟩ := b.multiples σ
  rw [h]
  change b.put r (E.ρₙ m σ y) ∈ f.range
  obtain ⟨a,c,hac⟩ := t.decompose (E.ρₙ m σ y)
  refine ⟨(a • r,c • r), ?_⟩
  simp [← hac, f, put]

variable {A : AV K} (f : X.toGS ⟶ A.toGS)

/-- Scalars carrying X[m] into the kernel of f. -/
def ideal (m : ℕ) : Ideal R where
  carrier := {r | ∀ x : X.Short m, f.onPts Ω (b.op r x.val) = 0}
  add_mem' := by
    intro r s hr hs x
    rw [op_add, map_add, hr x, hs x, add_zero]
  zero_mem' := by
    intro x
    simp
  smul_mem' := by
    intro r s hs x
    rw [smul_eq_mul, mul_comm, map_mul]
    exact hs ((b.act r).short m x)

lemma nat_mem (m : ℕ) : (m : R) ∈ b.ideal f m := by
  intro x
  rw [map_natCast]
  simp

variable [NeZero m]

lemma mem_of_put {r : R} (h : ∀ y : E.Short m, f.onPts Ω (b.put r y) = 0) :
    r ∈ b.ideal f m := by
  refine b.orbit m (((f.onPts Ω).comp (b.op r)).ker) ?_
  intro σ y
  change f.onPts Ω (b.op r _) = _
  rw [op_gal, f.onPts_smul]
  change σ • (f.onPts Ω (b.put r y)) = 0
  rw [h, smul_zero]

lemma pair (t : Table E π m) (r s : R)
    (h : f.onPts Ω (b.put r (t.b 0) + b.put s (t.b 1)) = 0) :
    r ∈ b.ideal f m ∧ s ∈ b.ideal f m := by
  have all (x : Fin 2 → E.Short m) :
      f.onPts Ω (b.put r (x 0) + b.put s (x 1)) = 0 := by
    let p : (Fin 2 → E.Short m) →+ X.pts Ω :=
      AddMonoidHom.mk' (fun x => b.put r (x 0) + b.put s (x 1)) (by
        intros
        simp only [put, Pi.add_apply, AddSubgroup.coe_add, map_add]
        abel)
    refine t.joint ((f.onPts Ω).comp p).ker ?_ x
    intro σ hσ
    change f.onPts Ω (b.put r (E.ρₙ m σ (t.b 0)) + b.put s (E.ρₙ m σ (t.b 1))) = 0
    unfold put at h ⊢
    simp only [GS.val_ρₙ, ← b.fixed σ hσ, op_gal, ← smul_add, f.onPts_smul, h, smul_zero]
  constructor
  · exact b.mem_of_put f fun y => by simpa [put] using all ![y,0]
  · exact b.mem_of_put f fun y => by simpa [put] using all ![0,y]

omit [NeZero m] in
lemma kill (e r : R) (hm : (m : R) ∣ e*r) (x : E.Short m) :
    b.op e (b.put r x) = 0 := by
  obtain ⟨s,h⟩ := hm
  change (b.op e * b.op r) (b.link x.val) = _
  rw [← map_mul, h, mul_comm, map_mul, map_natCast]
  have hx := ntors.smul_val x
  change b.op s ((m : AddMonoid.End _) _) = _
  simp [← map_nsmul, hx]

omit [NeZero m] in
lemma quasi (d e : R) (h : d*e = m) :
    b.act d ≫ b.act e = m • 𝟙 X.toGS := by
  change b.act e * b.act d = m • (1 : End X.toGS)
  rw [← map_mul, mul_comm, h, map_natCast, nsmul_eq_mul, mul_one]

variable [CharZero K] [IsPrincipalIdealRing R]

include b in
theorem rigid (tables : ∀ n [NeZero n], Nonempty (Table E π n))
    (h : X.toGS.Isogenous A.toGS) : Nonempty (X.toGS ≅ A.toGS) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨n,hn,g,hfg,-⟩ := id hf
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨t⟩ := tables n
  obtain ⟨d,h⟩ := Submodule.IsPrincipal.principal (b.ideal f n)
  rw [Ideal.submodule_span_eq] at h
  have iff (r) : r ∈ b.ideal f n ↔ d ∣ r := by rw [h, Ideal.mem_span_singleton]
  obtain ⟨e,he⟩ := (iff _).mp (b.nat_mem f n)
  have de := b.quasi d e he.symm
  have ed := b.quasi e d ((mul_comm ..).trans he.symm)
  refine same_image (f := b.act e) ⟨n,hn,b.act d,ed,de⟩ hf ?_
  intro x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := point_surj (f := b.act d) ⟨n,hn,b.act e,de,ed⟩ x
    have hyd : d ∈ b.ideal f n := (iff _).mpr dvd_rfl
    refine hyd ⟨y, ntors.mem_iff.mpr ?_⟩
    change (b.act d ≫ b.act e).onPts Ω y = 0 at hx
    simpa [de] using hx
  · intro hx
    have nx : n • x = 0 := by
      have z : (f ≫ g).onPts Ω x = 0 := (congrArg (g.onPts Ω) hx).trans (map_zero _)
      simpa [hfg] using z
    obtain ⟨r,s,eq⟩ := b.coordinates t ⟨x,ntors.mem_iff.mpr nx⟩
    change _ = x at eq
    rw [← eq] at hx ⊢
    obtain ⟨hr,hs⟩ := b.pair f t r s hx
    have scaled (a) (ha : a ∈ b.ideal f n) : (n:R) ∣ e*a := by
      rw [he, mul_comm d]
      exact mul_dvd_mul_left _ ((iff _).mp ha)
    change b.op e _ = 0
    rw [map_add, b.kill _ _ (scaled _ hr), b.kill _ _ (scaled _ hs), add_zero]

end Band

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
