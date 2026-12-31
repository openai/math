module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Label
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.J.Coeff

/-!
# Piecewise lookup of lines and caps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Torsion

variable {R S : Type} [CommRing R] [Algebra K0 R] [CommRing S] [Algebra K0 S]
variable {α : Type}

/-- Compose a label with an additive map. -/
def Cap.labelPost {V W : Type} [AddMonoid V] [AddMonoid W] (f : V →+ W) :
    Label R V →+ Label R W where
  toFun x := x.map f
  map_zero' := by ext; exact map_zero f
  map_add' x y := by ext; exact map_add f _ _

namespace Cap

/-- Germ at a prime as an algebra hom. -/
def germ (p : PrimeSpectrum R) : R →ₐ[K0] Localization.AtPrime p.asIdeal :=
  IsScalarTower.toAlgHom K0 R _

lemma germ_apply (p : PrimeSpectrum R) (x : R) : germ p x = Label.germ p x := rfl

/-- Lookup a matrix-valued label. -/
def lookupMat (x : Label R (Mat R)) : Mat R :=
  Matrix.of fun i j => Label.lookup R (x.map fun Q : Mat R => Q i j)

omit [Algebra K0 R] in
lemma lookupMat_apply (x : Label R (Mat R)) (i j : Vec) :
    lookupMat x i j = Label.lookup R (x.map fun Q : Mat R => Q i j) := rfl

omit [Algebra K0 R] in
lemma lookupMat_map_apply (x : Label R α) (Q : α → Mat R) (i j : Vec) :
    lookupMat (x.map Q) i j = Label.lookup R (x.map fun a => Q a i j) := rfl

@[simp]
lemma germ_lookupMat (p : PrimeSpectrum R) (x : Label R (Mat R)) :
    (lookupMat x).map (germ p) = (x p).map (germ p) :=
  Matrix.ext fun i j => Label.germ_lookup p (x.map fun Q : Mat R => Q i j)

lemma map_lookupMat (f : R →ₐ[K0] S) (x : Label R (Mat R)) :
    (lookupMat x).map f =
      lookupMat ((Label.push f.toRingHom x).map fun Q : Mat R => Q.map f) :=
  Matrix.ext fun i j => Label.map_lookup f.toRingHom (x.map fun Q : Mat R => Q i j)

variable [Quartic] [Package]

lemma caps_germ {Q : Mat R} {x : Line R}
    (h : ∀ p, Caps (Q.map (germ p)) (map (germ p) x)) : Caps Q x :=
  caps_reflect germ (fun _ _ he => Label.germ_ext he) h

lemma germ_ext {x y : Line R} (h : ∀ p, map (germ p) x = map (germ p) y) : x = y := by
  obtain ⟨Q, hQ⟩ := exists_caps x
  exact hQ.unique (caps_germ (fun p => h p ▸ hQ.map _))

/-- Lookup a label of points. -/
lemma exists_lookup (x : Label R (Line R)) :
    ∃ y : Line R, ∀ p, map (germ p) y = map (germ p) (x p) := by
  choose Q hQ using exists_caps (R := R)
  have hv : Valid (lookupMat (x.map Q)) := by
    intro f hf
    apply Label.germ_ext
    intro p
    rw [← germ_apply, map_eval, germ_lookupMat, map_zero]
    exact ((hQ (x p)).map _).valid f hf
  obtain ⟨y, hy⟩ := (valid_iff _).mp hv
  refine ⟨y, fun p => (hy.map _).unique ?_⟩
  rw [germ_lookupMat]
  exact (hQ _).map _

/-- Lookup a label of points. -/
def lookup (R : Type) [CommRing R] [Algebra K0 R] :
    Label R (Line R) →+ Line R where
  toFun x := (exists_lookup x).choose
  map_zero' := germ_ext fun p => (exists_lookup 0).choose_spec p
  map_add' x y := germ_ext fun p => by
    rw [map_add, (exists_lookup x).choose_spec p, (exists_lookup y).choose_spec p,
      ← map_add]
    exact (exists_lookup _).choose_spec p

@[simp] lemma germ_lookup (p : PrimeSpectrum R) (x : Label R (Line R)) :
    map (germ p) (lookup R x) = map (germ p) (x p) :=
  (exists_lookup x).choose_spec p

@[simp] lemma lookup_const (x : Line R) : lookup R (Label.const R x) = x :=
  germ_ext fun p => germ_lookup p _

lemma caps_lookup {Q : Label R (Mat R)} {x : Label R (Line R)}
    (h : ∀ p, Caps (Q p) (x p)) :
    Caps (lookupMat Q) (lookup R x) :=
  caps_germ fun p => by rw [germ_lookupMat, germ_lookup]; exact (h p).map _

lemma caps_lookup_map (x : Label R α) (Q : α → Mat R) (l : α → Line R)
    (h : ∀ a, Caps (Q a) (l a)) :
    Caps (lookupMat (x.map Q)) (lookup R (x.map l)) :=
  caps_lookup fun p => h (x p)

lemma map_lookup (f : R →ₐ[K0] S) (x : Label R (Line R)) :
    map f (lookup R x) =
      lookup S ((Label.push f.toRingHom x).map (map f)) := by
  choose Q hQ using exists_caps (R := R)
  apply ((caps_lookup_map x Q id hQ).map f).unique
  rw [map_lookupMat]
  exact caps_lookup fun _ => (hQ _).map _

/-- Cap of a torsion point over the constants. -/
def ref (x : DeckMod) : Mat K0 :=
  (exists_caps (tor K0 x)).choose

def refAt (R : Type) [CommRing R] [Algebra K0 R] (x : DeckMod) : Mat R :=
  (ref x).map (algebraMap K0 R)

lemma ref_caps (x : DeckMod) : Caps (ref x) (tor K0 x) :=
  (exists_caps (tor K0 x)).choose_spec

lemma refAt_caps (x : DeckMod) : Caps (refAt R x) (tor R x) := by
  have h := (ref_caps x).map (Algebra.ofId K0 R)
  rw [map_tor] at h
  exact h

/-- Point associated to a torsion label. -/
def torLabel (R : Type) [CommRing R] [Algebra K0 R] :
    Label R DeckMod →+ Line R :=
  (lookup R).comp (labelPost (tor R))

@[simp]
lemma germ_torLabel (p : PrimeSpectrum R) (x : Label R DeckMod) :
    map (germ p) (torLabel R x) = tor _ (x p) :=
  (germ_lookup p _).trans (map_tor (germ p) (x p))

@[simp]
lemma torLabel_const (x : DeckMod) : torLabel R (Label.const R x) = tor R x :=
  lookup_const (tor R x)

lemma map_torLabel (f : R →ₐ[K0] S) (x : Label R DeckMod) :
    map f (torLabel R x) = torLabel S (Label.push f.toRingHom x) := by
  refine (map_lookup f _).trans (congrArg (lookup S) ?_)
  ext
  exact map_tor f _

lemma torLabel_injective : Function.Injective (torLabel R) := by
  intro x y hxy
  ext p
  apply tor_injective (Localization.AtPrime p.asIdeal)
  rw [← germ_torLabel, hxy, germ_torLabel]

lemma caps_torLabel (x : Label R DeckMod) :
    Caps (lookupMat (x.map (refAt R))) (torLabel R x) :=
  caps_lookup_map _ _ _ refAt_caps

lemma indicator_torLabel {x : Label R DeckMod} {n : ℕ} (hn : 0 < n)
    (hx : ∀ p, n • x p = 0) {Q : Mat R} (h : Caps Q (torLabel R x)) (y : DeckMod) :
    indicator n y Q = Label.cell x y := by
  classical
  apply Label.germ_ext
  intro p
  have hc := h.map (germ p)
  rw [germ_torLabel] at hc
  rw [Label.germ_cell, ← germ_apply, map_indicator]
  exact indicator_eq hn (hx p) hc y

end Cap

namespace J
open Cap hiding tor

variable [Quartic] [Package] {M : ℕ}

/-- Point associated to a `J M` label. -/
def tor (M : ℕ) (R : Type) [CommRing R] [Algebra K0 R] :
    Label R (J M) →+ Line R :=
  (torLabel R).comp (labelPost (into M))

@[simp]
lemma germ_tor (p : PrimeSpectrum R) (x : Label R (J M)) :
    map (germ p) (tor M R x) = Cap.tor _ (into M (x p)) :=
  germ_torLabel p (x.map (into M))

@[simp]
lemma tor_const (x : J M) : tor M R (Label.const R x) = Cap.tor R (into M x) :=
  torLabel_const (R := R) (into M x)

lemma map_tor (f : R →ₐ[K0] S) (x : Label R (J M)) :
    map f (tor M R x) = tor M S (Label.push f.toRingHom x) :=
  map_torLabel f (x.map (into M))

/-- Reference (lookup) cap. -/
def reference (x : Label R (J M)) : Mat R :=
  lookupMat (x.map fun a => refAt R (into M a))

lemma caps_reference (x : Label R (J M)) :
    Caps (reference x) (tor M R x) :=
  caps_torLabel (x.map (into M))

lemma reference_apply (x : Label R (J M)) (i j : Vec) :
    reference x i j =
      Label.lookup R (x.map fun a => algebraMap K0 R (ref (into M a) i j)) := rfl

variable [NeZero M]

lemma indicator_tor {x : Label R (J M)} {n : ℕ} (hn : 0 < n)
    (hx : ∀ p, n • x p = 0) {Q : Mat R} (h : Caps Q (tor M R x)) (y : J M) :
    indicator n (into M y) Q = Label.cell x y := by
  classical
  have hk p : n • (x.map (into M)) p = 0 := by
    rw [Label.map_apply, ← map_nsmul, hx, map_zero]
  rw [indicator_torLabel hn hk h]
  exact Label.germ_ext fun p => by
    simp only [Label.germ_cell, Label.map_apply, (into_injective M).eq_iff]

lemma reference_sum (x : Label R (J M)) (i j : Vec) :
    reference x i j = ∑ a, Label.cell x a * algebraMap K0 R (ref (into M a) i j) := by
  rw [reference_apply, Label.lookup_map _ _ (fun _ => Finset.mem_univ _)]

end J
end OAI.NumberTheory.Langlands.BlochKato.TP
