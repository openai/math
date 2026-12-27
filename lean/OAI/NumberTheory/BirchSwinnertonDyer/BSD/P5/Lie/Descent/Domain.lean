module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Digits

/-!

# Rational domain of a matrix at one place

The rational input vectors on which its value is also rational.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat
open scoped ENNReal

variable {r : Realization} {p : Nat.Primes} {i j : Type} {U : r.sat.C}

lemma A_inj {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun x : A r p i U => n • x) := by
  have : IsIso (n • 𝟙 (r.W.adic p)) := by
    simpa [Scalars.natCast] using (r.W.padicScalars p).isIso
      (isUnit_iff_ne_zero.mpr (show (n:ℚ_[p]) ≠ 0 by exact_mod_cast hn.ne'))
  intro x y h
  exact funext fun a => injective (n • 𝟙 _) (congrFun h a)

lemma Q_surj {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun x : Q r i U => n • x) := by
  have : IsIso (n • 𝟙 r.W.generic) :=
    (Frac.isLocal_none_iff _).mp (Frac.isLocal_obj _ _) n hn
  intro x
  choose y hy using fun a => surjective (n • 𝟙 _) (x a)
  exact ⟨y,funext hy⟩

variable [Finite j]

def domain (m : Matrix i j (r.F p)) : (Q r j).Part :=
  (Part.image ⊤ (ad r p i)).preimage (ad r p j ≫ vfin m)

lemma domain_iff (m : Matrix i j (r.F p)) (y : Q r j U) :
    domain m y ↔ ∃ x, ad r p i x = vfin m (ad r p j y) := by
  simp [domain,Part.image_apply_of_mono]

lemma domain_rational (m : Matrix i j (r.F p)) : Rational (domain m) where
  group := (Part.IsGroup.top.image _).preimage _
  sat {U y n} hn hy := by
    obtain ⟨x,hx⟩ := (domain_iff ..).mp hy
    obtain ⟨z,rfl⟩ := Q_surj hn x
    rw [PreAb.Hom.app_nsmul,PreAb.Hom.app_nsmul,PreAb.Hom.app_nsmul] at hx
    exact (domain_iff ..).mpr ⟨z,A_inj hn hx⟩

def Returns (m : Matrix i j (r.F p)) :=
  ∃ f : Q r j ⟶ Q r i, f ≫ ad r p i = ad r p j ≫ vfin m

lemma returns_iff (m : Matrix i j (r.F p)) :
    Returns m ↔ ⊤ ≤ domain m := by
  constructor
  · rintro ⟨f,hf⟩ U y _
    exact (domain_iff ..).mpr ⟨_, congr_apply hf y⟩
  · intro h
    exact lift_mono_exists _ _ (fun y => (domain_iff ..).mp (h (Part.top_apply y)))

/-- Commutative square at one entry. -/
def Sends (m : r.F p) (f : r.W.generic ⟶ r.W.generic) :=
  f ≫ r.W.toAdic p = r.W.toAdic p ≫ (r.fc p m).coeHom

lemma sends_entries {m : Matrix i j (r.F p)} {f}
    (hf : f ≫ ad r p i = ad r p j ≫ vfin m) (a b) :
    Sends (m a b) (basis _ b ≫ f ≫ coord _ a) := by
  unfold Sends
  unfold ad at hf
  rw [Category.assoc,Category.assoc,← vecMap_coord,← Category.assoc f,hf]
  rw [Category.assoc,basis_vecMap_assoc,vfin_ext]

lemma returns_entries (m : Matrix i j (r.F p)) :
    Returns m ↔ ∀ a b, ∃ f, Sends (m a b) f := by
  constructor
  · rintro ⟨f,hf⟩ a b
    exact ⟨_, sends_entries hf a b⟩
  · intro h
    choose f hf using h
    exact ⟨vecMat (Matrix.of fun a b => End.coeEnd (f a b)),vecMat_vecMap _ hf⟩

lemma Returns.transpose [Finite i] {m : Matrix i j (r.F p)} (h : Returns m) :
    Returns m.transpose :=
  (returns_entries _).mpr (fun a b => (returns_entries _).mp h b a)

lemma returns_map (p : Nat.Primes) (m : Matrix i j r.AQ) : Returns (m.map (r.af p)) :=
  ⟨_,rat_ad ..⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
