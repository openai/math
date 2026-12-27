module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Rows

/-!
# Raw local criteria

These criteria will follow from a tower of elliptic markings,
with local data at a noncusp value x. They involve the sheet S
(complete local ring with parameters q and w), and field-valued
points with coefficient/field maps. They are algebraic, with **no**
valuation requirements. Later we convert to disk/annulus charts.

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open Sheet Polynomial

/-- Branch equation in the ordinary case. -/
structure OrdForm (q : Nat.Primes) where
  f : Polynomial (Sheet q)
  monic : f.Monic
  degree : f.natDegree = q.val
  b : Sheet q
  A : Polynomial (Sheet q)
  shape : f = X^q.val + C (w q * b) + C (q.val : Sheet q) * A
  b_unit : center q b ≠ 0

/-- Supersingular line equation. -/
structure LineForm (q : Nat.Primes) where
  f : Polynomial (Sheet q)
  monic : f.Monic
  degree : f.natDegree = q.val + 1
  b : Sheet q
  A : Polynomial (Sheet q)
  shape : f = X^(q.val+1) + C (w q * b) * X + C (q.val : Sheet q) * A
  b_unit : center q b ≠ 0
  A_unit : center q (A.coeff 0) ≠ 0

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
variable {K : Type} [Field K]

/-- Over the image of S and the constants, y detects the point. -/
def Control (φ : L →+* K) (α : Sheet q →+* K) (y : K) : Prop :=
  ∀ g : K →+* K, g.comp α = α → Agrees (g.comp φ) φ →
    (g.comp φ = φ ↔ g y = y)

def Plain (t : L) (x : kq q) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (φ : L →+* K) (α : Sheet q →+* K),
    φ t = α (spot x) → Control φ α 0

def Ordinary (t : L) (x : kq q) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (φ : L →+* K) (α : Sheet q →+* K),
    φ t = α (spot x) →
    Control φ α 0 ∨ ∃ (d : OrdForm q) (y : K), d.f.eval₂ α y = 0 ∧ Control φ α y

/-- Detection by a line root. Plus a criterion for invariance of the
geometric annulus under a fourth-Frobenius operation: the transformed
point has key given by another line root. -/
structure LineKey (op : L →+* L) (φ : L →+* K) (α : Sheet q →+* K) where
  d : LineForm q
  y : K
  root : d.f.eval₂ α y = 0
  control : Control φ α y
  frob : ∀ g : K ≃+* K,
    g.toRingHom.comp α = α.comp (gal (Fq q ^ 4)) →
    Agrees (g.toRingHom.comp φ) (φ.comp op) →
    ∃ y', d.f.eval₂ α y' = 0 ∧ ∀ h : K →+* K, h.comp α = α → Agrees (h.comp φ) φ →
      h y = y' → g.toRingHom.comp (h.comp φ) = φ.comp op

structure Line (t : L) (x : kq q) (op : L →+* L) : Prop where
  fixed : Fq q ^ 4 • x = x
  key : ∀ {K : Type} [Field K] [IsAlgClosed K] (φ : L →+* K) (α : Sheet q →+* K),
    φ t = α (spot x) → Nonempty (LineKey op φ α)

/-- Full frame readout, detecting the point compatibly with specified
operations R (Galois or deck). -/
structure Frame (R : (L →+* L) → HQ q → Prop) (φ : L →+* K) (α : Sheet q →+* K) where
  d : LineForm q
  z : Row q → K
  injective : Function.Injective z
  zero : z 0 = 0
  root : ∀ {r}, r ≠ 0 → d.f.eval₂ α ((z r)^(q.val-1)) = 0
  aligned : ∀ (r) (a : ZMod q), a ≠ 0 → z (a • r) ^ (q.val-1) = z r ^ (q.val-1)
  integral : ∀ {O : Type} [CommRing O] [IsLocalRing O]
    (i : O →+* K), Function.Injective i → ∀ β : Sheet q →+* O, i.comp β = α →
    ∀ r s, (∃ x, i x = z r) → (∃ y, i y = z s) →
    ∃ e, z (r+s) = z r + z s + z r * z s * i e
  test : ∀ {W : Type} [Field W] [IsAlgClosed W] (i j : K →+* W) (op h),
    (R op h ∨ op = .id L ∧ h = 1) →
    i.comp α = j.comp α → Agrees (i.comp (φ.comp op)) (j.comp φ) →
    (i.comp (φ.comp op) = j.comp φ ↔ ∀ r, i (z (back h r)) = j (z r))

def Full (t : L) (x : kq q) (R : (L →+* L) → HQ q → Prop) : Prop :=
  ∀ {K : Type} [Field K] (φ : L →+* K) (α : Sheet q →+* K),
    φ t = α (spot x) → Nonempty (Frame R φ α)

namespace Frame

variable {R : (L →+* L) → HQ q → Prop} {φ : L →+* K} {α : Sheet q →+* K} (d : Frame R φ α)

lemma fixes_iff [IsAlgClosed K] (g : K →+* K)
    (hg : g.comp α = α) (hc : Agrees (g.comp φ) φ) :
    g.comp φ = φ ↔ ∀ r, g (d.z r) = d.z r := by
  simpa [back_one] using d.test g (.id K) (.id L) 1 (.inr ⟨rfl,rfl⟩) hg hc

/-- Fixing two readouts on different lines fixes the frame. -/
lemma fixes_pair (g : K →+* K) (hg : g.comp α = α) {r s : Row q}
    (hr : r ≠ 0) (hs : s ≠ 0) (hne : d.z r ^ (q.val-1) ≠ d.z s ^ (q.val-1))
    (hgr : g (d.z r) = d.z r) (hgs : g (d.z s) = d.z s) (t : Row q) :
    g (d.z t) = d.z t := by
  have hi (a : ZMod q) : s ≠ a • r := by
    rintro rfl
    exact hne (d.aligned r a (by rintro rfl; exact hs (zero_smul _ _))).symm
  let O := g.eqLocusField (.id K)
  let β : Sheet q →+* O := α.codRestrict O (fun x => DFunLike.congr_fun hg x)
  have add (x y : Row q) (hx : d.z x ∈ O) (hy : d.z y ∈ O) : d.z (x+y) ∈ O := by
    obtain ⟨e,he⟩ := d.integral O.subtype Subtype.val_injective β rfl x y
      ⟨⟨_,hx⟩,rfl⟩ ⟨⟨_,hy⟩,rfl⟩
    rw [he]
    exact O.add_mem (O.add_mem hx hy) (O.mul_mem (O.mul_mem hx hy) e.property)
  have smul (x : Row q) (hx : d.z x ∈ O) (n : ℕ) : d.z (n • x) ∈ O := by
    induction n with
    | zero => simp [d.zero]
    | succ n h => rw [succ_nsmul]; exact add _ _ h hx
  obtain ⟨a,b,rfl⟩ := row_span hr hi t
  exact add _ _ (smul _ hgr _) (smul _ hgs _)

open Finset

lemma card_indices : (univ.erase (0 : Row q)).card = (q.val + 1) * (q.val - 1) := by
  rw [card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card,row_card]
  generalize h : q.val = n
  have hn : n ≠ 0 := h ▸ q.2.ne_zero
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_sub_one,Nat.succ_eq_add_one,
    show (k+1)^2 = (k+1+1)*k+1 by ring,Nat.add_sub_cancel]

lemma eval_prod (x : K) :
    d.d.f.eval₂ α (x^(q.val-1)) = ∏ r ∈ univ.erase 0, (x - d.z r) := by
  have he : (d.d.f.map α).comp (X^(q.val-1)) = ∏ r ∈ univ.erase 0, (X - C (d.z r)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _))
      ((d.d.monic.map _).comp (monic_X_pow _) (by
        rw [natDegree_X_pow]; exact (Nat.sub_pos_of_lt q.2.one_lt).ne'))
    · apply prod_dvd_of_coprime
      · exact fun _ _ _ _ h => isCoprime_X_sub_C_of_isUnit_sub <|
          isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (d.injective.ne h))
      · intro r hr
        rw [dvd_iff_isRoot,IsRoot.def,eval_comp,eval_pow,eval_X, ← eval₂_eq_eval_map]
        exact d.root (mem_erase.mp hr).1
    · rw [natDegree_comp,d.d.monic.natDegree_map,d.d.degree,natDegree_X_pow,
          natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C,sum_const,card_indices,smul_eq_mul,mul_one,le_refl]
  simpa [Polynomial.eval_prod,eval₂_eq_eval_map] using congrArg (eval x) he

lemma root_row {x : K} (hx : d.d.f.eval₂ α (x^(q.val-1)) = 0) :
    ∃ r, r ≠ 0 ∧ d.z r = x := by
  rw [d.eval_prod, prod_eq_zero_iff] at hx
  obtain ⟨r,hr,he⟩ := hx
  exact ⟨r,(mem_erase.mp hr).1,(sub_eq_zero.mp he).symm⟩

end Frame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
