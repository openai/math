module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Palm
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic

/-!
# Tails and quantitative hypotheses for compact comparison

`Net` describes depth systems on short fans; `Net.Green` and `Net.Pressure`
state the required formal properties and Riemann–Roch bounds, respectively.
This is the interface for amplification in Synthetic II §15.

-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function

open scoped ENNReal
open Filter

variable {R : Type} [Ring R] {h : ℝ}

/-- Restrict a system to submodules. -/
abbrev Sys.sub {U : Type} [Preorder U] (X : Sys R U)
    (S : ∀ D, Submodule R (X.val D))
    (hs : ∀ {A B} (h : A ≤ B), Set.MapsTo (X.res h) (S B) (S A)) :
    Sys R U where
  val D := Ob.of R (S D)
  res h := (X.res h).restrict (hs h)
  res_self x := Subtype.ext (X.res_self x.val)
  res_res a b x := Subtype.ext (X.res_res a b x.val)

abbrev Sys.Hom.ker {U : Type} [Preorder U] {X Y : Sys R U} (f : X.Hom Y) :
    Sys R U :=
  X.sub (fun D ↦ (f.app D).ker) (fun {_ _} h _ hx ↦ by
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
    rw [f.map_res, hx, map_zero])

abbrev Sys.pi {U ι : Type} [Preorder U] (X : ι → Sys R U) : Sys R U where
  val A := Ob.of R (∀ i, (X i).val A)
  res h := LinearMap.pi (fun i ↦ ((X i).res h).comp (LinearMap.proj i))
  res_self x := funext fun i ↦ (X i).res_self (x i)
  res_res a b x := funext fun i ↦ (X i).res_res a b (x i)

/-- A descending filtration by depth, preserved by restriction along arrows
that don't change the root. -/
structure Vault (X : Germ R h) where
  tail (D : ShortFan h) (t : ℝ) : Submodule R (X.val D)
  anti (D) : Antitone (tail D)
  fixed {A B} (p : A ≤ B) (e : A.val.root = B.val.root) (t : ℝ) :
    Set.MapsTo (X.res p) (tail B t) (tail A t)

namespace Vault

variable {X : Germ R h}

structure Key (V : Vault X) where
  fan : ShortFan h
  depth : ℝ

variable (V : Vault X)

def Keeps {A B : ShortFan h} (p : A ≤ B) (source target : ℝ) :=
  Set.MapsTo (X.res p) (V.tail B source) (V.tail A target)

instance : Preorder V.Key where
  le a b := ∃ p : a.fan ≤ b.fan, V.Keeps p b.depth a.depth
  le_refl a := ⟨le_rfl, V.fixed _ rfl _⟩
  le_trans a b c := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p.trans q, fun x hx ↦ ?_⟩
    rw [← X.res_res p q]
    exact hp (hq hx)

lemma mono : Monotone (fun A : V.Key ↦ A.fan) :=
  fun _ _ h ↦ by obtain ⟨p,-⟩ := h; exact p

abbrev slot : Sys R V.Key :=
  (X.reindex _ V.mono).sub (fun a ↦ V.tail a.fan a.depth)
    (fun h ↦ by obtain ⟨_,e⟩ := h; exact e)

lemma slot_res {a b : V.Key} (p : a ≤ b) (x) :
    (V.slot.res p x).val = X.res (V.mono p) x.val := rfl

abbrev pay : V.slot.Hom (X.reindex _ V.mono) where
  app _ := Submodule.subtype _
  map_res _ _ := rfl

/-- Insertion cube as a scene for the tail system at constant depth. -/
abbrev ins (D : Fan) (I : Finset ℕ) (hd : D.Short h) (t : ℝ) : Strip V.Key ℕ where
  live := (D.ins I).live
  area s hs := ⟨(D.insShort I hd).area s hs, t⟩
  mid := (D.ins I).mid
  anti a b c := ⟨(D.insShort I hd).anti a b c, V.fixed ((D.insShort I hd).anti a b c) rfl _⟩

/-- All changes of root with the old root now carrying a leaf window of
height ≤u and support in [d−u,d+u] preserve the indicated depths. -/
def Guard (u d source target : ℝ) : Prop :=
  ∀ {A B : ShortFan h} (p : A ≤ B), A.val.root ≠ B.val.root →
    (∀ x, (A.val.win B.val.root) x ≤ u) →
    (∀ x, 0 < (A.val.win B.val.root) x → |x - d| ≤ u) →
    V.Keeps p source target

/-- Uniformity properties used for extending depth cutoffs. -/
structure Deep (b : ℕ → ℝ) : Prop where
  inserts (D : Fan) (hd : D.Short h) (I) (hi : I ⊆ D.leaves)
    (hm : ∀ i ∈ I, b i < (D.win i).mass) (t) (i : ℤ) (hi' : i < I.card) :
    Subsingleton ((V.slot.cell (V.ins D I hd t)).total.H i)
  forward (u : ℝ) (hu : 0 < u) (source : ℝ) : ∃ target, V.Guard u 0 source target
  backward (u : ℝ) (hu : 0 < u) (target : ℝ) : ∃ source, V.Guard u 0 source target
  lift (u : ℝ) (hu : 0 < u) : ∃ source, ∀ target, ∀ᶠ d in atTop, V.Guard u d source target

end Vault

/-- Regional Laurent contributions to the compact cohomology input,
on short fans. Depths are plain real numbers, positive or negative. -/
structure Net (R : Type) [Ring R] (h : ℝ) (ι : Type) where
  P : Germ R h
  L (i : ι) : Germ R h
  pay (i) : (L i).Hom P
  vault (i) : Vault (L i)

namespace Net

variable {ι : Type}

structure Key (N : Net R h ι) where
  fan : ShortFan h
  depth : ι → ℝ

variable (N : Net R h ι)

abbrev atKey (i : ι) (a : N.Key) : (N.vault i).Key := ⟨a.fan, a.depth i⟩

instance : Preorder N.Key where
  le a b := a.fan ≤ b.fan ∧ ∀ i, N.atKey i a ≤ N.atKey i b
  le_refl _ := ⟨le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ p q := ⟨p.1.trans q.1, fun i ↦ (p.2 i).trans (q.2 i)⟩

lemma mono : Monotone (fun A : N.Key ↦ A.fan) := fun _ _ h ↦ h.1

abbrev slot : Sys R N.Key :=
  Sys.pi fun i ↦ (N.vault i).slot.reindex (N.atKey i) (fun _ _ h ↦ h.2 i)

lemma slot_res {a b : N.Key} (p : a ≤ b) (x) (i) :
    (N.slot.res p x i).val = (N.L i).res (N.mono p) (x i).val := rfl

variable [Fintype ι]

def collect : N.slot.Hom (N.P.reindex _ N.mono) where
  app a := ∑ i, ((N.pay i).app a.fan).comp
    (((N.vault i).pay.app (N.atKey i a)).comp (LinearMap.proj i))
  map_res p x := by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ (N.pay i).map_res (N.mono p) (x i).1)

lemma collect_apply (a : N.Key) (x : N.slot.val a) :
    N.collect.app a x = ∑ i, (N.pay i).app a.fan (x i).1 := by
  rw [collect, LinearMap.sum_apply]
  rfl

abbrev ins (D : Fan) (I : Finset ℕ) (hd : D.Short h) (t : ι → ℝ) : Strip N.Key ℕ where
  live := (D.ins I).live
  area s hs := ⟨(D.insShort I hd).area s hs, t⟩
  mid := (D.ins I).mid
  anti a b c := ⟨(D.insShort I hd).anti a b c,
    fun i ↦ (((N.vault i).ins D I hd (t i)).anti a b c)⟩

/-- Short-fan model agrees with the systems used on the full complexity of areas. -/
structure Model (P : Sys R Area) (L : ι → Sys R Area) (pay : ∀ i, (L i).Hom P) where
  pl : (P.germ h).Hom N.P
  ll (i : ι) : ((L i).germ h).Hom (N.L i)
  pl_bij (D) : Bijective (pl.app D)
  ll_bij (i) (D) : Bijective ((ll i).app D)
  comm (i) (D : ShortFan h) (x) :
    pl.app D (((pay i).germ h).app D x) = (N.pay i).app D ((ll i).app D x)

variable {E : Point}

/-- Pointwise finiteness and separation axioms used in addition to
`Palm` on P and each L. -/
structure Green (N : Net E.R h ι) (b : ℕ → ℝ) : Prop where
  deep (i : ι) : (N.vault i).Deep b
  stone (D) : E.Stone (N.P.val D)
  tailStone (i D t) : E.Stone ((N.vault i).tail D t)
  finite (a : N.Key) :
    E.length (N.P.val a.fan ⧸ (N.collect.app a).range) ≠ ⊤
  injective (D) : ∃ t, Injective (N.collect.app ⟨D, t⟩)
  separated (i D) : (⨅ t, (N.vault i).tail D t) = ⊥

/-- Bound supplied by star Riemann–Roch, used only for amplification.
`A w a` means that w has an allowance of size a at both ends. -/
structure Pressure (N : Net E.R h ι) (b : ℕ → ℝ)
    (m : ℕ → ℝ) (A : Win → ℝ → Prop) : Prop where
  -- surjective from sufficiently large pole stages
  surj (w : Win) (k : ℕ) : ∃ K : ℝ, ∀ (D : Fan) (hd : D.Short h),
    D.leaves.card = k → (∀ i ∈ D.leaves, D.win i = w) →
    (∀ i ∈ D.face, b i ≤ 1) → ∀ (t : ι → ℝ), (∑ i, t i) ≤ -K →
    Surjective (N.collect.app ⟨⟨D,hd⟩, t⟩)
  -- upper bound for top cohomology of the kernel on the whole insertion cube
  bound (w : Win) (k : ℕ) (hk : 3 ≤ k) (mass : w.mass = 1)
      (a : ℝ) (pos : 0 < a) (small : a ≤ 1) (ha : A w a) :
    ∃ K : ℝ, ∀ (t : ι → ℝ), (∑ i, t i) ≤ -K →
      ∃ δ C : ℝ, 0 < δ ∧ ∀ (γ : ℝ), 0 < γ → γ < δ →
        ∀ (D : Fan) (hd : D.Short h), D.leaves.card = k →
          (∀ i ∈ D.leaves, D.win i = w) →
          b D.root ≤ 1 → (∀ i ∈ D.leaves, b i = 1-γ) →
          E.length ((N.collect.ker.cell (N.ins D D.leaves hd t)).total.H k) ≤
            ENNReal.ofReal ((C * γ^k + m k * a^2 * γ^(k-1)) /
              (b D.root * (1-γ)^k))

end Net

/-- Passive widths preloaded on infinitely many axes. -/
def Stock (b : ℕ → ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → r ≤ 1 → Set.Infinite {i | b i = r}

/-- Allowance hypothesis used to pick a window. -/
def Thin (A : Win → ℝ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (w : Win) (U L a : ℝ), w.mass = 1 ∧
    1 ≤ U ∧ (∀ x, 0 < w x → |x| ≤ U) ∧
    0 ≤ L ∧ (∀ x y, |w x - w y| ≤ L * |x - y|) ∧
    0 < a ∧ a ≤ 1 ∧ A w a ∧ U * (L + Real.exp U) * a ≤ δ

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
