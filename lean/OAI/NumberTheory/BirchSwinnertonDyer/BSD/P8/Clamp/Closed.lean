module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.StepDown.StepDown
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Omega
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Prices


set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P8.Clamp
open Depth Lv StepDown P3 Paired Vol Det

variable {P : Probe} [P.Saturated] {r : ℝ} {X Y Z : LSeries (Ban ℂ P) r}

def Static (f : X ⟶ Y) : Prop :=
  f.series = Formal.const (f.series 0)

/-- Closed subspace. -/
abbrev Sub (X : LSeries (Ban ℂ P) r) := X.base.Space

abbrev sub (V : Sub X) : LSeries (Ban ℂ P) r := LSeries.of V.obj

def incl (V : Sub X) : sub V ⟶ X :=
  LSeries.const (.of_ocost_zero V.ocost_ι)

lemma incl_series (V : Sub X) : (incl V).series = Formal.const V.ι := rfl

lemma mono_static {f : X ⟶ Y} {b : X.base ⟶ Y.base} (hf : f.series = Formal.const b) [Mono b] :
    Mono f := by
  constructor
  intro Z g h e
  have s := congrArg LSeries.Hom.series e
  rw [LSeries.comp_series, LSeries.comp_series, hf] at s
  exact LSeries.ext <| funext fun i => by
    rw [← cancel_mono b, ← Formal.comp_const_apply, ← Formal.comp_const_apply, s]

instance (V : Sub X) : Mono (incl V) :=
  mono_static (incl_series V)

def fixed (f : X ⟶ Y) : Sub X := Ban.ker (f.series 0)

namespace Static
variable {f : X ⟶ Y}

lemma le {V : Sub X} (e : incl V ≫ f = 0) : V ≤ fixed f := by
  apply Ban.le_ker_iff.mpr
  rw [← Formal.const_comp_apply, ← incl_series, ← LSeries.comp_series, e]
  rfl

lemma killed (hf : Static f) {V : Sub X} (h : V = fixed f) : incl V ≫ f = 0 := by
  subst V
  apply LSeries.ext
  rw [LSeries.comp_series, incl_series, hf, ← Formal.const_comp]
  rw [show (fixed f).ι ≫ _ = 0 from Ban.ker_ι_comp _, Formal.const_zero, LSeries.zero_series]

lemma lift (hf : Static f) {V : Sub X} (h : V = fixed f) (g : Z ⟶ X) (e : g ≫ f = 0) :
    ∃ k, k ≫ incl V = g := by
  subst V
  have z (i) : g.series i ≫ f.series 0 = 0 := by
    rw [← Formal.comp_const_apply, ← hf, ← LSeries.comp_series, e]
    rfl
  refine ⟨⟨fun i => Ban.kerLift _ _ (z i), g.isLocal.of_ocost_le fun _ _ =>
    (Ban.ocost_kerLift ..).le⟩, LSeries.ext ?_⟩
  rw [LSeries.comp_series, incl_series]
  exact funext fun i => (Formal.comp_const_apply ..).trans (Ban.kerLift_ι _ _ (z i))

end Static

lemma lSums : HasBinaryBiproducts (LSeries (Ban ℂ P) r) :=
  ⟨fun X Y => ((entireSum X.base Y.base).image (onDisk _ r)).hasBinaryBiproduct⟩

section
variable {V : Sub X} {W : Sub Y}

def Saves {A B C D : Ban ℂ P} (g : C ⟶ D) (f : A ⟶ B) : Prop :=
  ∀ (c : ℂ) (t : ℝ), ocost (c • g) t ≤ ocost (c • f) t ∧
    omegaCost (c • g) t ≤ omegaCost (c • f) t

lemma saves {f : X.base ⟶ Y.base} {g : V.obj ⟶ W.obj} (h : V.ι ≫ f = g ≫ W.ι) :
    Saves g f := by
  intro c t
  have o (t : ℝ) : ocost (c • g) t ≤ ocost (c • f) t := by
    rw [← W.ocost_comp_ι, Linear.smul_comp, ← h, ← Linear.comp_smul]
    exact V.ocost_ι_comp ..
  exact ⟨o t, dyadicSum_mono fun _ _ => o _⟩

def Cheaper (g : sub V ⟶ sub W) (f : X ⟶ Y) : Prop :=
  (∀ n, Saves (g.series n) (f.series n)) ∧
    ∀ z : ℂ, ‖z‖ ≤ r → Saves (Formal.eval g.series z) (Formal.eval f.series z)

lemma cheaper {g : sub V ⟶ sub W} {f : X ⟶ Y}
    (h : incl V ≫ f = g ≫ incl W) : Cheaper g f := by
  have e := congrArg LSeries.Hom.series h
  rw [LSeries.comp_series, LSeries.comp_series] at e
  constructor
  · intro n
    apply saves
    rw [← Formal.const_comp_apply, ← incl_series, e, incl_series, Formal.comp_const_apply]
  · intro z hz
    apply saves
    have hz' := congrArg (Formal.eval · z) e
    dsimp only at hz'
    rwa [(incl V).isLocal.eval_comp f.isLocal hz, g.isLocal.eval_comp (incl W).isLocal hz,
      incl_series, incl_series, Formal.eval_const, Formal.eval_const] at hz'

end

variable {I : Type*} [AddCommGroup I] [One I]
  {A L G : Pair (LSeries (Ban ℂ P) r) I}

/-- Restriction of A to closed lanes. -/
structure Window (A : Pair (LSeries (Ban ℂ P) r) I) where
  V : ∀ n, Sub (A.R n)
  blocks : Blocks (fun n => sub (V n))
  inter : Paired.Inter blocks A.blocks (fun n => incl (V n))

namespace Window
variable (W : Window A)

abbrev K : Pair (LSeries (Ban ℂ P) r) I :=
  ⟨_, _, A.isDiff.of_mono W.inter⟩
def j : W.K ⟶ A := ⟨_, W.inter⟩

lemma costs (t n) : Cheaper (δ W.K t n) (δ A t n) :=
  cheaper (δ_comm W.j t n)

lemma unique {W W' : Window A} (e : ∀ n, W.V n = W'.V n) : W = W' := by
  obtain ⟨V,x,h⟩ := W
  obtain ⟨V',x',h'⟩ := W'
  cases (show V = V' from funext e)
  congr
  apply Blocks.get_ext
  intro t n
  rw [← cancel_mono (incl (V _)), ← h.get, ← h'.get]

instance (n) : Mono (W.j.f n) := inferInstanceAs (Mono (incl (W.V n)))

open Germ

abbrev pull {D E : Disk} {A : Pair (LSeries (Ban ℂ P) E.r) I}
    (W : Window A) (g : Travel D E) :
    Window (A.map (g.substitute _)) where
  V := W.V
  blocks := W.blocks.map (g.substitute _)
  inter := by
    refine Paired.Inter.of_get fun t n => ?_
    let V (n) : Sub ((A.map (g.substitute _)).R n) := W.V n
    have h (n) : (g.substitute _).map (incl (W.V n)) = incl (V n) :=
      LSeries.ext (g.pull_const _)
    rw [← h, ← h]
    exact (W.inter.map _).get ..

end Window

lemma window {f : A ⟶ G} (hf : ∀ n, Static (f.f n)) :
    ∃ W : Window A, ∀ n, W.V n = fixed (f.f n) := by
  let V (n) := fixed (f.f n)
  have h (t : Tag) (n) : ∃ k : sub (V n) ⟶ sub (V (t.dst n)),
      k ≫ incl (V _) = incl (V _) ≫ A.blocks.get t n := by
    apply (hf _).lift rfl
    rw [assoc, ← f.comm.get, ← assoc, (hf n).killed rfl, zero_comp]
  choose k hk using h
  exact ⟨⟨V, Blocks.of k, Paired.Inter.of_get fun t n =>
    by rw [Blocks.of_apply, hk]⟩, fun _ => rfl⟩

/-- Action on lowering, fixed-point test, compatibility. -/
structure Pattern (W : Window A) (i : L ⟶ A) (v : A ⟶ G) where
  mono (n) : Mono (v.f n)
  test : A ⟶ G
  static (n) : Static (test.f n)
  fix (n) : W.V n = fixed (test.f n)
  b : L ⟶ A
  zero (n) : b.f n ≫ test.f n = 0
  agree (n) : b.f n ≫ v.f n = i.f n ≫ (v.f n - test.f n)

namespace Pattern

variable {W W' : Window A} {i : L ⟶ A} {v : A ⟶ G} (p : Pattern W i v)

lemma lifts : ∃ B : L ⟶ W.K, ∀ n, B.f n ≫ W.j.f n = p.b.f n := by
  have h (n) : ∃ k, k ≫ W.j.f n = p.b.f n :=
    (p.static n).lift (p.fix n) _ (p.zero n)
  choose k hk using h
  refine ⟨⟨k, Paired.Inter.of_get ?_⟩, hk⟩
  intro t n
  rw [← cancel_mono (W.j.f _), assoc, ← W.j.comm.get, ← assoc, hk, assoc, hk, p.b.comm.get]

def B := p.lifts.choose
lemma B_j (n) : p.B.f n ≫ W.j.f n = p.b.f n := p.lifts.choose_spec n
lemma B_comp : p.B ≫ W.j = p.b := by
  ext n : 1
  exact p.B_j n

variable (d : Down i)

@[reassoc]
private lemma through (t n) :
    W.j.f n ≫ d.d t n ≫ p.b.f _ = W.j.f n ≫ d.d t n ≫ i.f _ := by
  have := p.mono (t.dst n)
  rw [← cancel_mono (v.f _), assoc, assoc, p.agree]
  rw [← assoc (d.d ..), d.high, Preadditive.comp_sub, Preadditive.comp_sub,
    ← δ_comm p.test, ← assoc (W.j.f n) (p.test.f n)]
  rw [show W.j.f n ≫ _ = 0 from (p.static n).killed (p.fix n),
    zero_comp, sub_zero, assoc]

lemma core : d.Core W.j p.B := by
  intro t n
  rw [← cancel_mono (W.j.f _), assoc, assoc, B_j, p.through, d.high, δ_comm]

attribute [local instance] lSums

lemma orthogonal (q : Pattern W' i v)
    (h : ∀ n, p.b.f n ≫ (v.f n - q.test.f n) = 0) :
    (Pair.complexFunctor _ I).map W.j ≫ d.u q.B = 0 := by
  apply d.orthogonal
  intro t n
  rw [← cancel_mono (W'.j.f _), assoc, assoc, B_j, zero_comp]
  have := p.mono (t.dst n)
  rw [← cancel_mono (v.f _), assoc, assoc, q.agree, ← p.through_assoc, h]
  rw [zero_comp, comp_zero, comp_zero]

end Pattern

attribute [local instance] lSums

variable {N : Type*} [Fintype N]

local notation "𝖢" => Pair.complexFunctor (LSeries (Ban ℂ P) r) I

/-- Homotopy splitting with given inclusions (matrix formulation; composites
exactly x, hence homotopic to 1). -/
def Split (W : N → Window A) : Prop :=
  ∃ u : ∀ n, (𝖢).obj A ⟶ (𝖢).obj (W n).K,
    (∀ n, (𝖢).map (W n).j ≫ u n = x (W n).K) ∧
    (∀ n m, n ≠ m → (𝖢).map (W n).j ≫ u m = 0) ∧
    ∑ n, u n ≫ (𝖢).map (W n).j = x A

lemma split {W : N → Window A} {i : L ⟶ A} {v : A ⟶ G}
    (d : Down i) (p : ∀ n, Pattern (W n) i v)
    (orth : ∀ n m, n ≠ m → ∀ k, (p n).b.f k ≫ (v.f k - (p m).test.f k) = 0)
    (total : ∑ n, (p n).b = i) :
    Split W := by
  refine ⟨fun n => d.u (p n).B, fun n => d.center ((p n).core d),
    fun n m h => (p n).orthogonal d _ (orth n m h), d.total _ _ ?_⟩
  simp only [Pattern.B_comp, total]


/-! Schedules for the two auxiliary pairs in which we'll arrange
restriction: we may nudge rates up or down without ruining the strict
inequalities. No uniform bounds required. -/

lemma weaken {ρ : Power} {a b c d : Speed} {l : Label}
    (h : Fits ρ b c l) (hab : a ≤ b) (hcd : c ≤ d) : Fits ρ a d l :=
  ⟨(mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ b from hab) (Real.exp_pos _).le).trans_lt
    (h.1.trans_le hcd),
   fun hρ => (mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ b from hab) l.pos.le).trans_lt (h.2 hρ)⟩

open Filter Topology
local instance : OrderTopology Speed :=
  inferInstanceAs (OrderTopology (Set.Ioi (0 : ℝ)))

lemma upper {ρ : Power} {s : I → Speed} {l : Tag → I → Label}
    (h : ∀ t n, Fits ρ (s n) (s (t.dst n)) (l t n)) :
    ∃ v : I → Speed, (∀ n, s n < v n) ∧
      ∀ t n, Fits ρ (v n) (s (t.dst n)) (l t n) := by
  suffices ∀ n, ∃ v, s n < v ∧ ∀ t, Fits ρ v (s (t.dst n)) (l t n) by
    choose v hv h using this
    exact ⟨v,hv,fun t n => h n t⟩
  intro n
  have P : ∀ᶠ v : Speed in 𝓝 (s n), ∀ t, Fits ρ v (s (t.dst n)) (l t n) := by
    refine eventually_all.mpr fun t => ?_
    have e (x y : ℝ) (h : (s n : ℝ) * x < y) :
        ∀ᶠ v : Speed in 𝓝 (s n), (v : ℝ)*x < y :=
      (continuous_subtype_val.mul continuous_const).continuousAt.eventually (gt_mem_nhds h)
    exact (e _ _ (h t n).1).and (eventually_all.mpr fun hρ => e _ _ ((h t n).2 hρ))
  have R : ∀ᶠ v in 𝓝[>] (s n), s n < v := self_mem_nhdsWithin
  exact (R.and (P.filter_mono nhdsWithin_le_nhds)).exists

lemma lower {ρ : Power} {s : I → Speed} {l : Tag → I → Label}
    (h : ∀ t n, Fits ρ (s n) (s (t.dst n)) (l t n)) :
    ∃ u : I → Speed, (∀ n, u n < s n) ∧
      ∀ t n, Fits ρ (s n) (u (t.dst n)) (l t n) := by
  let src (t : Tag) (n : I) := n - t.dst 0
  have left t n : src t (t.dst n) = n := by cases t <;> simp [src, add_assoc]
  have right (t : Tag) n : t.dst (src t n) = n := by cases t <;> simp [src, add_assoc]
  suffices ∀ n, ∃ u, u < s n ∧ ∀ t, Fits ρ (s (src t n)) u (l t (src t n)) by
    choose u hu h using this
    exact ⟨u,hu,fun t n => by simpa only [left] using h (t.dst n) t⟩
  intro n
  have P : ∀ᶠ u in 𝓝 (s n), ∀ t, Fits ρ (s (src t n)) u (l t (src t n)) := by
    refine eventually_all.mpr fun t => ?_
    have k := h t (src t n)
    rw [right] at k
    exact (continuous_subtype_val.continuousAt.eventually (lt_mem_nhds k.1)).mono
      fun _ b => ⟨b,k.2⟩
  have L : ∀ᶠ u in 𝓝[<] (s n), u < s n := self_mem_nhdsWithin
  exact (L.and (P.filter_mono nhdsWithin_le_nhds)).exists

end BSD.P8.Clamp

end OAI.NumberTheory.BirchSwinnertonDyer
