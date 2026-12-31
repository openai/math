module

public import OAI.NumberTheory.Langlands.Bose.Clip
public import OAI.NumberTheory.Langlands.Bose.Reads
import OAI.NumberTheory.Langlands.Bose.Route.TwoRoutes

/-! # Mask increments and exposure -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology


theorem Gap.cut {f g h} (k : Gap f g) (l : Gap (f ⊓ g) h) (b) :
    excess b f (h ⊓ g) = excess b f g + excess b (f ⊓ g) h := by
  rw [excess, excess, excess, ← integral_add (k.int b) (l.int b)]
  congr 1; ext z
  simp only [delta, Pi.inf_apply]
  grind

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {σ : Stage Space K} {s : Back Space K A} {x : Sheet Space A} {y : A}

namespace Mask

open MvPolynomial

private theorem two (hd : σ.Euclidean)
    {C₁ C₂ : Route} (h : C₁.Has σ s x y) (g : C₂.Has σ s x y)
    {m : Mask Space} (v : m.Valid) (hl : m.profile 0 < (C₁.prof ⊔ C₂.prof) 0) :
    bill σ.p s (x * m.sheet σ.b y) ≤
      bill σ.p s x + ↑(excess σ.b m.profile (C₁.prof ⊔ C₂.prof)) := by
  induction m generalizing C₁ C₂ A with
  | base c =>
    rw [fan, profile_base, ← c.prof_fan]
    exact (Route.two hd h g (by rwa [c.prof_fan])).le
  | clip m c ih =>
    have gap : Gap (m.profile ⊓ c.fan.prof) (C₁.prof ⊔ C₂.prof) := by
      rw [c.prof_fan]
      exact ⟨m.pl.min c.pl, C₁.pl.max C₂.pl, hl⟩
    rw [clip_zero v] at hl
    have ⟨vm, _, k⟩ := valid_clip.mp v
    let D := Route.single c.fan
    have dx : D.Has σ (c.root.extend σ.b s)
        (x.map C * c.fan.sheet σ.b (X ())) (X ()) :=
      .single (Covers.self.left _)
    have push : Push σ s x (c.root.extend σ.b s)
        (x.map C * c.fan.sheet σ.b (X ())) (Roots.lift K A Unit) := c.root.push.right _
    specialize ih ((push.has h).add dx) ((push.has g).add dx) vm
    rw [Route.prof_add, Route.prof_add, Route.prof_single,
      ← inf_sup_right] at ih
    rw [clip_bill]
    refine (add_le_add (ih (lt_min hl v.gap.lt)) le_rfl).trans ?_
    rw [k.peak.bill _ _ _ hd, v.normer, v.gap.cut gap, c.prof_fan,
      add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
    gcongr
    change _ ≤ excess _ (m.profile ⊓ c.profile) _
    linarith

end Mask

abbrev Read (σ : Stage Space K) := @Reads K A _ _ _ σ.p σ.b

theorem Route.Has.pair (hd : σ.Euclidean)
    {C D : Route} (h : C.Has σ s x y) (g : D.Has σ s x y) :
    Read σ s x y (C.prof ⊔ D.prof) := by
  refine ⟨C.pl.max D.pl, fun m v hl z => ?_⟩
  rw [mul_right_comm x]
  exact Mask.two hd (h.right z) (g.right z) v hl

theorem Route.Has.read (hd : σ.Euclidean) {C : Route} (h : C.Has σ s x y) :
    Read σ s x y C.prof := by simpa using h.pair hd h

theorem Covers.read (hd : σ.Euclidean) {F} (h : Covers σ s x y F) :
    Read σ s x y F.prof := by simpa using (Route.Has.single h).read hd

theorem Taps.read (hd : σ.Euclidean) {a} (h : Taps σ s x y a) :
    Read σ s x y (aff a) := by simpa using (Covers.single h).read hd

variable {B : Type} [CommRing B] [Algebra K B]
  {t : Back Space K B} {z : Sheet Space B} {φ : A →ₐ[K] B}
  {f g : Space → ℝ}

theorem Mask.map_alg (m : Mask Space) (b) (y) (φ : A →ₐ[K] B) :
    (m.sheet b y).map φ = m.sheet b (φ y) :=
  m.map_sheet b y φ.toRingHom

theorem Push.read (h : Push σ s x t z φ) (k : Read σ s x y f) :
    Read σ t z (φ y) f := by
  refine ⟨k.pl, fun m v l => ?_⟩
  rw [← m.map_alg]
  exact h (k.pays m v l)

theorem Pull.read (h : Pull σ s x t z φ) (k : Read σ t z (φ y) f) :
    Read σ s x y f := by
  refine ⟨k.pl, fun m v l => h ?_⟩
  rw [m.map_alg]
  exact k.pays m v l

theorem Mask.read (hd : σ.Euclidean) (m : Mask Space) :
    Read σ s (m.sheet σ.b y) y m.profile := by
  obtain ⟨_, _, _, _, _, _, _, p, k⟩ := m.unpack σ s 1 y
  simpa using p.read (k.read hd)

theorem Read.pay (h : Read σ s x y f)
    {m : Mask Space} (v : m.Valid) (l : m.profile 0 < f 0) :
    Pays σ.p s x (m.sheet σ.b y) (excess σ.b m.profile f) :=
  h.pays m v l

theorem Read.mono (h : Read σ s x y f) (hg : IsPL g) (le : g ≤ f) :
    Read σ s x y g := by
  refine ⟨hg, fun m v l => ?_⟩
  have l' := l.trans_le (le _)
  exact (h.pay v l').mono
    (excess_le _ ⟨m.pl, h.pl, l'⟩ ⟨m.pl, hg, l⟩ (delta_le le_rfl le))

theorem Read.limit (hf : IsPL f)
    (h : ∀ ε, 0 < ε → Read σ s x y (fun z => f z - ε)) :
    Read σ s x y f := by
  refine ⟨hf, fun m v l => ?_⟩
  have g : Gap m.profile f := ⟨m.pl, hf, l⟩
  exact g.pays (fun ε e d => (h ε e).pay v (g.relax d).lt)

theorem Fan.clause (F : Fan Space) :
    ∃ c : Clause Space, c.profile = F.prof ∧
      ∀ {B} [CommRing B] b (y : B), (Mask.base c).sheet b y = F.sheet b y := by
  let e := (Fintype.equivFin F.I).symm
  obtain ⟨c, k⟩ : ∃ c : Clause Space, c.endpoints = List.ofFn (fun i => F.e (e i)) := by
    cases l : List.ofFn _ with
    | nil =>
      have := congrArg List.length l
      simp at this
    | cons a t => exact ⟨⟨a, t⟩, rfl⟩
  refine ⟨c, ?_, ?_⟩
  · ext z
    obtain ⟨i, h⟩ := F.exists_index z
    refine le_antisymm (Clause.profile_le ?_) (h.le.trans (c.le_profile ?_ z))
    · rw [k]
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact Fan.le_prof (F.mem _) _
    · rw [k, List.mem_ofFn]
      exact ⟨e.symm i, by simp⟩
  · intro B _ b y
    rw [Mask.sheet_base, k, taps, List.map_ofFn, List.prod_ofFn]
    exact e.prod_comp (fun i => tap b (F.e i) y)

theorem Read.fan (h : Read σ s x y f)
    {F : Fan Space} (l : F.prof 0 < f 0) :
    Pays σ.p s x (F.sheet σ.b y) (excess σ.b F.prof f) := by
  obtain ⟨c, g, e⟩ := F.clause
  rw [← e, ← g]
  exact h.pay (Mask.valid_base _) (by rwa [Mask.profile_base, g])

end OAI.NumberTheory.Langlands.Bose
