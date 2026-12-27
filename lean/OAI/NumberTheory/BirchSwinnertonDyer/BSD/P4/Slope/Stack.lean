module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Panorama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitMV


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat

variable {n : ℕ} {K : Ridge n} {C : Type*} [Category* C] [Abelian C]

open Category

/-! ## The pointwise input -/

section
variable {A A' B B' E Z : C}

/-- How mu relates to the cutoffs at a single face: compare high-cutoff
objects `B ⟶ A` against middle-cutoff objects `R ⟶ S`. The latter map
factors through the low-cutoff object underlying A. -/
def Shelf {R S : C} (a₁ : A' ⟶ S) (a₂ : S ⟶ A) (b₂ : R ⟶ B) (d : B ⟶ A) :=
  ∃ d₁ : R ⟶ S, (∃ g : R ⟶ A', g ≫ a₁ = d₁) ∧ SplitMV d₁ b₂ a₂ d

/-- The cutoff factorizations needed:
```
      B'   A'
      ↓    ↓
 T →  R →  S
 ↓    ↓    ↓
 E →  B →  A  → Z
```
(the first line sits over R and S).
On the left two squares we have Shelf. On the right the
projection identifies the low-to-middle quotient. -/
def Stack (a : A' ⟶ A) (b : B' ⟶ B) (e : E ⟶ B) (d : B ⟶ A) (p : A ⟶ Z) : Prop :=
  Mono a ∧ Mono b ∧ d ≫ p = 0 ∧
    ∃ (S R T : C) (a₁ : A' ⟶ S) (a₂ : S ⟶ A) (b₁ : B' ⟶ R)
      (b₂ : R ⟶ B) (c₂ : T ⟶ E),
        a₁ ≫ a₂ = a ∧ b₁ ≫ b₂ = b ∧
        Shelf a₁ a₂ b₂ d ∧ Shelf b₁ b₂ c₂ e ∧ IsSES a₁ (a₂ ≫ p)

namespace Stack
variable {a : A' ⟶ A} {b : B' ⟶ B} {e : E ⟶ B} {d : B ⟶ A}
    {p : A ⟶ Z} (s : Stack a b e d p)
    {X Y : C} {q : A ⟶ X} {r : B ⟶ Y}

include s

lemma kills : a ≫ p = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _, _, _, h⟩ := s
  rw [assoc, h.zero]

lemma cuts (h : a ≫ q = 0) : b ≫ d ≫ q = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, ⟨_, ⟨_, rfl⟩, m⟩, _⟩ := s
  rw [assoc] at h
  rw [assoc, ← m.isPushout.w_assoc, assoc, h, comp_zero, comp_zero]

variable (x : IsSES a q) {π : X ⟶ Z} (proj : q ≫ π = p)

include proj in
lemma epi : Epi π := by
  obtain ⟨_, _, _, _, _, _, _, a₂, _, _, _, _, _, _, _, h⟩ := s
  rw [← proj, ← assoc] at h
  have := h.epi
  exact epi_of_epi (a₂ ≫ q) _

include proj x in
lemma exactPair : ExactPair (e ≫ d ≫ q) π := by
  have := s.epi proj
  obtain ⟨_, _, zero, _, _, _, _, a₂, _, _, _, rfl, _, ⟨_, _, m⟩, ⟨_, _, n⟩, h⟩ := s
  have w : (e ≫ d ≫ q) ≫ π = 0 := by rw [assoc, assoc, proj, zero, comp_zero]
  have := x.epi
  let g {V : C} (f : X ⟶ V) := h.desc (a₂ ≫ q ≫ f) (by rw [← assoc, x.zero_assoc, zero_comp])
  have fac {V : C} (f : X ⟶ V) (z : (e ≫ d ≫ q) ≫ f = 0) : π ≫ g f = f := by
    rw [← cancel_epi q, ← assoc, proj]
    apply (n.isPushout.paste_horiz m.isPushout).hom_ext
    · exact (assoc ..).symm.trans (h.g_desc ..)
    · rw [assoc, ← assoc d, zero, zero_comp, comp_zero, assoc, ← assoc d, ← assoc, z]
  exact ExactPair.of_isCokernel w (CokernelCofork.IsColimit.ofπ _ w
    (fun f _ => g f) fac (fun f z _ hm => (cancel_epi π).mp (hm.trans (fac f z).symm)))

include x in
lemma returns (y : b ≫ r = 0) : ∃ f : X ⟶ Y, (e ≫ d ≫ q) ≫ f = e ≫ r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, ⟨_, _, m⟩, ⟨_, ⟨_, rfl⟩, n⟩, _⟩ := s
  rw [assoc] at y
  let u := n.isPushout.paste_horiz m.isPushout
  refine ⟨x.desc (u.desc 0 (e ≫ r) (by
    rw [comp_zero, ← n.isPushout.w_assoc, assoc, y, comp_zero]))
    (by rw [assoc, u.inl_desc, comp_zero]), ?_⟩
  rw [assoc, assoc, x.g_desc, ← assoc, u.inr_desc]

end Stack

end

variable {X Y Z : Pan K C}

namespace Pan
namespace Hom

variable (f : X ⟶ Y)

@[instance_reducible]
def arrow : Pan K (Arrow C) where
  node i := {
    obj s := Arrow.mk (f.app s)
    map g := Arrow.homMk _ _ (f.commute g)
    map_id s := Arrow.hom_ext _ _ ((X.node i).map_id s) ((Y.node i).map_id s)
    map_comp g h := Arrow.hom_ext _ _ ((X.node i).map_comp g h) ((Y.node i).map_comp g h)
  }
  edge a := {
    app s := Arrow.homMk _ _ (f.jump a s)
    naturality _ _ g := Arrow.hom_ext _ _ (X.move a g) (Y.move a g)
  }

@[instance_reducible]
def embed : f.arrow.post (ker C) ⟶ X :=
  ⟨fun s => kernel.ι (f.app s),
    fun u => (ker.ι C).naturality ((f.arrow.node _).map u),
    fun a s => (ker.ι C).naturality (f.arrow.drop a s)⟩

@[instance_reducible]
def project : Y ⟶ f.arrow.post (coker C) :=
  ⟨fun s => cokernel.π (f.app s),
    fun u => (coker.π C).naturality ((f.arrow.node _).map u),
    fun a s => (coker.π C).naturality (f.arrow.drop a s)⟩

omit [Abelian C] in
lemma factors (epi : ∀ {i} (s : K.Look i), Epi (f.app s))
    (q : X ⟶ Z)
    (h : ∀ {i} (s : K.Look i), ∃ r, f.app s ≫ r = q.app s) :
    ∃ g : Y ⟶ Z, ∀ {i} (s : K.Look i), f.app s ≫ g.app s = q.app s := by
  choose r e using @h
  refine ⟨⟨@r, ?_, ?_⟩, @e⟩
  · intro i s t u
    rw [← cancel_epi (f.app s), ← f.commute_assoc, e, ← assoc (f.app s), e, q.commute]
  · intro i j a s
    rw [← cancel_epi (f.app _), ← f.jump_assoc, e, ← assoc (f.app _), e, q.jump]

omit [Abelian C] in
lemma factors' (mono : ∀ {i} (s : K.Look i), Mono (f.app s))
    (q : Z ⟶ Y)
    (h : ∀ {i} (s : K.Look i), ∃ r, r ≫ f.app s = q.app s) :
    ∃ g : Z ⟶ X, ∀ {i} (s : K.Look i), g.app s ≫ f.app s = q.app s := by
  choose r e using @h
  refine ⟨⟨@r, ?_, ?_⟩, @e⟩
  · intro i s t u
    rw [← cancel_mono (f.app t), assoc, e, assoc, f.commute, ← assoc (r _), e, q.commute]
  · intro i j a s
    rw [← cancel_mono (f.app s), assoc, e, assoc, f.jump, ← assoc (r _), e, q.jump]

end Hom
end Pan

variable {E : Pan K C}

private lemma at_kernel {V X Z : C} {p : X ⟶ Z}
    (k : V ⟶ kernel p) {g : V ⟶ X} (e : ExactPair g p)
    (h : k ≫ kernel.ι p = g) : Epi k := by
  have he : Epi (kernel.lift p g e.zero) :=
    e.sc.exact_iff_epi_kernel_lift.mp e.exact
  rwa [show k = kernel.lift p g e.zero from
    (cancel_mono (kernel.ι p)).mp (by rw [h, kernel.lift_ι])]

/-- If Y to X covers the kernel and we can lift that kernel to Y
via its generators from E, it's a retract. -/
lemma Snow.drift {m u v} (sx : Snow u m X) (sy : Snow v m Y)
    (t : E ⟶ Y) (d : Y ⟶ X) (p : X ⟶ Z)
    (z : ∀ {i} (s : K.Look i), d.app s ≫ p.app s = 0)
    (ep : ∀ {i} (s : K.Look i), Epi (p.app s))
    (ex : ∀ {i} (s : K.Look i), ExactPair (t.app s ≫ d.app s) (p.app s))
    (ret : ∀ {i} (s : K.Look i), ∃ g, (t.app s ≫ d.app s) ≫ g = t.app s) :
    Snow (u+v) (m-1) Z := by
  have km {i} (s : K.Look i) : Mono (p.embed.app s) :=
    inferInstanceAs (Mono (kernel.ι _))
  obtain ⟨j, hj⟩ := p.embed.factors' km d fun s => ⟨_, kernel.lift_ι _ _ (z s)⟩
  let k := t ≫ j
  have sq {i} (s : K.Look i) :
      k.app s ≫ p.embed.app s = t.app s ≫ d.app s := by rw [← hj, ← assoc]; rfl
  have ek {i} (s : K.Look i) : Epi (k.app s) := at_kernel _ (ex s) (sq s)
  obtain ⟨f, hf⟩ := k.factors ek t fun s => by
    obtain ⟨g, hg⟩ := ret s
    exact ⟨p.embed.app s ≫ g, by rw [← assoc, sq, hg]⟩
  refine (sy.retract f j ?_).quotient sx p.embed p fun s => IsSES.kernel _
  intro i s
  rw [← cancel_epi (k.app s), ← assoc, hf, comp_id]
  rfl

private lemma Snow.trim {m} (x : Snow 1 m X) (y : Snow 1 m Y)
    (f : X ⟶ Y) (mono : ∀ {i} (s : K.Look i), Mono (f.app s)) :
    ∃ Z, Snow 2 (m-1) Z ∧ ∃ q : Y ⟶ Z,
      ∀ {i} (s : K.Look i), IsSES (f.app s) (q.app s) := by
  exact ⟨_, x.quotient y f f.project (fun _ => IsSES.cokernel _),
    f.project, fun _ => IsSES.cokernel _⟩

theorem stack {A' A B' B : Pan K C} {m}
    (u' : Snow 1 m A') (u : Snow 1 m A)
    (v' : Snow 1 m B') (v : Snow 1 m B)
    (a : A' ⟶ A) (b : B' ⟶ B) (e : E ⟶ B) (d : B ⟶ A) (p : A ⟶ Z)
    (h : ∀ {i} (s : K.Look i), Stack (a.app s) (b.app s) (e.app s) (d.app s) (p.app s)) :
    Snow 4 (m-1-1) Z := by
  obtain ⟨X, sx, q, x⟩ := u'.trim u a (fun s => (h s).1)
  obtain ⟨Y, sy, r, y⟩ := v'.trim v b (fun s => (h s).2.1)
  obtain ⟨π, proj⟩ := q.factors (fun s => (x s).epi) p fun s =>
    ⟨_, (x s).g_desc _ (h s).kills⟩
  obtain ⟨g, push⟩ := r.factors (fun s => (y s).epi) (d ≫ q) fun s =>
    ⟨_, (y s).g_desc _ ((h s).cuts (x s).zero)⟩
  refine sx.drift sy (e ≫ r) g π ?_ (fun s => (h s).epi (proj s)) ?_ ?_
  · intro i s
    have := (y s).epi
    rw [← cancel_epi (r.app s), ← assoc, push, Pan.comp_app, assoc, proj, comp_zero]
    exact (h s).2.2.1
  · intro i s
    rw [Pan.comp_app, assoc, push]
    exact (h s).exactPair (x s) (proj s)
  · intro i s
    rw [Pan.comp_app, assoc, push]
    exact (h s).returns (x s) (y s).zero

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
