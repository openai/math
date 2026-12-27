module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-!
# Systems approximating a scheme, good at spreading étale charts

We'd like base change when pulling to a geometric generic point. We set this up more generally
for a stage in a "grove". For a grove on P:
* There are "stages" p : P ⟶ S.
* We allow refinements p = q ≫ e, for some étale e.
* Clearing: if p avoids a constructible locus, can refine with e avoiding it.
* Charts: for finite type X ⟶ S, any étale chart on X_P spreads to some refinement.

For example P might be the spectrum of a separable closure of the function field of S;
one could allow pointed integral étale neighborhoods (P mapping dominantly) as stages.

Here we show stability under pulling back to X as above. I.e., the stage p yields
a stage i : X_P ⟶ X in a new grove, where the refinements of i will come from refinements
of p downstairs. This is why in general we include an auxiliary state with each stage:
to remember who is refining whom.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Moon.Spring

open Land Topology

/-- Layout in the Charts condition:
```
     W ----- u -----> W'
     |                |
     w                w'
     |                |
     v                v
     Y ----- j -----> X' ----- a -----> X
     |                |                 |
     g                k                 f
     |                |                 |
     v                v                 v
     P ----- q -----> S' ----- e -----> S
```
All squares pullbacks. Given lower rectangle and w étale, produce shared stage refinement
and middle column with w' étale. -/
structure Grove (P : Land) where
  State : Land → Type 1
  Stage {S : Land} : State S → (P ⟶ S) → Prop
  Step {S S' : Land} : State S → State S' → (S' ⟶ S) → Prop
  étale {S S'} {s : State S} {s' : State S'} {e} : Step s s' e → Et e
  step_id {S} (s : State S) : Step s s (𝟙 _)
  step_comp {S S' S''} {s : State S} {s' : State S'} {s'' : State S''} {e e'} :
    Step s s' e → Step s' s'' e' → Step s s'' (e' ≫ e)
  clearing {S} {s : State S} {p} : Stage s p →
    ∀ {D : Set S.scm}, IsConstructible D → (∀ x, p.scm x ∉ D) →
      ∃ (S' : Land) (s' : State S') (q : P ⟶ S') (e : S' ⟶ S),
        Stage s' q ∧ Step s s' e ∧ q ≫ e = p ∧ ∀ x, e.scm x ∉ D
  charts {S} {s : State S} {p} : Stage s p →
    ∀ {X Y W : Land} {i : Y ⟶ X} {g : Y ⟶ P} {f : X ⟶ S} {w : W ⟶ Y},
      Ft f → PB i g f p → Et w →
        ∃ (S' : Land) (s' : State S') (q : P ⟶ S') (e : S' ⟶ S),
          Stage s' q ∧ Step s s' e ∧ q ≫ e = p ∧
          ∃ (X' W' : Land) (j : Y ⟶ X') (a : X' ⟶ X) (k : X' ⟶ S')
            (u : W ⟶ W') (w' : W' ⟶ X'),
            PB j g k q ∧ PB a k f e ∧ j ≫ a = i ∧ PB u w w' j ∧ Et w'

namespace Grove

variable {P S S' X Y : Land}

/-- Split the lower rectangle given q and e. -/
lemma split {i : Y ⟶ X} {g : Y ⟶ P} {f : X ⟶ S}
    {q : P ⟶ S'} {e : S' ⟶ S} (hf : Ft f) (h : PB i g f (q ≫ e)) :
    ∃ (X' : Land) (j : Y ⟶ X') (a : X' ⟶ X) (k : X' ⟶ S'),
      PB j g k q ∧ PB a k f e ∧ j ≫ a = i := by
  obtain ⟨X', a, k, t⟩ := hf.pb e
  obtain ⟨j, rfl, w⟩ := t.exists_lift i (g ≫ q) h.w
  exact ⟨_, _, _, _, h.of_right w t, t, rfl⟩

/-- On passing to a finite type family, track the original stage. -/
structure OverState (G : Grove P) (X : Land) where
  S : Land
  s : G.State S
  p : P ⟶ S
  f : X ⟶ S
  stage : G.Stage s p
  ft : Ft f

/-- Induced grove on passing to a finite type family. -/
def branch (G : Grove P) (g : Y ⟶ P) : Grove Y where
  State := G.OverState
  Stage t i := PB i g t.f t.p
  Step t t' a := ∃ e, G.Step t.s t'.s e ∧ t'.p ≫ e = t.p ∧ PB a t'.f t.f e
  étale := by
    rintro _ _ _ _ _ ⟨_, step, -, h⟩
    exact (G.étale step).bc h.flip
  step_id _ := ⟨_, G.step_id _, rfl, .id_horiz _⟩
  step_comp := by
    rintro _ _ _ _ _ _ _ _ ⟨_, b, w, h⟩ ⟨_, b', w', h'⟩
    exact ⟨_, G.step_comp b b', (Category.assoc ..).symm.trans (by rw [w', w]), h'.paste_horiz h⟩
  clearing := by
    rintro X ⟨S, s, p, f, v, hf⟩ i (h : PB i g f p) D hd hd'
    obtain ⟨S', s', q, e, v', b, rfl, avoid⟩ := G.clearing v (f.scm.isConstructible_image hd)
      (by
        rintro y ⟨x, hx, hxy⟩
        obtain ⟨z, rfl, -⟩ := Scheme.exists_preimage_of_isPullback h.scm x y hxy
        exact hd' _ hx)
    obtain ⟨X', j, a, k, h₁, h₂, rfl⟩ := split hf h
    refine ⟨X', ⟨_, _, _, _, v', hf.bc h₂⟩, j, a, h₁, ⟨_, b, rfl, h₂⟩, rfl, ?_⟩
    intro x hx
    exact avoid _ ⟨_, hx, congr($(h₂.scm.w) x)⟩
  charts := by
    rintro X ⟨S, s, p, f, v, hf⟩ i (h : PB i g f p) U V W ii gg ff w hff hh hw
    obtain ⟨S', s', q, e, v', b, rfl, U', W', jj, aa, kk', u, w', hh₁, hh₂, rfl, t, hw'⟩ :=
      G.charts v (hff.comp hf) (hh.paste_vert h) hw
    obtain ⟨X', j, a, k, h₁, h₂, rfl⟩ := split hf h
    obtain ⟨kk, wk, rfl⟩ := h₂.exists_lift (aa ≫ ff) kk' hh₂.w
    refine ⟨X', ⟨_, _, _, _, v', hf.bc h₂⟩, j, a, h₁, ⟨_, b, rfl, h₂⟩, rfl, U', W', jj, aa, kk, u, w',
      hh₁.of_bot ?_ h₁, hh₂.of_bot wk.symm h₂, rfl, t, hw'⟩
    exact h₂.hom_ext (by rw [Category.assoc, wk]; exact hh.w)
      (hh₁.w.trans (by rw [Category.assoc, Category.assoc, h₁.w]))

/-- Thus pulling a stage along a finite type map gives a stage. -/
lemma branch_stage (G : Grove P) {s : G.State S} {p : P ⟶ S}
    (hp : G.Stage s p) {i : Y ⟶ X} {g : Y ⟶ P} {f : X ⟶ S} (hf : Ft f) (h : PB i g f p) :
    (G.branch g).Stage ⟨S, s, p, f, hp, hf⟩ i :=
  h

end Grove

end BSD.Moon.Spring

end OAI.NumberTheory.BirchSwinnertonDyer
