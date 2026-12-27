module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Shape.Slit

/-!
Time-local gluing on full-depth slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {Y : Fielding} {A : Arena C Y}

variable {s s' : Finset ℝ} {t t' u : ℝ → ℝ} {δ ε i : ℝ}
variable {T U S : Shape} {v : ℝ → Window}

namespace Arena

variable {x y z : A.E T.face}

/-!
### Concrete forms of arena laws
-/

lemma read_empty (lt : Y.Live T) (h : ∀ t, ¬ T.Pos t) (x y : A.E T.face) :
    A.read T ⊤ x = A.read T ⊤ y := by
  rw [A.full.dead lt h, A.full.dead lt h]

lemma read_via (lt : Y.Live T) (lu : Y.Live U) (p : T.Path U)
    (eq : A.read T ⊤ x = A.read T ⊤ y) :
    A.read U ⊤ (A.via p.sub x) = A.read U ⊤ (A.via p.sub y) := by
  exact (A.path lt.ok lu.ok p .full).congr eq

lemma read_over (lt : Y.Live T) (le : T.Over v) (eq : A.read T ⊤ x = A.read T ⊤ y) :
    A.read (T.atW v) ⊤ x = A.read (T.atW v) ⊤ y := by
  have h : A.read (T.atW v) ⊤ (A.via Finset.Subset.rfl x) =
      A.read (T.atW v) ⊤ (A.via Finset.Subset.rfl y) :=
    read_via lt (lt.atW v) le.path eq
  rwa [Vox.via_refl, Vox.via_refl] at h

lemma read_split (lt : Y.Live T) (s : T.Slit)
    (l : A.read (T.atW s.L) ⊤ x = A.read (T.atW s.L) ⊤ y)
    (r : A.read (T.atW s.R) ⊤ x = A.read (T.atW s.R) ⊤ y) :
    A.read T ⊤ x = A.read T ⊤ y := by
  rw [← sub_eq_zero, ← map_sub]
  apply A.full.split lt s.hi _ _ _ s.sep s.sum.symm <;> rw [map_sub, sub_eq_zero]
  · exact l
  · exact r

lemma paste_split (lt : Y.Live T) (s : T.Slit)
    (eq : A.read (T.atW s.M) ⊤ x = A.read (T.atW s.M) ⊤ y) :
    ∃ z, A.read (T.atW s.L) ⊤ z = A.read (T.atW s.L) ⊤ x ∧
         A.read (T.atW s.R) ⊤ z = A.read (T.atW s.R) ⊤ y := by
  exact A.full.glue lt s.hi _ _ _ s.sep _ _ eq

/-!
### Slot germs
-/

/-- Two elements agree in the germ of this reading around this lag. This tests
agreement after shrinking the windows to sufficiently close-by rectangles. -/
def Mute (A : Arena C Y) (T : Shape) (t : ℝ → ℝ) (x y : A.E T.face) : Prop :=
  ∃ ε > 0, ∀ v, T.Over v → (T.atW v).Tight t ε →
    A.read (T.atW v) ⊤ x = A.read (T.atW v) ⊤ y

namespace Mute

@[refl] lemma refl (x : A.E T.face) : A.Mute T t x x :=
  ⟨1, one_pos, fun _ _ _ => rfl⟩

@[symm] lemma symm (h : A.Mute T t x y) : A.Mute T t y x :=
  let ⟨r, r0, h⟩ := h
  ⟨r, r0, fun _ le ti => (h _ le ti).symm⟩

lemma trans (h : A.Mute T t x y) (g : A.Mute T t y z) : A.Mute T t x z :=
  let ⟨r, r0, h⟩ := h
  let ⟨q, q0, g⟩ := g
  ⟨min r q, lt_min r0 q0, fun v le ti => (h v le (ti.mono (min_le_left ..))).trans
    (g v le (ti.mono (min_le_right ..)))⟩

lemma add {x' y' : A.E T.face} (h : A.Mute T t x y) (g : A.Mute T t x' y') :
    A.Mute T t (x + x') (y + y') := by
  obtain ⟨r, r0, h⟩ := h
  obtain ⟨q, q0, g⟩ := g
  refine ⟨_, lt_min r0 q0, fun v le ti => ?_⟩
  erw [map_add, map_add, h v le (ti.mono (min_le_left ..)),
    g v le (ti.mono (min_le_right ..))]

lemma smul (c : R C) (h : A.Mute T t x y) : A.Mute T t (c • x) (c • y) := by
  obtain ⟨r, r0, h⟩ := h
  refine ⟨r, r0, fun v le ti => ?_⟩
  erw [map_smul, map_smul, h v le ti]

lemma neg (h : A.Mute T t x y) : A.Mute T t (-x) (-y) := by simpa using h.smul (-1)

lemma sub {x' y' : A.E T.face} (h : A.Mute T t x y) (g : A.Mute T t x' y') :
    A.Mute T t (x - x') (y - y') := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma eventually (h : A.Mute T t x y) : ∀ᶠ u in lagFilter T.face t, A.Mute T u x y := by
  obtain ⟨r, r0, h⟩ := h
  refine ⟨_, half_pos r0, fun u hu => ⟨_, half_pos r0, fun v le ti => h _ le ?_⟩⟩
  exact fun z hz => (hu.trans (ti z hz)).mono (by linarith)

lemma over (le : T.Over v) (h : A.Mute T t x y) : A.Mute (T.atW v) t x y := by
  obtain ⟨r, r0, h⟩ := h
  exact ⟨r, r0, fun w le' ti => h w (fun i hi => (le' i hi).trans (le i hi)) ti⟩

variable (lt : Y.Live T)
include lt

lemma of_read (eq : A.read T ⊤ x = A.read T ⊤ y) : A.Mute T t x y :=
  ⟨1, one_pos, fun _ le _ => read_over lt le eq⟩

lemma of_not_foot (h : ¬ T.Foot t) : A.Mute T t x y := by
  obtain ⟨r, r0, k⟩ := Shape.lagFilter_not_foot lt.root h
  exact ⟨_, r0, fun v le ti => read_empty (lt.atW v)
    (fun u hu => k u (ti u hu) (le.foot hu.foot)) x y⟩

/-- Route the silence of a germ across a change of window, root, even face.
Cut off the sender first, then test sufficiently tight receivers. -/
lemma via (lu : Y.Live U) (f : T.face ⊆ U.face)
    (p : ∀ᶠ u in lagFilter U.face t, T.Route U u) (h : A.Mute T t x y) :
    A.Mute U t (A.via f x) (A.via f y) := by
  obtain ⟨r, r0, h⟩ := h
  obtain ⟨v, le, ti, q⟩ := Shape.focus lt.root t r0
  obtain ⟨d, hd, g⟩ := p.and (q.filter_mono (lagFilter_mono f))
  refine ⟨_, hd, fun w le' ti' => ?_⟩
  refine read_via (lt.atW v) (lu.atW w) ⟨f, ?_⟩ (h _ le ti)
  intro u hu
  obtain ⟨p', q'⟩ := g _ (ti' _ hu)
  have r₁ := p'.trans (S := U.atW w) lt.root lu.root f Finset.Subset.rfl (le'.path.pays u)
  exact q'.trans (lt.atW v).root lt.root Finset.Subset.rfl f r₁ hu

lemma path (lu : Y.Live U) (p : T.Path U) (h : A.Mute T t x y) :
    A.Mute U t (A.via p.sub x) (A.via p.sub y) :=
  h.via lt lu _ (.of_forall p.pays)

lemma resize (p : ∀ᶠ u in lagFilter T.face t, T.Route (T.atW v) u)
    (h : A.Mute T t x y) : A.Mute (T.atW v) t x y := by
  have k : A.Mute (T.atW v) t (A.via Finset.Subset.rfl x) (A.via Finset.Subset.rfl y) :=
    h.via lt (lt.atW v) _ p
  rwa [Vox.via_refl, Vox.via_refl] at k

lemma unslit (s : T.Slit)
    (l : A.Mute (T.atW s.L) t x y) (r : A.Mute (T.atW s.R) t x y) :
    A.Mute T t x y := by
  rcases s.cover lt.root t with p | p
  · exact l.resize (T := T.atW s.L) (lt.atW _) (v := T.w) p
  · exact r.resize (T := T.atW s.R) (lt.atW _) (v := T.w) p

/-- Full-depth slot values are determined by their germs. -/
lemma detect (h : ∀ t, T.Foot t → A.Mute T t x y) :
    A.read T ⊤ x = A.read T ⊤ y :=
  T.slit_induction (fun v => A.read (T.atW v) ⊤ x = A.read (T.atW v) ⊤ y)
    (fun v _ h => read_empty (lt.atW v) h _ _)
    (fun v _ s => read_split (lt.atW v) s)
    h

lemma iff_read :
    (∀ t, A.Mute T t x y) ↔ A.read T ⊤ x = A.read T ⊤ y :=
  ⟨fun h => detect lt fun t _ => h t, fun e _ => of_read lt e⟩

/-- From locally given germ data, obtain an actual section of the whole rectangle.
The subdivision hypothesis, not any infinite preservation by FM, powers this glue. -/
lemma paste (f : (ℝ → ℝ) → A.E T.face)
    (h : ∀ t, T.Foot t → ∃ x, ∀ᶠ u in lagFilter T.face t, A.Mute T u x (f u)) :
    ∃ x, ∀ t, A.Mute T t x (f t) := by
  apply T.slit_induction (fun v => ∃ x, ∀ t, A.Mute (T.atW v) t x (f t))
  · exact fun v _ e => ⟨0, fun _ => of_read (lt.atW v) (read_empty (lt.atW v) e _ _)⟩
  · rintro v _ s ⟨l, hl⟩ ⟨r, hr⟩
    have mid : A.read (T.atW s.M) ⊤ l = A.read (T.atW s.M) ⊤ r :=
      (iff_read (lt.atW s.M)).mp fun t => by
        have a := (hl t).over s.over_LM
        have b := (hr t).over s.over_RM
        exact a.trans b.symm
    obtain ⟨z, zl, zr⟩ := paste_split (lt.atW v) s mid
    exact ⟨z, fun t => unslit (lt.atW v) s
      ((of_read (lt.atW s.L) zl).trans (hl t))
      ((of_read (lt.atW s.R) zr).trans (hr t))⟩
  · intro t ht
    obtain ⟨x, d, hd, g⟩ := h t ht
    refine ⟨_, half_pos hd, fun v le ti => ⟨x, fun u => ?_⟩⟩
    by_cases hu : (T.atW v).Foot u
    · exact (g u (ti.mono_foot (half_lt_self hd) hu)).over le
    · exact of_not_foot (lt.atW v) hu

end Mute
end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
