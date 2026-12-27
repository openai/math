module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake

open P3.Stars

variable {J K : Finset ℝ}

/-- Root of a face. -/
abbrev faceTop (s : FaceIx K) : ℝ := s.val.max' s.property.2

lemma faceTop_mem (s : FaceIx K) : faceTop s ∈ s.val := Finset.max'_mem ..

lemma faceTop_mem_block (s : FaceIx K) : faceTop s ∈ K := s.property.1 (faceTop_mem s)

lemma faceTop_mono : Monotone (faceTop (K := K)) :=
  fun s _ h => Finset.le_max' _ _ (h (faceTop_mem s))

@[simp] lemma faceTop_lift (u : J ⊆ K) (s : FaceIx J) :
    faceTop (liftFace u s) = faceTop s := rfl

namespace Tempo

variable (T : Tempo)

/-- Seam window as a uniform spoke. -/
abbrev spoke (x y : ℝ) : Spoke := fun _ => T.W x y

lemma spokeValid (x y : ℝ) : (T.spoke x y).Valid := .const _

section

variable (C : Context) (coeff : ℝ → Wrd Unit)

/-- Ribbon at a positive face. -/
@[instance_reducible]
def ribbon (s : FaceIx K) : Ribbon where
  star := (T.star s.val s.property.2).uniform
  base _ := C.R.ref
  coeff := coeff (faceTop s)

@[simp] lemma ribbon_lift (u : J ⊆ K) (s : FaceIx J) :
    T.ribbon C coeff (liftFace u s) = T.ribbon C coeff s := rfl

variable (s : FaceIx K)

lemma ribbon_star : (T.ribbon C coeff s).star = (T.star s.val s.property.2).uniform := rfl

@[simp] lemma ribbon_face : (T.ribbon C coeff s).star.face = s.val := rfl

@[simp] lemma ribbon_root : (T.ribbon C coeff s).star.root = faceTop s := rfl

@[simp] lemma ribbon_spoke (x) :
    (T.ribbon C coeff s).star.spoke x = T.spoke x (faceTop s) := rfl

@[simp] lemma ribbon_base (x) : (T.ribbon C coeff s).base x = C.R.ref := rfl

@[simp] lemma ribbon_coeff : (T.ribbon C coeff s).coeff = coeff (faceTop s) := rfl

@[simp] lemma ribbon_scale : (T.ribbon C coeff s).scale = 1 := rfl

@[simp] lemma ribbon_width (x) : (T.ribbon C coeff s).width x = C.R.b := by
  simp [Ribbon.width, P2.Realization.ref]

@[simp] lemma ribbon_axes : (T.ribbon C coeff s).axes C = s.val := by
  ext
  simp [Ribbon.axes, Ribbon.mem_live]

variable {C}

lemma ribbon_valid (h : C.Zone K) : (T.ribbon C coeff s).Valid C :=
  Ribbon.good_nominal (by simpa [P2.Realization.ref] using C.R.b_pos.le)
    _ (fun _ hx => h.subset (s.property.1 hx)) (Aster.arithmetic_uniform _) _ one_pos

end

/-- Forward spacing paid on every edge. -/
structure Spacing (K : Finset ℝ) (coeff : ℝ → Wrd Unit) (cap : ℝ → Wide.Pole (Place ℚ)) : Prop where
  switch {x y : ℝ} : x ∈ K → y ∈ K → x < y →
    (T.spoke x y).Switch (coeff x) (coeff y)
  pay {x y : ℝ} : x ∈ K → y ∈ K → x < y →
    ((T.spoke x y).switchFee (coeff x)).pay (cap x) ≤ cap y

/-- Positive-list profile. -/
structure Composition (C : Context) (K : Finset ℝ) (coeff : ℝ → Wrd Unit)
    (cap : ℝ → Wide.Pole (Place ℚ)) : Prop where
  zone : C.Zone K
  tuned : T.Tuned K
  spacing : T.Spacing K coeff cap
  high (s : FaceIx K) : (T.ribbon C coeff s).ceil C ≤ Wide.deg (cap (faceTop s))

variable {T} {C : Context} {coeff : ℝ → Wrd Unit} {cap : ℝ → Wide.Pole (Place ℚ)}
variable {s t : FaceIx K}

lemma Spacing.sub (h : T.Spacing K coeff cap) (u : J ⊆ K) :
    T.Spacing J coeff cap :=
  ⟨fun hx hy => h.switch (u hx) (u hy), fun hx hy => h.pay (u hx) (u hy)⟩

namespace Composition
variable (h : T.Composition C K coeff cap)
include h

lemma sub (u : J ⊆ K) : T.Composition C J coeff cap :=
  ⟨h.zone.mono u, h.tuned.sub u, h.spacing.sub u, fun s => h.high (liftFace u s)⟩

lemma valid (s : FaceIx K) : (T.ribbon C coeff s).Valid C := T.ribbon_valid coeff s h.zone

lemma switch (e : s ≤ t) :
    (T.ribbon C coeff s).Switch (T.ribbon C coeff t) := by
  refine ⟨(Aster.uniform_le ..).mpr (h.tuned.star_mono e t.property.1 _ _), le_rfl, ?_⟩
  rcases (faceTop_mono e).eq_or_lt with eq|lt
  · rw [Aster.switch_same eq, ribbon_coeff, ribbon_coeff, eq]
    exact Wrd.rise_refl _
  · rw [Aster.switch_move lt.ne]
    exact h.spacing.switch (faceTop_mem_block _) (faceTop_mem_block _) lt

lemma pay (e : s ≤ t) :
    ((T.ribbon C coeff s).switchFee (T.ribbon C coeff t)).pay (cap (faceTop s)) ≤
      cap (faceTop t) := by
  rcases (faceTop_mono e).eq_or_lt with eq|lt
  · rw [Ribbon.switchFee_same eq, eq]; simp
  · rw [Ribbon.switchFee, Aster.switchFee_move _ lt.ne]
    exact h.spacing.pay (faceTop_mem_block _) (faceTop_mem_block _) lt

end Composition
end Tempo

namespace Theme

variable (T : Theme)

/-- Sufficient degree for a negative vertex. -/
def bar (C : Context) (coeff : ℝ → Wrd Unit) (a : ℝ) : ℝ :=
  (coeff a).dual.margin C.model.cost () + ∑ x ∈ before T.A a, (T.W x a).transpose.mass

/-- Finite profile on all three lists. -/
structure Recital (C : Context) (coeff : ℝ → Wrd Unit) (cap : ℝ → Wide.Pole (Place ℚ)) :
    Prop where
  zone : C.Zone T.all
  b : T.b = C.R.b
  spacing : T.toTempo.Spacing T.all coeff cap
  pos (s : FaceIx T.posLists) :
    (T.ribbon C coeff s).ceil C ≤ Wide.deg (cap (faceTop s))
  neg (a) : a ∈ T.A → T.bar C coeff a ≤ Wide.deg (cap a)

lemma Recital.positive {T : Theme} {C : Context} {coeff cap} (h : T.Recital C coeff cap) :
    T.toTempo.Composition C T.posLists coeff cap :=
  ⟨h.zone.mono T.pos_all, T.good.pos, h.spacing.sub T.pos_all, h.pos⟩

end Theme
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake
