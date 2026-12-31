module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sky

/-!
# Arithmetic evaluation at finite coefficients: characterization

`Displays` describes how a paper presents an amplified, normalized
triple (t, c, y) of period input, global cocycle and local
trivializing data. (Here we don't require cocycle/trivialization laws
yet.) The presentation is unambiguous in both directions; in
particular paper zero implies triple zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open CMP
open scoped Classical

variable {R : Type} [Ring R] {W : Nominal R} {S : Finset VPlace} {M T : Coef}
variable (B : Album W) (a : Dye M) (p : ↥S) (l : Lens T M) {J : Finset ℕ}

/-- Lens supported at p. -/
def slit (v : ↥S) : Lens T M := if v = p then l else 0

lemma slit_self : slit p l p = l := ite_eq_left rfl

lemma slit_other {v : ↥S} (h : v ≠ p) : slit p l v = 0 := ite_eq_right h

def tag (W : Nominal R) (a : Dye M) (p : ↥S) (l : Lens T M)
    (t : W.val T) (c : AbsGal ℚ → W.val M) (y : ↥S → W.val M)
    (v : ↥S) (g : AbsGal ℚ) : W.val M :=
  W.map (a g) (W.map (slit p l v 1 g) t - y v) + c g

/-- Normalize (c(1)=0 is automatic for cocycles). Each vertex
component has integral local representatives at S given by the
tag formula. -/
structure Displays (z : B.Paper S M T J) (t : W.val T)
    (c : AbsGal ℚ → W.val M) (y : ↥S → W.val M) : Prop where
  one : c 1 = 0
  base : y p = 0
  first : z.1 = t
  vertices (i : ↥J) :
    ∃ x, (B.curve M (Fan.vertex i).test).mkP S _ x = z.2 i ∧
      ∀ v : ↥S, x v ∈ (B.fil M (Fan.vertex i).test).tail v 0 ∧
        B.Shows (fun g => tag W a p l t c y v (g i)) (x v)

variable {B a p l}

namespace Displays
variable {z z' : B.Paper S M T J} {t t' : W.val T}
  {c c' : AbsGal ℚ → W.val M} {y y' : ↥S → W.val M}

lemma unique (h : Displays B a p l z t c y) (o : B.Basic)
    (h' : Displays B a p l z' t c y) : z = z' := by
  refine Prod.ext (h.first.trans h'.first.symm) (funext fun i => ?_)
  obtain ⟨x, hx, ex⟩ := h.vertices i
  obtain ⟨b, hb, eb⟩ := h'.vertices i
  rw [← hx, ← hb, show x = b from funext fun v => (ex v).2.unique o (eb v).2]

lemma zero : Displays B a p l (J := J) 0 0 0 0 where
  one := rfl
  base := rfl
  first := rfl
  vertices i := ⟨0, map_zero _, fun v => ⟨Submodule.zero_mem _, fun g => by
    simp [tag]; exact Album.at_refl _⟩⟩

lemma add (h : Displays B a p l z t c y) (k : Displays B a p l z' t' c' y') :
    Displays B a p l (z+z') (t+t') (c+c') (y+y') where
  one := by simp [h.one, k.one]
  base := by simp [h.base, k.base]
  first := by rw [← h.first, ← k.first]; rfl
  vertices i := by
    obtain ⟨x, hx, ex⟩ := h.vertices i
    obtain ⟨b, hb, eb⟩ := k.vertices i
    refine ⟨x+b, by rw [map_add, hx, hb]; rfl,
      fun v => ⟨Submodule.add_mem _ (ex v).1 (eb v).1, fun g => ?_⟩⟩
    dsimp only [tag, Pi.add_apply]
    rw [map_add _ t, add_sub_add_comm, map_add (W.map (a _)), add_add_add_comm, map_add]
    exact ((ex v).2 g).add ((eb v).2 g)

lemma smul (h : Displays B a p l z t c y) (r : R) :
    Displays B a p l (r • z) (r • t) (r • c) (r • y) where
  one := by simp [h.one]
  base := by simp [h.base]
  first := by rw [← h.first]; rfl
  vertices i := by
    obtain ⟨x, hx, ex⟩ := h.vertices i
    refine ⟨r • x, by rw [map_smul, hx]; rfl,
      fun v => ⟨Submodule.smul_mem _ r (ex v).1, fun g => ?_⟩⟩
    dsimp only [tag, Pi.smul_apply]
    rw [map_smul, ← smul_sub, map_smul, ← smul_add, map_smul]
    exact ((ex v).2 g).smul r

lemma sum {ι : Type*} {z : ι → B.Paper S M T J} {t : ι → W.val T}
    {c : ι → AbsGal ℚ → W.val M} {y : ι → ↥S → W.val M}
    (h : ∀ i, Displays B a p l (z i) (t i) (c i) (y i)) (s : Finset ι) :
    Displays B a p l (∑ i ∈ s, z i) (∑ i ∈ s, t i)
      (∑ i ∈ s, c i) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable {M' T' : Coef} {a' : Dye M'} {l' : Lens T' M'} {e : T →+ T'} {f : M →+ M'}

private lemma tag_map (w : W.Exact) (ha : a.Maps a' f) (hl : l.Maps l' e f) (v : ↥S) (g) :
    tag W a' p l' (W.map e t) (fun b => W.map f (c b)) (fun u => W.map f (y u)) v g =
      W.map f (tag W a p l t c y v g) := by
  have hs : (slit p l' v 1 g).comp e = f.comp (slit p l v 1 g) := by
    by_cases h : v = p
    · rw [h, slit_self, slit_self]
      exact AddMonoidHom.ext (hl 1 g)
    · ext; simp [slit_other _ _ h]
  have he : f.comp (a g) = (a' g).comp f := AddMonoidHom.ext (ha g)
  rw [tag, tag, map_add, ← w.comp _ e, hs, w.comp, ← w.comp f (a g), he, w.comp, map_sub (W.map f)]

lemma map (h : Displays B a p l z t c y)
    (o : B.Basic) (w : W.Exact) (ha : a.Maps a' f) (hl : l.Maps l' e f) :
    Displays B a' p l' (B.mapPaper S J e f z) (W.map e t)
      (fun b => W.map f (c b)) (fun u => W.map f (y u)) where
  one := by simp [h.one]
  base := by simp [h.base]
  first := by rw [← h.first]; rfl
  vertices i := by
    obtain ⟨x, hx, ex⟩ := h.vertices i
    refine ⟨fun v => (B.map f _).loc v (x v), ?_,
      fun v => ⟨o.map_tail f _ _ _ (ex v).1, fun g => ?_⟩⟩
    · rw [← o.mapP_mk, hx]; rfl
    · dsimp only
      rw [tag_map w ha hl, ← o.map_nomL]
      exact o.at_map _ ((ex v).2 g)

lemma vanish (h : Displays B a p l z t c y)
    (o : B.Operates) (s : B.Sky) (ha : a.Action) (hJ : J.Nonempty) (hz : z = 0) :
    t = 0 ∧ c = 0 ∧ y = 0 := by
  subst z
  have ht : t = 0 := h.first.symm
  subst t
  obtain ⟨i⟩ : Nonempty ↥J := hJ.coe_sort
  obtain ⟨x, hx, ex⟩ := h.vertices i
  obtain ⟨z, hm, hz⟩ := Curve.mkP_zero.mp hx
  have hnom : z ∈ (B.nom M (Fan.vertex i).test).range := by
    rw [(o.vertex_nom M i).2, Curve.Fil.mem_reg]
    intro v
    by_cases hv : v ∈ S
    · exact hz ⟨v, hv⟩ ▸ (ex ⟨v, hv⟩).1
    · exact (Curve.Fil.mem_mer _).mp hm v hv
  obtain ⟨b, rfl⟩ := hnom
  have key (v : ↥S) (g : AbsGal ℚ) :
      b = (W.map (a g) (- y v)) + c g := by
    have e := (ex v).2 (fun _ => g)
    dsimp only [tag] at e
    rw [map_zero, zero_sub, ← hz] at e
    exact s.vertex_at e
  have hb : b = 0 := by simpa [h.base, h.one] using key p 1
  have ha1 : a 1 = AddMonoidHom.id M := AddMonoidHom.ext ha.one
  exact ⟨rfl, funext fun g => by simpa [hb, h.base] using (key p g).symm,
    funext fun v => by simpa [hb, ha1, o.exact.id, h.one] using (key v 1).symm⟩

end Displays

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
