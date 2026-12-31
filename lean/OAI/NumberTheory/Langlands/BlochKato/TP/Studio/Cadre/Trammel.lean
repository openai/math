module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.Screen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Ghost

/-!
# Compact congruence kernels on rectangular sections

Towards transferring face estimates: `Trammel` says that a family of congruences
is respected by coefficient maps and defines a compact kernel on sections.
This holds for masks on pairs, and for ghost blocks (by the pair reduction from
the ghost API).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre

open Light RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

public structure Trammel (D : Cadre K) {ι : Type} (d : ℕ →₀ Pole K)
    (cuts : ∀ U, ι → Submodule D.E.R (D.M U)) : Prop where
  goes {U V : Coef} (f : U →+ V) (i : ι) : cuts U i ≤ (cuts V i).comap (D.map f)
  compact (U : Coef) :
    D.E.Compact (((⨅ i, cuts U i).comap (D.X U d).subtype : Submodule D.E.R _) :
      Set (D.X U d))

section Relations

variable {R A B : Type} [Ring R] [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]

private def Rel (f : A →ₗ[R] B) (p : Submodule R A) (q : Submodule R B) : Prop :=
  p ≤ q.comap f

variable {f : A →ₗ[R] B} {p p' : Submodule R A} {q q' : Submodule R B}

private theorem Rel.inf (h : Rel f p q) (h' : Rel f p' q') :
    Rel f (p ⊓ p') (q ⊓ q') :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩

private theorem Rel.sup (h : Rel f p q) (h' : Rel f p' q') :
    Rel f (p ⊔ p') (q ⊔ q') :=
  sup_le (le_trans h (Submodule.comap_mono le_sup_left))
    (le_trans h' (Submodule.comap_mono le_sup_right))

variable {ι : Sort*} {s : ι → Submodule R A} {t : ι → Submodule R B}

private theorem Rel.iInf (h : ∀ i, Rel f (s i) (t i)) : Rel f (iInf s) (iInf t) := by
  rw [Rel, Submodule.comap_iInf]
  exact iInf_mono h

private theorem Rel.iSup (h : ∀ i, Rel f (s i) (t i)) : Rel f (iSup s) (iSup t) :=
  iSup_le fun i => le_trans (h i) (Submodule.comap_mono (le_iSup t i))

end Relations

variable {D : Cadre K} {R : Rates K} {d : ℕ →₀ Pole K}

private theorem compact_pair (h : D.Equipped R)
    (U : Coef) (a b d : ℕ →₀ Pole K) :
    D.E.Compact (↑((D.X U a ⊔ D.X U b).comap (D.X U d).subtype) : Set (D.X U d)) := by
  have : Clear D.E (D.M U) := (h.rect U).clear
  let P (z : ℕ →₀ Pole K) : Pebble D.E (D.M U) :=
    ⟨D.X U z, (h.rect U).stone z, (h.rect U).finite z⟩
  change D.E.Compact (↑((P a ⊔ P b).sub.comap (P d).sub.subtype) : Set (P d).sub)
  have compact := Pebble.comap_compact_of_le (show P d ⊓ (P a ⊔ P b) ≤ P d from inf_le_left)
  rwa [Pebble.sub_inf, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at compact

public theorem Trammel.pair (h : D.Equipped R) {ι : Type}
    (a b : ι → ℕ →₀ Pole K) :
    D.Trammel d (fun U i => D.X U (a i) ⊔ D.X U (b i)) where
  goes f i := Rel.sup (D.goes _ _) (D.goes _ _)
  compact U := by
    rw [Submodule.comap_iInf]
    exact ((h.rect U).stone d).iInf fun i => compact_pair h _ _ _ _

variable {x y : ℕ} {v : Place ℚ}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

/-- Ghost block conditions obey coefficient maps, by their definition via lattice operations
on wire modules. -/
private theorem rel_block {U V : Coef} (f : U →+ V) (a b : Pole K)
    {σ : Type} (e : σ → Echo K) (i : ∀ j, (e j).I) :
    Rel (D.map f) (((D.rect U).film x y).block v a b d e i)
      (((D.rect V).film x y).block v a b d e i) := by
  have w (d) : Rel (D.map f) (((D.rect U).film x y).wAway v d)
      (((D.rect V).film x y).wAway v d) := by
    unfold Film.wAway
    exact Rel.iSup fun _ => Rel.iSup fun _ => D.goes _ _
  have z (F d) : Rel (D.map f) (((D.rect U).film x y).zAway v F d)
      (((D.rect V).film x y).zAway v F d) := by
    unfold Film.zAway
    refine Rel.iSup fun _ => Rel.iSup fun _ => ?_
    dsimp only [Rectangular.film, Rectangular.J]
    exact Rel.inf (D.goes _ _) (Rel.iInf fun _ => Rel.iInf fun _ => Rel.iInf fun _ =>
      Rel.sup (D.goes _ _) (D.goes _ _))
  unfold Film.block Film.duo
  exact Rel.iInf fun _ => Rel.sup (Rel.sup (w _) (w _)) (Rel.iSup fun _ => z _ _)

private theorem split_kernel
    {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
    {d' : Type} [AddCommGroup d'] {p : Film K E A d'} {u : d'}
    {a b : Pole K} {σ : Type} {e : σ → Echo K}
    (s : p.Split v a b e)
    (ha : Pole.width a ≤ p.u u) (hb : Pole.width b ≤ p.v u) :
    (⨅ i, p.block v a b u e i).comap (p.w u).subtype =
      (p.w (u - p.x a) ⊔ p.w (u - p.y b)).comap (p.w u).subtype := by
  obtain ⟨e₁, e₂⟩ := s.pair ha hb
  have le : p.w u ≤ p.wAway v u := e₁ ▸ le_sup_left
  rw [← e₂]
  ext z
  rw [Submodule.mem_comap, Submodule.mem_iInf, Submodule.mem_comap]
  exact ⟨fun hz => ⟨z.property, s.detect (le z.property) hz⟩, fun hz i => s.lower _ _ hz.2⟩

omit [Group K] [GalCompact K] [BorelSpace K] in
private theorem squeeze {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {F : Profile K}
    (h : MaxPlateau F v (4 * a) (4 * b)) :
    MaxPlateau F v a b := by
  obtain ⟨pos, c, hc⟩ := h
  refine ⟨pos, c, fun t ht => le_trans (max_le_max (by linarith) ?_) (hc t ht)⟩
  exact div_le_div_of_nonneg_right (by linarith) (TimeGroup.scale_pos t).le

end

public theorem Trammel.ghost (h : D.Equipped R) (api : GhostAPI R) (ne : x ≠ y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {σ : Type} [Finite σ] {e : σ → Echo K}
    (he : ∀ j, (e j).Chamber R v)
    (hp : ∀ j, MaxPlateau (e j).P v (4 * a) (4 * b))
    (hx : a ≤ boxWidth D.b d x) (hy : b ≤ boxWidth D.b d y) :
    D.Trammel d (fun U => ((D.rect U).film x y).block v (coin K v a) (coin K v b) d e) where
  goes f i := rel_block f _ _ _ _
  compact U := by
    have split := (api ((h.rect U).litPulse ne)).split ha hb he (fun j => squeeze ha hb (hp j))
    let p := (D.rect U).film x y
    change D.E.Compact ((↑((⨅ i, p.block v (coin K v a) (coin K v b) d e i).comap
      (p.w d).subtype)) : Set (p.w d))
    have width t : Pole.width (coin K v t) = t := by
      rw [coin, Pole.width_pin, map_smul, Pin.width_base, smul_eq_mul, mul_one]
    rw [split_kernel split (by rw [width]; exact hx) (by rw [width]; exact hy)]
    exact compact_pair h _ _ _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
