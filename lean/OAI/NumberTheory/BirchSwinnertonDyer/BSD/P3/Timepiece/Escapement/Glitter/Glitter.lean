module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM.Tools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Probe

/-!
Probe transport through the rank quotient from intertwining strip and rewrite entries.
A uniform properness certificate on rewrites ensures finite-computation semantics for
the probe through a varying family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSDSpec.Timepiece.Comb
open scoped Classical

namespace Glitter

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
section

variable {I : Type*} {A B : I → Type*} [∀ i, Ring (A i)] [∀ i, Ring (B i)]
variable (R : Subring ((∀ i, A i) × ∀ i, B i))

private def lproj (i : I) : R →+* A i where
  toFun x := x.1.1 i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

private def rproj (i : I) : R →+* B i where
  toFun x := x.1.2 i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

variable {L : Type}

/-- Laurent-liftable through a ring correspondence. -/
private def Links (f : ∀ i, LM L (A i)) (g : ∀ i, LM L (B i)) : Prop :=
  ∃ z : LM L R, (∀ i, f i = LM.mapRing (lproj R i) z) ∧ ∀ i, g i = LM.mapRing (rproj R i) z

variable {R} {f : ∀ i, LM L (A i)} {g : ∀ i, LM L (B i)}

private lemma Links.of_entries
    (hf : Proper (fun m n => ∃ i, (f i).entry m n ≠ 0))
    (hg : Proper (fun m n => ∃ i, (g i).entry m n ≠ 0))
    (h : ∀ m n, (fun i => (f i).entry m n, fun i => (g i).entry m n) ∈ R) :
    Links R f g := by
  let e (m n : Cell L) : R := ⟨_, h m n⟩
  have hp : Proper (fun m n => e m n ≠ 0) := by
    refine (hf.or hg).mono ?_
    intro m n hn
    by_contra! hc
    exact hn (Subtype.ext <| Prod.ext (funext hc.1) (funext hc.2))
  exact ⟨hp.matrix, fun _ => LM.ext (by intros; rfl), fun _ => LM.ext (by intros; rfl)⟩

private lemma Links.entries (h : Links R f g) (m n : Cell L) :
    (fun i => (f i).entry m n, fun i => (g i).entry m n) ∈ R := by
  obtain ⟨z, h, h'⟩ := h
  simp_rw [h, h']
  exact (z.entry m n).2

private lemma Links.mul {f' : ∀ i, LM L (A i)} {g' : ∀ i, LM L (B i)}
    (h : Links R f g) (h' : Links R f' g') :
    Links R (fun i => f i * f' i) (fun i => g i * g' i) := by
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨y, hy, hy'⟩ := h'
  exact ⟨x * y, by simp [hx, hy], by simp [hx', hy']⟩

private lemma Links.sum {J : Type*} [Fintype J]
    (f : J → ∀ i, LM L (A i)) (g : J → ∀ i, LM L (B i))
    (h : ∀ j, Links R (f j) (g j)) :
    Links R (fun i => ∑ j, f j i) (fun i => ∑ j, g j i) := by
  choose z hf hg using h
  exact ⟨∑ j, z j, by simp [hf], by simp [hg]⟩

private lemma Links.diag
    (f : ∀ i, Cell L → A i) (g : ∀ i, Cell L → B i)
    (h : ∀ m, (fun i => f i m, fun i => g i m) ∈ R) :
    Links R (fun i => diagonal (f i)) (fun i => diagonal (g i)) :=
  ⟨diagonal (fun m => ⟨_, h m⟩), fun _ => by rw [LM.mapRing_diagonal]; rfl,
    fun _ => by rw [LM.mapRing_diagonal]; rfl⟩

end

/-- Width and band in units of the leaf cell scale. -/
abbrev comb {A : Type*} [Ring A] {G : Grid A} (W : Weft G) (P : G.Pair) (r a : ℝ) :=
  let c := (P.track false).scale
  (W.slot P (c * r)).write false (c * a)

/-- Part of one leaf cell, in dimensionless units. -/
abbrev chip {A : Type*} [Ring A] {G : Grid A} (P : G.Pair) (j : ℤ) (a b : ℝ) :=
  let c := (P.track false).scale
  (P.track false).part j (c * a) (c * b)

open CategoryTheory.Limits CategoryTheory.Category

variable {I : Type*} {C : I → Type*}
  [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C) (X Y : U.Raw) (θ : X ⟶ Y)

/-- Intertwining. -/
def Like (x : ∀ i, End (X.rep i)) (y : ∀ i, End (Y.rep i)) : Prop :=
  U.rawArrow X X (fun i => (x i).coeHom) ≫ θ = θ ≫ U.rawArrow Y Y (fun i => (y i).coeHom)

private def span : Subring ((∀ i, End (X.rep i)) × ∀ i, End (Y.rep i)) where
  carrier := {z | Like U X Y θ z.1 z.2}
  zero_mem' := by
    change U.rawArrow X X (fun _ => 0) ≫ θ = θ ≫ U.rawArrow Y Y (fun _ => 0)
    simp
  one_mem' := by
    change U.rawArrow X X (fun _ => 𝟙 _) ≫ θ = θ ≫ U.rawArrow Y Y (fun _ => 𝟙 _)
    simp
  add_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h k
    simp only [_root_.Set.mem_ofPred_eq, Like] at h k
    change U.rawArrow X X (fun i => (a i).coeHom + (c i).coeHom) ≫ θ =
      θ ≫ U.rawArrow Y Y (fun i => (b i).coeHom + (d i).coeHom)
    rw [U.rawArrow_add, U.rawArrow_add, Preadditive.add_comp, Preadditive.comp_add, h, k]
  neg_mem' := by
    rintro ⟨a, b⟩ h
    simp only [_root_.Set.mem_ofPred_eq, Like] at h
    change U.rawArrow X X (fun i => -(a i).coeHom) ≫ θ =
      θ ≫ U.rawArrow Y Y (fun i => -(b i).coeHom)
    rw [U.rawArrow_neg, U.rawArrow_neg, Preadditive.neg_comp, Preadditive.comp_neg, h]
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h k
    simp only [_root_.Set.mem_ofPred_eq, Like] at h k
    change U.rawArrow X X (fun i => (c i).coeHom ≫ (a i).coeHom) ≫ θ =
      θ ≫ U.rawArrow Y Y (fun i => (d i).coeHom ≫ (b i).coeHom)
    rw [← U.rawArrow_comp_rawArrow, ← U.rawArrow_comp_rawArrow,
      assoc, h, ← assoc, k, assoc]

/-- Glitter lemma for probes. -/
theorem run
    {G : ∀ i, Grid (End (X.rep i))}
    {H : ∀ i, Grid (End (Y.rep i))}
    (W : ∀ i, Weft (G i)) (V : ∀ i, Weft (H i))
    (P : ∀ i, (G i).Pair) (Q : ∀ i, (H i).Pair)
    (hstrip : ∀ j a b, Like U X Y θ
      (fun i => chip (P i) j a b)
      (fun i => chip (Q i) j a b))
    (hp : ∀ r, 0 < r → ∀ a, Proper
      (fun m n => ∃ i, (comb (W i) (P i) r a).entry m n ≠ 0))
    (hq : ∀ r, 0 < r → ∀ a, Proper
      (fun m n => ∃ i, (comb (V i) (Q i) r a).entry m n ≠ 0))
    (hwrite : ∀ r, 0 < r → ∀ a m n, Like U X Y θ
      (fun i => (comb (W i) (P i) r a).entry m n)
      (fun i => (comb (V i) (Q i) r a).entry m n))
    (Z : Probe) :
    Like U X Y θ (fun i => Z.run (W i) (P i)) (fun i => Z.run (V i) (Q i)) := by
  let R := span U X Y θ
  change (fun i => Z.run (W i) (P i), fun i => Z.run (V i) (Q i)) ∈ R
  unfold Probe.run
  dsimp only
  apply Links.entries
  apply Links.sum
  intro j
  iterate 4 apply Links.mul
  all_goals first
    | apply Links.diag; intro m; apply hstrip
    | exact Links.of_entries (hp _ Z.pos _) (hq _ Z.pos _) (hwrite _ Z.pos _)

end Glitter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
