module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Side
public import OAI.NumberTheory.Langlands.GField.Rgb

/-!
# Local badges

The local face tags and aligned labels at a finite Galois level.
`badge p F r` is the sector where the absolute tag F.side equals r.
`ico p F s` is the clopen of Gp with local projection through F in s.
`label p F r s g` is the edge color allowed given x-tag r, y-tag s,
and relative element g∈Gp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Filter TopologicalSpace Raster

variable (p : ℕ) [Fact p.Prime] (F : GField)

def badgeSpot (r : F.G) : Spot p :=
  ⟨{w | F.proj w.side = r}, (Face.step_side p F).map (· = r)⟩

def badge (r : F.G) : Sector p :=
  (badgeSpot p F r).sector

def ico (s : Set F.G) : Clopens (Gp p) :=
  ⟨_, (F.rgb s).isClopen.preimage (base p).galMap.continuous⟩

def label (r s : F.G) (g : Gp p) : F.G :=
  r * F.localProj (base p) g * s⁻¹

lemma existsUnique_badge (x : Ray p) : ∃! r, x ∈ badge p F r :=
  ⟨_, rfl, fun _ h => Eq.symm h⟩

lemma sum_badge : ∑ r, (badge p F r).ind = 1 := by
  simp only [Sector.ind]
  rw [Chip.idemp_sum (a := ⊤) _ _ (fun _ => le_top)
    (fun x _ => existsUnique_badge _ _ x), Chip.idemp_top]

variable {p F} {E : GField} {r s : F.G}

@[simp] lemma mem_badgeSpot {w : Face p} :
    w ∈ badgeSpot p F r ↔ F.proj w.side = r := Iff.rfl

@[simp] lemma mem_badge {x : Ray p} :
    x ∈ badge p F r ↔ F.proj x.face.side = r := Iff.rfl

lemma badge_disjoint (p : ℕ) [Fact p.Prime] (h : r ≠ s) :
    Disjoint (badge p F r) (badge p F s) := by
  intro t h₁ h₂ x hx
  exact (h ((mem_badge.mp (h₁ hx)).symm.trans (mem_badge.mp (h₂ hx)))).elim

variable (p)

lemma badgeSpot_res (h : E ≤ F) (r : F.G) :
    badgeSpot p F r ≤ badgeSpot p E (GField.res h r) := by
  intro w hw
  simp [← mem_badgeSpot.mp hw]

lemma badge_res (h : E ≤ F) (r : F.G) :
    badge p F r ≤ badge p E (GField.res h r) :=
  fun _ h' => badgeSpot_res p h r h'

lemma badgeSpot_cell (r : F.G) :
    badgeSpot p F r ≤ Spot.cell F (r • F.visible (base p)) := by
  intro w hw
  rw [← mem_badgeSpot.mp hw, Spot.mem_cell, w.proj_side]

lemma badge_cell (r : F.G) :
    badge p F r ≤ (Spot.cell F (r • F.visible (base p))).sector :=
  fun _ h => badgeSpot_cell p r h

variable {p}

lemma badge_eval {x : Ray p} (hx : x ∈ badge p F r) (a : F) :
    x.face.eval (F.emb a) = F.localCp (base p) (r⁻¹ a) := by
  rw [← mem_badge.mp hx, ← map_inv]
  change algebraMap _ _ ((base p).bar (x.face.side⁻¹ (F.emb a))) = _
  rw [← F.emb_proj]
  rfl

@[simp] lemma res_localProj (h : E ≤ F) (g : Gp p) :
    GField.res h (F.localProj (base p) g) = E.localProj (base p) g :=
  GField.res_proj ..

@[simp] lemma mem_ico {s : Set F.G} {g : Gp p} :
    g ∈ ico p F s ↔ F.localProj (base p) g ∈ s := Iff.rfl

lemma ico_res (p : ℕ) [Fact p.Prime] (h : E ≤ F) (s : Set E.G) :
    ico p F (GField.res h ⁻¹' s) = ico p E s := by
  ext g
  simp

lemma eventually_ico (U : Clopens (Gp p)) :
    ∀ᶠ F : GField in atTop, ∃ s, ico p F s = U := by
  filter_upwards [GField.eventually_proj_clopen (base p).galMap.continuous
    (galMap_base_injective p) U] with F ⟨s,hs⟩
  refine ⟨s,?_⟩
  ext g
  exact hs g

@[simp] lemma res_label (h : E ≤ F) (r s : F.G) (g : Gp p) :
    GField.res h (label p F r s g) = label p E (GField.res h r) (GField.res h s) g := by
  simp [label]

lemma label_inv (r s : F.G) (g : Gp p) :
    label p F r s g⁻¹ = (label p F s r g)⁻¹ := by
  simp [label, mul_assoc]

lemma label_eq_iff {σ : F.G} {g : Gp p} :
    label p F r s g = σ ↔ F.localProj (base p) g = r⁻¹ * σ * s := by
  rw [label, mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]

lemma exists_label (p : ℕ) [Fact p.Prime] (r s σ : F.G) :
    (∃ g, label p F r s g = σ) ↔
      σ • s • F.visible (base p) = r • F.visible (base p) := by
  simp only [label_eq_iff]
  change r⁻¹ * σ * s ∈ (F.localProj (base p)).range ↔ _
  rw [F.range_localProj, FinPlace.mem_decomp, mul_smul, mul_smul, inv_smul_eq_iff]

lemma label_speaker (p : ℕ) [Fact p.Prime] (F : GField) (a b : AbsGal ℚ) :
    label p F (F.proj (Face.orbit p a).side) (F.proj (Face.orbit p b).side)
      (speaker p a * (speaker p b)⁻¹) = F.proj (a * b⁻¹) := by
  rw [label_eq_iff]
  change F.proj ((base p).galMap _) = _
  simp [galMap_speaker, mul_assoc]

lemma label_eval {x y : Ray p} (hx : x ∈ badge p F r) (hy : y ∈ badge p F s)
    (g : Gp p) (a : F) :
    x.face.eval (F.emb (label p F r s g a)) = g • y.face.eval (F.emb a) := by
  rw [badge_eval hx, badge_eval hy, ← F.localCp_localProj]
  change F.localCp _ ((r⁻¹ * label p F r s g) a) = _
  rw [label, mul_assoc, inv_mul_cancel_left]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
