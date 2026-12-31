module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Chime.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.LitRay
public import OAI.NumberTheory.Langlands.Row.RowIso
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.ScoreTensorSpace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.StringLaw

/-! Local shear test for calibrated probes. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum

open CategoryTheory.Langlands
open FB Row Filter _root_.Topology BLine Cyc Rack
universe u

section
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}

/-- Pull score back through iso. -/
def through (i : IsoA X Y) (z : Score2 (Sb Y)) : Score2 (Sb X) :=
  i.symm.rankHom.mapScore2 z

lemma through_mem (i : IsoA X Y) (z : Score2 (Sb Y)) (u : ℝ) (x) :
    x ∈ (through i z).ge u ↔ i.hom x ∈ z.ge u := by
  change x ∈ i.symm.sub (z.ge u) ↔ _
  exact i.symm.mem_sub _ _

lemma through_mean (i : IsoA X Y) (z : Score2 (Sb Y)) :
    (through i z).mean = z.mean := by
  change (i.symm.rankHom.mapScore z.toScore).mean = z.mean
  simp

lemma through_dist (i : IsoA X Y) (z w : Score2 (Sb Y)) :
    dist (through i z) (through i w) = dist z w := by
  simp only [through, RankHom.dist_mapScore2, IsoA.scale_rankHom, Real.sqrt_one, one_mul]
end

variable [GenericKit.{u}] [VelocityKit.{u}] [LMS.CompletionTheory.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {A B : Row (FB C)} {p : ℕ} [Fact p.Prime]
variable {W : Set (BLine (K p)) → Gens (system C) (K p) → Prop}

lemma Lit.flare [MarkGeoAPI.{u,0}] (z : A.Burst) :
    Lit W (fun _ t => A.flare z t) := by
  refine straight _ (dist z 0 / √A.dim) (A.flare_begin z) ?_
  intro s t hs h
  rw [A.dist_flare z hs (hs.trans h), abs_of_nonpos (sub_nonpos.mpr h), neg_sub, mul_comm]

section
variable (s : A.Same B) (f : Mor A.obj B.obj)
open scoped Ac

abbrev hatch := (gen C).iso (Iso.shear s f).toIsoA

omit [VelocityKit] [LMS.CompletionTheory]
lemma hatch_fst :
    (hatch s f).hom ≫ₐ bip.fst = bip.fst := by
  change (gen C).map (bip.shear f).hom ≫ₐ (gen C).map bip.fst = (gen C).map bip.fst
  rw [← AF.map_seq, bip.shear_hom_fst]

lemma hatch_snd :
    (hatch s f).hom ≫ₐ bip.snd = bip.snd + bip.fst ≫ₐ (gen C).map f := by
  change (gen C).map (bip.shear f).hom ≫ₐ (gen C).map bip.snd =
    (gen C).map bip.snd + (gen C).map bip.fst ≫ₐ (gen C).map f
  rw [← AF.map_seq, bip.shear_hom_snd, AF.map_add, AF.map_seq]

lemma mirror_hatch (l : B.Burst) (h : A.Burst) (z : B.Burst) (g : A.Burst)
    (le : l ≤ z)
    (pre : ∀ u x, x ∈ g.ge u ↔ x ∈ h.ge u ∧ (gen C).map f x ∈ z.ge u) :
    Mirror s l (through (hatch s f) (h.prod z)) g := by
  intro u p hp
  have hy : bip.snd.act p ∈ z.ge u := le u hp
  rw [through_mem, pre]
  change (bip.fst.act ((hatch s f).hom p) ∈ h.ge u ∧
    bip.snd.act ((hatch s f).hom p) ∈ z.ge u) ↔ _
  erw [← Mor.seq_apply, ← Mor.seq_apply]
  erw [hatch_fst, hatch_snd, Mor.add_apply, Mor.seq_apply]
  refine and_congr_right fun _ => ⟨?_, fun hr => (z.ge u).add_mem hy hr⟩
  intro ha
  simpa using (z.ge u).sub_mem ha hy

end

lemma through_flaring (i : A.Iso B) {z : ℝ → system C B} {s}
    (hs : Flaring z s) :
    Flaring (fun t => (system C).act i.symm (z t)) (through ((gen C).iso i.toIsoA) s) := by
  apply hs.act
  intro u a
  rw [through_mem]
  change ((gen C).iso i.toIsoA).hom (((gen C).iso i.toIsoA).inv a) ∈ _ ↔ _
  rw [← Mor.seq_apply, IsoA.inv_hom]; simp

variable [MarkGeoAPI.{u,0}] {Q : Row (FB C)}

variable (s : (A * Q).Same B) (f : Mor (A * Q).obj B.obj)
variable (l : B.Burst) (h : (A * Q).Burst) (v : ℝ)
variable {bg : K p → ℝ → system C B} (hb : Lit W bg)

def scuttle (s : (A * Q).Same B) (f : Mor (A * Q).obj B.obj)
    (l : B.Burst) (h : (A * Q).Burst) (v : ℝ)
    {bg : K p → ℝ → system C B} (hb : Lit W bg) :
    Chime W A where
  Q := Q
  B := B
  h := s
  bg a t := (system C).act (Iso.shear s f).symm
    ((system C).sum s ((A * Q).flare h t) (bg a t))
  floor _ t := B.flare l t
  level := (h.mean + v) / (A * Q).dim
  bl := ((Lit.flare h).sum hb s).act _
  fl := .flare _

set_option backward.isDefEq.respectTransparency.types false in
lemma crosses {a : K p} {x : A.Burst} {ε}
    (z : B.Burst) (g : (A * Q).Burst)
    (hz : Flaring (bg a) z) (le : l ≤ z) (mean : z.mean = v)
    (pre : ∀ u x, x ∈ g.ge u ↔ x ∈ h.ge u ∧ (gen C).map f x ∈ z.ge u)
    (dist : dist (FG.tensorFlag x (0 : Q.Burst)) g / √((A * Q).dim) ≤ ε) :
    (scuttle s f l h v hb).Cross ε a x := by
  refine ⟨l, _, g, Flaring.refl l, through_flaring _ ((.refl h : Flaring ..).sum hz s),
    mirror_hatch s f l h z g le pre, ?_, dist⟩
  rw [through_mean]

  rw [Score2.toScore_prod, Score.mean_prod, mean]
  · rfl
  all_goals exact (Score2.l2 _).l1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
