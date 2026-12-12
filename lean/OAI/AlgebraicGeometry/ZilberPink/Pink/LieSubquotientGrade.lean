module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientRep
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureWeights

/-!
# Plates on a single weight grade
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp DirectSum Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace DeligneAction
variable {V : Type} [AddCommGroup V] [Module ℂ V] (s : DeligneAction V)

/-- A single weight. -/
abbrev band (j : ℤ) := part s.piece (fun i => i.1+i.2 = j)

lemma band_le (j) : s.band j ≤ s.W j :=
  part_mono _ fun _ h => le_of_eq h

lemma band_sup (j) : s.band j ⊔ s.W (j-1) = s.W j := by
  rw [band,W,W,part_sup]
  congr; ext; omega

lemma band_stable (t) {j x} (hx : x ∈ s.band j) : s.act t x ∈ s.band j :=
  map_part_le (s.map_piece_self t) _ ⟨_,hx,rfl⟩

variable [FiniteDimensional ℂ V]

lemma band_disjoint (j) : Disjoint (s.band j) (s.W (j-1)) :=
  s.internal.part_disjoint (by intros; omega)

lemma mem_band (j x) :
    x ∈ s.band j ↔ ∀ z : ℂˣ, s.act (z,z) x = (z:ℂ)^(-j) • x := by
  have e := s.regrade onWeight (fun i => -(i.1+i.2)) FiltrationLimits.weight.test (-j)
  simp only [neg_inj] at e
  rw [band,← e,mem_cocharWeight]; rfl

end DeligneAction

variable {G H : QGrp} {h : Hodge G} {T S U : G.QSub} {j : ℤ}

/-- Lie pieces T,S are consecutive stages of W. -/
structure Hodge.Slab (h : Hodge G) (T S : G.QSub) (j : ℤ) : Prop where
  upper : T.skin = h.adj.W j
  lower : S.skin = h.adj.W (j-1)

lemma Hodge.stdOp_hue (h : Hodge G) (s v) : stdOp (h s) v = h.hue.act s v := by
  rw [stdOp_eq,h.hue_act]

lemma Hodge.stdOp_mem (h : Hodge G) {i v} :
    v ∈ h.hue.piece i ↔ ∀ s, stdOp (h s) v = char i.1 i.2 s • v := by
  simp only [stdOp_hue,h.hue.mem_piece]

namespace Hodge.Slab
variable (s : h.Slab T S j) (p : LieSubquotient T S)
include s

lemma band_le : h.adj.band j ≤ T.skin := s.upper.symm ▸ h.adj.band_le _

lemma restrict_inj : InjOn p.π (h.adj.band j : Set G.lie) := by
  intro X hX Y hY e
  have hx : X-Y ∈ h.adj.band j := sub_mem hX hY
  refine sub_eq_zero.mp ((Submodule.disjoint_def.mp (h.adj.band_disjoint j)) _ hx ?_)
  rw [← s.lower,← p.ker (s.band_le hx),map_sub,e,sub_self]

lemma restrict_surj (v) : ∃ X ∈ h.adj.band j, p.π X = v := by
  obtain ⟨X,hX,rfl⟩ := p.surj v
  rw [s.upper,← h.adj.band_sup,← s.lower] at hX
  obtain ⟨X,hx,Y,hY,rfl⟩ := Submodule.mem_sup.mp hX
  exact ⟨X,hx,by rw [map_add,p.π_zero hY,add_zero]⟩

lemma mem_piece_iff {i X} (hX : X ∈ h.adj.band j) :
    p.π X ∈ (h.map p.rep).hue.piece i ↔ X ∈ h.adj.piece i := by
  rw [stdOp_mem,adj_mem_piece]
  refine forall_congr' fun t => ?_
  change stdOp (p.rep (h t)) _ = _ ↔ _
  rw [← p.π_ad _ (s.band_le hX),← map_smul]
  exact (s.restrict_inj p).eq_iff (show G.ad (h t) X ∈ h.adj.band j from h.adj.band_stable t hX)
    ((h.adj.band j).smul_mem _ hX)

lemma diag (z : ℂˣ) (v : p.V) :
    stdOp (p.rep (h (z,z))) v = (z:ℂ)^(-j) • v := by
  obtain ⟨X,hX,rfl⟩ := s.restrict_surj p v
  rw [← p.π_ad _ (s.band_le hX)]
  change p.π (h.adj.act (z,z) X) = _
  rw [(h.adj.mem_band ..).mp hX z,map_smul]

lemma test (ht : h.Types) {i v} (hv : v ∈ (h.map p.rep).hue.piece i) (hn : v ≠ 0) :
    -1 ≤ i.1 ∧ -1 ≤ i.2 ∧ i.1+i.2 = j := by
  obtain ⟨X,hX,rfl⟩ := s.restrict_surj p v
  have hz : X ≠ 0 := fun he => hn (by rw [he,map_zero])
  have hY := (s.mem_piece_iff p hX).mp hv
  obtain ⟨a,b,-⟩ := h.types_iff.mp ht i X hY hz
  exact ⟨a,b,(h.adj.mem_part_iff hY hz _).mp hX⟩

lemma kernel (v : h.WeightReality U) : G.unipRad ≤ p.rep.kernel := by
  intro g hg
  rw [p.rep.mem_kernel,p.rep_eq_one]
  intro X hX
  rw [← sub_eq_zero,← map_sub]
  apply p.π_zero
  rw [s.lower]
  exact G.adTorch.lowers_W v.shape j X (s.upper ▸ hX) g hg

lemma descend (v : h.WeightReality U) {q : G.Hom H} (hq : q.RQ) :
    ∃ r : H.Rep p.n, r.comp q = p.rep :=
  hq.red_factor _ (s.kernel p v)

lemma bright (v : h.WeightReality U) (t) :
    (gl p.n).gal cc (p.rep (h t)) = p.rep (h (twist cc t.swap)) := by
  rw [← p.rep.gal, ← inv_mul_eq_one, ← map_inv, ← map_mul, ← p.rep.mem_kernel]
  exact s.kernel p v (v.drop.le (v.real t))
