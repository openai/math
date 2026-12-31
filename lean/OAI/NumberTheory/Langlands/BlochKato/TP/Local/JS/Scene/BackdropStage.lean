module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene.Backdrop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed.Wrap
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairCuts

/-!
# Supply geometric backdrop from stage-like hypotheses
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Scene
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}

section

private theorem small {X : DC E.R} (n : X.Nonneg) (h : X.Polished) :
    E.length (X.cycles 0) ≠ ⊤ ∧ E.Stone (X.cycles 0) := by
  rw [E.length_equiv (LinearEquiv.ofBijective _ n.bij)]
  exact ⟨h.finite 0, Point.Stone.of_bijective (h.stone 0) (E.equivar_linearMap _) n.bij⟩

private def I (s : Scene p F) : Finset ℕ := {s.x, s.y}

private theorem tree {e} (he : s.zone e) :
    LoomTree (shortRoad K) s.I (s.edge e) :=
  .edge s.ne he.nonneg he.compact he.flip.compact

variable (s)

private def nib (_s : Scene p F) (t : ℝ) : Pole K :=
  Pole.pin K ((⊤ : Spot p).tick t)

private lemma nib_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ s.nib t :=
  (Pole.pin_nonneg ..).mpr (map_nonneg _ ht)

private lemma nib_width (t : ℝ) : Pole.width (s.nib t) = t * Real.log p := by
  simp [nib, Spot.tick_apply]

variable {s} {P : Packets K} {a : ℕ → ℝ}
  (loom : F.Loom (P.bed a) (shortRoad K))
  (polished : F.Polished)
  (boost : F.Boost (P.bed a) (shortRoad K))
  {e : Seam K} (he : s.zone e)

include he loom

private lemma contact_monic (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    F.Monic (s.edge e) (timer p (tack K i) t) :=
  (tree he).monic_mark loom i (s.nib_nn ht)

include polished in
private lemma edge_fin (d : Paint K) : (F.slot (s.edge e) d).Polished :=
  polished.slot (Set.finite_singleton _) (loom.reg (tree he).forest) d

include polished in
private lemma contact_fin (i : ℕ) (d) {t : ℝ} (ht : 0 ≤ t) :
    (F.slot (insert (timer p (tack K i) t) (s.edge e)) d).Polished :=
  polished.slot ((Set.finite_singleton _).insert _)
    (loom.reg ((tree he).forest_insert_mark i (s.nib_nn ht))) d

include polished boost in
private lemma track {i : ℕ} (hi : i ∈ s.I) {d} (hd : (P.bed a).Wrap (s.I : Set ℕ) d) :
    Track F (timer p (tack K i)) (s.edge e) d where
  reg := (F.radReg_iff _).mpr fun _ ht => contact_monic loom he i ht
  pos := loom.pos
  finite _ _ ht := (small (loom.pos.slot _ _) (contact_fin loom polished he i _ ht)).1
  van u t ht := by
    obtain ⟨l,legal,eq,sub,pay⟩ := (tree he).mark_at hi (s.nib_nn ht)
    have hot := (hd.sub_mark hi (s.nib u)).hot
    change (F.slot (insert (mark i (s.nib t)) (s.edge e)) _).Van 1
    rw [← eq]
    apply boost.upper legal ∅ (by simpa [pay]) _ 1 (by simp)
    rw [pay, Finset.coe_empty, Set.empty_union]
    exact hot

private lemma spend_contact :
    Spend F (P.bed a) s.x s.y (s.u e) (s.b * Real.log p + exp (-s.l)) where
  aligned := loom.toAligned
  ne := s.ne
  nonneg := (seam_nonneg_iff s.ne).mpr he.nonneg
  monic _ hp := (tree he).monic_mark loom s.x hp
  swap u hu := by
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have v := div_nonneg hu hl.le
    refine ⟨s.nib (s.b + exp (-s.l)*(u/Real.log p)),_,⟨(tree he).monic_mark loom s.y (s.nib_nn v), (s.link he).guardX v⟩, ?_, ?_⟩
    · rw [Packets.bed_pole, nib_width, add_mul, mul_assoc, div_mul_cancel₀ _ hl.ne']
      linarith only [Real.exp_pos (-s.l), mul_nonneg (mul_nonneg s.thick hl.le) hu]
    · rw [Packets.bed_pole, nib_width, div_mul_cancel₀ _ hl.ne']

omit he
include polished boost

theorem backdrop (eq : s.wrap = (P.bed a).Wrap {s.x,s.y}) :
    s.Backdrop := by
  have ex : s.x ∈ s.I := by simp [I]
  have ey : s.y ∈ s.I := by simp [I]
  replace eq : s.wrap = (P.bed a).Wrap (s.I : Set ℕ) := by simpa [I] using eq
  refine {
    trackX := fun he hd => track loom polished boost he ex (eq ▸ hd)
    trackY := fun he hd => track loom polished boost he ey (eq ▸ hd)
    stone := fun he _ _ ht => (small (loom.pos.slot _ _) (contact_fin loom polished he s.x _ ht)).2
    monic := fun he _ ht => (contact_monic loom he s.x ht).back
      ((seam_nonneg_iff s.ne).mpr he.nonneg)
    sub := ?_
    pos := loom.pos
    finite0 := fun he _ => (small (loom.pos.slot _ _) (edge_fin loom polished he _)).1
    finite1 := fun he _ => (edge_fin loom polished he _).finite _
    spend := ⟨P,a,_,?_,fun he => spend_contact loom he⟩
  }
  · intro d hd e
    rw [eq] at hd ⊢
    exact hd.sub_seam loom.ok ex ey e
  · exact add_nonneg (mul_nonneg s.thick (Real.log_nonneg
      (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))) (Real.exp_pos _).le

end

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
