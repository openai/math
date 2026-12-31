module

public import OAI.NumberTheory.Langlands.AG.ModelLift
public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.AG.StampIso
import OAI.NumberTheory.Langlands.AG.IsBlowup.Free

/-! # Models of ideal heights -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open QIdeal

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {t : Parameter G}

/-- Equip a stamp with trivial equivariance. -/
def QIdeal.Stamp.discrete (D : Stamp X) : EStamp (GD.discrete X) where
  L := ⟨{
    val := D.L.sheaf
    act := fun {A x y} _ h => (show x = y from h.src.symm.trans h.tgt) ▸
      (LinearMap.id : D.L.sheaf.obj x →ₗ[A] D.L.sheaf.obj x)
    act_bij h := by obtain rfl := h.src.symm.trans h.tgt; exact Function.bijective_id
    act_act h i _ _ _ := by
      obtain rfl := h.src.symm.trans h.tgt; obtain rfl := i.src.symm.trans i.tgt; rfl
    map_act _ h i _ _ _ _ := by
      obtain rfl := h.src.symm.trans h.tgt; obtain rfl := i.src.symm.trans i.tgt; rfl
  }, D.L.isLine⟩
  e := ⟨D.e, fun h _ => by obtain rfl := h.src.symm.trans h.tgt; rfl⟩

namespace VHeight

/-- Read the height from a vertical stamp. -/
structure Seal (h : VHeight t) (D : Stamp X) : Prop where
  vertical : t.genSet ⊆ D.ideal.good
  heq : ofIdeal t D.ideal = h

namespace Seal

variable {h : VHeight t} {D : Stamp X}

lemma over (s : Seal h D) (f : Y ⟶ X) : Seal (h.over f) (D.pull f) where
  vertical := by
    change _ ⊆ (D.ideal.pull _).good
    rw [QIdeal.good_pull, t.over_gen]; exact Set.preimage_mono s.vertical
  heq := by rw [← s.heq]; rfl

lemma eVertical (s : Seal h D) : D.discrete.Vertical t.bare := by
  intro A x hx
  refine (D.ideal.val_eq_top x).mpr (fun p => s.vertical ?_)
  rw [Parameter.genSet, Set.mem_compl_iff, t.point_zeroSet]
  exact fun e => p.isPrime.1 (p.asIdeal.eq_top_of_isUnit_mem e hx)

lemma read (s : Seal h D) : ofBare t s.eVertical.toVDiv = h :=
  (ofIdeal_stamp s.eVertical.extends_sec).symm.trans
    ((ofIdeal_ofSec_sec D).trans s.heq)

lemma rep (s : Seal h D) : Represented h :=
  ⟨1, Nat.one_pos, _, s.read.trans (one_smul _ _).symm⟩

lemma polar (s : Seal h D) {f : X ⟶ Y} (ha : RelAmple f D.L) : Polarized h f := by
  refine ⟨1, s.eVertical.primal, Nat.one_pos, ?_, ha⟩
  have e := s.read
  rw [s.eVertical.eq_neg, map_neg] at e
  rw [one_smul]; exact neg_eq_iff_eq_neg.mp e

lemma eq_ideal [RowsAPI k] (s : Seal h D) {C : Stamp X} (s' : Seal h C)
    (hx : Charted X) (hn : NormalP X) (hd : Dense t.genSet) :
    D.ideal = C.ideal :=
  EStamp.Same.ideal ((s.eVertical.eq_iff s'.eVertical ⟨hn.reduced, hd⟩).mp
    (ofBare_injective hx hn hd (s.read.trans s'.read.symm)))

end Seal

lemma Seal.ample [RowsAPI k] [AmpleAPI] {h : VHeight t} {D : Stamp X}
    (s : Seal h D) {f : X ⟶ Y} (p : Polarized h f)
    (hx : Charted X) (hn : NormalP X) (hd : Dense t.genSet) :
    RelAmple f D.L := by
  refine p.predetermines hx hn hd s.eVertical.primal Nat.one_pos ?_
  have e := s.read
  rw [s.eVertical.eq_neg, map_neg] at e
  rw [one_smul]; exact neg_eq_iff_eq_neg.mp e

variable [AmpleAPI] [BlowupAPI] [ChartedAPI k] [ChartedNormalizationAPI k]
variable {I : QIdeal X}

lemma ideal_model (hx : Charted X) (hn : NormalP X) (fg : I.FG) (hv : t.genSet ⊆ I.good) :
    ∃ (Y : Space k) (f : Y ⟶ X) (D : Stamp Y), (ofIdeal t I).IsModel f ∧
      Seal ((ofIdeal t I).over f) D ∧ D.ideal = I.pull f := by
  obtain ⟨Z, g, hg⟩ := hx.exists_blowup fg
  obtain ⟨E, eE, -⟩ := hg.exists_stamp
  have iso := hg.free.mono hv
  obtain ⟨Y, j, hy, ny, ji, jp, jo, jd⟩ := iso.normalizePreimage hg.domain hn t.genOpen
  have e : (E.pull j).ideal = I.pull (j ≫ g) := congrArg (QIdeal.pull · j) eE
  have s : Seal ((ofIdeal t I).over (j ≫ g)) (E.pull j) :=
    ⟨by rw [t.over_gen, e, QIdeal.good_pull]; exact Set.preimage_mono hv,
     by rw [e]; rfl⟩
  exact ⟨Y, _, _, ⟨hy, ny, jp.comp hg.proper, jo.comp iso,
    by rw [ptMap_comp']; exact jd, s.polar ((hg.ample E eE).pull ji.affine.quasiAffine)⟩,
    s, e⟩

lemma ideal_represented [RowsAPI k]
    (hx : Charted X) (hn : NormalP X) (hd : Dense t.genSet)
    (fg : I.FG) (h : I.vanishing ⊆ t.sec.zeroSet) :
    (ofIdeal t I).Represented ↔ ∃ D : Stamp X, D.ideal = I := by
  have hv : t.genSet ⊆ I.good := Set.compl_subset_compl.mpr h
  constructor
  · intro hr
    obtain ⟨Y, f, D, m, -, e⟩ := ideal_model hx hn fg hv
    obtain ⟨i, ei, -⟩ := m.modelLift hx hx hn hd
      (show t.Away t (𝟙 X) from fun _ _ h => h) hr
    exact ⟨D.pull i, show D.ideal.pull i = I from by rw [e, ← QIdeal.pull_comp, ei]; rfl⟩
  · rintro ⟨D, rfl⟩
    exact Seal.rep ⟨hv, rfl⟩

end VHeight
end OAI.NumberTheory.Langlands.AG
