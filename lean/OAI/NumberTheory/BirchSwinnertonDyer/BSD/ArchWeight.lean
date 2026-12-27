module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-!
# Archimedean sector weights

A locally constant integer weight on archimedean sectors acts on any
integral model on an arch marker. Binary sector decomposition; the
only extra hypothesis on the model is binary Chinese remainders
for disjoint cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P2 SharedCat Log BSD.Bound TopologicalSpace

local notation "∞" => Place.infinite ratInf

lemma ArchSector.toPlace_ofRep (g : GQ) :
    toPlace (ofRep g) = g • PlaceOver.origin ∞ := by
  refine Subtype.ext (AbsPlace.ext_abs fun x => ?_)
  rw [toPlace_abs, norm_emb_ofRep, PlaceOver.val_smul,
    AbsPlace.abs_smul, AbsPlace.abs_origin]
  exact ratInf.norm_complexClosure _

namespace P4.ArchPiece

def asPlace (U : Clopens ArchSector) : Clopens (PlaceOver ∞) :=
  ⟨_, U.isClopen.preimage ArchSector.toPlace.symm.continuous⟩

variable {α I : Type} {u : α → ℝ}
variable (s : Cut (Ctrl u ℝ)) (U V : Clopens ArchSector) (i : α)

/-- The part of the arch marker on `U`. -/
def pole : Cut (Ctrl u Pole) :=
  ⟨⟨fun i => s.val i • Pole.sector ∞ (asPlace U),
    (Controlled.const _ _).pole_smul s.val.controlled⟩,
    fun i x => mul_nonneg (s.property i) (Pole.sector_nonneg _ _ x)⟩

open Classical in
lemma lab (x : PlaceOver ∞) :
    (pole s U).val i x.lab =
      if ArchSector.toPlace.symm x ∈ U then s.val i else 0 := by
  change _ * Pole.sector _ _ _ = _
  rw [Pole.sector_lab]
  split
  · rename_i h
    rw [ite_eq_left (show ArchSector.toPlace.symm x ∈ U from h), mul_one]
  · rename_i h
    rw [ite_eq_right (show ArchSector.toPlace.symm x ∉ U from h), mul_zero]

lemma off {x} (h : x ∉ Label.baseSet ∞) : (pole s U).val i x = 0 := by
  change _ * Pole.sector _ _ _ = _
  rw [Pole.sector_off _ _ h, mul_zero]

lemma top :
    pole s ⊤ = (atlas (Ctrl u Pole)).cut false s := by
  apply Subtype.ext
  refine Ctrl.ext (funext fun i => ?_)
  change s.val i • Pole.sector ∞ ⊤ = _
  rw [Pole.sector_top]
  rfl

lemma le : pole s U ≤ pole s ⊤ := by
  rw [top]
  exact fun i x => mul_le_mul_of_nonneg_left (Pole.sector_le _ _ x) (s.property i)

lemma plus (h : Disjoint (U : Set ArchSector) (V : Set ArchSector)) :
    pole s (U ⊔ V) = pole s U + pole s V := by
  apply Subtype.ext
  ext i x
  change (pole s _).val i x = (pole s U).val i x + (pole s V).val i x
  induction x using PlaceOver.lab_cases ∞ with
  | onLab x =>
    rw [lab, lab, lab]
    set y := ArchSector.toPlace.symm x
    have hh : y ∈ U ⊔ V ↔ y ∈ U ∨ y ∈ V := Iff.rfl
    by_cases hu : y ∈ U
    · have hv : y ∉ V := Set.disjoint_left.mp h hu
      simp [hh, hu, hv]
    · by_cases hv : y ∈ V
      · have hw := hh.mpr (.inr hv)
        rw [ite_eq_left hw, ite_eq_right hu, ite_eq_left hv, zero_add]
      · have hw := mt hh.mp (not_or.mpr ⟨hu,hv⟩)
        rw [ite_eq_right hw, ite_eq_right hu, ite_eq_right hv, zero_add]
  | off x hx =>
    rw [off s _ _ hx, off s _ _ hx, off s _ _ hx, add_zero]

lemma sep (h : Disjoint (U : Set ArchSector) (V : Set ArchSector)) :
    apart (pole s U).val (pole s V).val := by
  intro i x
  induction x using PlaceOver.lab_cases ∞ with
  | onLab x =>
    rw [lab, lab]
    split_ifs <;> simp
    rename_i hu hv
    exact (Set.disjoint_left.mp h hu hv).elim
  | off x hx =>
    rw [off s _ _ hx, off s _ _ hx]
    simp

def zone (j : I) : WZone I := .pin j ∞ ((pole s U).atIndex i)

lemma labels {j : I} {g} (h : (zone s U i j).Labels g) :
    ArchSector.ofRep (g j) ∈ U := by
  change 0 < (pole s U).val i (g j • PlaceOver.origin ∞).lab at h
  rw [lab, ← ArchSector.toPlace_ofRep, Homeomorph.symm_apply_apply] at h
  by_contra hn
  rw [ite_eq_right hn] at h
  exact lt_irrefl _ h

lemma zone_le (j : I) :
    zone s U i j ≤ (WKey.pin j ∞ (s.atIndex i)).zone :=
  WZone.Under.pin (by have := le s U; rw [top] at this; exact this i)

end P4.ArchPiece

namespace P4

open _root_.CategoryTheory CategoryTheory Limits ArchPiece

variable {α I : Type} {b : Budget α}

namespace ArchPiece

def cut (j : I) (s : Cut (Ctrl b.u ℝ)) (U : Clopens ArchSector) : Cut (OTb b I) :=
  unaryCut j (pole s U)

variable (j : I) (s : Cut (Ctrl b.u ℝ)) (U V : Clopens ArchSector)

lemma cut_plus (h : Disjoint (U : Set ArchSector) (V : Set ArchSector)) :
    cut j s (U ⊔ V) = cut j s U + cut j s V := by
  rw [cut, plus s U V h]
  exact Subtype.ext (Twist.unary_add j _ _)

lemma cut_le : cut j s U ≤ cut j s ⊤ :=
  Twist.unary_mono j (show (pole s U).val ≤ _ from le s U)

/-- Induct a property of pieces, using a finite partition. -/
lemma induction {β : Type*} (φ : ArchSector → β) (hφ : IsLocallyConstant φ)
    (P : Clopens ArchSector → Prop)
    (atom : ∀ U w, (∀ x ∈ U, φ x = w) → P U)
    (join : ∀ U V : Clopens ArchSector, Disjoint (U : Set ArchSector) (V : Set ArchSector) →
      P U → P V → P (U ⊔ V)) : P U := by
  suffices ∀ t : Set β, t.Finite → (∀ x ∈ U, φ x ∈ t) → P U from
    this _ hφ.range_finite fun x _ => ⟨x,rfl⟩
  intro t ht
  induction t, ht using Set.Finite.induction_on generalizing U with
  | empty =>
    intro h
    exact atom U (φ 1) (fun x hx => False.elim (h x hx))
  | @insert w t _ _ ih =>
    intro h
    let V : Clopens ArchSector := ⟨_, hφ.isClopen_fiber w⟩
    have eq : U ⊓ V ⊔ U ⊓ Vᶜ = U := by rw [← inf_sup_left]; simp
    rw [← eq]
    exact join _ _ (Set.disjoint_left.mpr fun _ h h' => h'.2 h.2)
      (atom _ w (fun _ hx => hx.2))
      (ih _ (fun x hx => (h x hx.1).resolve_left hx.2))

end ArchPiece

variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}

omit [R.World] in
lemma ArchPiece.cuts (j : I) (s : Cut (Ctrl b.u ℝ)) (U : Clopens ArchSector)
    (t : Sonde R b B) :
    t.cuts (.ord b I) [cut j s U] = (zone s U t.i j).scuts t.p := by
  exact congrArg (fun x => [x]) (t.tw_cut_unaryCut (.ord b I) j (pole s U))

variable [Finite I] [LinearOrder I]

namespace Station

variable {S : Station R B (.ord b I)} {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}
variable {d : OTb b I} {j : I} {s : Cut (Ctrl b.u ℝ)}

lemma Pledge.piece (p : S.Pledge [cut j s ⊤] d f) (U : Clopens ArchSector) :
    S.Pledge [cut j s U] d f :=
  p.res (p.src.shrink (cut_le ..)) (p.tgt.shrink (cut_le ..))
    (restr_shrink (cut_le ..))

lemma Pledge.sectors (p : S.Pledge [cut j s ⊤] d f)
    (hy : Chinese (RΓ (S.X y)))
    {β : Type*} {φ : ArchSector → β} (hφ : IsLocallyConstant φ)
    (h : ∀ (U : Clopens ArchSector) (w : β), (∀ x ∈ U, φ x = w) → S.Has [cut j s U] d f) :
    S.Has [cut j s ⊤] d f := by
  apply ArchPiece.induction _ φ hφ (fun U => S.Has [cut j s U] d f) h
  intro U V dis l m
  exact (p.piece _).crt (cut_plus _ _ _ _ dis)
    (l.tgt.reg.iso_of_mem (S.scan p.tgt.valid).pm.toIsSheaf
      (List.mem_singleton_self _) (hy j (sep _ _ _ dis))) l m

variable {φ : ArchSector → ℤ}

omit [Finite I] [LinearOrder I] in
lemma arch_piece_top (j : I) (s : Cut (Ctrl b.u ℝ)) :
    (Gate.arch j s).cuts (.ord b I) = [cut j s ⊤] := by
  rw [cut, top]
  rfl

/-- Integral lift of arch sector weights on the arch marker. -/
lemma Slot.archWeight (hx : S.Slot ((Gate.arch j s).cuts (.ord b I)) x)
    (cr : Chinese (RΓ (S.X x))) (hφ : IsLocallyConstant φ) :
    S.Has ((Gate.arch j s).cuts (.ord b I)) 0
      (fun i => (WAtom.archWeight (x i) j (s.atIndex i) φ).op) := by
  let f := fun i => (WAtom.archWeight (x i) j (s.atIndex i) φ).op
  have p : S.Pledge ((Gate.arch j s).cuts (.ord b I)) 0 f :=
    ⟨hx, hx, by simp [f], fun t =>
      WOp.Single.admits_gate t _ (by simp [WOp.Single, f])
        (WOp.archWeight_avail _ _ _ hφ)⟩
  rw [arch_piece_top] at p ⊢
  apply p.sectors cr hφ
  intro U w hw
  have q := p.piece U
  refine ⟨q.src,q.tgt,q.cost,q.admits, w • Sat.id _, ?_⟩
  intro t
  have hz := zone_le s U t.i j
  let z := zone s U t.i j
  have wf : z.WFAt t.p := WZone.WFAt.of_le ((WKey.wfAt_zone ..).mpr (by simp)) hz (by simp)
  have acc : t.sense.Accurate z.Fits (t.cuts (.ord b I) [cut j s U]) z.Labels := by
    rw [ArchPiece.cuts]; exact t.sense.accurate_self wf
  apply ((Shows.id q.src).zsmul w).rel_eval acc (q.cost _) (q.admits t).heard
  · simpa [f] using WZone.fits_of_le hz
  · intro g hg
    simp only [f, WOp.testMat, Pi.smul_apply, Pi.one_apply, WAtom.op_eq,
      WOp.mat_atom, WAtom.archWeight_mat, WAtom.archWeight_key, WKey.label_pin,
      hw _ (labels s U t.i hg)]
    ext k l
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, map_zsmul]
    split <;> simp

/-- The `Basic.archWeight` operation follows from plot CRT. -/
lemma works_archWeight [S.Standard] (cr : ∀ v, S.Valid v → Chinese (RΓ (S.X v)))
    (hx : S.Valid x) (j : I) (s : Cut (Ctrl b.u ℝ)) (hφ : IsLocallyConstant φ) :
    S.Works (.arch j s) 0 (fun i => (WAtom.archWeight (x i) j (s.atIndex i) φ).op) where
  wf := trivial
  single := by simp [WOp.Single]
  avail _ := WOp.archWeight_avail _ _ _ hφ
  has := (S.gate (k := .arch j s) trivial hx).archWeight (cr _ hx) hφ
  has_right {w} hw := by
    have h := S.valid_mul hx hw
    simpa [WAtom.right_archWeight] using
      (S.gate (k := .arch j s) trivial h).archWeight (cr _ h) hφ

end Station
end P4
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
