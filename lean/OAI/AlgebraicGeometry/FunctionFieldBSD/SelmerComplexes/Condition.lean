module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic

/-!
# Local conditions

For an algebraic group on the Laurent line, local subgroups
(arithmetic and geometric). `Condition.Sound` denotes the descent
condition we will require.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
open La

variable (p : ℕ) [Fact p.Prime]

abbrev tip (v : Bool) : (Sp (G p)).pt (L p) := Sp.pt (ι v)

abbrev tipg (v : Bool) : (Sp (G p)).pt (Lg p) := Sp.pt ((cL p).comp (ι v))

lemma tip_map_cL (v : Bool) : (tip p v).map (cL p) = tipg p v :=
  Sp.pt_map _ _

lemma φL_comp_cL :
    (φL p).toRingHom.comp (cL p) = cL p := by
  apply RingHom.ext; intro x
  apply (aL p).injective
  change aL p ((aL p).symm (cL p x)) = _
  rw [RingEquiv.apply_symm_apply]
  apply Subtype.ext
  change Lmap (ck p) x = Lequiv (ak p) (Lmap (ck p) x)
  ext
  rw [coeff_Lequiv, coeff_Lmap, ak_ck]

lemma tipg_map_φL (v : Bool) :
    (tipg p v).map (φL p).toRingHom = tipg p v := by
  rw [← tip_map_cL, Scheme.pt.map_map, φL_comp_cL]

variable {p}

structure Condition (A : AGp (Sp (G p))) where
  ar (v : Bool) : AddSubgroup (A.pt (tip p v))
  geo (v : Bool) : AddSubgroup (A.pt (tipg p v))
  base_mem (v : Bool) {x} : x ∈ ar v →
    A.map _ (tip_map_cL p v) x ∈ geo v
  frob_mem (v : Bool) {x} : x ∈ geo v →
    A.map _ (tipg_map_φL p v) x ∈ geo v

namespace Condition
variable {A : AGp (Sp (G p))} (D : Condition A) (v : Bool)

def base : D.ar v →+ D.geo v :=
  ((A.map _ (tip_map_cL p v)).comp (D.ar v).subtype).codRestrict (D.geo v)
    fun x => D.base_mem v x.property

def frob : D.geo v →+ D.geo v :=
  ((A.map _ (tipg_map_φL p v)).comp (D.geo v).subtype).codRestrict (D.geo v)
    fun x => D.frob_mem v x.property

def diff : D.geo v →+ D.geo v := .id _ - D.frob v

structure Sound : Prop where
  inj (v : Bool) : Function.Injective (D.base v)
  exact (v : Bool) : Function.Exact (D.base v) (D.diff v)
  co (v : Bool) (n : ℕ) : 0 < n →
    Function.Bijective fun x : D.geo v ⧸ (D.diff v).range => n • x

abbrev Q := ∀ v, A.pt (tip p v) ⧸ D.ar v

def loc : A.ratPt →+ D.Q :=
  AddMonoidHom.pi fun v => (QuotientAddGroup.mk' _).comp (A.ratMap (tip p v))

theorem loc_eq_zero_iff (x : A.ratPt) :
    D.loc x = 0 ↔ ∀ v, A.ratMap (tip p v) x ∈ D.ar v := by
  rw [funext_iff]
  exact forall_congr' fun v => QuotientAddGroup.eq_zero_iff _

theorem val_base (x : D.ar v) :
    (D.base v x).val = A.map _ (tip_map_cL p v) x := rfl

theorem val_frob (x : D.geo v) :
    (D.frob v x).val = A.map _ (tipg_map_φL p v) x := rfl

theorem frob_base (x : D.ar v) : D.frob v (D.base v x) = D.base v x := by
  apply Subtype.ext
  rw [val_frob, val_base, AGp.map_map]
  exact DFunLike.congr_fun (AGp.map_congr (φL_comp_cL p)) _

end Condition

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
