module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Aut
public import OAI.NumberTheory.Langlands.BlochKato.Section.BoxLift
import OAI.NumberTheory.Langlands.BlochKato.Section.PouchFam

/-!
# Fractional hull and extension closures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

lemma hasHulls : HasHulls := hulls_full

lemma hasExtLifts : HasExtLifts := ext_full

namespace Hull.BoxLift
variable {D : DivSys} {A : IntFam D} {F : Fam D}
  (I : Hull A F) (σ : A.Aut)

def selfExt : IntExtension (.id D.pr) A A where
  hom := σ.iso
  cut hp x := σ.cut_pos hp x
  ell := σ.ell

def act := lift I I (selfExt σ)

lemma read_act (p u) : read I p (act I σ u) = σ (read I p u) :=
  read_lift I I (selfExt σ) monotone_id p u

lemma compare {u v} (h : ∀ p, read I p u ≤ read I p v) : u ≤ v := by
  rw [←density I u,←density I v]
  exact iSup_mono fun p => (gc I p).monotone_l (h p)

lemma read_eq {u v} (h : ∀ p, read I p u = read I p v) : u = v :=
  le_antisymm (compare I (fun p => (h p).le)) (compare I (fun p => (h p).ge))

lemma act_inc (x) : act I σ (I.inc x) = I.inc (σ x) :=
  lift_inc I I (selfExt σ) monotone_id x

lemma act_ord {u v} : act I σ u ≤ act I σ v ↔ u ≤ v := by
  constructor
  · intro h
    refine compare I fun p => ?_
    have := (gc I p).monotone_u h
    rwa [read_act,read_act,σ.iso.le_iff_le] at this
  · intro h
    refine compare I fun p => ?_
    rw [read_act,read_act,σ.iso.le_iff_le]
    exact (gc I p).monotone_u h

def sym : F.Aut where
  iso := {
    toFun := act I σ
    invFun := act I σ⁻¹
    left_inv u := read_eq I fun p => by rw [read_act,read_act,σ.inv_apply_apply]
    right_inv u := read_eq I fun p => by rw [read_act,read_act,σ.apply_inv_apply]
    map_rel_iff' := act_ord I σ}
  ell := lift_ell I I (selfExt σ) monotone_id (fun _ => rfl)
  cut_pos {p} _ := lift_cut I I (selfExt σ) monotone_id (fun q => ⟨q,le_rfl⟩) p
  scalar_pos {d} h := by
    change act I σ _ = _
    rw [←I.scalar h,act_inc,σ.scalar_pos h]

def symLift : A.Aut →* F.Aut where
  toFun := sym I
  map_one' := by
    ext x
    change act I 1 x = x
    exact read_eq I fun p => read_act I 1 p x
  map_mul' f g := by
    ext x
    change act I (f*g) x = act I f (act I g x)
    exact read_eq I fun p => by rw [read_act,read_act,read_act]; rfl

end Hull.BoxLift

lemma hasSymLifts : HasSymLifts :=
  fun I => ⟨Hull.BoxLift.symLift I, Hull.BoxLift.act_inc I⟩

end OAI.NumberTheory.Langlands.BlochKato.Section
