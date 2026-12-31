module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Patch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime

/-!
# Moving forms away from a place

Forms connected by chains of moves away from v have common lower bounds
preserving images in v-local targets.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {P Q : R.G} {v w : R.Place}

@[expose] public section

/-- Connection by moves at places coprime to v. -/
def CoNear (v : R.Place) : Form P → Form P → Prop :=
  Relation.ReflTransGen (fun L M => ∃ w, v.Coprime w ∧ w.Near L M)

namespace CoNear

variable {L M N : Form P} {L' M' : Form Q}

theorem refl : v.CoNear L L := Relation.ReflTransGen.refl

theorem step (hc : v.Coprime w) (h : w.Near L M) : v.CoNear L M :=
  .single ⟨w, hc, h⟩

theorem symm (h : v.CoNear L M) : v.CoNear M L := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨w, hc, h⟩ := h
    exact Relation.ReflTransGen.trans (step hc h.symm) ih

theorem trans (h : v.CoNear L M) (k : v.CoNear M N) : v.CoNear L N := Relation.ReflTransGen.trans h k

theorem map (f : Form P → Form Q)
    (hf : ∀ {w : R.Place} {K K'}, w.Near K K' → w.Near (f K) (f K'))
    (h : v.CoNear L M) : v.CoNear (f L) (f M) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨w,hc,h⟩ := h
    exact trans ih (step hc (hf h))

theorem tensor (h : v.CoNear L M) (h' : v.CoNear L' M') :
    v.CoNear (L.tensor L') (M.tensor M') :=
  trans
    (map (fun X => X.tensor L') (fun g => g.tensor (.refl ..)) h)
    (map (fun Y => M.tensor Y) (fun g => (.refl _ M : Near _ M M).tensor g) h')

theorem bip (h : v.CoNear L M) (h' : v.CoNear L' M') :
    v.CoNear (L.bip L') (M.bip M') :=
  trans
    (map (fun X => X.bip L') (fun g => g.bip (.refl ..)) h)
    (map (fun Y => M.bip Y) (fun g => (.refl _ M : Near _ M M).bip g) h')

theorem reframe (h : v.CoNear L M) (e : IsoA P Q) :
    v.CoNear (L.reframe e) (M.reframe e) :=
  map _ (fun g => g.reframe _) h

end CoNear

end

variable {Y : R.C} {A : R.Bundle} {L M : Form A.gen}

private theorem full (hc : v.Coprime w) (hy : v.IsLocal Y) (f : Mor A.obj Y)
    (hl : L ≤ A.form) (hn : w.Near A.form L) :
    f.push (A.shadow L) = f.range := by
  let U := A.shadow L
  have hw : w.IsLocal U.quot := A.isLocal_shadow hl hn U.proj_epic (by simp [U])
  let S := f.push U
  have hv : v.IsLocal S.quot := hy.of_epic S.proj_epic
  have hl' : U ≤ (f ≫ₐ S.proj).ker := by
    rw [Mor.ker_seq, Sb.ker_proj, ← Mor.push_le_iff]
  have h : f.range ≤ S.proj.ker := by
    rw [Mor.range_le_ker_iff, ← U.proj_desc _ hl', hc.symm.eq_zero hw hv (U.desc _ hl'), Mor.seq_zero]
  rw [Sb.ker_proj] at h
  exact le_antisymm (Mor.push_le_range ..) h

private theorem same (hc : v.Coprime w) (hy : v.IsLocal Y) (f : Mor A.obj Y)
    (hl : L ≤ A.form) (hm : M ≤ L) (hn : w.Near L M) :
    f.push (A.shadow M) = f.push (A.shadow L) := by
  rw [← L.form_rep] at hm hn
  have h := full hc hy (A.fromForm hl ≫ₐ f) hm hn
  rw [Mor.seq_push, Mor.range_seq, A.range_fromForm] at h
  have he : L.rep.map A (A.fromForm hl) = (IsoA.refl _).hom := A.map_fromForm _
  rw [L.rep.push_shadow hm A _ _ he, Form.reframe_refl] at h
  exact h

public theorem CoNear.lower (h : v.CoNear L M) (hy : v.IsLocal Y) (f : Mor A.obj Y)
    (hl : L ≤ A.form) :
    ∃ N ≤ L, N ≤ M ∧ f.push (A.shadow N) = f.push (A.shadow L) := by
  induction h with
  | refl => exact ⟨L, le_rfl, le_rfl, rfl⟩
  | @tail B C _ h ih =>
    obtain ⟨N,hL,hB,e⟩ := ih
    obtain ⟨w,hc,a,_,ha,_⟩ := h
    have hn : N.shift w (min a 0) ≤ N :=
      (Form.shift_mono w le_rfl (min_le_right _ _)).trans_eq (N.shift_zero _)
    exact ⟨_, hn.trans hL, (Form.shift_mono w hB (min_le_left _ _)).trans ha,
      (same hc hy f (hL.trans hl) hn (.shiftRight ..)).trans e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
