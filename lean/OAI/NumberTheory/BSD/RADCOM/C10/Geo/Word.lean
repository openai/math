module

public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.BlockDiag

/-!
# Uniform slots

Word geometry repeats a single slot, exposing as probe coordinates
a chosen subset of the slots. Statement of the universal tail property
(`Geo.Tower`) at the end of this file.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Function (Embedding)

variable {I I' D C : Type}

section Pins

/-- Copies of one pin set. -/
abbrev Pins.repeat [Finite I] (P : Pins I) (C : Type) [Fintype C] :
    Pins (C × I) where
  J := C × P.J
  mat := QMat.blockDiag (fun _ => P.mat)

variable [Finite I] [Finite I'] {P : Pins I} {P' : Pins I'}

@[simp] theorem Pins.repeat_mat (P : Pins I) (C : Type) [Fintype C] :
    (P.repeat C).mat = QMat.blockDiag (fun _ => P.mat) := rfl

theorem Pins.repeat_base (P : Pins I) (C : Type) [Fintype C] :
    (P.repeat C).base = HMat.blockDiag (fun _ => P.base) := by
  simp [Pins.base, HMat.blockDiag_sub, HMat.blockDiag_cov]

theorem Pins.Legal.repeat [Fintype C] {f : C → HMat I} (h : ∀ c, P.Legal (f c)) :
    (P.repeat C).Legal (HMat.blockDiag f) := by
  refine ⟨?_, ?_⟩
  · rw [Pins.repeat_base, HMat.blockDiag_posDef_iff]
    exact fun c => (h c).base_pos
  · choose Y hi hY using fun c => (h c).above
    rw [Pins.repeat_base]
    refine ⟨HMat.blockDiag Y, ?_, ?_⟩
    · simp [← QMat.blockDiag_mul, hi]
    · rw [← HMat.blockDiag_sub, HMat.blockDiag_posDef_iff]
      exact hY
/-- Slot inclusion of one set of pins. -/
def Pins.slot (P : Pins I) [Fintype C] (c : C) : PinEmb P (P.repeat C) where
  anc := .sectR c I
  pin := .sectR c P.J
  compat := QMat.blockDiag_mul_slot_adj (fun _ => P.mat) c

@[simp] theorem Pins.slot_anc (P : Pins I) [Fintype C] (c : C) :
    (P.slot c).anc = .sectR c I := rfl
@[simp] theorem Pins.slot_pin (P : Pins I) [Fintype C] (c : C) :
    (P.slot c).pin = .sectR c P.J := rfl

theorem select_prod (e : I ↪ I') (C : Type) [Finite C] :
    QMat.select ((Embedding.refl C).prodMap e) = QMat.blockDiag (fun _ => QMat.select e) :=
  (QMat.blockDiag_select (fun _ : C => (e : I → I'))).symm

/-- Slot-wise pin extension. -/
def PinEmb.repeat (e : PinEmb P P') (C : Type) [Fintype C] :
    PinEmb (P.repeat C) (P'.repeat C) where
  anc := (Embedding.refl C).prodMap e.anc
  pin := (Embedding.refl C).prodMap e.pin
  compat := by
    rw [select_prod e.pin C, select_prod e.anc C]
    simp [← QMat.blockDiag_mul, e.compat]

@[simp] theorem PinEmb.repeat_anc (e : PinEmb P P') (C : Type) [Fintype C] :
    (e.repeat C).anc = (Embedding.refl C).prodMap e.anc := rfl
@[simp] theorem PinEmb.repeat_pin (e : PinEmb P P') (C : Type) [Fintype C] :
    (e.repeat C).pin = (Embedding.refl C).prodMap e.pin := rfl
theorem PinEmb.Free.repeat {e : PinEmb P P'} (he : e.Free) (C : Type) [Fintype C] :
    (e.repeat C).Free := by
  obtain ⟨R, ha, hp⟩ := he
  refine ⟨QMat.blockDiag (fun _ => R), ?_, ?_⟩
  · rw [PinEmb.repeat_anc, select_prod]
    simp [← QMat.blockDiag_mul, ha]
  · rw [PinEmb.repeat_pin, select_prod]
    simp [← QMat.blockDiag_mul, hp, QMat.blockDiag_sub]

theorem PinEmb.slot_natural (e : PinEmb P P') [Fintype C] (c : C) :
    (P.slot c).trans (e.repeat C) = e.trans (P'.slot c) := rfl

/-- Inclusion of slots along `u`. -/
def Pins.repeatEmb (P : Pins I) [Fintype C] [Fintype D] (u : C ↪ D) :
    PinEmb (P.repeat C) (P.repeat D) where
  anc := u.prodMap (.refl _)
  pin := u.prodMap (.refl _)
  compat := by
    -- Check after composing on right with each slot.
    apply QMat.adjLinearEquiv.injective
    simp only [QMat.adjLinearEquiv_apply, QMat.adj_mul,
      QMat.adj_adj, QMat.adj_blockDiag]
    apply QMat.ext_slot
    intro c
    have h (ι : Type) [Finite ι] :
        QMat.slot ι c * QMat.select (u.prodMap (.refl ι)) = QMat.slot ι (u c) := by
      unfold QMat.slot; rw [QMat.select_mul]; rfl
    rw [← QMat.mul_assoc, h, QMat.slot_mul_blockDiag,
      ← QMat.mul_assoc, QMat.slot_mul_blockDiag, QMat.mul_assoc, h]
@[simp] theorem Pins.repeatEmb_anc (P : Pins I) [Fintype C] [Fintype D] (u : C ↪ D) :
    (P.repeatEmb u).anc = u.prodMap (.refl _) := rfl
@[simp] theorem Pins.repeatEmb_pin (P : Pins I) [Fintype C] [Fintype D] (u : C ↪ D) :
    (P.repeatEmb u).pin = u.prodMap (.refl _) := rfl

end Pins

/-- Slot geometry: one probe coordinate. -/
abbrev SiteGeo (Ω : Samples) := Geo Ω (id : Unit → Unit)

namespace Geo

variable {Ω : Samples}

section Word
variable (G : SiteGeo Ω) [Fintype C] [Fintype D] (a : D ↪ C)

/-- Slot geometry repeated independently at every `C`, with `a` specifying
the active slots. -/
abbrev word : Geo (Ω.power C) (a : D → C) where
  I := C × G.I
  P := G.P.repeat C
  pos := (Embedding.refl C).prodMap G.pos
  c := Prod.fst
  X := HMat.blockDiag (fun _ => G.X)
  noise ω := HMat.blockDiag (fun c => G.noise (ω c))
  B := QMat.blockDiag (fun _ : C => G.B) * (QMat.select (fun i => (a i, ()))).adj
  pins := by
    rw [select_prod, Pins.repeat_mat, G.pins, QMat.blockDiag_smul, QMat.adj_blockDiag]
  X_color := by
    classical
    refine ⟨?_, fun _ _ => trivial⟩
    intro i j h
    by_contra w
    exact h (by simp [QMat.blockDiag_apply, w])
  B_color := by
    classical
    refine ⟨?_, fun _ _ => trivial⟩
    intro i j h
    by_contra w
    exact h (by simp [QMat.blockDiag_apply, w])
  noise_nonneg ω := HMat.blockDiag_nonneg_iff.mpr (fun _ => G.noise_nonneg _)
  noise_cont i j := by
    classical
    simp only [HMat.mat_blockDiag, QMat.blockDiag_apply]
    by_cases h : i.1 = j.1
    · simp only [h, ↓reduceIte]
      exact (G.noise_cont _ _).comp (continuous_apply j.1)
    · simp only [h, ↓reduceIte]
      exact continuous_const
  legal := Pins.Legal.repeat (fun _ : C => G.legal)

theorem word_P : (G.word a).P = G.P.repeat C := rfl
theorem word_c : (G.word a).c = Prod.fst := rfl
theorem word_pos : (G.word a).pos = (Embedding.refl C).prodMap G.pos := rfl
theorem word_X : (G.word a).X = HMat.blockDiag (fun _ => G.X) := rfl
theorem word_noise (ω) : (G.word a).noise ω = HMat.blockDiag (fun c => G.noise (ω c)) := rfl
theorem word_B : (G.word a).B = QMat.blockDiag (fun _ : C => G.B)
    * (QMat.select (fun i => (a i, ()))).adj := rfl

theorem word_B_apply [DecidableEq C] (i) (j) :
    (G.word a).B i j = if i.1 = a j then G.B i.2 () else 0 := by
  simp [QMat.blockDiag_apply]

variable {G} {H I : SiteGeo Ω}

/-- Slot-wise extension of word geometry. -/
def Ext.word (e : Ext G H) (a : D ↪ C) : Ext (G.word a) (H.word a) where
  pe := e.pe.repeat C
  free := e.free.repeat C
  color := rfl
  X_eq := by
    rw [word_X, word_X, PinEmb.repeat_anc]
    have h := HMat.blockDiag_select (fun _ : C => H.X)
      (fun _ : C => (e.pe.anc : G.I → H.I))
    simp only [e.X_eq] at h
    exact h.symm
  B_eq := by
    rw [word_B, word_B, PinEmb.repeat_anc, select_prod,
      ← QMat.mul_assoc, ← QMat.blockDiag_mul]
    simp only [e.B_eq]
  noise_eq ω := by
    rw [word_noise, word_noise, PinEmb.repeat_anc, select_prod, ← HMat.blockDiag_pull]
    simp only [e.noise_eq]

theorem Ext.word_pe (e : Ext G H) :
    (e.word a).pe = e.pe.repeat C := rfl

@[simp] theorem word_refl : (Ext.refl G).word a = .refl _ := rfl

theorem word_trans (e : Ext G H) (f : Ext H I) :
    (e.trans f).word a = (e.word a).trans (f.word a) := rfl

end Word

/-- Common index set for all slot towers. -/
abbrev Tower.Idx := Finset ℝ

/-- A directed system universal for extensions of words, not just
of individual sites. -/
structure Tower (Ω : Samples) where
  site : Tower.Idx → SiteGeo Ω
  ext {i j} (h : i ≤ j) : Ext (site i) (site j)
  ext_refl (i) : ext (le_refl i) = .refl _
  ext_trans {i j k} (h : i ≤ j) (h' : j ≤ k) : (ext h).trans (ext h') = ext (h.trans h')
  absorb {D C : Type} [Fintype D] [Fintype C] {a : D ↪ C} {i : Tower.Idx}
      {G : Geo (Ω.power C) (a : D → C)} (e : Ext ((site i).word a) G) :
      ∃ (j : Tower.Idx) (h : i ≤ j) (f : Ext G ((site j).word a)), e.trans f = (ext h).word a

/-- Standalone proposition discharged by Geo/Tower. -/
class HasTowers : Prop where
  exists_tower {Ω : Samples} (g : SiteGeo Ω) : ∃ T : Tower Ω, T.site ⊥ = g

end Geo
end OAI.NumberTheory.BSD.RADCOM.C10
