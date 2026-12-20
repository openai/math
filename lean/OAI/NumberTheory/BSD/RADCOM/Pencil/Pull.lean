module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Regrading and shifting pencil modules

`F.pull S P b` evaluates `F` at widths `u.pull P + b`. On sections,
`T.pull P` takes pencils to pencils geometrically. Thus along a
compatible width substitution (`FitsPull`) we can pull back lex
or ex pencil modules.

`F.slice S b` evaluates at `u+b`, with `S` usually smaller than
the original support. `F.shift b` keeps the full support.

Lemmas on preservation of actions and transformations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {F G : Pen T C}
variable {S : Finset ℕ} {P : QMat ℕ ℕ}
variable {b u v : HMat ℕ}

/-! ## Substitution -/

section
variable (F S P b)

@[simp] theorem pull_supp : (F.pull S P b).supp = S := rfl
@[simp] theorem mem_pull : u ∈ (F.pull S P b).dom ↔ u.Width S ∧ u.pull P + b ∈ F.dom :=
  Iff.rfl

@[simp] theorem pull_obj (u) :
    (F.pull S P b).obj u = F.obj (u.pull P + b) := rfl

@[simp] theorem pull_map (u v s) :
    (F.pull S P b).map u v s =
      F.map (u.pull P + b) (v.pull P + b) (T.pull P s) := rfl

theorem pull_col (u d s t) :
    (F.pull S P b).col u d s t =
    F.col (u.pull P + b) (d.pull P) (T.pull P s) (T.pull P t) := by
  simp only [col, pull_map, HMat.add_pull]
  rw [add_right_comm _ _ b]

theorem pull_row (u d s t) :
    (F.pull S P b).row u d s t =
    F.row (u.pull P + b) (d.pull P) (T.pull P s) (T.pull P t) := by
  simp only [row, pull_map, HMat.add_pull]
  rw [add_right_comm (_ + _) _ b, add_right_comm _ _ b]

end

theorem Linear.pull [C.Linear KB] (h : F.Linear) (S P b) :
    (F.pull S P b).Linear :=
  ⟨fun hu a => by rw [pull_map, AlgHom.commutes, h.map_sca hu.2, pull_obj]⟩

section
variable [T.BasicLaws]

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Tower.pull_mem_at (T : Tower) [T.BasicLaws] (h : P.Allowed) {s}
    (hs : s ∈ T.H (v-u)) (b : HMat ℕ) :
    T.pull P s ∈ T.H ((v.pull P + b) - (u.pull P + b)) := by
  rw [add_sub_add_right_eq_sub, ← HMat.sub_pull]
  exact T.pull_mem h hs

theorem Act.pull (h : F.Act) (S) (hp : P.Allowed) (b) : (F.pull S P b).Act where
  width hu := hu.1
  map_one hu := by rw [pull_map, _root_.map_one, h.map_one hu.2, pull_obj]
  map_add hu hv hs ht := by
    rw [pull_map, pull_map, pull_map, _root_.map_add]
    exact h.map_add hu.2 hv.2 (T.pull_mem_at hp hs b) (T.pull_mem_at hp ht b)
  map_comp hu hv hw hs ht := by
    rw [pull_map, pull_map, pull_map, map_mul]
    exact h.map_comp hu.2 hv.2 hw.2 (T.pull_mem_at hp hs b) (T.pull_mem_at hp ht b)

theorem Lex.pull (h : F.Lex) (hp : FitsPull S F.supp P) (b) :
    (F.pull S P b).Lex :=
  { h.toDomain.pull hp b, h.toAct.pull S hp.allowed b with
    lexAt hu hd hs hj := by
      rw [lexAt_iff_and, pull_col, pull_row, ← lexAt_iff_and]
      exact h.lexAt hu.2 (hp.width (hs.width hd)).on
        (hs.pull hp.allowed) (hj.pull hp.allowed) }

theorem Ex.pull (h : F.Ex) (hp : FitsPull S F.supp P) (b) :
    (F.pull S P b).Ex :=
  { h.toLex.pull hp b with
    epi hu hd hs hj := by
      rw [pull_row]
      exact h.epi hu.2 (hp.width (hs.width hd)).on
        (hs.pull hp.allowed) (hj.pull hp.allowed) }

theorem HomOn.pull {a D} (h : F.HomOn G a D) (S) (hp : P.Allowed) (b) {E : Set (HMat ℕ)}
    (hE : ∀ u ∈ E, u.pull P + b ∈ D) :
    (F.pull S P b).HomOn (G.pull S P b) (fun u => a (u.pull P + b)) E where
  on hu := h.on (hE _ hu)
  natural hu hv hs := h.natural (hE _ hu) (hE _ hv) (T.pull_mem_at hp hs b)

theorem Hom.pull {a} (h : F.Hom G a) (S) (hp : P.Allowed) (b) :
    (F.pull S P b).Hom (G.pull S P b) (fun u => a (u.pull P + b)) :=
  HomOn.pull h S hp b (fun _ hu => ⟨hu.1.2, hu.2.2⟩)

theorem Iso.pull {a} (h : F.Iso G a) (S) (hp : P.Allowed) (b) :
    (F.pull S P b).Iso (G.pull S P b) (fun u => a (u.pull P + b)) :=
  { Hom.pull h.toHomOn S hp b with isIso hu := h.isIso ⟨hu.1.2, hu.2.2⟩ }

theorem EqOn.pull {D} (h : F.EqOn G D) (S) (hp : P.Allowed) (b) {E : Set (HMat ℕ)}
    (hE : ∀ u ∈ E, u.pull P + b ∈ D) :
    (F.pull S P b).EqOn (G.pull S P b) E where
  obj hu := h.obj (hE _ hu)
  map hu hv hs := h.map (hE _ hu) (hE _ hv) (T.pull_mem_at hp hs b)

end

section
variable [Laws] [T.Laws] [C.Reg]

theorem RawLex.pull (h : F.RawLex) (hp : FitsPull S F.supp P)
    (hg : Grid S (F.pull S P b).dom) : (F.pull S P b).RawLex :=
  (h.up_eqOn.symm.pull S hp.allowed b (fun _ hu => hu.2)).rawLex
    (h.up_lex.pull hp b).rawLex (Finset.Subset.refl _)
    (fun _ hu => ⟨hu.1, h.subset_up hu.2⟩) hg

theorem RawEx.pull (h : F.RawEx) (hp : FitsPull S F.supp P)
    (hg : Grid S (F.pull S P b).dom) : (F.pull S P b).RawEx :=
  (h.rawLex.up_eqOn.symm.pull S hp.allowed b (fun _ hu => hu.2)).rawEx
    (h.up_ex.pull hp b).rawEx (Finset.Subset.refl _)
    (fun _ hu => ⟨hu.1, h.subset_up hu.2⟩) hg

end

/-! ## Slice -/

section
variable (F S b)

@[simp] theorem slice_supp : (F.slice S b).supp = S := rfl

@[simp] theorem mem_slice : u ∈ (F.slice S b).dom ↔ u.Width S ∧ u+b ∈ F.dom := Iff.rfl

@[simp] theorem slice_obj (u) :
    (F.slice S b).obj u = F.obj (u+b) := rfl

@[simp] theorem slice_map (u v s) :
    (F.slice S b).map u v s = F.map (u+b) (v+b) s := rfl

theorem slice_col (u d s t) :
    (F.slice S b).col u d s t = F.col (u+b) d s t := by
  rw [col, slice_map, slice_map, add_right_comm _ d b]
  rfl

theorem slice_row (u d s t) :
    (F.slice S b).row u d s t = F.row (u+b) d s t := by
  rw [row, slice_map, slice_map, add_right_comm (_ + _) d b, add_right_comm _ d b]
  rfl

@[simp] theorem slice_lexAt (u d s t) :
    (F.slice S b).LexAt u d s t ↔ F.LexAt (u+b) d s t := by
  rw [lexAt_iff_and, slice_col, slice_row, lexAt_iff_and]

@[simp] theorem slice_exAt (u d s t) :
    (F.slice S b).ExAt u d s t ↔ F.ExAt (u+b) d s t := by
  rw [ExAt, slice_col, slice_row, ExAt]

end

theorem Linear.slice [C.Linear KB] (h : F.Linear) (S b) :
    (F.slice S b).Linear := ⟨fun hu => h.map_sca hu.2⟩

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Tower.mem_shift (T : Tower) {s}
    (hs : s ∈ T.H (v-u)) (b : HMat ℕ) : s ∈ T.H ((v+b)-(u+b)) := by
  rwa [add_sub_add_right_eq_sub]

theorem Act.slice (h : F.Act) (S b) : (F.slice S b).Act where
  width hu := hu.1
  map_one hu := h.map_one hu.2
  map_add hu hv hs ht := h.map_add hu.2 hv.2 (T.mem_shift hs b) (T.mem_shift ht b)
  map_comp hu hv hw hs ht :=
    h.map_comp hu.2 hv.2 hw.2 (T.mem_shift hs b) (T.mem_shift ht b)

theorem Lex.slice (h : F.Lex) (hs : S ⊆ F.supp) (b) : (F.slice S b).Lex :=
  { h.toDomain.slice hs b, h.toAct.slice S b with
    lexAt hu hon hd hp := (slice_lexAt ..).mpr (h.lexAt hu.2 (hon.mono hs) hd hp) }

theorem Ex.slice (h : F.Ex) (hs : S ⊆ F.supp) (b) : (F.slice S b).Ex :=
  { h.toLex.slice hs b with
    epi hu hon hd hp := by
      rw [slice_row]; exact h.epi hu.2 (hon.mono hs) hd hp }

open HMat in
theorem Grid.slice {U : Finset ℕ} {D} (h : Grid U D) (hs : S ⊆ U) (b : HMat ℕ) :
    Grid S {u | u.Width S ∧ u+b ∈ D} where
  width hu := hu.1
  lower {u} hu := by
    obtain ⟨q, hq, hl⟩ := h.lower hu.2
    refine ⟨q, hq, hu.1.sub ((Width.diagId _).rat_smul _), ?_⟩
    convert h.add_diag_subset hl (show U \ S ⊆ U from Finset.sdiff_subset) hq.le using 1
    rw [diagId_sdiff hs, smul_sub]
    abel
  step hu hi _ hq := by
    refine ⟨hu.1.add (((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul _),
      ?_⟩
    rw [add_right_comm]
    exact h.step hu.2 (hs hi) hq

theorem RawLex.slice (h : F.RawLex) (hs : S ⊆ F.supp) (b) : (F.slice S b).RawLex :=
  { h.toGrid.slice hs b, h.toAct.slice S b with
    exists_lex hi := by
      obtain ⟨q, s, t, hq, hp, hj⟩ := h.exists_lex (hs hi)
      exact ⟨q, s, t, hq, hp, fun _ hu => (slice_lexAt ..).mpr (hj _ hu.2)⟩ }

theorem RawEx.slice (h : F.RawEx) (hs : S ⊆ F.supp) (b) : (F.slice S b).RawEx :=
  { h.toGrid.slice hs b, h.toAct.slice S b with
    exists_ex hi := by
      obtain ⟨q, s, t, hq, hp, hj⟩ := h.exists_ex (hs hi)
      exact ⟨q, s, t, hq, hp, fun _ hu => (slice_exAt ..).mpr (hj _ hu.2)⟩ }

theorem HomOn.slice {a D} (h : F.HomOn G a D) (S) (b : HMat ℕ)
    {E : Set (HMat ℕ)} (hE : ∀ u ∈ E, u+b ∈ D) :
    (F.slice S b).HomOn (G.slice S b) (fun u => a (u+b)) E where
  on hu := h.on (hE _ hu)
  natural hu hv hs := h.natural (hE _ hu) (hE _ hv) (T.mem_shift hs b)

theorem Hom.slice {a} (h : F.Hom G a) (S b) :
    (F.slice S b).Hom (G.slice S b) (fun u => a (u+b)) :=
  HomOn.slice h S b (fun _ hu => ⟨hu.1.2, hu.2.2⟩)

theorem Iso.slice {a} (h : F.Iso G a) (S b) :
    (F.slice S b).Iso (G.slice S b) (fun u => a (u+b)) :=
  { Hom.slice h.toHomOn S b with isIso hu := h.isIso ⟨hu.1.2, hu.2.2⟩ }

theorem EqOn.slice {D} (h : F.EqOn G D) (S) (b : HMat ℕ)
    {E : Set (HMat ℕ)} (hE : ∀ u ∈ E, u+b ∈ D) :
    (F.slice S b).EqOn (G.slice S b) E where
  obj hu := h.obj (hE _ hu)
  map hu hv hs := h.map (hE _ hu) (hE _ hv) (T.mem_shift hs b)

/-! ## Compositions -/

theorem ext (hs : F.supp = G.supp) (hd : F.dom = G.dom)
    (ho : ∀ u, F.obj u = G.obj u)
    (hm : ∀ u v s, F.map u v s = G.map u v s) : F = G := by
  cases F
  cases G
  congr
  · exact funext ho
  · exact funext fun u => funext fun v => funext (hm u v)

variable {U V : Finset ℕ} {Q : QMat ℕ ℕ} {c : HMat ℕ}

theorem slice_slice (F : Pen T C) (b) (hs : S ⊆ U) (hc : c.Width U) :
    (F.slice U b).slice S c = F.slice S (c+b) := by
  refine ext rfl ?_ ?_ ?_
  · ext u
    simp only [mem_slice, add_assoc]
    exact and_congr_right (fun hu => and_iff_right ((hu.mono hs).add hc))
  · intros; simp only [slice_obj, add_assoc]
  · intros; simp only [slice_map, add_assoc]

theorem slice_pull (F : Pen T C) (b) (hp : FitsPull S U P) (hc : c.Width U) :
    (F.slice U b).pull S P c = F.pull S P (c+b) := by
  refine ext rfl ?_ ?_ ?_
  · ext u
    simp only [mem_pull, mem_slice, add_assoc]
    exact and_congr_right (fun hu => and_iff_right ((hp.width hu).add hc))
  · intros; simp only [pull_obj, slice_obj, add_assoc]
  · intros; simp only [pull_map, slice_map, add_assoc]

theorem pull_slice (F : Pen T C) (Q b) (hs : S ⊆ U) (hc : c.Width U) :
    (F.pull U Q b).slice S c = F.pull S Q (c.pull Q+b) := by
  refine ext rfl ?_ ?_ ?_
  · ext u
    simp only [mem_slice, mem_pull, HMat.add_pull, add_assoc]
    exact and_congr_right (fun hu => and_iff_right ((hu.mono hs).add hc))
  · intros; simp only [slice_obj, pull_obj, HMat.add_pull, add_assoc]
  · intros; simp only [slice_map, pull_map, HMat.add_pull, add_assoc]

theorem pull_pull [T.BasicLaws] (F : Pen T C) (b)
    (hp : FitsPull S U P) (hq : Q.Allowed) (hc : c.Width U) :
    (F.pull U Q b).pull S P c = F.pull S (P*Q) (c.pull Q+b) := by
  refine ext rfl ?_ ?_ ?_
  · ext u
    simp only [mem_pull, HMat.add_pull, HMat.pull_mul, add_assoc]
    exact and_congr_right (fun hu => and_iff_right ((hp.width hu).add hc))
  · intros; simp only [pull_obj, HMat.add_pull, HMat.pull_mul, add_assoc]
  · intros; simp only [pull_map, HMat.add_pull, HMat.pull_mul, add_assoc, T.pull_pull hq hp.allowed]

theorem FitsPull.comp (hp : FitsPull S U P) (hq : FitsPull U V Q) :
    FitsPull S V (P*Q) where
  allowed := hp.allowed.mul hq.allowed
  width hu := by rw [HMat.pull_mul]; exact hq.width (hp.width hu)

theorem pull_diagId_dom (F : Pen T C) (hs : S ⊆ U) (b) :
    (F.pull S (.diagId U) b).dom = (F.slice S b).dom := by
  ext u
  rw [mem_pull, mem_slice]
  exact and_congr_right (fun hu => by rw [(hu.mono hs).on.pull_diagId])

theorem eqOn_pull_diagId [T.BasicLaws] (F : Pen T C) (hs : S ⊆ U) (b) :
    (F.pull S (.diagId U) b).EqOn (F.slice S b) (all S) where
  obj hu := by
    rw [mem_all] at hu
    rw [pull_obj, slice_obj, (hu.mono hs).on.pull_diagId]
  map hu hv ht := by
    rw [mem_all] at hu hv
    rw [pull_map, slice_map, (hu.mono hs).on.pull_diagId, (hv.mono hs).on.pull_diagId,
      T.pull_diagId (((hv.sub hu).mono hs).on) ht]

theorem All.pull {R} (h : F.All R) (S P b) :
    (F.pull S P b).All R := fun _ hu => h hu.2

theorem All.slice {R} (h : F.All R) (S b) :
    (F.slice S b).All R := fun _ hu => h hu.2

/-! ## Shift -/

theorem Widths.mem_shift (h : Widths F.supp F.dom) (hb : b.Width F.supp) :
    u ∈ (F.shift b).dom ↔ u+b ∈ F.dom :=
  ⟨fun hu => hu.2, fun hu => ⟨by simpa using (h.width hu).sub hb, hu⟩⟩

theorem Widths.shift_zero (h : Widths F.supp F.dom) :
    F.shift 0 = F := by
  refine ext rfl ?_ ?_ ?_
  · ext; rw [h.mem_shift .zero, add_zero]
  · intro u; simp only [shift, slice_obj, add_zero]
  · intro u v s; simp only [shift, slice_map, add_zero]

theorem shift_shift (F : Pen T C) (b) (hc : c.Width F.supp) :
    (F.shift b).shift c = F.shift (c+b) :=
  F.slice_slice _ (Finset.Subset.refl _) hc

theorem Act.shift (h : F.Act) (b) : (F.shift b).Act := h.slice _ _

theorem Linear.shift [C.Linear KB] (h : F.Linear) (b) : (F.shift b).Linear := h.slice _ _

theorem Lex.shift (h : F.Lex) (b) : (F.shift b).Lex :=
  h.slice (Finset.Subset.refl _) _

theorem Ex.shift (h : F.Ex) (b) : (F.shift b).Ex :=
  h.slice (Finset.Subset.refl _) _

theorem RawLex.shift (h : F.RawLex) (b) : (F.shift b).RawLex :=
  h.slice (Finset.Subset.refl _) _

theorem RawEx.shift (h : F.RawEx) (b) : (F.shift b).RawEx :=
  h.slice (Finset.Subset.refl _) _

theorem Hom.shift {a} (h : F.Hom G a) (b) :
    (F.shift b).Hom (G.shift b) (fun u => a (u+b)) where
  on hu := h.on ⟨hu.1.2, hu.2.2⟩
  natural hu hv hs := h.natural ⟨hu.1.2, hu.2.2⟩ ⟨hv.1.2, hv.2.2⟩ (T.mem_shift hs b)

theorem Iso.shift {a} (h : F.Iso G a) (b) :
    (F.shift b).Iso (G.shift b) (fun u => a (u+b)) :=
  { Hom.shift h.toHomOn b with isIso hu := h.isIso ⟨hu.1.2, hu.2.2⟩ }

end OAI.NumberTheory.BSD.RADCOM.Pen
