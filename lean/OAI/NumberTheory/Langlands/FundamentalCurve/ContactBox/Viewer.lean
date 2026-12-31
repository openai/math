module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Vitrine
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Test

/-!
# Slits in enlarged film
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    [SecondCountableTopology K] {I : Type} [Fintype I]
    {S : Site K} {E : Engine S} {ι : Type} {U : UFrame ι} {V : ι → Tray K I}

/-- Enlarged film with slit presentations simultaneously for the whole experiment. -/
structure Viewer (E : Engine S) (U : UFrame ι) (V : ι → Tray K I) where
  boxes (n) : Vitrine E (V n)
  film (w) : Film U (fun n => (boxes n).rack w)

namespace Viewer

variable (Z : Viewer E U V) {i j : I} {r : Ray K} {u w : Shape I}

def slit (w) (ne : i ≠ j) (F : Light K) : (Z.film w).L :=
  (Z.film w).cls (fun n => (Z.boxes n).cut w ne F)

open _root_.Topology
open Filter hiding map_sup map_inf map_top map_bot

section
variable (ne : i ≠ j) {F : Light K}

lemma mono {G} (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
    (le : F ≤ G) : Z.slit w ne F ≤ Z.slit w ne G :=
  (Z.film w).mono (.of_forall fun n => (Z.boxes n).mono ne hf hg le)

lemma rank (h : S.Covers (w i) (w j) F) :
    rk (Z.slit w ne F) = w.vol / w i * S.toll F := by
  have e : rk (Z.slit w ne F) / w.vol = S.toll F / w i :=
    (Z.film w).eq_frac _ _ (.of_forall fun n => (Z.boxes n).rank ne h)
  rw [(div_eq_iff w.vol_pos.ne').mp e]; ring

lemma le_kernel [T2Space K] (a : Signal U V i j r)
    (h : S.Covers (w i) (w j) r.val) :
    Z.slit w ne r.val ≤ (Z.film w).kernel a := by
  have cov (t) := h.smaller (r.val.trim_le t)
  refine le_of_rank_limit (fun t => Z.slit w ne (r.val.trim t)) ?_
    (fun t ht => ⟨Z.mono ne (cov t) h (r.val.trim_le t), ?_⟩)
  · rw [Z.rank ne h]
    exact ((Light.integral_trim (S.vol_int _)).const_mul _).congr
      fun t => (Z.rank ne (cov t)).symm
  rw [Film.kernel, ← ((Z.film w).act a).gc, Film.act,slit,(Z.film w).img,(Z.film w).bot_cls]
  apply (Z.film w).mono
  filter_upwards [a.entries,a.thin.eventually (r.clears (r.val.trim_under ht))]
    with n entry cl
  obtain ⟨d,e⟩ := entry
  rw [e.val]
  exact (Z.boxes n).slide ne (cov t) e.src e.tgt (by rw [e.A,e.F]; exact cl)

end

section
variable (D : u.Slice w) (a : D.a = 0) (ne : D.i ≠ j)

def crop : LatticeHom (Z.film u).L (Z.film w).L :=
  (Z.film u).slice _ fun n => (Z.boxes n).erode D a ne

lemma fits : (Z.film w).frame.Fits (Z.film u).frame D (Z.crop D a ne) :=
  (Z.film u).fits ..

lemma crop_bot : Z.crop D a ne ⊥ = ⊥ :=
  (Z.fits D a ne).bot.trans (a.symm ▸ (Z.film w).frame.axis_zero _)

lemma crop_slit (F) :
    Z.crop D a ne (Z.slit u ne F) = Z.crop D a ne ⊤ ⊓ Z.slit w ne F := by
  rw [inf_comm, ← bot_sup_eq (_ ⊓ _), ← Z.crop_bot D a ne]
  rw [slit,slit,crop,(Z.film u).top_cls,(Z.film u).bot_cls,Film.slice_cls,
    Film.slice_cls,Film.slice_cls,(Z.film w).inf_cls,(Z.film w).sup_cls]
  exact congrArg _ (funext fun n => (Z.boxes n).prefix_cut D a ne F)

lemma crop_kernel (b : Signal U V D.i j r) :
    Z.crop D a ne ((Z.film u).kernel b) = Z.crop D a ne ⊤ ⊓ (Z.film w).kernel b := by
  have l : End.Lifts (Z.crop D a ne) (endOf ((Z.film u).act b))
      (endOf ((Z.film w).act b)) := (Z.film u).lifts _ _ _
  have h := l.pre 1 (fun x y => ((Z.fits D a ne).gap_lift x y).trans (one_mul _).symm) ⊥
  rw [Z.crop_bot] at h
  exact h

lemma crop_inj : Function.Injective (Z.crop D a ne) := by
  intro x y h
  exact le_antisymm
    (gap_eq_zero.mp (((Z.fits D a ne).gap_lift x y).symm.trans (gap_eq_zero.mpr h.le)))
    (gap_eq_zero.mp (((Z.fits D a ne).gap_lift y x).symm.trans (gap_eq_zero.mpr h.ge)))

end

variable [U.CI] [HasRoll]

def pad (w : Shape I) : BoundedLatticeHom (E.film U V w).L (Z.film w).L :=
  (E.film U V w).pad _ (fun n => (Z.boxes n).via w)

lemma rk_pad (x) : rk (Z.pad w x) = rk x := by
  rw [pad,Film.rank_pad,div_self w.vol_pos.ne',one_mul]

lemma pad_axis (i t) :
    Z.pad w ((E.film U V w).axis i t) = (Z.film w).axis i t := by
  rw [pad,Film.pad_axis]
  simp

lemma pad_img (a : Signal U V i j r) (x) :
    Z.pad w (((E.film U V w).act a).img x) = ((Z.film w).act a).img (Z.pad w x) :=
  Film.pad_img _ _ _ (.of_forall fun _ => (congrFun Option.map_id _).symm) _

lemma pad_pre (a : Signal U V i j r) (x) :
    Z.pad w (((E.film U V w).act a).pre x) = ((Z.film w).act a).pre (Z.pad w x) :=
  Film.pad_pre _ _ _ (.of_forall fun _ => (congrFun Option.map_id _).symm) _

lemma pad_kernel (a : Signal U V i j r) :
    Z.pad w ((E.film U V w).kernel a) = (Z.film w).kernel a := by
  rw [Film.kernel,Z.pad_pre,map_bot]; rfl

variable [T2Space K] (ne : i ≠ j)

lemma kernel_broad (a : Signal U V i j r)
    (hf : S.Covers (w i) (w j) r.val) :
    Z.slit w ne r.val = (Z.film w).kernel a := by
  apply eq_of_le_of_rk_ge (Z.le_kernel ne a hf)
  rw [Z.rank ne hf, ← Z.pad_kernel,Z.rk_pad, ← S.cost_ne ne]
  exact (E.film U V w).kernel_upper (E.reads w V) a (fun h => (ne h).elim)

lemma kernel (a : Signal U V i j r) :
    Z.slit w ne r.val = (Z.film w).kernel a := by
  obtain ⟨v,D,rfl,z,h⟩ := Vitrine.wider (S := S) (F := r.val) ne w
  apply Z.crop_inj D z ne
  rw [Z.crop_slit,Z.crop_kernel,Z.kernel_broad ne a h]

/-- Literal arithmetic image formula for the engine slits;
together with pad rules, transports all edge conclusions there. -/
theorem pad_slit (c : Catalog U V) {F : Light K} {M : (E.street U V).Mark}
    (h : E.IsSlit i j F M) (w) :
    Z.pad w (M.val w) = Z.slit w ne F := by
  rw [h.unique (E.catalog_isSlit c i j F) ne]
  exact (Z.pad_kernel (c i j F.ray)).trans (by rw [← Z.kernel ne];simp)

end Viewer
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
