module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG

/-!
# Increasing poles away from a marker
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits Log
open scoped List
variable {C : Context} {g : Glass C.R} {W : WX C}

namespace Places

/-- If a cap vanishes at this place, its uniform pole is disjoint
from every pin at this place. -/
lemma apart_single {I : Type} {u : I → ℝ} (v : Places u)
    {a : Caps u} (h : v.get a = 0) (t : Ctrl u ℝ) :
    apart a.uniform (v.single t).uniform := by
  intro i
  rw [Pole.apart_def]
  rintro (x|x)
  · rw [Ctrl.uniform_apply,Ctrl.uniform_apply,Pole.uniform_inl,Pole.uniform_inl]
    by_cases e : x.base = v i
    · rw [e]; exact .inl (congrArg (fun d : Ctrl _ ℝ => d i) h)
    · exact .inr (Finsupp.single_eq_of_ne e)
  · exact .inl (Pole.uniform_inr ..)

end Places

namespace WX.Tray.BlankG

open LegTwist
variable {x : W.Tray}


/-- Invert any pole apart from a pin in the slot. -/
lemma iso_pin (h : x.BlankG g) {i : W.I} {p : Cut W.P}
    (hp : pinCut i p ∈ x.ps) (q : Cut W.P) (ha : apart q.val p.val) (d) :
    IsIso (QSlot.inc (x.slotG g) (pinCut i q) d) := by
  apply (h.ambient.toIsSheaf.iso_qslot_iff h.regular).mpr
  exact ((W.frameG g h.valid).sliced.cr i ha).subperm
    (((List.singleton_sublist.mpr hp).cons_cons _).subperm)

/-- Any pole increase away from a marker is invertible, at all twists. -/
lemma iso_away (h : x.BlankG g) {i : W.I} {v : W.Plc} {t}
    (hp : W.pin i v t ∈ x.ps)
    (a : W.Cap) (ha : v.get a = 0) {d e} (de : d ≤ e)
    (diff : e-d = W.pole i a) :
    IsIso ((x.slotG g).map (homOfLE de)) := by
  have pos : 0 ≤ a := (W.pole_le i 0 a).mp (by rw [map_zero,← diff]; exact sub_nonneg.mpr de)
  have nn (b : W.Cap) (nb : 0 ≤ b) : 0 ≤ b.uniform := by
    rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; exact nb
  let p : Cut W.P := ⟨_,nn (v.single (t ⊔ 0)) (by simp)⟩
  let q : Cut W.P := ⟨_,nn a pos⟩
  have eq : d = e - W.pole i a := by rw [← diff]; abel
  subst d
  exact h.iso_pin (i := i) (p := p) hp q (v.apart_single ha _) _

end WX.Tray.BlankG

namespace WX.Box.Refines

attribute [local instance_reducible] Γ

lemma iso_map {t : W.Tray} {a b} (h : (t.box a).Refines (t.box b))
    (m : IsIso (t.slot.map (homOfLE h.d))) : IsIso h.hom := by
  rw [hom_map]
  change IsIso ((sections W.I _).map (t.slot.map (homOfLE h.d)))
  infer_instance

lemma iso_tray {x y : W.Box} (h : x.Refines y) (e : x.toTray = y.toTray)
    (m : IsIso (x.slot.map (homOfLE h.d))) : IsIso h.hom := by
  obtain ⟨t,a⟩ := x
  obtain ⟨u,b⟩ := y
  change t = u at e
  subst u
  exact iso_map (t := t) (a := a) (b := b) h m

end WX.Box.Refines

namespace WX.WireBox.Valid

attribute [local instance_reducible] Γ

variable {x : W.WireBox}
variable (h : x.Valid) (v : W.Plc) {a b : W.Cap}
include h

/-- Increasing away from the marker. -/
lemma isoR_map (t) (ab : a ≤ b) (e : v.get a = v.get b) :
    IsIso ((x.boxR v a t).slot.map (homOfLE (x.refinesR v t ab).d)) :=
  (h.blankR v a t).iso_away List.mem_cons_self (b-a) (by simp [e]) _
    (by rw [boxR_d,boxR_d,map_sub,add_sub_add_left_eq_sub])

lemma isoR (t) (ab : a ≤ b) (e : v.get a = v.get b) :
    IsIso (x.refinesR v t ab).hom := by
  exact (x.refinesR v t ab).iso_tray (by rw [boxR_tray,boxR_tray]) (h.isoR_map v t ab e)

/-- Increasing away does not affect concentration. -/
lemma conc_iff (t) (ab : a ≤ b) (e : v.get a = v.get b) :
    Concentrated (x.boxR v a t).slot (x.boxR v a t).d ↔
    Concentrated (x.boxR v b t).slot (x.boxR v b t).d := by
  have := h.isoR_map v t ab e
  let iso : (RΓ (x.boxR v a t).slot).obj (x.boxR v a t).d ≅
      (RΓ (x.boxR v b t).slot).obj (x.boxR v b t).d :=
    (cech W.I).cochainFunctor.mapIso
      (asIso ((x.boxR v a t).slot.map (homOfLE (x.refinesR v t ab).d)))
  rw [concentrated_iff,concentrated_iff]
  constructor
  · intro _; exact CochainComplex.isLE_of_iso iso _
  · intro _; exact CochainComplex.isLE_of_iso iso.symm _

lemma soundR (a) (t) : (x.boxR v a t).Sound := by
  let k := -v.get a
  have e : v.get a = -k := (neg_neg _).symm
  refine ⟨h.blankR ..,(h.conc_iff v t (le_sup_left (b := v.single (-k))) (by simp [e])).mpr
    ((h.conc_iff v t le_sup_right (by simp [e])).mp ?_)⟩
  have s := (h.band v k (t+k)).conc
  rw [boxB,add_sub_cancel_right] at s
  exact s


/-- Sections at a marker with arbitrary away cap, identified with
the band cell. -/
def toBand (a : W.Cap) (k l : W.Depth) (hk : v.get a = -k) :
    x.secR v a (l-k) ≅ x.secB v k l :=
  have i : IsIso (x.refinesR v (l-k) (le_sup_left (a := a) (b := v.single (-k)))).hom :=
    h.isoR v _ le_sup_left (by rw [Places.get_sup,Places.get_single,hk,sup_idem])
  have j : IsIso (x.refinesR v (l-k) (le_sup_right (a := a) (b := v.single (-k)))).hom :=
    h.isoR v _ le_sup_right (by rw [Places.get_sup,Places.get_single,hk,sup_idem])
  asIso (x.refinesR v (l-k) (le_sup_left (b := v.single (-k)))).hom ≪≫
    (asIso (x.refinesR v _ le_sup_right).hom).symm


variable {k : W.Depth}

@[reassoc]
lemma toBand_sup (l) (hk : v.get a = -k) :
    (h.toBand v a k l hk).hom ≫ (x.refinesR v (l-k) (le_sup_right (a := a))).hom =
      (x.refinesR v _ le_sup_left).hom := by
  unfold toBand
  simp


/-- After any further refinement. -/
@[reassoc]
lemma toBand_hom (l) (hk : v.get a = -k)
    {z : W.Box} (r : (x.readBox v k l a).Refines z) :
    (h.toBand v a k l hk).hom ≫ ((x.refines_readB v k l a).trans r).hom =
      ((x.refinesR v _ le_sup_left).trans r).hom := by
  rw [← Box.Refines.hom_comp]
  exact (h.toBand_sup_assoc v l hk r.hom).trans (Box.Refines.hom_comp ..)

/-- Computation at any common upper cap. -/
@[reassoc]
lemma toBand_common (l) (hk : v.get a = -k) (ab : a ≤ b) (kb : v.single (-k) ≤ b) :
    (h.toBand v a k l hk).hom ≫ (x.refinesR v (l-k) kb).hom =
      (x.refinesR v (l-k) ab).hom :=
  h.toBand_hom v l hk (x.refinesR v _ (sup_le ab kb))

lemma toBand_single (k l) :
    (h.toBand v _ k l (v.get_single _)).hom = 𝟙 _ := by
  simpa only [Box.Refines.hom_id,Category.comp_id] using
    h.toBand_common v l (v.get_single (-k)) le_rfl le_rfl


lemma iso_readB (l) (hk : k ≤ -v.get a) :
    IsIso (x.refines_readB v k l a).hom :=
  h.isoR v _ le_sup_right ((v.get_single _).trans (read_get v k a hk).symm)


/-- Naturality for transition in the band. -/
@[reassoc]
lemma toBand_tr {l k' l'} (ha : v.get a = -k) (hb : v.get b = -k')
    (ab : a ≤ b) (hk : k' ≤ k) (hl : l' ≤ l) :
    (h.toBand v a k l ha).hom ≫ (x.refinesB v hk hl).hom =
      (x.refines_mark v ab ha hb hl).hom ≫ (h.toBand v b k' l' hb).hom := by
  have := h.iso_readB v (a := b) (k := k') l' (by rw [hb,neg_neg])
  rw [← cancel_mono (x.refines_readB v k' l' b).hom,Category.assoc,Category.assoc]
  rw [h.toBand_sup, Box.Refines.hom_comp, Box.Refines.hom_comp]
  exact h.toBand_hom v l ha (x.refines_mark v
    (sup_le_sup ab ((v.single_le_single ..).mpr (neg_le_neg hk)))
    (read_get v k a (by rw [ha,neg_neg]))
    (read_get v k' b (by rw [hb,neg_neg])) hl)

@[reassoc]
lemma increase_toBand (l) (ha : v.get a = -k) (hb : v.get b = -k)
    (ab : a ≤ b) :
    (x.refinesR v (l-k) ab).hom ≫ (h.toBand v b k l hb).hom =
      (h.toBand v a k l ha).hom := by
  simpa only [Box.Refines.hom_id,Category.comp_id] using
    (h.toBand_tr v ha hb ab le_rfl (le_refl l)).symm


/-- Reading a section in a band. -/
def read (l : W.Depth) (hk : k ≤ -v.get a) : x.secE a ⟶ x.secB v k l :=
  have := h.iso_readB v l hk
  (x.refines_readE v k l a).hom ≫ inv (x.refines_readB v k l a).hom


@[reassoc]
lemma read_sup (l) (hk : k ≤ -v.get a) :
    h.read v l hk ≫ (x.refines_readB v k l a).hom = (x.refines_readE v k l a).hom := by
  have := h.iso_readB v l hk
  unfold read; rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

/-- After further refinement. -/
@[reassoc]
lemma read_hom (l) (hk : k ≤ -v.get a)
    {z : W.Box} (r : (x.readBox v k l a).Refines z) :
    h.read v l hk ≫ ((x.refines_readB v k l a).trans r).hom =
      ((x.refines_readE v k l a).trans r).hom := by
  rw [← Box.Refines.hom_comp (x.refines_readB ..) r,read_sup_assoc,Box.Refines.hom_comp]

/-- Triangle formula for a cell mapping by restriction into both. -/
@[reassoc]
lemma res_read (l) (hk : k ≤ -v.get a)
    {z : W.Box} (r : z.Refines (x.boxE a)) (s : z.Refines (x.boxB v k l)) :
    r.hom ≫ h.read v l hk = s.hom := by
  have := h.iso_readB v l hk
  rw [← cancel_mono (x.refines_readB v k l a).hom,Category.assoc,read_sup,
    Box.Refines.hom_comp,Box.Refines.hom_comp]


/-- Read via restriction at an arbitrary suitable upper cap. -/
lemma read_eq (l) (hk : k ≤ -v.get a) (ab : a ≤ b) (hb : v.get b = -k) :
    h.read v l hk =
      (x.refinesER v (l-k) ab).hom ≫ (h.toBand v b k l hb).hom := by
  have := h.iso_readB v (a := b) (k := k) l (by rw [hb,neg_neg])
  rw [← cancel_mono (x.refines_readB v k l b).hom,Category.assoc]
  rw [h.toBand_sup,Box.Refines.hom_comp]
  exact h.read_hom v l hk (x.refinesR v _ (sup_le_sup ab le_rfl))

@[reassoc]
lemma inc_read (l) (ab : a ≤ b) (hk : k ≤ -v.get b) :
    (x.refinesE ab).hom ≫ h.read v l hk =
      h.read v l (hk.trans (neg_le_neg (v.get_mono ab))) := by
  have := h.iso_readB v l hk
  rw [← cancel_mono (x.refines_readB v k l b).hom,Category.assoc,read_sup,
    Box.Refines.hom_comp]
  exact (h.read_hom v l _ (x.refinesR v _ (sup_le_sup ab le_rfl))).symm

@[reassoc]
lemma read_tr {l k' l'} (hk : k ≤ -v.get a) (kk : k' ≤ k) (ll : l' ≤ l) :
    h.read v l hk ≫ (x.refinesB v kk ll).hom = h.read v l' (kk.trans hk) := by
  have := h.iso_readB v l' (kk.trans hk)
  rw [← cancel_mono (x.refines_readB v k' l' a).hom,Category.assoc,read_sup,
    Box.Refines.hom_comp]
  exact h.read_hom v l hk (x.refines_mark v (sup_le_sup le_rfl
    ((v.single_le_single ..).mpr (neg_le_neg kk)))
    (read_get v _ _ hk) (read_get v _ _ (kk.trans hk)) ll)

end WX.WireBox.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
