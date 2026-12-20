module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Iris
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CouplingTape

/-!
# Coupling between opposite cut and independent probe
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Weaver Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

namespace Weaver.Cloth
variable (c : L.Cloth ι)

def spindle (i : ι) : Kernel W G := (c.slot i).amplify (c.erase i).obj

lemma obj_peel' {i} (d : Removes i f) :
    c.obj = (c.pull f).obj * (c.slot i).obj := by
  rw [c.obj_peel d]
  exact (c.apart_peel d).commute.eq

lemma spindle_obj (i) : (c.spindle i).obj = c.obj :=
  (c.obj_peel' (removesSubtype i)).symm

lemma spindle_input [R.KernelRules] [L.Ready] (h : L.Normal R)
    (hpos : 0 < W.r c.obj) (i) : (c.spindle i).Input R := by
  apply Kernel.Input.amplify (h.normal _ _).toInput (c.erase i).neutral
  rw [c.obj_peel (removesSubtype i), W.r_mul] at hpos
  exact pos_of_mul_pos_right hpos (W.r_nonneg _)

lemma spindle_ker [L.Ready] (i P) : (c.spindle i).ker P = c.kAt false i P :=
  ((c.aparte_peel (removesSubtype i)).commute_cut ((c.basic i).ker_le P) le_rfl).eq.symm

omit [Finite ι] in
lemma aparte_peel' {i} (d : Removes i f) (j) :
    (c.fiber i).Apart ((c.pull f).erase j).baseOb := by
  rw [base_batch]
  exact Ob.apart_ten fun k _ => c.aparte (d.ne k.val).symm

lemma edge_spindle [L.Ready] {i} (d : Removes i f) (j P) :
    c.edge (f j) i P = ((c.pull f).spindle j).diag (c.slot i) P := by
  rw [c.edge_swap (d.ne j), c.edge_peel d, slot_pull, ← c.diag_swap (d.ne j),
    spindle, slot_pull, (c.algebra (f j) i).amplify]
  have ha : (c.fiber (f j)).Apart ((c.pull f).erase j).baseOb :=
    (c.pull f).aparte_peel (removesSubtype j)
  exact ((ha.mul_left (c.aparte_peel' d j)).commute_cut (c.diag_le ..) le_rfl).eq

lemma spindle_exhaust [S.Basic] (h : L.Link R S) (hE : E.Lsc)
    (p : ι → Profile G) (y : ι) (u : ℝ) (hu : c.width y - E.cost y - (p y).mass ≤ u) :
    Coupling.Exhausts (c.spindle y) (c.fieldCut E p) u := by
  have := h.ready
  refine ⟨c.sec E, p y, le_inf (c.field_le_sec ..) ?_, ?_⟩
  · rw [c.spindle_ker]
    exact (c.field_le_kernels ..).trans (c.kAll_le_kAt false p y)
  intro P hp
  rw [c.spindle_ker, ← c.kernels_atOne, ← fieldCut,
    c.len_field h hE, Sky.irisLen, Sky.raw, S.vol_vanish hE (i := y)]
  simp only [Pi.sub_apply, atOne_self]
  linarith only [hp, hu]

lemma field_aug_zero [L.Ready] (b : L.Cloth (ι ⊕ Unit))
    (E : Edges ι (Profile G)) (p P) :
    b.fieldCut (E.aug 0) (vaug p P) =
      (b.pull (bud ι)).fieldCut E p * (b.slot (rootSlot ι)).ker P := by
  rw [b.field_eq_peel (removesRoot ι) (by simp), comp_bud_vaug, vaug_root,
    Edges.submatrix_bud]
  exact ((b.aparte_peel (removesRoot ι)).commute_cut ((b.basic _).ker_le _) (field_le ..)).eq

lemma field_aug_le [L.Ready] (b : L.Cloth (ι ⊕ Unit))
    (E : Edges ι (Profile G)) (p P) (y : ι) (F) :
    b.fieldCut (E.aug (atOne y F)) (vaug p P) ≤
      b.fieldCut (E.aug 0) (vaug p P) ⊓
      ((b.pull (bud ι)).spindle y).diag (b.slot (rootSlot ι)) F := by
  refine le_inf (inf_le_inf (b.sec_anti ?_) le_rfl) ?_
  · rintro (i|_) (j|_) <;> simp
  · have e := b.sec_le_edge (E.aug (atOne y F)) ((removesRoot ι).ne y)
    change _ ≤ b.edge _ _ (atOne y F y) at e
    rw [atOne_self, b.edge_spindle (removesRoot ι)] at e
    exact (b.field_le_sec ..).trans e

end Weaver.Cloth

variable [W.Scaled] [R.Law] [R.HasTapes] [S.Basic] [C08.StarTheory.{0}]
  [C08.CoreTheory] [TensorPressureTheory] [C08.RectangleTheory]

namespace Weaver.Link

lemma couple_iris (h : L.Link R S) (hE : E.Lsc) (y : ι) (hq : ∀ i, S.regular (q i))
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    {P} (hP : S.regular P) {u : ℝ} (hu : 0 ≤ u)
    {F : Profile G} (hF : F.Lsc) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb : u - P.mass ≤ n * F.mass)
    (hc : w y - E.cost y - (q y).mass ≤ m * F.comass) :
    let U := S.iris (E.aug 0) (vaug q P) (vaug w u) t
    ((n:ℝ)+m-1)/(n*m) * U ≤
      U - S.iris (E.aug (atOne y F)) (vaug q P) (vaug w u) t := by
  have := h.ready
  let b : L.Cloth (ι ⊕ Unit) := ⟨palette _, vaug w u⟩
  let c := b.pull (bud ι)
  let T := b.slot (rootSlot ι)
  have hl (j) : (vaug q P j).Lsc := by
    apply Sky.Basic.regular_lsc (S := S)
    cases j with
    | inl j => exact hq j
    | inr _ => exact hP
  have h₀ : (E.aug 0).Lsc := hE.aug (by simp)
  have h₁ : (E.aug (atOne y F)).Lsc :=
    hE.aug fun i => by by_cases e : i = y <;> simp [e,hF]
  dsimp only
  rw [show vaug w u = b.width from rfl, ← b.cap_field h h₀ hl, ← b.cap_field h h₁ hl]
  by_cases hp : 0 < W.r c.obj
  · refine le_trans ?_ (sub_le_sub_left (b.neutral.bundle.cap_mono
      (b.field_aug_le E q P y F) t) _)
    rw [b.field_aug_zero, b.obj_peel' (removesRoot ι), ← c.spindle_obj y]
    have hT : T.Input R := (h.normal _ _).toInput
    have uT : T.width = u := max_eq_left hu
    exact Coupling.coupling_loss R.rectangle_spec (c.spindle_input h.toNormal hp y)
      hT hF (by rw [c.spindle_obj]; exact c.reg_field h E hq) (h.reg _ _ hP) hn hm
      (c.spindle_exhaust h hE q y _ hc)
      (Coupling.exhausts_slot hT.toBasic _ _ (by rw [uT]; linarith only [hb])) ht
  · have bz : W.r b.obj = 0 := by
      rw [b.obj_peel' (removesRoot ι), W.r_mul,
        show W.r c.obj = 0 from le_antisymm (not_lt.mp hp) (W.r_nonneg _), zero_mul]
    have e (E' : Edges _ (Profile G)) : W.cap b.obj (b.fieldCut E' (vaug q P)) t = 0 := by
      refine le_antisymm ?_ (b.neutral.bundle.cap_nonneg ..)
      refine (b.neutral.bundle.cap_mono (b.field_le ..) t).trans ?_
      simpa [b.len_full,bz] using b.neutral.cap_le_mul b.full ht
    rw [e,e,mul_zero,sub_self]

lemma couple (h : L.Link R S) {E : Edges ι (Profile G)} (hE : E.All S.regular)
      {x y : ι} (hne : x ≠ y) {w : ι → ℝ} (hw : 0 ≤ w x)
      {P} (hP : S.regular P) {u : ℝ} (hW : P.mass < u)
      {F : Profile G} (hF : F.Lsc) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (hb : u - P.mass ≤ n * F.mass) (hc : w y - E.cost y ≤ m * F.comass) :
    let U := S.raw (E.aug (atOne x P)) (vaug w u)
    ((n:ℝ)+m-1)/(n*m) * U ≤
      U - S.raw (E.aug (atOne x P + atOne y F)) (vaug w u) := by
  have el := S.lsc_of_regular hE
  have pl : ∀ i, (atOne x P i).Lsc :=
    fun i => Sky.Basic.regular_lsc (S.regular_atOne x hP i)
  have ql : ∀ i, ((atOne x P + atOne y F) i).Lsc :=
    fun i => (pl i).add (by by_cases e : i = y <;> simp [e,hF])
  let j : {i // i ≠ x} := ⟨y,hne.symm⟩
  have e : verase (atOne y F) x = atOne j F := by
    funext k
    by_cases h : k = j
    · subst k; rw [atOne_self]; exact atOne_self ..
    · rw [atOne_other h]
      exact atOne_other (show k.val ≠ y from fun e => h (Subtype.ext e)) F
  dsimp only
  rw [S.raw_aug_as_iris el pl _ _ x, S.raw_aug_as_iris el ql _ _ x,
    verase_add, verase_atOne, e, zero_add, Pi.add_apply, atOne_other hne, add_zero, atOne_self]
  refine h.couple_iris (el.erase x) j (fun _ => hE _ _) _ hw hP
    (P.mass_nonneg.trans hW.le) hF hn hm hb ?_
  rwa [Edges.cost_erase, sub_sub, sub_add_cancel]

omit [S.Basic] [C08.CoreTheory] [TensorPressureTheory] [C08.RectangleTheory] in
lemma jensen_iris (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    (w : ι → ℝ) {P} (pl : P.Lsc) (hP : S.regular P)
    {u : ℝ} (hW : P.mass < u) (s : ℝ) :
    let t := u - P.mass
    t * S.iris E q w (s + -(S.price u P / t)) ≤
      S.iris (E.aug 0) (vaug q P) (vaug w u) s := by
  have := h.ready
  let b : L.Cloth (ι ⊕ Unit) := ⟨palette _, vaug w u⟩
  let c := b.pull (bud ι)
  let T := b.slot (rootSlot ι)
  have hT := b.basic (rootSlot ι)
  have el : (E.aug 0).Lsc := hE.aug (by simp)
  have ql : ∀ i, (vaug q P i).Lsc := by rintro (i|_); exact hq _; exact pl
  intro t
  have ht : 0 < t := sub_pos.mpr hW
  have hw : T.width = u := max_eq_left (P.mass_nonneg.trans hW.le)
  have he : len (T.ker P) = t := by
    rw [hT.len_ker, hw, max_eq_left ht.le, b.slot_ρ, one_mul]
  have r : W.Reg T.obj (T.ker P) := h.reg _ _ hP
  have p : S.price u P = -W.deg T.obj (T.ker P) := h.price _ _ hP
  rw [show vaug w u = b.width from rfl, ← b.cap_field h el ql, show w = c.width from rfl,
    ← c.cap_field h hE hq,
    b.field_aug_zero, b.obj_peel' (removesRoot ι)]
  nth_rw 1 [← he]
  apply r.mul_cap_le_right ⟨c.neutral.bundle, c.field_le E q⟩
  rw [add_sub_cancel_left, he, neg_mul, div_mul_cancel₀ _ ht.ne', p, neg_neg]

omit [C08.CoreTheory] [TensorPressureTheory] [C08.RectangleTheory] in
lemma jensen (h : L.Link R S) {E : Edges ι (Profile G)} (hE : E.All S.regular)
      (x : ι) (w : ι → ℝ) {P} (hP : S.regular P) {u : ℝ} (hW : P.mass < u) :
    let t := u - P.mass
    t * S.raw E (w - atOne x (S.price u P / t)) ≤
      S.raw (E.aug (atOne x P)) (vaug w u) := by
  have el := S.lsc_of_regular hE
  have pl : ∀ i, (atOne x P i).Lsc :=
    fun i => Sky.Basic.regular_lsc (S.regular_atOne x hP i)
  intro t
  rw [sub_eq_add_neg w, ← atOne_neg, S.raw_as_iris_add el,
    S.raw_aug_as_iris el pl _ _ x, verase_atOne, atOne_self]
  exact h.jensen_iris (el.erase x) (fun _ => el _ _) _ (Sky.Basic.regular_lsc hP) hP hW _

end Weaver.Link
end OAI.NumberTheory.BSD.RADCOM.C09
