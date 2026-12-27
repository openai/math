module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Cuts.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split

/-!
# Boolean region projections

Gluing the support decomposition by completeness. Then we have the
`Cuts` API at our disposal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}


open FM

section
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

open BirchSwinnertonDyer.CategoryTheory.Subobject (splitProj)
variable {S T : Subobject X} {x y : El X}

lemma disjoint_zero (h : Disjoint S T) (hs : x ∈ S) (ht : x ∈ T) : x = 0 :=
  (mem_bot _).mp (mem_of_le h.le_bot (mem_inf.mpr ⟨hs,ht⟩))

lemma split_mem (h : IsCompl S T) (x) : ap (splitProj h) x ∈ S :=
  mem_of_le (Subobject.image_splitProj h).le ((mem_imageSubobject ..).mpr ⟨x,rfl⟩)

lemma split_diff (h : IsCompl S T) (x) : x - ap (splitProj h) x ∈ T := by
  rw [show x - ap (splitProj h) x = ap (splitProj h.symm) x by
    rw [Subobject.splitProj_symm h,ap_sub,ap_id]]
  exact split_mem h.symm _

lemma split_eq (h : IsCompl S T) (hy : y ∈ S) (hd : x - y ∈ T) :
    ap (splitProj h) x = y :=
  sub_eq_zero.mp (disjoint_zero h.disjoint (S.sub_mem (split_mem ..) hy)
    (by simpa using T.sub_mem hd (split_diff h x)))

lemma split_fixed (h : IsCompl S T) : ap (splitProj h) x = x ↔ x ∈ S :=
  ⟨fun hx => hx ▸ split_mem h x, fun hx => split_eq h hx (by rw [sub_self]; exact T.zero_mem)⟩

lemma split_zero (h : IsCompl S T) : ap (splitProj h) x = 0 ↔ x ∈ T := by
  rw [← split_fixed h.symm, Subobject.splitProj_symm h, ap_sub,ap_id,sub_eq_self]

variable [SubobjectComplete C]

/-- Solve `f x = y` to within decreasing target errors T,
given approximations also satisfying tightening constraints on x.
Assume completeness for the corresponding uniqueness kernel. -/
theorem solve_fill (f : X ⟶ Y) {U S : ℕ → Subobject X} {T : ℕ → Subobject Y}
    (s : Antitone S) (t : Antitone T)
    (eq : ∀ n, S n ⊓ (T n).pull f = U n)
    (fill : Subobject.Fill U)
    {P : Subobject Y} (h : ∀ n, P ≤ (S n).push f ⊔ T n) :
    P ≤ (⨅ n, S n).push f ⊔ ⨅ n, T n := by
  have ex (n) (p : El (P : C)) : ∃ x ∈ S n, ap P.arrow p - ap f x ∈ T n := by
    obtain ⟨y,hy,z,hz,e⟩ := mem_sup.mp (mem_of_le (h n) (arrow_mem P p))
    obtain ⟨x,hx,rfl⟩ := (mem_push ..).mp hy
    exact ⟨x,hx,by rw [← e,add_sub_cancel_left]; exact hz⟩
  choose b hs ht using ex
  let l (n) (p : El (P : C)) := ap (U n).proj (b n p)
  have test n p x : l n p = ap (U n).proj x ↔
      x ∈ S n ∧ ap P.arrow p - ap f x ∈ T n := by
    unfold l
    rw [← sub_eq_zero, ← map_sub,ap_proj_eq_zero,← eq,mem_inf,mem_pull,map_sub,
      show ap f (b n p) - ap f x =
        (ap P.arrow p - ap f x) - (ap P.arrow p - ap f (b n p)) by abel]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨by simpa using (S n).sub_mem (hs n p) h,
        by simpa using (T n).add_mem k (ht n p)⟩
    · exact fun h => ⟨(S n).sub_mem (hs n p) h.1,(T n).sub_mem h.2 (ht n p)⟩
  let ll (n) : El (P : C) →ₗ[R C] El (U n).quot := {
    toFun := l n
    map_add' := by
      intro p q
      change _ = ap (U n).proj _ + ap (U n).proj _
      rw [← map_add,test,map_add,map_add,add_sub_add_comm]
      exact ⟨(S n).add_mem (hs n _) (hs n _),(T n).add_mem (ht n _) (ht n _)⟩
    map_smul' := by
      intro a p
      change _ = a • ap (U n).proj _
      rw [← map_smul,test,map_smul,map_smul,← smul_sub]
      exact ⟨(S n).smul_mem _ (hs n p),(T n).smul_mem _ (ht n p)⟩ }
  have compat {i j} (h : i ≤ j) :
      ofEl (ll j) ≫ Subobject.quotStep (fill.anti h) = ofEl (ll i) := by
    apply ap_ext
    intro p
    rw [ap_comp, ap_ofEl, ap_ofEl]
    symm
    change l i p = ap _ (ap (U j).proj (b j p))
    rw [← ap_comp,Subobject.proj_quotStep,test]
    exact ⟨mem_of_le (s h) (hs j p), mem_of_le (t h) (ht j p)⟩
  let a := fill.lift _ compat
  have spec n p : ap a p ∈ S n ∧ ap P.arrow p - ap f (ap a p) ∈ T n := by
    rw [← test,← ap_comp,fill.lift_proj,ap_ofEl]; rfl
  have si : imageSubobject a ≤ ⨅ n, S n := by
    refine le_iInf fun n => FM.le_iff.mpr (fun {x} hx => ?_)
    obtain ⟨p,rfl⟩ := (mem_imageSubobject ..).mp hx
    exact (spec n p).1
  have ti : imageSubobject (P.arrow - a ≫ f) ≤ ⨅ n, T n := by
    refine le_iInf fun n => FM.le_iff.mpr (fun {x} hx => ?_)
    obtain ⟨p,rfl⟩ := (mem_imageSubobject ..).mp hx
    rw [ap_sub,ap_comp]
    exact (spec n p).2
  apply FM.le_iff.mpr
  rintro _ ⟨p,rfl⟩
  apply mem_sup.mpr
  refine ⟨_,(mem_push ..).mpr ⟨_,mem_of_le si
    ((mem_imageSubobject ..).mpr ⟨p,rfl⟩),rfl⟩,
    _,mem_of_le ti ((mem_imageSubobject ..).mpr ⟨p,rfl⟩),?_⟩
  rw [ap_sub,ap_comp,add_sub_cancel]

end

namespace Mesh
open Shape
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable (M : Mesh I L) {q r : Shape I} {s t : Zone I} {x y : I → ℝ}
variable {e f : Edge I} {i j : I} {a b : ℝ}

private lemma corner_cover (h : q.Short) (s) :
    M.box q ≤ M.box q ⊓ M.paint s ⊔ M.box q ⊓ M.paint sᶜ := by
  have a := M.paint_cover h.bdd (fun b : Bool => if b then s else sᶜ)
    (fun x _ => by
      by_cases h : x ∈ s
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩)
  simp only [M.paint_inf,M.paint_zone] at a
  exact a.trans (iSup_le fun | true => le_sup_left | false => le_sup_right)

theorem paint_parts (s) : Parts ⊤ (M.paint s) (M.paint sᶜ) := by
  refine ⟨top_unique (M.cover.ge.trans (iSup_le fun x => ?_)),M.pair_disjoint s⟩
  let Q := M.box (rays x)
  let U := M.tails x
  let S t n := Q ⊓ (M.paint t ⊔ U n)
  have anti t : Antitone (S t) := fun _ _ h =>
    inf_le_inf le_rfl (sup_le_sup le_rfl ((M.tails_fill x).anti h))
  have le t n : U n ≤ S t n := le_inf M.tails_le le_sup_right
  have eq n : S s n ⊓ S sᶜ n = U n := by
    refine le_antisymm ?_ (le_inf (le ..) (le ..))
    have a t : S t n ≤ M.paint t ⊔ M.off (corner x n) :=
      inf_le_right.trans (sup_le_sup le_rfl ((M.tails_eq x n).ge.trans inf_le_right))
    exact (le_inf (inf_le_left.trans inf_le_left)
      ((inf_le_inf (a s) (a sᶜ)).trans (M.local_disjoint short_corner _))).trans
        (M.tails_eq x n).le
  have span (n) : Q ≤ S s n ⊔ S sᶜ n := by
    have l : M.box (corner x n) ≤ Q := M.mono corner_le
    refine (M.parts_off.restrict l le_top).cover.trans (sup_le ?_ ?_)
    · exact (M.corner_cover short_corner s).trans
        (sup_le_sup (inf_le_inf l le_sup_left) (inf_le_inf l le_sup_left))
    · exact (M.tails_eq x n).le.trans ((le s n).trans le_sup_left)
  have glued := solve_fill (𝟙 L) (anti s) (anti sᶜ) (fun n => by
    rw [Subobject.pull_id]; exact eq n) (M.tails_fill x)
    (P := Q) (fun n => by rw [Subobject.push_id]; exact span n)
  rw [Subobject.push_id] at glued
  have closed t : ⨅ n, S t n ≤ M.paint t :=
    M.tails_closed (x := x) (fun n => (iInf_le _ n).trans inf_le_right)
  exact glued.trans (sup_le_sup (closed s) (closed sᶜ))

lemma paint_sup : M.paint (s ⊔ t) = M.paint s ⊔ M.paint t :=
  le_antisymm
    (((M.paint_parts s).restrict (M.paint_mono le_sup_left) le_top).cover.trans
      (sup_le_sup le_rfl (M.paint_inf.ge.trans (M.paint_mono
        (fun _ h => h.1.resolve_left h.2)))))
    (sup_le (M.paint_mono le_sup_left) (M.paint_mono le_sup_right))

lemma paint_split (s t) :
    M.paint s = M.paint (s ⊓ t) ⊔ M.paint (s ⊓ tᶜ) := by
  rw [← paint_sup, ← inf_sup_left]
  simp

lemma paint_compl (s) : IsCompl (M.paint s) (M.paint sᶜ) :=
  Parts.top_iff.mp (M.paint_parts s)

open BirchSwinnertonDyer.CategoryTheory.Subobject (splitProj)

def paintP (s) := splitProj (M.paint_compl s)

variable {u : El L}

private lemma keeps (h : u ∈ M.paint s) (t) :
    ap (M.paintP t) u ∈ M.paint (s ⊓ t) := by
  rw [M.paint_split s t] at h
  obtain ⟨v,vh,w,wh,rfl⟩ := mem_sup.mp h
  have eq : ap (M.paintP t) (v+w) = v :=
    split_eq _ (mem_of_le (M.paint_mono inf_le_right) vh)
      (by rw [add_sub_cancel_left]; exact mem_of_le (M.paint_mono inf_le_right) wh)
  exact eq.symm ▸ vh

def cuts : Cuts I L where
  P := M.paintP
  top := ap_ext fun u => by
    rw [ap_id]; exact (split_fixed _).mpr (by simp)
  compl s := by
    rw [paintP,paintP,← Subobject.splitProj_symm]
    exact (Subobject.idem_eq_iff (Subobject.splitProj_idem _) (Subobject.splitProj_idem _)).mpr
      (by simp)
  neg f a h := by
    exact (Subobject.idem_eq_iff (Subobject.splitProj_idem _) (Subobject.splitProj_idem _)).mpr
      (by simp only [Subobject.image_splitProj,Subobject.kernel_splitProj,compl_compl]
          exact ⟨(M.paint_neg h a).1.le,(M.paint_neg h a).2.le⟩)
  comp s t := by
    apply ap_ext
    intro u
    rw [ap_comp]
    symm
    let v := ap (M.paintP s) u
    refine split_eq _ (M.keeps (split_mem _ _) _) ?_
    rw [← sub_add_sub_cancel u v]
    exact (M.paint _).add_mem
      (mem_of_le (M.paint_mono (compl_le_compl inf_le_left)) (split_diff _ u))
      (mem_of_le (M.paint_mono (compl_le_compl inf_le_right)) (split_diff _ v))

lemma image_cut : imageSubobject (M.cuts.P s) = M.paint s :=
  Subobject.image_splitProj _

lemma kernel_cut : kernelSubobject (M.cuts.P s) = M.paint sᶜ :=
  Subobject.kernel_splitProj _

lemma cut_fixed : ap (M.cuts.P s) u = u ↔ u ∈ M.paint s :=
  split_fixed _

lemma cut_zero : ap (M.cuts.P s) u = 0 ↔ u ∈ M.paint sᶜ :=
  split_zero _

lemma cut_mem (s u) : ap (M.cuts.P s) u ∈ M.paint s :=
  split_mem _ _

lemma supp : (∀ᶠ z in M.cuts.supp u, z ∈ s) ↔ u ∈ M.paint s :=
  M.cuts.zone.trans M.cut_fixed

lemma supp_box : (∀ᶠ z in M.cuts.supp u, z ∈ q.zone) ↔ u ∈ M.box q := by
  rw [M.supp,M.paint_zone]

lemma erk_cut : erk (M.cuts.P s) = esize (M.paint s) := congrArg _ M.image_cut

lemma regular : M.cuts.Regular where
  lt_top _ h := (M.erk_cut).trans_lt (M.paint_finite h)
  cont _ h f a _ hp := by
    simpa only [M.erk_cut] using M.paint_cont h f a hp

lemma push_paint_cut :
    (M.paint s).push (M.cuts.P t) = M.paint (s ⊓ t) := by
  rw [← M.image_cut,← M.image_cut, ← Subobject.image_comp,M.cuts.comp]

lemma paint_parts_of {s t r : Zone I} (h : Parts s t r) :
    Parts (M.paint s) (M.paint t) (M.paint r) :=
  ⟨by rw [← paint_sup,h.sup_eq],M.paint_disjoint h.disjoint⟩

lemma paint_finset_sup {κ : Type*} (a : Finset κ) (s : κ → Zone I) :
    M.paint (a.sup s) = a.sup fun i => M.paint (s i) := by
  induction a using Finset.induction with
  | empty => simp
  | @insert i a _ ih => simp [paint_sup,ih]

lemma paint_finset_inf {κ : Type*} (a : Finset κ) (s : κ → Zone I) :
    M.paint (a.inf s) = a.inf fun i => M.paint (s i) := by
  induction a using Finset.induction with
  | empty => simp
  | @insert i a _ ih => simp [paint_inf,ih]

lemma separated {S : Subobject L}
    (h : ∀ q : Shape I, q.Short → S ≤ M.off q) : S = ⊥ :=
  bot_unique ((M.le_paint.mpr fun q k _ => h q k).trans M.paint_bot.le)

namespace Rescale

variable {M} {N : Mesh I L} {ha : 0 < a} (h : M.Rescale N e ha)
include h

lemma off_eq (q : Shape I) : N.off (q.scale e ha) = M.off q := by
  symm
  refine M.parts_off.symm.compare N.parts_off.symm (M.off_le.mpr fun r d => ?_) (h.boxes q).ge
  rw [← h.boxes]
  apply N.le_off
  apply disjoint_zone.mpr
  intro x
  rw [← e.scale_inv ha.ne' x, scale_mem, scale_mem]
  exact fun hx => disjoint_zone.mp d hx

lemma paint_eq (s) : N.paint s = M.paint (s.pull (e.scale a)) := by
  have le (s) : N.paint s ≤ M.paint (s.pull (e.scale a)) := by
    apply M.le_paint.mpr
    intro q _ d
    rw [← h.off_eq q, ← N.paint_zone_compl]
    apply N.paint_mono
    apply Zone.le_def.mpr
    intro x
    rw [← e.scale_inv ha.ne' x,Zone.mem_compl,scale_mem]
    exact fun hx => disjoint_zone.mp d (Zone.mem_pull.mpr hx)
  exact (N.paint_parts s).compare (M.paint_parts _) (le s) (le sᶜ)

lemma cuts_eq (s) : N.cuts.P s = M.cuts.P (s.pull (e.scale a)) := by
  rw [Subobject.idem_eq_iff (N.cuts.idempotent _) (M.cuts.idempotent _),
    image_cut,image_cut,kernel_cut,kernel_cut]
  exact ⟨(h.paint_eq s).le,(h.paint_eq sᶜ).le⟩

end Rescale
end Mesh

end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
