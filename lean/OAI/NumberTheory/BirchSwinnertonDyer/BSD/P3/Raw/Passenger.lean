module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Author
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Surface

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Critical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Passive splittings

On a passive axis (outside the face), section modules are binary
additive in the rectangle axis, even in a wide-system sense.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw
open P2 SharedCat P4 Box

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {I A : Type*} [Finite I] [LinearOrder I] [Category* A] [Abelian A]
  {X Y Z T : Chart I ⥤ A}

lemma sections_iso {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g)
    (ac : ((cech I).cochain X).Acyclic) : IsIso ((sections I A).map g) := by
  have k := h.map ((cech I).cochainFunctor)
  have : IsIso (HomologicalComplex.homologyMap ((cech I).cochainMap g) 0) :=
    @isIso_of_mono_of_epi _ _ _ _ _ _
      ((k.exact₂ 0).mono_iff.mpr ((ac 0).isZero_homology.eq_of_src ..))
      ((k.exact₃ 0).epi_iff.mpr ((ac _).isZero_homology.eq_of_tgt ..))
  have e : (sections I A).map g = (Cech.zeroIso Y).inv ≫
      HomologicalComplex.homologyMap ((cech I).cochainMap g) 0 ≫ (Cech.zeroIso Z).hom := by
    rw [Cech.zeroIso_naturality,Iso.inv_hom_id_assoc]; rfl
  rw [e]; exact inferInstanceAs (IsIso ((Cech.zeroIso Y).inv ≫
    HomologicalComplex.homologyMap ((cech I).cochainMap g) 0 ≫ (Cech.zeroIso Z).hom))

lemma sections_sum {s : T ⟶ X} {t : T ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (po : IsPushout s t f g) (m : Mono s) (ac : ((cech I).cochain T).Acyclic) :
    IsSum ((sections I A).map f) ((sections I A).map g) := by
  have ses : IsSES (biprod.lift s (-t)) (biprod.desc f g) := by
    refine ⟨⟨po.shortComplex.zero, po.exact_shortComplex⟩,
      mono_of_mono_fac (biprod.lift_fst ..), ?_⟩
    constructor
    intro _ a b e
    apply po.hom_ext
    · simpa using biprod.inl ≫= e
    · simpa using biprod.inr ≫= e
  have := sections_iso ses ac
  apply Rect.Duo.isSum
  refine ((Rect.duo_biprod X Y).map (sections I A)).of_iso
    (𝟙 _) (𝟙 _) (inv ((sections I A).map (biprod.desc f g))) ?_ ?_ <;>
      rw [Category.id_comp,← cancel_mono ((sections I A).map (biprod.desc f g)),
        Category.assoc,IsIso.inv_hom_id,Category.comp_id,← Functor.map_comp] <;> simp

end

namespace Cabin.Fits
variable {C : Context} {b : Cabin C} {a : Spokes} (h : b.Fits a) (M : FAb)

structure Flat (i : b.I) (d : b.T) : Prop where
  width : d.width i = 0
  seam : ∀ j, d.seam i j = 0

lemma flat_zero {i : b.I} {d : b.T} (z : Flat i d) :
    ((RΓ (b.X M)).obj d).Acyclic :=
  (b.frame M).toInertia.critical_zero (b.frame M).cr
    (U := {i}) (V := ∅) (by simp) (by simp)
    (by simpa using z.width) (by simp [z.seam])

lemma Flat.sub {i : b.I} {d e : b.T} (x : Flat i d) (y : Flat i e) : Flat i (d-e) :=
  ⟨by simp [x.width,y.width],by simp [x.seam,y.seam]⟩

include h
variable {i : ℝ} (m : i ∈ b.range) (hi : i ∉ a.face)
include m hi

lemma seam_flat {q} (hq : q ∈ b.spokes a) : Flat (b.axis i) q.val := by
  obtain ⟨j,hj,rfl⟩ := (b.mem_spokes a).mp hq
  have n (k) (hk : k ∈ a.face) : b.axis i ≠ b.axis k :=
    fun e => hi (b.axis_inj m (h hk) e ▸ hk)
  constructor <;> simp [seam,SeamTuple.pair_apply,n j hj.1,n a.root a.root_mem]

lemma flat_corners {qs : List (Cut b.T)} (sub : qs ⊆ b.spokes a)
    {d : b.T} (z : Flat (b.axis i) d) : Corners qs d (Flat (b.axis i)) := by
  induction qs generalizing d with
  | nil => simpa
  | cons p _ ih =>
    rw [List.cons_subset] at sub
    rw [Corners.cons]
    exact ⟨ih sub.2 z, ih sub.2 (z.sub (h.seam_flat m hi sub.1))⟩

lemma y_flat {d : b.T} (z : Flat (b.axis i) d) :
    ((RΓ (b.Y M a)).obj d).Acyclic := by
  intro k
  have le : ((RΓ (b.Y M a)).obj d).IsLE (k-1) := by
    apply (h.regular M.obj).isLE
    refine KSlot.upperCorners (fun qs e => (Kle_iff ..).mpr fun j _ =>
      (flat_zero M (h.flat_corners m hi (fun _ => id) z qs e) j).isZero_homology)
  exact (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr
    ((Kle_iff ..).mp le k (by omega))

variable {D E F : Sheet C}

lemma axis_width (D : Sheet C) (r) :
    (b.top D a r).width (b.axis i) = (D i).width := by
  have ne : b.axis i ≠ b.axis a.root :=
    fun e => hi (b.axis_inj m h.hub e ▸ a.root_mem)
  simp [top,rect,rise_apply,ne,b.k_axis m,Pole.mass_eq_width]

omit h hi in
lemma split_add (s : Sheet.Split i D E F) (r) :
    b.top E a r + Twist.unary (b.axis i) (D i - E i) = b.top D a r := by
  have e : b.rect D = b.rect E + Twist.unary (b.axis i) (D i - E i) :=
    b.rect_add _ m (by abel) (fun j n => (s.box.left_off j n).symm)
  rw [top,top,e]; abel

omit h m hi in
lemma split_apart (s : Sheet.Split i D E F) :
    apart (D i - F i) (D i - E i) := by
  rw [Pole.apart_iff (sub_nonneg.mpr (s.right i)) (sub_nonneg.mpr (s.left i))]
  rw [inf_comm, ← sub_sup, s.box.unary.sup_eq,sub_self]

lemma split_flat (s : Sheet.Split i D E F) (r) :
    Flat (b.axis i) (b.top E a r - Twist.unary (b.axis i) (D i - F i)) := by
  refine ⟨?_, by simp⟩
  have e := s.box.unary.mass_eq
  simp only [Pole.mass_eq_width] at e
  simp [h.axis_width m hi,Pole.mass_eq_width,e]

lemma y_split (s : Sheet.Split i D E F) (r) :
    IsSum
      ((Γ (b.Y M a)).map (homOfLE (b.top_mono E a s.left rfl (le_refl r))))
      ((Γ (b.Y M a)).map (homOfLE (b.top_mono F a s.right rfl (le_refl r)))) := by
  let p : Cut Pole := ⟨D i - F i, sub_nonneg.mpr (s.right i)⟩
  let q : Cut Pole := ⟨D i - E i, sub_nonneg.mpr (s.left i)⟩
  let x : Cut b.T := unaryCut (b.axis i) p
  let y : Cut b.T := unaryCut (b.axis i) q
  let d := b.top E a r - x.val
  have e : d + x.val = b.top E a r := sub_add_cancel ..
  have up : b.top E a r + y.val = b.top D a r := split_add m s r
  have f : d + y.val = b.top F a r :=
    add_right_cancel (b := x.val) (by rw [add_right_comm,e,up]; exact (split_add m s.symm r).symm)
  let l : d ⟶ b.top E a r :=
    homOfLE (by rw [← e]; exact le_add_of_nonneg_right x.property)
  let k : d ⟶ b.top F a r :=
    homOfLE (by rw [← f]; exact le_add_of_nonneg_right y.property)
  have crt : CoCartSq (b.Y M a) x y :=
    ((h.regular M.obj).crt (b.isSheaf M) ((b.frame M).cr _ (split_apart s))).2
  exact sections_sum (crt.at' e f up l k
      (homOfLE (b.top_mono E a s.left rfl (le_refl r)))
      (homOfLE (b.top_mono F a s.right rfl (le_refl r))))
    ((h.reg M.obj _ p).mono_map _ e.ge)
    (h.y_flat M m hi (h.split_flat m hi s r))

end Cabin.Fits

open Cabin

variable {C : Context} {b : Cabin C} {D E F : Sheet C} {i : ℝ} {a : Spokes}

abbrev passUp (b : Cabin C) (M a) (l : D ≤ E) (p) :
    b.val M (b.upper D a p) ⟶ b.val M (b.upper E a p) :=
  b.res M (Folio.le_of_subset (b.top_mono D a l rfl le_rfl) (fun _ => id))

@[reassoc]
lemma send_passUp (h : b.Covers D a) (j : b.Covers E a) (M) (l : D ≤ E) (p) :
    h.send M p ≫ (D.shift E a a M).mapTotal = passUp b M a l p ≫ j.send M p :=
  h.send_shiftImpl j M l le_rfl (b.top_mono D a l rfl le_rfl)

lemma passUp_sum (h : b.Fits a) (m : i ∈ b.range) (hi : i ∉ a.face)
    (M) (s : Sheet.Split i D E F) (p) :
    IsSum (passUp b M a s.left p) (passUp b M a s.right p) := by
  unfold passUp Cabin.res Folio.restrict upper
  rw [Folio.Sends.res_of_deg,Folio.Sends.res_of_deg]
  exact h.y_split M m hi s p

@[reassoc]
lemma passUp_res (b : Cabin C) (M a) (l : D ≤ E) {p q} (i : p ≤ q) :
    passUp b M a l p ≫ b.res M (b.upper_mono _ _ i) =
      b.res M (b.upper_mono _ _ i) ≫ passUp b M a l q := by
  rw [Folio.Sends.res_comp,Folio.Sends.res_comp]

namespace Sheet.Split

variable (s : Split i D E F) (hi : i ∉ a.face)
  (m : i ∈ b.range) (d : b.Covers D a) (e : b.Covers E a) (f : b.Covers F a) (M : FAb)
include s hi m d e f

open Wide

lemma passenger :
    ∃ g : D.wide a M ⟶ E.wide a M, g.Fits 1 ∧
      E.shift D a a M ≫ g = 𝟙 _ ∧ F.shift D a a M ≫ g = 0 := by
  have w := passUp_sum d.fits m hi M s
  obtain ⟨g,gf,hg⟩ := d.author_free e M M (fun p => (w p).fst) (by
    intro p q i
    refine (w p).ext ?_ ?_
    · rw [passUp_res_assoc _ _ _ _ i,IsSum.left_fst,IsSum.left_fst_assoc,
        Category.comp_id]
    · rw [passUp_res_assoc _ _ _ _ i,IsSum.right_fst,IsSum.right_fst_assoc,comp_zero,zero_comp])
  refine ⟨g,gf,e.ext_send M _ _ (fun p => ?_),f.ext_send M _ _ (fun p => ?_)⟩
  · rw [Hom.mapTotal_comp,send_passUp_assoc e d M s.left, hg,
        IsSum.left_fst_assoc,Hom.mapTotal_id,Category.comp_id]
  · rw [Hom.mapTotal_comp,send_passUp_assoc f d M s.right, hg,
        IsSum.right_fst_assoc,Hom.mapTotal_zero,comp_zero,zero_comp]

lemma passenger_ext {Y} {g k : D.wide a M ⟶ Y}
    (hl : E.shift D a a M ≫ g = E.shift D a a M ≫ k)
    (hr : F.shift D a a M ≫ g = F.shift D a a M ≫ k) :
    g = k := by
  refine d.ext_send M _ _ (fun p => (passUp_sum d.fits m hi M s p).ext ?_ ?_)
  · rw [← send_passUp_assoc e d,← send_passUp_assoc e d,
        ← Hom.mapTotal_comp, ← Hom.mapTotal_comp, hl]
  · rw [← send_passUp_assoc f d,← send_passUp_assoc f d,
        ← Hom.mapTotal_comp, ← Hom.mapTotal_comp, hr]

open Preadditive

lemma passenger_map (p : Panel)
    (hl : p.Ready (E.shift D a a M)) (hr : p.Ready (F.shift D a a M)) :
    IsSum (p.map _ hl) (p.map _ hr) := by
  obtain ⟨g,bg,lg,rg⟩ := s.passenger hi m d e f M
  obtain ⟨k,bk,rk,lk⟩ := s.symm.passenger hi m d f e M
  have both : g ≫ E.shift D a a M + k ≫ F.shift D a a M = 𝟙 _ := by
    apply s.passenger_ext hi m d e f M
    · rw [comp_add,← Category.assoc,lg,← Category.assoc _ k,lk,zero_comp,add_zero,
        Category.id_comp,Category.comp_id]
    · rw [comp_add,← Category.assoc,rg,← Category.assoc _ k,rk,zero_comp,zero_add,
        Category.id_comp,Category.comp_id]
  refine ⟨p.map g (p.ready bg), p.map k (p.ready bk), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Panel.map_map,Panel.congr_map lg,Panel.map_id]
  · rw [Panel.map_map,Panel.congr_map lk,Panel.map_zero]
  · rw [Panel.map_map,Panel.congr_map rg,Panel.map_zero]
  · rw [Panel.map_map,Panel.congr_map rk,Panel.map_id]
  · rw [Panel.map_map,Panel.map_map,← Panel.map_add,Panel.congr_map both,Panel.map_id]

end Sheet.Split

public lemma Sheet.Split.passive (s : Sheet.Split i D E F)
    (p : Panel) (ha : Valid C a) (hi : i ∉ a.face) (M) :
    IsSum ((widen p s.left ha).app M) ((widen p s.right ha).app M) := by
  obtain ⟨b,m,d,e,f⟩ := ((eventually_contains (C := C) (.singleton s.live)).and
    ((eventually_covers D ha).and ((eventually_covers E ha).and
      (eventually_covers F ha)))).exists
  have l : Pass E D a a := ⟨s.left,le_rfl,ha,ha⟩
  have r : Pass F D a a := ⟨s.right,le_rfl,ha,ha⟩
  exact s.passenger_map hi (m rfl) d e f M p
    (l.rootReady rfl p M) (r.rootReady rfl p M)

/-! Monomorphism on all wheels. -/

variable {n : Node}

namespace Sheet.Press
variable {p : Pole} (a : Wheel C n) (M : FAb)

lemma split (h : Sheet.Press i p D E) (ne : D i ≠ E i) :
    ∃ F, Sheet.Split i E D F := by
  obtain ⟨z,g⟩ := Box.complement (h.le i) (by rw [Pole.mass_eq_width]; exact (D.pos _).le)
  have hz : 0 < z.width := by
    have l := Pole.strictMono_width (lt_of_le_of_ne (h.le i) ne)
    have e := g.mass_eq
    simp only [Pole.mass_eq_width] at e
    linarith
  exact ⟨E.update h.live hz, by simpa, fun j n => (h.off j n).symm,fun j n => by simp [n]⟩

lemma has_laur (n : Node) : ∃ v, n ≤ .laur v :=
  match n with
  | .glob S => ⟨Classical.ofNonempty,Node.toLaur S _⟩
  | .disc p => ⟨_,Node.incl p⟩
  | .laur v => ⟨v,le_rfl⟩

lemma panel_mono {X Y : Wide (Place ℚ) (Curr C)} (f : X ⟶ Y) [IsIso f]
    (h : n.panel.Ready f) : Mono (n.panel.map f h) := by
  obtain ⟨v,e⟩ := has_laur n
  let r : (Node.laur v).panel.Ready (inv f) := fun _ _ w => w.elim
  have : Mono ((Node.laur v).panel.map f (Node.ready_mono e h)) :=
    mono_of_mono_fac (show _ ≫ (Node.laur v).panel.map (inv f) r = 𝟙 _ by
      rw [Panel.map_map,Panel.congr_map (IsIso.hom_inv_id _),Panel.map_id])
  exact mono_of_mono_fac (Node.map_jump e h)

lemma mono (h : Sheet.Press i p D E) (ne : p ≠ 0)
    (pin : i ∈ a.val.face → p.IsPin) :
    Mono ((move h.le (le_refl n) (le_refl a.val)).app M) := by
  by_cases m : i ∈ a.val.face
  · have := h.active a.valid M m (pin m)
    rw [move_app]
    exact panel_mono _ _
  obtain ⟨F,s⟩ := h.split (by rw [h.eqn]; intro e; exact ne (by simpa using e.symm))
  rw [move_change]
  exact mono_of_mono_fac (s.passive n.panel a.valid m M).left_fst

end Sheet.Press

public lemma mono_shift_wheel (δ : D ≤ E) (a : Wheel C n)
    (pin : ∀ i ∈ a.val.face, (E i - D i).IsPin) (M) :
    Mono ((move δ (le_refl n) (le_refl a.val)).app M) := by
  refine Sheet.increase_induction
    (fun _ _ d => Mono ((move d (le_refl n) (le_refl a.val)).app M)) ?_ ?_ δ ?_
  · intro D
    rw [move_refl,NatTrans.id_app]
    infer_instance
  · intro _ _ _ d e h k
    rw [← move_move d (le_refl n) (le_refl a.val) e (le_refl n) (le_refl a.val),
        NatTrans.comp_app]
    exact mono_comp _ _
  · intro i ne _ _ p
    exact p.mono a M (sub_ne_zero.mpr ne.symm) (pin i)

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
