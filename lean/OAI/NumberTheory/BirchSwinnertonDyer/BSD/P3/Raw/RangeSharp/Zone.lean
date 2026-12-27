module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Optics
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx

/-!
# Big poles in a zone

Any vector in `Y` (on one star) comes, epic locally, from bounded Laurent
inputs which are of specified depth *except in a single desired zone*.
This will force both one-place surjectivity from Laurent and simultaneous
surjectivity (up to summation) from meromorphic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

open P4 Wide

variable {C : Context} {S : Finset Nat.Primes}

section
variable (X Y : Band (Curr C)) {Z : Curr C} {k l : ℝ}

def Deep (k : ℝ) (x : Z ⟶ X.L) : Prop := ∃ b, b ≫ X.jetι k = x

lemma deep_iff (h : k ≤ l) (b : Z ⟶ X.J k) :
    Deep X l (b ≫ X.jetι k) ↔ b ≫ X.jetπ k l = 0 := by
  have s : IsSES (X.jetInc h) (X.jetπ k l) := (X.jet_shortExact h).ses
  constructor
  · rintro ⟨c,e⟩
    rw [← X.jetInc_ι h, ← Category.assoc, cancel_mono] at e
    rw [← e, Category.assoc, s.zero, comp_zero]
  · intro z
    exact ⟨s.lift b z, by rw [← X.jetInc_ι h, s.lift_f_assoc]⟩

variable {X Y} {x : Z ⟶ X.L}

lemma Deep.less (h : Deep X l x) (e : k ≤ l) : Deep X k x := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b ≫ X.jetInc e, by rw [Category.assoc, Band.jetInc_ι]⟩

lemma Deep.to (h : Deep X k x) {m : X ⟶ Y} (hm : m.Allows k l) :
    Deep Y l (x ≫ m.mapL) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b ≫ m.mapJ hm, by rw [Category.assoc, Category.assoc, m.jetι_mapL hm]⟩

end

section
variable {D E : Sheet C} {a : Spokes} {M : FAb}
  {v : Place ℚ} {U V : Zones v} {k l t : ℝ} {Z : Curr C}

private lemma shade_zero (ok : Valid C a) (p : Beam D E a.root U t) (sep : Disjoint V U)
    {x : Z ⟶ ((D.wide a M).band v).B k l}
    (hx : x ≫ Sheet.shine p.le ok M v k l = 0) :
    x ≫ D.shade a M v V k l = 0 := by
  obtain ⟨b,h⟩ := (Cabin.eventually_covers D ok).exists
  apply h.look_ext M v V
  · have := p.iso_zoom_root h M k l sep
    rw [Category.assoc, h.shade_look, zero_comp,
      ← cancel_mono (b.res M (b.zoom_spread p.le a v V k l)), Category.assoc,
      ← h.shine_look (p.covers h h.fits.hub) M v V k l p.le, ← Category.assoc,hx,zero_comp,zero_comp]
  · rw [Category.assoc,h.shade_look_compl,comp_zero,zero_comp]

private lemma deep_zone (ok : Valid C a) (p : Beam D E a.root U t) (sep : Disjoint V U)
    {x : Z ⟶ ((D.wide a M).band v).L}
    (bd : Deep _ k x)
    (d : Deep _ l (x ≫ ((D.shift E a a M).localMap v).mapL)) :
    Deep _ l (x ≫ (D.eye a M v V).mapL) := by
  rcases le_total l k with e|e
  · exact (bd.less e).to ((D.eye_fits _ _ _ _).refl _)
  obtain ⟨b,rfl⟩ := bd
  have s := (p.pass ok).strict rfl M v
  rw [Category.assoc,Band.Hom.jetι_mapL _ (s.refl k), ← Category.assoc,
    deep_iff _ e] at d
  rw [Category.assoc,Band.Hom.mapJ_π _ _ (s.refl l), ← Category.assoc] at d
  have z := D.eye_fits a M v V
  rw [Category.assoc,Band.Hom.jetι_mapL _ (z.refl k), ← Category.assoc,deep_iff _ e,
    Category.assoc,Band.Hom.mapJ_π _ _ (z.refl l), ← Category.assoc]
  exact shade_zero ok p sep d

end

variable (D : Sheet C) (a : Wheel C (.glob S)) (M : FAb)

private lemma high_beam {v : Place ℚ} {U : Zones v} (hne : ∃ x, x ∈ U)
    (o : Pole (Place ℚ)) :
    ∃ E t, Beam D E a.val.root U t ∧ (WS E a M).High o := by
  let B := a.val.face.sup' ⟨_, a.val.root_mem⟩ D.width
  let L := clearance a.val B - deg o - D.width a.val.root
  have pos : 0 < (P2.Pole.sector v U).width := by
    rw [← P2.Pole.width_zero]
    apply P2.Pole.strictMono_width
    refine lt_of_le_of_ne (P2.Pole.sector_nonneg _ _) fun e => ?_
    obtain ⟨x,hx⟩ := hne
    have h := (P2.Pole.sector_lab v U x).trans (ite_eq_left hx)
    rw [← e] at h
    exact zero_ne_one h
  obtain ⟨E,p⟩ := exists_beam D (a.valid.live a.val.root_mem) U
    (le_max_right (L / (P2.Pole.sector v U).width) 0)
  refine ⟨_,_,p,E.high a.val M (B:=B) ?_ o ?_⟩
  · intro i hi
    rw [Sheet.width,p.off i hi.2]
    exact Finset.le_sup' D.width hi.1
  · rw [Sheet.width,p.center,P2.Pole.width_add,P2.Pole.width_smul]
    rw [← sub_le_iff_le_add', ← sub_le_iff_le_add']
    exact (div_le_iff₀ pos).mp (le_max_left ..)

variable [Fintype (SPlace ℚ S)]

private lemma covers_beam (v : SPlace ℚ S) {U : Zones v.val} (hne : ∃ x, x ∈ U) (t : ℝ) :
    ∃ E l, Beam D E a.val.root U l ∧
      Epi ((WS E a M).tailsY (Splaces ℚ S) (fun _ => t)) := by
  let o := Finsupp.indicator (Splaces ℚ S).toFinset (fun _ _ => -t)
  have hs : Supported (Splaces ℚ S) o :=
    fun w hw => Finsupp.indicator_of_notMem (by simpa using hw) _
  obtain ⟨E,l,p,h⟩ := high_beam D a M hne o
  refine ⟨E,l,p,?_⟩
  have : depths (Splaces ℚ S) o = fun _ => t := by
    funext w
    simp [depths,o,Finsupp.indicator_of_mem]
  rw [← this]
  exact ((WS E a M).tails_high h hs).ses.epi

abbrev BeamBand (w : SPlace ℚ S) := (WS D a M).band w.val

structure Springs (t : ℝ) (v : SPlace ℚ S) (U : Zones v.val) {Z : Curr C}
    (x : ∀ w, Z ⟶ (BeamBand D a M w).L) : Prop where
  epi : Epi (∑ w, x w ≫ (D.quot a w).app M)
  bounded (w) : ∃ k, Deep _ k (x w)
  off (w) : w ≠ v → Deep _ t (x w)
  sep {V} : Disjoint V U → Deep _ t (x v ≫ (D.eye a.val M v.val V).mapL)

lemma zoneSprings (t : ℝ) (v : SPlace ℚ S) {U : Zones v.val} (hne : ∃ x, x ∈ U) :
    ∃ Z x, Springs D a M t v U (Z:=Z) x := by
  obtain ⟨E,l,p,ep⟩ := covers_beam D a M v hne t
  let P := tale E a M (fun _ => t)
  let d := D.shift E a.val a.val M
  have iso (v) : IsIso (d.localMap v) := by
    have : IsIso d := (p.inflate a.val.root_mem).isIso a.valid M
    exact ⟨(inv d).localMap v, by simp [← Hom.localMap_comp], by simp [← Hom.localMap_comp]⟩
  let r (w : SPlace ℚ S) := inv (d.localMap w.val)
  let y w := P.π w ≫ (BeamBand E a M w).jetι t
  have dy (w) : Deep _ t (y w) := ⟨_,rfl⟩
  let x w := y w ≫ (r w).mapL
  have bd (w) : ∃ k, Deep _ k (x w) := by
    obtain ⟨k,h⟩ := (r w).low t
    exact ⟨k,(dy w).to h⟩
  have sq (w) : x w ≫ (d.localMap w.val).mapL = y w := by
    dsimp only [x,r]
    rw [Category.assoc,← Band.Hom.mapL_comp,IsIso.inv_hom_id,Band.Hom.mapL_id,Category.comp_id]
  refine ⟨_,x,?_,bd,fun w ne => ?_, fun {V} h => ?_⟩
  · let m := (moveY p.le (le_refl a.val)).app M
    have : IsIso m := p.iso_panel a.val.root_mem a.valid M (.prin S) (fun _ h => h.1 v.property)
    let T := (WS E a M).tailsY (Splaces ℚ S) (fun _ => t)
    have e : (∑ w, x w ≫ (D.quot a w).app M) ≫ m = T := by
      rw [Preadditive.sum_comp, ← Category.id_comp T,
        ← P.total (s:=Finset.univ) (by simp), Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h : (D.quot a w).app M ≫ m = (d.localMap w.val).mapL ≫ (E.quot a w).app M := by
        have e := NatTrans.congr_app (quot_moveY p.le (le_refl a.val) w) M
        rw [NatTrans.comp_app,NatTrans.comp_app,move_app] at e
        exact e
      rw [Category.assoc,h,← Category.assoc,sq,Category.assoc,Category.assoc,tale_ι]
    rw [show (∑ w, x w ≫ (D.quot a w).app M) = T ≫ inv m by
      rw [← e,Category.assoc,IsIso.hom_inv_id,Category.comp_id]]
    infer_instance
  · have z := p.strictIso a.val.root_mem a.valid M (Subtype.coe_injective.ne ne)
    exact (dy w).to (z.inv_fits.refl _)
  · obtain ⟨_,b⟩ := bd v
    exact deep_zone a.valid p h b ((sq v).symm ▸ dy v)

omit [Fintype (SPlace ℚ S)] in
lemma grip_zone {Q : Curr C} {q : (D.Y a).obj M ⟶ Q} (e : Epi q) (read : Reads D a M q)
    (v : SPlace ℚ S) {U : Zones v.val} (hne : ∃ x, x ∈ U) :
    ∃ k, Epi ((BeamBand D a M v).jetι k ≫
      (D.eye a.val M v.val U).mapL ≫ (D.quot a v).app M ≫ q) := by
  let := Fintype.ofFinite (SPlace ℚ S)
  obtain ⟨t,ht⟩ := read
  obtain ⟨Z,x,s⟩ := zoneSprings D a M t v hne
  have := s.epi
  obtain ⟨k,b,hb⟩ := s.bounded v
  refine ⟨k, epi_of_epi_fac (f:=b) (h:=(∑ w, x w ≫ (D.quot a w).app M) ≫ q) ?_⟩
  rw [← Category.assoc,hb,Preadditive.sum_comp,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · obtain ⟨z,hz⟩ := s.sep disjoint_compl_left
    rw [Category.assoc]
    nth_rw 2 [← Category.comp_id (x v)]
    rw [← Band.Hom.mapL_id,← D.eye_add_compl a.valid M _ U,
      Band.Hom.mapL_add,Preadditive.comp_add,Preadditive.add_comp,← hz,
      Category.assoc,Category.assoc,ht,comp_zero,add_zero]
  · intro w _ n
    obtain ⟨z,hz⟩ := s.off w n
    rw [Category.assoc,← hz,Category.assoc,ht,comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
