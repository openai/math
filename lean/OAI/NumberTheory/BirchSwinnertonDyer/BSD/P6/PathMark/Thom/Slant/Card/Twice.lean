module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant.Card.Light

/-!
# Twice tilted
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant

open Plate Dia CategoryTheory

open scoped Classical

open Common Hang Crown Beat

namespace Card
variable {m d : ℤ} {b : Beat m}
variable {R : Type} [CommRing R] {T D : Dia (VI R)} {c : footD R d ⟶ᵈ T}
variable {f : c.cone ⟶ᵈ D} {k r : ℕ} (s : Card b f k r)
variable (a : ℚ →+* R) (ha : a.Smooth) (ξ : R →+* Qbar)

local notation "A" => f.cone
local notation "N" => (2*(r:ℤ))

variable {a ha ξ}
variable {z : high k a ha ξ (2*r) D} (h : s.Root z)

private lemma roof :
    exit A (2*m) =
      ((f.π.seq (tipoff c)).seq (hit (tip f) s.nearTip)).rez _
        (by have := s.ed; omega) := by
  let g : (A).Hom (foot R) (2*m) :=
    (f.π.seq (tipoff c)).rez _ (by have := s.ed; omega)
  refine (tip_exit (tip f) s.nearTip s.highTip g ?_).trans (Hom.ext rfl)
  rw [show g.mat = f.π.mat ≫ₘ c.π.mat ≫ₘ DMat.id _ from rfl,DMat.seq_id,DMat.seq_apply]
  have e : f.π.mat (tip f) = Word.single ⟨.inl (),𝟙 _⟩ := rfl
  have b : c.π.mat (.inl ()) = Word.single ⟨(),𝟙 _⟩ := rfl
  rw [e,Word.single_bind,b,Word.map_single,Category.id_comp]
  rfl

include h

lemma final_value :
    (s.opL a ha ξ b.star z).val =
      (-(s.bill : ℚ)) • visit k a ha ξ (f.π.seq (tipoff c)) (ori k a ha ξ ⟨0⟩ k) := by
  obtain ⟨y,eq,v⟩ := (s.solo_zero h).wind (w:=m) (b.pos b.star).le
    (s.L b.star) (by rw [b.top,add_zero])
  rw [opL,← eq]
  change visit k a ha ξ (exit A (2*m)) y.val = _
  have lit := s.lit b.star
  have cst := s.costar b.star b.star rfl
  rw [s.label_star,b.top] at lit
  rw [s.label_star,_root_.ite_eq_left rfl] at cst
  rw [s.roof,visit_rez,visit_seq]
  erw [v _ s.nearTip lit]
  rw [_root_.ite_eq_left (by rw [b.top,add_zero]),cst,mul_one,map_rat_smul]
  have e : s.fee b.star = -(s.bill : ℚ) := by simp [fee,bill,dee,b.top,sign]
  rw [e,ray,s.rk,Int.toNat_natCast]
  rfl

lemma cap_star : cap f k r a ha ξ (s.opL a ha ξ b.star z) = 0 := by
  apply Subtype.ext
  change visit k a ha ξ f.ι (s.opL a ha ξ b.star z).val = 0
  rw [s.final_value h,map_rat_smul,visit_seq,
    ((visit_cone k a ha ξ f.view).right _).mpr ⟨_,rfl⟩,smul_zero]

omit h

private abbrev tilt (x : b.X) : Shift D D (b.wt x) :=
  (s.L x).pre (f.ι.map _)

private lemma tilt_entry (x i j) :
    Crown.coeff (s.tilt x) i j = Crown.coeff (s.L x) (.inr i) j := by
  unfold Crown.coeff tilt
  rw [Hom.mat_pre,DMat.seq_apply,Hom.mat_map,DMat.map,inr_mat,Word.map_single,
    Word.single_bind,Word.run_map]

private lemma cut_entry {w} (x i j) :
    Crown.coeff (s.L x ≫ᵈ exit D w) i j = Crown.coeff (s.L x) i j.val := by
  unfold Crown.coeff
  rw [Hom.mat_post,DMat.seq_apply,Stable.mat_π,Word.run_bind]
  refine congrArg ((s.L x).mat i).run ?_
  funext t; rw [Word.run_map]
  by_cases e : DMat.no (fun l => D.deg l < w) t.1
  · rw [DMat.subOut_pos _ e,Word.run_single,Subtype.ext_iff]
  · rw [DMat.subOut_neg _ e,Word.run_zero,_root_.ite_eq_right (fun h : t.1 = _ => e (h ▸ j.2))]

private lemma dcrit {x} (hx : x ≠ b.star) : D.deg (s.crit x) = 2*b.wt x := by
  rw [s.deg,low,_root_.ite_eq_right hx]

include h

private lemma leanCap (w) (hw : w ≠ b.star) :
    ∃ v, release k a ha ξ N D (2*b.wt w) v =
        cap f k r a ha ξ (s.opL a ha ξ w z) ∧
      Solo r (b.wt w) (hitCell _ (s.dcrit hw)) (s.dee w) v.val := by
  obtain ⟨v,eq,val⟩ := (s.solo_zero h).wind (w:=b.wt w) (b.pos w).le
    (s.tilt w) (by omega)
  refine ⟨v,by rw [eq,tilt,pull_pre],baseTail _ _,s.dcrit hw,?_,?_⟩
  · change ((D.X (s.crit w)).rank : ℤ) = _
    rw [s.rank,low,_root_.ite_eq_right hw]
  rintro ⟨i,l⟩ di
  change D.deg i = 2*b.wt w at di
  suffices visit k a ha ξ (hit i di) v.val =
      if i = s.crit w then s.dee w • ray k a ha ξ r (D.X i) (b.wt w) else 0 by
    rw [Subtype.ext_iff]; exact this
  rcases (s.slope i).eq_or_lt with e|lt
  · obtain ⟨x,rfl⟩ := s.spans i e
    have u := s.litD x
    have l : low b x = b.wt w := by have := s.deg x; omega
    have hx : x ≠ b.star := by
      rintro rfl
      rw [low,_root_.ite_eq_left rfl] at l
      exact (b.pos w).ne l
    rw [l] at u
    rw [low,_root_.ite_eq_right hx] at l
    rw [val _ _ u,_root_.ite_eq_left (by omega),tilt_entry,← s.label_of hx,
      s.costar x w l,mul_one,s.inj.eq_iff]
    split
    · rename_i e; subst x; rw [fee,sign,_root_.ite_eq_right hw,mul_one]
    · exact zero_smul _ _
  · have neq : i ≠ s.crit w := by
      rintro rfl; have r := s.rank w
      rw [low,_root_.ite_eq_right hw] at r; omega
    rw [_root_.ite_eq_right neq]
    exact ge_relative k a ha ξ _ (by omega) ((visit k a ha ξ (hit i di)).deg v.2)

/-- Double reading lemma: tilt the root, cap to D and tilt again. -/
lemma pair (rdr : Detector k a ha ξ N A)
    (x y w) (le : b.wt x ≤ b.wt y + b.wt w) :
    rdr.eye (s.label x) (s.opL a ha ξ y (cap f k r a ha ξ (s.opL a ha ξ w z))) =
      b.q x y w • s.unit a ha ξ x := by
  by_cases hw : w = b.star
  · subst w
    have val : b.q x y b.star = 0 := by
      by_contra ne
      have e := b.weight ne; have := b.pos y; have := b.top
      by_cases t : x = b.star
      · rw [t] at e; omega
      · have := b.bound x t; omega
    rw [s.cap_star h,map_zero,map_zero,val,zero_smul]
  obtain ⟨v,eq,so⟩ := s.leanCap h w hw
  rw [← eq,opL,release,← pull_post,
    so.see _ rdr _ le _ (s.dg x) (s.lit x),s.cut_entry]
  split
  · rename_i e
    rw [unit,smul_smul, s.cost x y w hw e]
  · rename_i ne
    have val : b.q x y w = 0 := by_contra fun nz => ne (b.weight nz)
    rw [val,zero_smul,zero_smul]

end Card
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant
