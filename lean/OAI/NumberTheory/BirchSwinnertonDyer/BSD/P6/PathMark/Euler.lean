module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Railing

/-!
Chern polynomial operators and Euler classes in PB presentations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

namespace Balcony
variable {A B C A' B' : M.Obj} {r s : ℕ} (b : Balcony A B r)

/-- Alternating Chern operator. -/
def cAsk : M A A := b.segre.inv

/-- PB coefficients of the first power beyond the basis. -/
def heel (i : Fin r) : M A A := b.β i ≫ᵐ (b.h ^ r) ≫ᵐ b.π

theorem pure_heel (i : Fin r) :
    (b.heel i).Pure (2*(r-(i.val:ℤ))) (r-i.val) := by
  apply ((b.pure_β i).comp ((b.pure_h.pow r).comp b.pure_π)).rez
  ext <;> simp <;> ring

theorem segre_iso : b.segre.IsIso := M.iso_of_nil b.segre_nil

private theorem cAsk_poly_pos (hr : 0 < r) :
    b.cAsk = 1 - ∑ i, b.heel i := by
  let p (n : ℕ) := (b.h ^ n) ≫ᵐ b.π
  let a := b.β (last hr) ≫ᵐ b.h.helix
  have e0 : a ≫ᵐ p 0 = b.segre := by
    rw [b.segre_eq hr]
    simp [p,a,coef,M.assoc]
  have step (n : ℕ) :
      (a ≫ᵐ p (n+1)) = (a ≫ᵐ p n) - (b.β (last hr) ≫ᵐ p n) := by
    have t := M.helix_mul b.nil
    rw [mul_sub,mul_one,sub_eq_iff_eq_add',← sub_eq_iff_eq_add] at t
    rw [show p (n+1) = b.h ≫ᵐ p n by simp [p,pow_succ',M.mul_def,M.assoc]]
    unfold a
    rw [M.assoc,← M.assoc b.h.helix,← M.mul_def,← t,M.sub_comp,M.comp_sub,M.one_comp,M.assoc]
  have low (n) (hn : n < r) : a ≫ᵐ p n = b.segre := by
    induction n with
    | zero => exact e0
    | succ n ih =>
      have t : b.β (last hr) ≫ᵐ p n = 0 :=
        b.pb.off (j:=⟨n,by omega⟩)
          (ne_of_gt (show n < r-1 by omega))
      rw [step,ih (by omega),t,sub_zero]
  have top : a ≫ᵐ p r = b.segre - M.id _ := by
    have t := step (last hr).val
    rw [show (last hr).val+1 = r by simp [last]; omega,low _ (last hr).isLt] at t
    exact t.trans (congrArg (b.segre - ·) (b.pb.diag (last hr)))
  have w : ∑ i, b.segre ≫ᵐ b.heel i = b.segre - M.id _ := by
    rw [← top,← b.pb.sum_left (p r),M.comp_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← M.assoc a,← low i.val i.isLt]
    rfl
  apply b.segre_iso.epi
  rw [cAsk,b.segre_iso.hom_inv,M.comp_sub,M.comp_one,M.comp_sum,w,sub_sub_cancel]


theorem cAsk_poly : b.cAsk = 1 - ∑ i, b.heel i := by
  cases r with
  | zero =>
    apply b.segre_iso.epi
    rw [cAsk,b.segre_iso.hom_inv,segre]
    simp [M.one_def]
  | succ r => exact b.cAsk_poly_pos (Nat.succ_pos _)

theorem cAsk_deg : b.cAsk.KDeg 0 := by
  rw [b.cAsk_poly]
  exact M.Deg.one.sub (M.Deg.sum fun i _ => (b.pure_heel i).kDeg.rez (by omega))

theorem cAsk_free (h : (b.h ^ r) ≫ᵐ b.π = 0) : b.cAsk = 1 := by
  simp [b.cAsk_poly,heel,h]

def cap (x : M A A) (r : ℕ) : M B A :=
  (b.h.helix ≫ᵐ b.π ≫ᵐ x).wt r

theorem cap_one (k : ℕ) :
    b.cap 1 k = (b.h ^ k) ≫ᵐ b.π := by
  simp [cap,b.pure_π.weight.wt_pre₀,b.pure_h.wt_helix]
  rw [_root_.ite_eq_right (by omega)]

variable (c : Balcony A C s)

theorem cap_expand :
    c.cap b.cAsk r = ((c.h ^ r) ≫ᵐ c.π) - ∑ i, (c.h ^ i.val) ≫ᵐ c.π ≫ᵐ b.heel i := by
  rw [← cap_one,b.cAsk_poly,cap,M.comp_sub,M.comp_sub,M.wt_sub,M.comp_sum,M.comp_sum,
    M.wt_sum]
  refine congrArg (c.cap 1 r - ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← M.assoc,(b.pure_heel i).weight.wt_pre,sub_sub_cancel,c.pure_π.weight.wt_pre₀,
    c.pure_h.wt_helix]
  simp [M.assoc]
  rw [_root_.ite_eq_right (by omega)]


theorem cap_self : b.cap b.cAsk r = 0 := by
  rw [cap_expand,sub_eq_zero]
  refine (b.pb.sum_left _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [pick,M.assoc]; rfl

theorem cap_top (c : Balcony A C (r+1)) :
    c.β (Fin.last r) ≫ᵐ c.cap b.cAsk r = M.id _ := by
  rw [cap_expand,M.comp_sub,M.comp_sum,Finset.sum_eq_zero,sub_zero]
  · exact c.pb.diag (Fin.last r)
  · intro i _
    have e := c.pb.off (show Fin.last r ≠ i.castSucc from ne_of_gt i.isLt)
    rw [← M.assoc (c.h ^ i.val), ← M.assoc]
    change (_ ≫ᵐ c.pick i.castSucc) ≫ᵐ _ = _
    rw [e,M.zero_comp]

theorem pure_cap {x : M A A} (hx : x.KDeg 0) (k : ℕ) :
    (b.cap x k).Pure (2*k) k := by
  apply (((b.pure_h.kDeg.helix b.nil).comp (b.pure_π.kDeg.comp hx)).wt_pure k).rez
  ext <;> simp

theorem Map.cAsk {b : Balcony A B r} {b' : Balcony A' B' r}
    {u : M A A'} {v : M B B'} (e : b.Map b' u v) :
    u.Sync b.cAsk b'.cAsk :=
  e.segre.inv b.segre_iso b'.segre_iso


theorem cap_mix {b : Balcony A B r} {c : Balcony A' C s}
    {u : M A A'} {v : M B C} (base : v.Moves u b.π c.π) (tw : v.Sync b.h c.h)
    (hu : u.Wt 0) (hv : v.Wt 0) {x y} (p : u.Sync x y) (k : ℕ) :
    v.Moves u (b.cap x k) (c.cap y k) := by
  rw [M.Moves,cap,cap,← hu.wt_pre₀,← hv.wt_comp₀]
  rw [((tw.helix b.nil c.nil).comp (base.comp p)).eq]

theorem Seat.cap {b : Balcony A B r} {x : M A A} {u : M A B}
    (e : b.Seat x u) (hu : u.Wt 0) (hx : IsNilpotent x) (y : M A A) (k : ℕ) :
    u ≫ᵐ b.cap y k = (x.helix ≫ᵐ y).wt k := by
  rw [Balcony.cap,← hu.wt_comp₀,(e.twist.helix hx b.nil).after,
    ← M.assoc u,e.base,M.one_comp]

end Balcony
end BSD.P6.PathMark.Character

namespace BSD.P6.PathMark
open Character Dia

universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}
variable {G : VRep X} {r : ℕ}

namespace VRep.Rank

/-- Alternating Chern operator for a bundle. -/
abbrev cAsk (g : G.Rank r) (D : Dia C) := (g.balcony D).cAsk


variable (g : G.Rank r)

theorem cAsk_nat {D E : Dia C} {k} (f : D.Hom E k) :
    (f.map X).m.Sync (g.cAsk D) (g.cAsk E) :=
  (g.balcony_nat f).cAsk

theorem cAsk_pre (K : J ⥤ C) (D : Dia J) :
    (g.pre K).cAsk D = g.cAsk (D.map K) := rfl

theorem cAsk_step {H : VRep Y} (h : H.Rank r) (u : X ⟶ Y)
    (e : G ≅ H.pull u) (D : Dia C) :
    (D.mStep u).Sync (g.cAsk D) (h.cAsk D) :=
  (g.segre_step h u e D).inv (g.balcony D).segre_iso (h.balcony D).segre_iso

theorem cAsk_pull (u : Y ⟶ X) (D : Dia C) :
    (D.mStep u).Sync ((g.pull u).cAsk D) (g.cAsk D) :=
  (g.pull u).cAsk_step g u (.refl _) D

theorem cAsk_iso {H : VRep X} (h : H.Rank r) (e : G ≅ H) (D : Dia C) :
    g.cAsk D = h.cAsk D :=
  congrArg M.inv (g.segre_iso h e D)

theorem cAsk_deg (D : Dia C) : (g.cAsk D).KDeg 0 :=
  (g.balcony D).cAsk_deg

theorem cAsk_free (D : Dia C) (e : G ≅ free X (Fin r)) : g.cAsk D = 1 := by
  rw [g.cAsk_iso (rank_freeFin _ _) e]
  apply Balcony.cAsk_free
  change ((free _ _).h D ^ _) ≫ᵐ _ = _
  rw [free_h,M.zero_comp]


variable {π : Y ⟶ X} {H : VRep Y} {q : G.pull π ⟶ H}
    (t : G.Classifies π q)

private theorem compare (D : Dia C) :
    ∃ v : M (D.map Y) (D.map G.P),
      v.IsIso ∧ v ≫ᵐ D.mStep G.π = D.mStep π ∧ v.Sync (t.line.c D) (G.h D) := by
  obtain ⟨u,h⟩ := G.classifies.lift π q t.line t.surj
  have hi (i) : IsIso (u.app i) := (G.classifies i).shows_iso (t i) (h i)
  have := NatIso.isIso_of_isIso_app u
  exact ⟨_,step_iso D u,by rw [← step_comp,h.base],
    t.line.c_step G.hyper_rank u (h.iso t.surj) D⟩

/-- Projective decomposition with specified projective bundle. -/
def classifiesBalcony (g : G.Rank r) (t : G.Classifies π q) (D : Dia C) :
    Balcony (D.map X) (D.map Y) r where
  π := D.mStep π
  h := t.line.c D
  pure_π := D.pure_step _
  pure_h := t.line.pure_c D
  decomp := by
    obtain ⟨v,i,e,h⟩ := compare t D
    apply (g.balcony D).decomp.pre i
    intro j
    exact ((h.pow _).after _).trans (congrArg _ e)

theorem classifies_cAsk (D : Dia C) :
    (g.classifiesBalcony t D).cAsk = g.cAsk D := by
  obtain ⟨v,_,e,h⟩ := compare t D
  have m : (g.classifiesBalcony t D).Map (g.balcony D) (M.id _) v :=
    ⟨e.trans (M.comp_id _).symm,h⟩
  exact (M.comp_id _).symm.trans (m.cAsk.eq.symm.trans (M.id_comp _))


theorem classifies_nat {D E : Dia C} {k} (f : D.Hom E k) :
    (g.classifiesBalcony t D).Map (g.classifiesBalcony t E)
      (f.map X).m (f.map Y).m :=
  ⟨step_nat f _, t.line.c_nat f⟩

theorem classifies_seat {L : VRep X} (l : L.Rank 1) (u : X ⟶ Y)
    (d : u ≫ π = 𝟙 _) (e : L ≅ H.pull u) (D : Dia C) :
    (g.classifiesBalcony t D).Seat (l.c D) (D.mStep u) :=
  ⟨show D.mStep u ≫ᵐ D.mStep π = 1 by rw [← step_comp,d,step_id]; rfl,
    l.c_step t.line u e D⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep.Rank
