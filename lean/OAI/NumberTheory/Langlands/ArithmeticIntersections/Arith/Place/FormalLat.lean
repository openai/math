module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatToFormal
public import OAI.NumberTheory.Langlands.BLTensor
public import OAI.NumberTheory.Langlands.BL.BLBT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip

/-! Compatibility of the local lattice identification. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open BF BL

variable {R : Arith} (v : R.Place) [v.Central] {A B D : R.Bundle}


open Lat
variable {x : v.Lat A} {y : v.Lat B} {f : Mor A.gen B.gen}

theorem visible_of_integralLat (h : x.form.Integral y.form f) : v.Visible A B f :=
  (sends_toFormal (x := x) (z := y) (f := f) (t := 0) (by simpa)).1

theorem sends_formalLat (h : x.form.Integral y.form f) :
    Sends (v.formalShow A B f) (v.formalLat A x) (v.formalLat B y) := by
  simpa [formalLat_apply] using (sends_toFormal (x := x) (z := y) (f := f) (t := 0) (by simpa)).2

theorem sends_formalLat_map (u : Mor A.obj B.obj)
    (h : x.form.Integral y.form (A.map B u)) :
    Sends (v.formalBFMap A B u) (v.formalLat A x) (v.formalLat B y) := by
  rw [← formalShow_map]
  exact v.sends_formalLat h

/-- Detection of a budget improvement on a single window. -/
theorem integral_of_floor {d : ℝ} (hd : 0 ≤ d) (A B : R.Bundle) (f : Mor A.gen B.gen)
    (h : A.Integral B f)
    (k : Sends (v.formalShow A B f) (base _) ((base _).move (-d))) :
    A.form.Integral (B.form.shift v (-d)) f := by
  obtain ⟨u,rfl⟩ := h
  rw [formalShow_map] at k
  suffices (v.grow (-d) 0 A ⊤).form.Integral (v.grow (-d) 0 B ⊥).form _ by
    simpa [hd]
  rw [integral_grow_iff, Mor.push_top, ← (v.formalWinSb B d).symm.le_iff_le,
    OrderIso.map_bot]
  change ((win d).map (v.formalMap u)).range ≤ ⊥
  apply (baseLayer (v.formal B) d).lift_le_lift.mp
  change ofSb ((win d).map (v.formalMap u)).range ≤ ofSb ⊥
  rw [ofSb_range hd, push_le]
  exact ⟨k.mono le_rfl (le_ofSb hd _), le_ofSb hd _⟩

/-- Integral if so up to a local shift, and the local rendering is integral. -/
theorem integral_of_sends {t : ℝ} (h : x.form.Integral (y.form.shift v t) f)
    (k : Sends (v.formalShow A B f) (v.formalLat A x) (v.formalLat B y)) :
    x.form.Integral y.form f := by
  let d := max t 0
  have hd : 0 ≤ d := le_max_right ..
  let z := y.move d
  have hz : x.form.Integral z.form f := by
    simpa [z,d] using h.seq ((Form.le_iff ..).mp (Form.shift_mono v (le_refl y.form) (le_max_left t 0)))
  have hf := v.visible_of_integralLat hz
  have kz : Sends (v.formalShow A B f) x.toFormal (z.toFormal.move (-d)) := by
    simpa [z,toFormal_move,formalLat_apply] using k
  rw [toFormal,toFormal,← act_move,sends_act_dom,sends_act_cod] at kz
  change Sends ((v.formalShow _ _ _ ≫ₐ _) ≫ₐ v.formalShow _ _ _) _ _ at kz
  erw [← formalShow_seq _ x.repOut hf,
     ← formalShow_seq _ (x.repOut.seq hf) z.repIn, Mor.aid_seq, Mor.seq_aid] at kz
  simpa [z] using v.integral_of_floor hd x.form.rep z.form.rep f (by
    rwa [← Bundle.integral_form, Form.form_rep, Form.form_rep]) kz

/-- On the pure local-budget domain integrality is fully detected on lattices. -/
theorem integral_iff_sends {t : ℝ} (h : A.form.Integral (B.form.shift v t) f) :
    x.form.Integral y.form f ↔
      Sends (v.formalShow A B f) (v.formalLat A x) (v.formalLat B y) := by
  obtain ⟨_,a,_,ha⟩ := x.near
  obtain ⟨_,b,_,hb⟩ := y.near.symm
  refine ⟨v.sends_formalLat, v.integral_of_sends (t := b+(t+a)) ?_⟩
  simpa using (((Form.le_iff ..).mp ha).seq ((Form.integral_shift_iff _ _ v a _).mpr h)).seq
    ((Form.le_iff ..).mp (show (B.form.shift v t).shift v a ≤ _ from by
      rw [Form.shift_shift]; simpa using Form.shift_mono v hb (le_refl (t+a))))

def nearIso (e : IsoA A.gen B.gen) (h : v.Near B.form (A.form.reframe e)) :
    IsoA (v.formalBF A) (v.formalBF B) :=
  let y : v.Lat B := ⟨_,h⟩
  v.formalIso (e := e) (v.visible_of_integralLat (x := 0) (y := y) (Form.integral_reframe_hom ..))
    (v.visible_of_integralLat (x := y) (y := 0) (Form.integral_reframe_inv ..))

theorem formalLat_changeBase (e : IsoA A.gen B.gen) (h : v.Near B.form (A.form.reframe e))
    (x : v.Lat A) :
    v.formalLat B (changeBase e h x) = act (v.nearIso e h) (v.formalLat A x) := by
  rw [eq_comm,act_eq]
  exact ⟨v.sends_formalLat (Form.integral_reframe_hom ..),
    v.sends_formalLat (Form.integral_reframe_inv ..)⟩

/-- Transport along an integral bundle isomorphism. -/
theorem formalLat_iso (u : IsoA A.inB B.inB) (x : v.Lat A) (y : v.Lat B)
    (h : x.form.Integral y.form (A.map B u.hom))
    (k : y.form.Integral x.form (B.map A u.inv)) :
    act ((bd _).iso (v.formalF.iso (X := A.inB) (Y := B.inB) u)) (v.formalLat A x) =
      v.formalLat B y := by
  rw [act_eq]
  exact ⟨v.sends_formalLat_map _ h,v.sends_formalLat_map _ k⟩

def formalBip (A B : R.Bundle) : IsoA (v.formal (A.bip B)) (bip (v.formal A) (v.formal B)) :=
  v.formalF.bipIso A.inB B.inB

open Langlands.bip in
theorem formalLat_bip (x : v.Lat A) (y : v.Lat B) :
    act ((bd _).iso (v.formalBip A B)) (v.formalLat (A.bip B) (x.bip y)) =
      (v.formalLat A x).sum (v.formalLat B y) := by
  rw [act_eq, sends_to_sum, sends_from_sum]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change Sends ((bd _).map (v.formalBip A B).hom ≫ₐ (bd _).map fst) _ _
    rw [← AF.map_seq, show (v.formalBip A B).hom ≫ₐ fst =
        v.formalMap (X := (A.bip B).obj) (Y := A.obj) fst from
      v.formalF.bipIso_hom_fst A.inB B.inB]
    exact v.sends_formalLat_map _ (by rw [Bundle.map_fst]; exact Form.integral_fst ..)
  · change Sends ((bd _).map (v.formalBip A B).hom ≫ₐ (bd _).map snd) _ _
    rw [← AF.map_seq, show (v.formalBip A B).hom ≫ₐ snd =
        v.formalMap (X := (A.bip B).obj) (Y := B.obj) snd from
      v.formalF.bipIso_hom_snd A.inB B.inB]
    exact v.sends_formalLat_map _ (by rw [Bundle.map_snd]; exact Form.integral_snd ..)
  · change Sends ((bd _).map inl ≫ₐ (bd _).map (v.formalBip A B).inv) _ _
    rw [← AF.map_seq, show inl ≫ₐ (v.formalBip A B).inv =
        v.formalMap (X := A.obj) (Y := (A.bip B).obj) inl from
      v.formalF.bipIso_inl_inv A.inB B.inB]
    exact v.sends_formalLat_map _ (by rw [Bundle.map_inl]; exact Form.integral_inl ..)
  · change Sends ((bd _).map inr ≫ₐ (bd _).map (v.formalBip A B).inv) _ _
    rw [← AF.map_seq, show inr ≫ₐ (v.formalBip A B).inv =
        v.formalMap (X := B.obj) (Y := (A.bip B).obj) inr from
      v.formalF.bipIso_inr_inv A.inB B.inB]
    exact v.sends_formalLat_map _ (by rw [Bundle.map_inr]; exact Form.integral_inr ..)

section

variable [SlopeTensor R]

/-- Typed alias for the tensor comparison at bundles. -/
abbrev formalMulIso (A B : R.Bundle) :
    IsoA (v.formal A ⊗ₒ v.formal B) (v.formal (A.tensor B)) :=
  v.formalMul _ _

theorem formalShow_tensor {H : R.Bundle} {g : Mor D.gen H.gen}
    (h : v.Visible A B f) (k : v.Visible D H g) :
    v.formalShow (A.tensor D) (B.tensor H) (f ⊗ₐ g) =
      (bd _).map (v.formalMulIso A D).inv ≫ₐ
        btensor (v.formalShow A B f) (v.formalShow D H g) ≫ₐ
        (bd _).map (v.formalMulIso B H).hom := by
  unfold formalShow
  erw [showing_tensor _ h k]
  exact bounded_tensor ..

theorem formalLat_tensor (x : v.Lat A) (y : v.Lat B) :
    v.formalLat (A.tensor B) (x.tensor y) =
      act ((bd _).iso (v.formalMulIso A B))
        ((v.formalLat A x).tensor (v.formalLat B y)) := by
  let U := x.form.rep
  let V := y.form.rep
  have h : (0 : v.Lat (U.tensor V)).form = (x.tensor y).form := by
    rw [form_zero, ← Bundle.tensor_form, Form.form_rep, Form.form_rep, form_tensor]
  conv_rhs => rw [formalLat_apply,formalLat_apply,toFormal,toFormal, tensor_chart]
  rw [eq_comm, ← act_trans, ← act_bd_base (v.formalMulIso U V).symm, ← act_trans, act_eq]
  rw [← v.formalLat_zero]
  constructor
  · change Sends ((bd _).map _ ≫ₐ btensor (v.formalShow _ _ _) (v.formalShow _ _ _) ≫ₐ
        (bd _).map _) _ _
    erw [← formalShow_tensor _ x.repOut y.repOut, tMap_aid]
    exact v.sends_formalLat ((Form.le_iff ..).mp h.le)
  · change Sends (((bd _).map _ ≫ₐ btensor (v.formalShow _ _ _) (v.formalShow _ _ _)) ≫ₐ
        (bd _).map _) _ _
    erw [Mor.seq_assoc, ← formalShow_tensor _ x.repIn y.repIn, tMap_aid]
    exact v.sends_formalLat ((Form.le_iff ..).mp h.ge)

end

theorem formalLat_shift (x : v.Lat A) (t : ℝ) :
    v.formalLat A (BT.shift x t) = BT.shift (v.formalLat A x) t :=
  v.formalLat_move x t

theorem len_formal_win (A : R.Bundle) (d : ℝ) :
    Langlands.len v.Tors (win d (v.formal A)) = max d 0 * A.rank := by
  change Langlands.len v.Tors (v.tailT d A.obj) = _
  rw [len_tailT, Bundle.rank]
  congr 1
  exact (Langlands.len R.G).iso A.iso

theorem mass_formal (A : R.Bundle) : BT.mass (BL (v.formal A)) = A.rank := by
  simp [BL.mass_eq, len_formal_win]

def formalWinSbIso (A : R.Bundle) (d : ℝ) (X : Sb (v.reduce (-d) 0 A.obj)) :
    IsoA (v.forget ((v.formalWinSb A d).symm X).obj) X.obj :=
  let S := (v.formalWinSb A d).symm X
  Mor.Monic.iso (f := v.forget.map S.incl) S.incl_monic X.incl_monic (by
    rw [Sb.range_incl]
    change v.forget.sub S = X
    rw [forget_sub]
    exact (v.formalWinSb A d).apply_symm_apply X)

theorem rk_formalLat (x : v.Lat A) : Ranked.rk (v.formalLat A x) = Ranked.rk x := by
  obtain ⟨d,t,hd,X,_,hx,_⟩ := x.pair_tail x
  suffices Ranked.rk (v.formalLat A (BT.shift x t)) = Ranked.rk (BT.shift x t) by
    rwa [formalLat_shift,BT.rk_shift,BT.rk_shift,Lat.mass,mass_formal,add_left_inj] at this
  change BT.shift x t = _ at hx
  rw [hx,v.formalLat_grow hd,rank_grow, min_eq_left (neg_nonpos.mpr hd),
    ← sub_eq_iff_eq_add', ← mass_formal v A]
  have hb : BT.mass (BL (v.formal A)) * -d =
      Ranked.rk ((base (v.formal A)).move (-d)) := by
    rw [← BL.shift_eq_move,BT.rk_shift,rk_base,zero_add]
  rw [hb, BL.rk_sub_of_le (le_ofSb hd _), Length.bGap_ofSb]
  rw [Length.sb, ← len_forget, len, len, R.deg_iso (v.formalWinSbIso A d X)]

theorem gap_formalLat (x y : v.Lat A) :
    gap (v.formalLat A x) (v.formalLat A y) = gap x y := by
  rw [gap,gap,← map_inf,rk_formalLat,rk_formalLat]

theorem d₂_formalLat (x y : v.Lat A) :
    d₂ (v.formalLat A x) (v.formalLat A y) = dist x y := by
  simp_rw [BTMetric.dist_eq_d₂, d₂, ← formalLat_shift, gap_formalLat]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
