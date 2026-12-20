module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Optic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register

/-! # Early tape: external naturality -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} [W.Here] [BackAPI]
variable {D : Drum W} (h : D.Good) {A A' : W.C.Ob}
variable {d s w : ℝ} {F G : ℝ → Thread W}

namespace Good

theorem pre_extend (A w u) :
    (D.extend A).tape.pre w u = D.tape.pre w u * (W.H A).id :=
  D.trim_extend A D.q w u

theorem suf_extend (A w u) :
    (D.extend A).tape.suf w u = D.tape.suf w u * (W.H A).id :=
  D.trim_extend A D.p w u

variable [DrumAPI]
include h

theorem bput_extend (a : W.Register A) (hd : 0 ≤ d) (hw : d ≤ w) :
    (D.extend A).btape.put d w = D.btape.put d w * A.back.id := by
  have h' := (h.extend a).btape
  refine h'.ext (sub_nonneg.mpr hw) hd (sub_add_cancel ..) ?_ ?_
  · rw [h'.pre_put hd hw]
    have e : (D.extend A).btape.pre w (w-d) = D.btape.pre w (w-d) * A.back.id :=
      D.btrim_extend ..
    rwₒ [e, ← Arr.comp_mul_id, h.btape.pre_put hd hw, Arr.zero_mul_arr]
    congr 1 <;> wt
  · rw [h'.suf_put hd hw]
    have e : (D.extend A).btape.suf w d = D.btape.suf w d * A.back.id :=
      D.btrim_extend ..
    rwₒ [e, ← Arr.comp_mul_id, h.btape.suf_put hd hw, ← Ob.id_mul]
    congr 1; wt

theorem put_extend (a : W.Register A) (hd : 0 ≤ d) (hw : d ≤ w) :
    (D.extend A).tape.put d w = D.tape.put d w * (W.H A).id := by
  rw [← (h.extend a).Harr_put hd hw, h.bput_extend a hd hw, W.Harr_mul,
    h.Harr_put hd hw, W.Harr_id]

theorem last_extend (a : W.Register A) (hd : 0 ≤ d) (hw : d ≤ w)
    {Y} (y : Y ≤ (W.H (D.T w)).full) :
    (D.extend A).tape.last d w (Y * (W.H A).full) =
      D.tape.last d w Y * (W.H A).full := by
  rwₒ [Reel.last, h.put_extend a hd hw, Arr.comap_mul_id (C := W.G.Back)]
  rfl

end Good

omit [BackAPI] in
theorem v_extend (A) : (D.extend A).v = D.v := rfl

variable [BackLocal]

namespace Good

theorem ker_extend {p : Nat.Primes} (hd : 0 ≤ d) (A B w s) :
    (D.extend A).ker p d B w s =
      D.ker p d B w s ⊛ ((W.place p).bred d A).full := by
  rw [ker, ker, bdel_extend, Place.bredArr_mul _ hd, Place.bredArr_id, Arr.ker_rmul_full]

include h

theorem arrival_cyl_le (a : W.Register A) {B s} (hd : 0 ≤ d)
    (x : W.BHost (D.S B w) (F s B w)) :
    (D.extend A).arrival d B (cyl F A s B) w s ≤
      D.arrival d B (F s B) w s ⊛ (D.v.bred d A).full := by
  rwₒ [arrival, gate, cyl_apply, bar_extend hd _ x a.bundle.regular_full.toBHost,
    p_extend, ker_extend hd, Place.bar_full _ hd a.bundle, ← Cut.inf_rmul
      (A := D.v.bred d (D.S B w)) (B := D.v.bred d A),
    v_extend, bev_extend, Place.bredArr_mul _ hd, Place.bredArr_id]
  refine (Arr.map_rmul_le (by wt) (by wt)).trans_eq ?_
  rw [Ob.map_id, inf_idem]; rfl

end Good

omit [BackAPI] [BackLocal] in
theorem turn {C : Sheet} [C.Tensor] {X Y M N : C.Ob} {f k : C.Arr}
    (hf : f :ₒ X ⟶ Y) (hk : k :ₒ M ⟶ N) :
    (Y.id * k) ⊚ (f * M.id) = (f * N.id) ⊚ (X.id * k) := by
  rwₒ [← Arr.comp_mul_comp, ← Arr.comp_mul_comp,
    Arr.id_comp, Arr.id_comp, Arr.comp_id, Arr.comp_id]

omit [BackAPI] [BackLocal] in
theorem turn_comap {C : Sheet} [C.Tensor] {X Y M N : C.Ob} {f k : C.Arr}
    (hf : f :ₒ X ⟶ Y) (hk : k :ₒ M ⟶ N) {U V : C.Cut}
    (l : (Y.id * k).map U ≤ V) :
    (X.id * k).map ((f * M.id).comap U) ≤ (f * N.id).comap V := by
  rwₒ [← Arr.map_le_iff_le_comap, ← Arr.map_comp, ← turn hf hk, Arr.map_comp,
    Arr.map_comap]
  exact (Arr.map_mono _ inf_le_right).trans l

namespace Good
variable [DrumAPI] [Reception]
include h

theorem early_nat (a : W.Register A) (a' : W.Register A') {k}
    (hk : k :ₒ A.back ⟶ A'.back)
    (f : (D.extend A).Bright F) (g : (D.extend A').Bright G)
    (l : D.Sends F G k) (w) :
    ((W.H (D.T w)).id * W.Harr k).map ((D.extend A).early F w) ≤
      (D.extend A').early G w := by
  have ha := h.extend a
  have ha' := h.extend a'
  rw [← W.Harr_id, ← W.Harr_mul]
  refine f.map_le ha (g.free ha' w) (by wt) ?_
  intro B d s hd hs
  refine le_trans ?_ (g.receives ha' B w hs d hd)
  rwₒ [arrival, arrival, ← Arr.map_comp, ← Place.bredArr_comp,
    bev_extend, turn (h.bev_on ..) hk, ← bev_extend,
    Place.bredArr_comp, Arr.map_comp, v_extend, v_extend]
  apply Arr.map_mono
  refine le_inf ?_ ?_
  · refine (Arr.map_mono _ (gate_le_bar ..)).trans
      ((W.extended D.p).map_bar hd ((f.stable _ _).regular _).toBHost
        ((g.stable _ _).regular _).toBHost (by wt) ?_)
    rw [W.Harr_mul, W.Harr_id]
    exact l s B w
  · refine (Arr.map_mono _ (gate_le_ker ..)).trans ?_
    simp only [ker, p_extend, bdel_extend, Place.bredArr_mul _ hd,
      Place.bredArr_id, ← Arr.comap_bot]
    exact turn_comap (Y := D.v.bred d (D.S B (w-s))) (by wt) (by wt) (by simp)

theorem early_cyl_le (f : D.Bright F) (a : W.Register A) (w) :
    (D.extend A).early (cyl F A) w ≤ D.early F w * (W.H A).full := by
  have ha := h.extend a
  have g := f.cylinder h a
  rw [← inf_eq_left.mpr (g.free ha w).le, ← Ob.map_id,
    ← W.Harr_id]
  refine g.map_le ha ((f.free h w).mul a.neutral.free_full) (by wt) ?_
  intro B d s hd hs
  rw [Place.bredArr_id, Ob.map_id, v_extend]
  refine inf_le_left.trans ((h.arrival_cyl_le a hd ((f.stable _ _).regular _).toBHost).trans ?_)
  have e : D.v.Extended := W.extended _
  rw [e.bar_mul hd (f.free h _).toBHost a.neutral.free_full.toBHost,
    D.v.bar_full hd a.bundle]
  exact Cut.rmul_mono (f.receives h B w hs d hd) le_rfl

variable [FiniteSurvival] [Reel.Entropy]

theorem early_cyl (f : D.Bright F) (a : W.Register A) (hw : 0 ≤ w) :
    (D.extend A).early (cyl F A) w = D.early F w * (W.H A).full := by
  have ha := h.extend a
  have g := f.cylinder h a
  obtain ⟨u,hu,h1,h2⟩ :=
    ((eventually_ge_atTop w).and ((g.eventually_len ha).and (f.eventually_len h))).exists
  have e : (D.extend A).early (cyl F A) u = D.early F u * (W.H A).full := by
    apply eq_of_len (h.early_cyl_le f a u)
    have l : len (W.H A).full = W.r A := W.rk_H _
    rw [h1, Cut.len_mul (f.free h _).le le_rfl, h2, f.mean_cyl h a, l, ρ_extend]
    exact le_of_eq (by ring)
  have := f.free h u
  rwₒ [← (g.tree ha).pre_eq hw hu, e, pre_extend, Arr.map_mul_id,
    (f.tree h).pre_eq hw hu]

end Good
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
