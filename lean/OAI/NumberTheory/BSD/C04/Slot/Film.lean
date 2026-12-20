module

public import OAI.NumberTheory.BSD.C04.Slot.Layer
public import OAI.NumberTheory.BSD.C04.Slot.Triangle
public import OAI.NumberTheory.BSD.C04.Slot.Local
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof

variable {A : AC} {pr : Set Nat.Primes}

structure Film (A : AC) (pr : Set Nat.Primes) [A.Tensor] where
  V : PlaceEnv A pr
  X : RDiag A pr
  hx : X.Pre V
  p : pr
  D : ℝ
  D_nn : 0 ≤ D

namespace Film

open scoped HeckeWeil.AR.DualLen
variable [A.Tensor] (f : Film A pr) {u w : ℝ}

abbrev v : A.BarePlace := f.V.place f.p
def P : ℝ := logp f.p
def F (I : Band) := f.P * I.lower
def U (I : Band) := f.P * I.upper
def r (I : Band) := f.X.rho * I.ell

theorem P_pos : 0 < f.P := logp_pos _
theorem F_pos (I : Band) : 0 < f.F I := mul_pos f.P_pos I.lower_pos

theorem r_nn (I : Band) : 0 ≤ f.r I := mul_nonneg f.X.rho_nonneg I.ell_pos.le

theorem F_le_U (I : Band) : f.F I ≤ f.U I :=
  mul_le_mul_of_nonneg_left I.lower_lt_upper.le f.P_pos.le

theorem U_pos (I : Band) : 0 < f.U I := (f.F_pos I).trans_le (f.F_le_U I)

theorem F_mono {I J : Band} (h : I.lo ≤ J.lo) : f.F I ≤ f.F J :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) f.P_pos.le

theorem U_mono {I J : Band} (h : I ≤ J) : f.U I ≤ f.U J :=
  mul_le_mul_of_nonneg_left (Band.upper_mono h) f.P_pos.le

theorem scale (h : u ≤ w) : u * f.P ≤ w * f.P :=
  mul_le_mul_of_nonneg_right h f.P_pos.le

abbrev T (w : ℝ) := f.X.tape (w * f.P)
abbrev L (w : ℝ) := f.v.RL f.D (f.T w)
abbrev ev (w : ℝ) (B : Box) := f.X.eval B (w * f.P)
abbrev rad (h : u ≤ w) := f.X.trad f.p (f.scale h)

def R (h : u ≤ w) : f.L u ⟶ₒ f.L w := rd f.v f.D (f.rad h)

def E (w : ℝ) (I : Band) (a : ℝ) : (f.L w).DCut :=
  if h : 0 < a then (rd f.v f.D (f.ev w ⟨I,a,h⟩)).drange else ⊥

def Z (w : ℝ) : ℝ → (f.L w).DCut := seg f.v f.D (f.T w)

def K (w a : ℝ) : (f.L w).DCut :=
  if h : 0 ≤ a then (f.R (sub_le_self w h)).dker else ⊥

variable {I J : Band} {a b : ℝ}

theorem rad_id (w : ℝ) : f.rad (le_refl w) = (f.T w).id :=
  f.hx.tape_law.rad_id ..

theorem R_id (w : ℝ) : f.R (le_refl w) = (f.L w).id := by
  rw [R, f.rad_id, rd_id]

theorem rad_comp {x} (h : x ≤ u) (g : u ≤ w) :
    f.rad g ∘ᵦ f.rad h = f.rad (h.trans g) :=
  f.hx.tape_law.rad_comp f.p (f.scale h) (f.scale g)

theorem eval_epi (B : Box) (hw : B.h ≤ w) :
    Surjective ((f.ev w B).red f.v f.D) :=
  eval_red_surjective f.hx f.p (f.scale hw) _

private theorem map_split {S T : Stage} (G : S.AddFun T)
    {X Y Z : S.Obj} {i : X ⟶ₒ Z} {j : Y ⟶ₒ Z} (h : Bijective (i.desc j)) :
    Injective (G.map i) := by
  have h₁ : Injective (G.map (i.desc j)) := (G.mapIso ⟨_,h⟩).injective
  have he : (G.map (fst X Y)).comp (G.map (inl X Y)) = (G.obj X).id := by
    rw [← G.map_comp, fst_inl, G.map_id]
  have h₂ : LeftInverse (G.map (fst X Y)) (G.map (inl X Y)) :=
    DFunLike.congr_fun he
  rw [← Hom.desc_inl i j, G.map_comp]
  exact h₁.comp h₂.injective

theorem rad_inj (h : u ≤ w) (hu : 0 ≤ u) (t : ℝ) :
    Injective ((f.rad h).red f.v t) := by
  obtain ⟨q, hq⟩ := f.V.exists_ne f.p
  exact map_split (f.v.red t) (f.hx.tape_ok.split hq.symm
    (mul_nonneg hu f.P_pos.le) (sub_nonneg.mpr (f.scale h)) (add_sub_cancel ..))

theorem E_pos (ha : 0 < a) :
    f.E w I a = (rd f.v f.D (f.ev w ⟨I,a,ha⟩)).drange :=
  dite_eq_left ha

theorem E_box (B : Box) : f.E w B.band B.h = (rd f.v f.D (f.ev w B)).drange :=
  f.E_pos B.pos

theorem E_zero (w : ℝ) (I : Band) : f.E w I 0 = ⊥ :=
  dite_eq_right (lt_irrefl _)

theorem E_le (h : I ≤ J) (hab : a ≤ b) : f.E w I a ≤ f.E w J b := by
  by_cases ha : 0 < a
  · rw [f.E_pos ha, f.E_pos (ha.trans_le hab)]
    have sub : (⟨I,a,ha⟩ : Box) ≤ ⟨J,b,ha.trans_le hab⟩ := ⟨h,hab⟩
    unfold ev
    rw [← f.hx.res_eval sub]
    apply drange_comp_le
  · rw [E, dite_eq_right ha]; exact bot_le

theorem E_mono (w : ℝ) (I : Band) : Monotone (f.E w I) :=
  fun _ _ => f.E_le le_rfl

theorem Z_mono (w : ℝ) : Monotone (f.Z w) :=
  seg_mono ..

theorem motion_E (h : u ≤ w) (I : Band) (a : ℝ) :
    (f.R h).dmap (f.E w I a) ≤ f.E u I a := by
  by_cases ha : 0 < a
  · rw [f.E_pos ha, f.E_pos ha]
    exact drange_sq _ _ (f.hx.eval_rad _ f.p (f.scale h))
  · rw [E, dite_eq_right ha, Hom.dmap_bot]
    exact bot_le

theorem K_nn (ha : 0 ≤ a) : f.K w a = (f.R (sub_le_self w ha)).dker :=
  dite_eq_left ha

theorem K_eq (h : u ≤ w) (he : w - u = a) :
    f.K w a = (f.R h).dker := by
  have ha : 0 ≤ a := he ▸ sub_nonneg.mpr h
  have hu : u = w - a := by linarith
  subst u
  exact f.K_nn ha

theorem K_zero (w : ℝ) : f.K w 0 = ⊥ := by
  rw [f.K_eq le_rfl (sub_self w), f.R_id, Hom.dker, Hom.id_dcomap]

theorem K_mono (w : ℝ) : Monotone (f.K w) := by
  intro a b h
  by_cases ha : 0 ≤ a
  · rw [f.K_nn ha, f.K_nn (ha.trans h), R, R,
      ← f.rad_comp (sub_le_sub_left h w) (sub_le_self w ha)]
    apply dker_le_comp
  · rw [K, dite_eq_right ha]; exact bot_le

theorem gridE [A.TorsionComplete] (w : ℝ) (I : Band) :
    AreaGrid (f.E w I) (f.Z w) (f.r I) w f.D where
  e_mono := f.E_mono _ _
  z_mono := f.Z_mono _
  e_zero := f.E_zero _ _
  z_zero := seg_zero ..
  len_rect {i z} hi hw hz hzd := by
    rcases hi.eq_or_lt with rfl|hi'
    · simp [f.E_zero]
    · rw [f.E_pos hi', Z, len_evalRect _ _ (f.eval_epi ⟨I,i,hi'⟩ hw) hzd,
        max_eq_left hz, f.hx.slot_rank]
      change z * (f.X.rho * (i * I.ell)) = _
      rw [r]
      ring

theorem gridK [A.TorsionComplete] (w : ℝ) :
    AreaGrid (f.K w) (f.Z w) (f.X.rho * f.P) w f.D where
  e_mono := f.K_mono _
  z_mono := f.Z_mono _
  e_zero := f.K_zero _
  z_zero := seg_zero ..
  len_rect {i z} hi hw hz hzd := by
    have hu := sub_nonneg.mpr hw
    rw [f.K_nn hi, Z, R, len_kerRect _ _ hzd (f.rad_inj _ hu z), max_eq_left hz,
      f.hx.tape_rank, f.hx.tape_rank, max_eq_left (mul_nonneg (hi.trans hw) f.P_pos.le),
      max_eq_left (mul_nonneg hu f.P_pos.le)]
    ring

/-- Joint independence in period, for a constant age. -/
theorem E_indep {ι : Type} [Fintype ι] {s : ι → Band}
    (hs : Pairwise fun i j => (s i).Apart (s j)) (x : ℝ)
    (hx : ∀ i, x ≤ (s i).lo ∧ (s i).hi ≤ x + f.P)
    (ha : 0 ≤ a) (hw : a ≤ w) :
    len (Finset.univ.sup (fun i => f.E w (s i) a)) = ∑ i, len (f.E w (s i) a) := by
  rcases ha.eq_or_lt with rfl|ha'
  · simp [f.E_zero]
  · let Y := fun i => (⟨s i,a,ha'⟩ : Box)
    simp_rw [f.E_pos ha']
    rw [len_join_drange _ _ _ (jointRed_surjective f.hx f.p (B := Y)
      hs x hx (fun _ => f.scale hw) _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [len_drange (surj_rd _ _ (f.eval_epi (Y i) hw)), f.v.vol_RL]

theorem drop (h : u ≤ w) (B : Box) (hu : B.h ≤ u) :
    len (f.E w B.band B.h ⊓ (f.R h).dker) = (f.X.srad B f.p (f.scale h)).drop f.v f.D := by
  rw [f.E_box B]
  exact len_inf_drop _ _ (f.hx.eval_rad B f.p (f.scale h))
    (f.eval_epi B hu) (f.eval_epi B (hu.trans h)) (f.V.wt_one _)
    (by rw [f.hx.slot_rank, f.hx.slot_rank])

def avg (I : Band) := f.P * I.avg

theorem F_le_avg (I : Band) : f.F I ≤ f.avg I :=
  mul_le_mul_of_nonneg_left I.lower_le_avg f.P_pos.le

theorem avg_le_U (I : Band) : f.avg I ≤ f.U I :=
  mul_le_mul_of_nonneg_left I.avg_le_upper f.P_pos.le

theorem loss (B : Box) (x y s : ℝ) (hs : y-x = s*f.P) :
    (f.X.slot B y).mass - (f.X.slot B x).mass = f.r B.band * f.avg B.band * s * B.h := by
  rw [slot_mass f.hx, hs, ← B.m_mul_avg, Box.m, avg, r]
  ring

theorem upper (h : u ≤ w) (I : Band) (ha : 0 < a) (hu : a ≤ u)
    {s} (hs : w-u = s) :
    len (f.E w I a ⊓ (f.R h).dker) ≤ f.r I * f.avg I * s * a := by
  let B : Box := ⟨I,a,ha⟩
  change len (f.E w B.band B.h ⊓ (f.R h).dker) ≤ f.r B.band * f.avg B.band * s * B.h
  rw [f.drop h B hu, ← f.loss B (u*f.P) (w*f.P) s (by rw [← sub_mul, hs])]
  exact drop_le _ _ (f.hx.sharp _ _ _).bijective _

variable {y z : ℝ}

theorem crossing (hy : 0 ≤ y) (h : y ≤ z) (hz : z ≤ f.D)
    (ha : 0 < a) (hab : a < b) (hw : a ≤ w)
    (hI : I = J.shift f.P) (hd : z-y ≤ f.F J * (b-a)) :
    f.E w I a ⊓ f.Z w z ≤ f.E w J b ⊔ f.Z w y := by
  let B : Box := ⟨I,a,ha⟩
  let C : Box := ⟨J,b,ha.trans hab⟩
  have hj : C.band.lower ≤ B.band.lower := by
    change J.lower ≤ I.lower
    rw [hI, Band.shift_lower]
    exact le_mul_of_one_le_right J.lower_pos.le (Real.one_le_exp f.P_pos.le)
  have hc : CrossSpec f.p (z-y) C B := by
    refine ⟨1, ?_, hab, ?_⟩
    · rw [Int.cast_one, one_mul]; exact hI
    · rw [min_eq_left hj]; exact hd
  rw [f.E_pos ha, f.E_pos (ha.trans hab)]
  exact evalRect_cross _ _ hy h hz (f.eval_epi B hw) ((hasCross f.hx f.p hc).eval _)

theorem eval_rad_zero (B : Box) (h : u ≤ w) {t}
    (ht : t ≤ f.F B.band * (w-u-B.h)) :
    (f.ev w B ∘ᵦ f.rad h).red f.v t = 0 := by
  have hle : t ≤ B.depthLo f.p (w*f.P - u*f.P) :=
    ht.trans_eq (by rw [F, Box.depthLo, P]; ring)
  have hz : (f.X.srad B f.p (f.scale h)).red f.v t = 0 := by
    rw [red_zero_iff]
    exact ((red_zero_iff _ _ _).mp (f.hx.lower B f.p (f.scale h))).trans
      (f.v.ideal_anti _ hle)
  rw [ev, rad, f.hx.eval_rad, Bundle.Hom.red_comp, hz, Obj.Hom.zero_comp]

/-- Key comparison between two widths. On the intervening duration the
total exponent to test includes the target kernel's exponent `b`. -/
theorem motion (h : u ≤ w)
    (hy : 0 ≤ y) (hz : z ≤ f.D)
    (ha : 0 < a) (hw : a ≤ w) (hb : 0 ≤ b) (hu : b ≤ u)
    (hd : y < z → z-y ≤ f.F I * (w-u+b-a)) :
    (f.R h).dmap (f.E w I a ⊓ f.Z w z) ≤ f.K u b ⊔ f.Z u y := by
  rw [f.E_pos ha, f.K_nn hb]
  let B : Box := ⟨I,a,ha⟩
  refine evalRect_motion _ _ hy hz (f.eval_epi B hw)
    (f.rad h) (f.rad (sub_le_self u hb)) (f.rad_inj _ (sub_nonneg.mpr hu) y) ?_
  intro hlt
  rw [f.rad_comp]
  apply f.eval_rad_zero
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  exact hd hlt

end Film

end SlotProof
end OAI.NumberTheory.BSD
