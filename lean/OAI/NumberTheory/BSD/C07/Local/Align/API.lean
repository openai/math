module

public import OAI.NumberTheory.BSD.C07.Local.Residue.Defs
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.C07.Trial.Cross
public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.Central.Point.LabelSpec
import OAI.NumberTheory.BSD.C03.LabelSpec
import OAI.NumberTheory.BSD.C07.Local.Residue.Regular
import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint
import OAI.NumberTheory.BSD.Prob.Label.Stage
import OAI.NumberTheory.BSD.Cat.LinkCut

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

/-! ## Equal-thickness residue crossings -/

namespace OAI.NumberTheory.BSD.AC.Place.Residue

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {x y : RDiag A pr} {p : pr} {ω : (V.place p).Eval}
    (r : (V.place p).Residue ω) {B C D : Box}

abbrev Routes (x : RDiag A pr) (B C : Box) :=
  ∀ w : ℝ, r.P.obj (x.slot B w) ⟶ₒ r.P.obj (x.slot C w)

/-- Bundle of coherence conditions picking out the crossing. -/
structure Leg (x : RDiag A pr) (B C : Box) (f : r.Routes x B C) : Prop where
  eval (w : ℝ) : f w ∘ₒ r.P.map (x.eval B w) = r.P.map (x.eval C w)
  rad (q : pr) {a b : ℝ} (h : a ≤ b) :
    f b ∘ₒ r.P.map (x.srad B q h) = r.P.map (x.srad C q h) ∘ₒ f a

variable {r}

theorem Leg.comp {f g} (hg : r.Leg x C D g) (hf : r.Leg x B C f) :
    r.Leg x B D (fun w => g w ∘ₒ f w) where
  eval w := by
    rw [Hom.assoc, hf.eval, hg.eval]
  rad q a b h := by
    rw [Hom.assoc, hf.rad, ← Hom.assoc, hg.rad, Hom.assoc]

theorem Leg.symm
    {f : ∀ w, r.P.obj (x.slot B w) ≅ₒ r.P.obj (x.slot C w)}
    (hf : r.Leg x B C (fun w => (f w).hom)) :
    r.Leg x C B (fun w => (f w).symm.hom) where
  eval w := by
    rw [← hf.eval, ← Hom.assoc]
    simp
  rad q a b h := by
    apply (Hom.cancel_right (f a).surjective).mp
    rw [Hom.assoc, ← hf.rad, ← Hom.assoc, Hom.assoc (r.P.map _)]
    simp

variable (r)

theorem leg_id (x : RDiag A pr) (B : Box) : r.Leg x B B (fun _ => Obj.id _) where
  eval _ := Hom.id_comp _
  rad _ _ _ _ := by simp

theorem leg_cross {t : ℝ} (ht : 0 < t) (hc : x.HasCross (V.place p) t B C) :
    r.Leg x B C (fun w => r.map ht _ _ (x.cross (V.place p) t B C w)) where
  eval w := ((r.rel_map ht _ _ _).comp (r.rel_base ht _)).congr_eq
    (r.rel_base ht _) (hc.eval w)
  rad q _ _ h := ((r.rel_map ht _ _ _).comp (r.rel_base ht _)).congr_eq
    ((r.rel_base ht _).comp (r.rel_map ht _ _ _)) (hc.rad q h)

variable (hx : x.Pre V)
include hx

theorem leg_res (h : C ≤ B) : r.Leg x B C (fun w => r.P.map (x.res h w)) where
  eval w := ((r.P.rel_map _).comp (r.P.rel_map _)).congr_eq (r.P.rel_map _)
    (congrArg Bundle.Hom.obj (hx.res_eval h w))
  rad q _ _ g := ((r.P.rel_map _).comp (r.P.rel_map _)).congr_eq
    ((r.P.rel_map _).comp (r.P.rel_map _))
    (congrArg Bundle.Hom.obj (hx.res_rad h q g))

variable [SlotAPI]

private theorem rad_bij (B : Box) {q} (hq : q ≠ p) {a b : ℝ} (h : a ≤ b) :
    Bijective (r.P.map (x.srad B q h)) :=
  (r.rel_base zero_lt_one _).bijective (hx.srad_red_bijective B hq h _)

private theorem eval_surj (B : Box) {w} (hw : B.h * logp p ≤ w) :
    Surjective (r.P.map (x.eval B w)) :=
  (r.rel_base zero_lt_one _).surjective (hx.eval_red_surjective p hw _)

variable {r}

theorem Leg.eq {f g} (hf : r.Leg x B C f) (hg : r.Leg x B C g) (w : ℝ) :
    f w = g w := by
  obtain ⟨q,hq⟩ := V.exists_ne p
  let a := max w (B.h * logp p)
  have ha : f a = g a := (Hom.cancel_right
    (r.eval_surj hx B (le_max_right _ _))).mp (by rw [hf.eval, hg.eval])
  apply (Hom.cancel_left (r.rad_bij hx C hq (le_max_left w (B.h * logp p))).1).mp
  rw [← hf.rad, ← hg.rad, ha]

variable (r)

theorem surj_res (h : C ≤ B) (w : ℝ) :
    Surjective (r.P.map (x.res h w)) :=
  (r.rel_base zero_lt_one _).surjective (hx.res_red_surjective p h w 1)

open Filter Topology in
theorem len_le_of_res {w c : ℝ} (U : (r.P.obj (x.slot C w)).Cut)
    (h : ∀ (D : Box) (hd : D ≤ C), D.band = C.band → D.h < C.h →
      len ((r.P.map (x.res hd w)).map U) ≤ c * D.m) :
    len U ≤ c * C.m := by
  have hm : Tendsto (fun b => b * C.band.ell) (𝓝[<] C.h) (𝓝 C.m) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  have ht := (hm.const_mul c).add
    (tendsto_const_nhds (x := x.rho * C.m) |>.sub (hm.const_mul x.rho))
  rw [sub_self, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT C.pos] with b hb
  let D : Box := ⟨C.band, b, hb.1⟩
  change len U ≤ c * D.m + (x.rho * C.m - x.rho * D.m)
  have hd : D ≤ C := ⟨le_rfl, hb.2.le⟩
  let f := r.P.map (x.res hd w)
  have hu : len (f.map U) ≤ _ := h D hd rfl hb.2
  have he := f.rk_add_len_ker
  rw [Hom.rk_eq_tgt.mpr (r.surj_res hx hd w), r.P.vol_obj, r.P.vol_obj,
    hx.slot_rank, hx.slot_rank] at he
  rw [Hom.len_map] at hu
  unfold HeckeWeil.AR.gap at hu
  refine (sub_le_iff_le_add.mp hu).trans (add_le_add le_rfl ?_)
  exact (len_mono inf_le_right).trans (le_sub_iff_add_le'.mpr he.le)

omit hx [SlotAPI] in
theorem one_cross {q : Nat.Primes} (hb : C.band = B.band.shift (logp q))
    (hh : C.h < B.h) : ∃ t, 0 < t ∧ CrossAt q 1 t B C :=
  ⟨_, mul_pos (mul_pos (logp_pos _) (lt_min B.band.lower_pos C.band.lower_pos))
    (sub_pos.mpr hh), by simpa using hb, hh, le_rfl⟩

variable {r}

private theorem ker_le (hc : C = B.shift (logp p)) {f g}
    (hf : r.Leg x D B f) (hg : r.Leg x D C g) (w : ℝ) :
    (f w).ker ≤ (g w).ker := by
  apply ((g w).gc _ ⊥).mp
  apply (eq_of_len_eq bot_le _).ge
  rw [Cut.len_bot]
  apply le_antisymm (len_nonneg _)
  rw [← zero_mul C.m]
  apply r.len_le_of_res hx
  intro E he hb hh
  obtain ⟨t,ht,a⟩ := one_cross (B := B) (q := p)
    (hb.trans (by rw [hc]; rfl)) (by rwa [hc] at hh)
  have leg := r.leg_cross ht (hx.hasCross p a.spec)
  rw [zero_mul, ← Hom.comp_map, ((r.leg_res hx he).comp hg).eq hx (leg.comp hf) w,
    Hom.comp_map]
  have hz : (f w).map (f w).ker = ⊥ := le_bot_iff.mp (((f w).gc _ _).mpr le_rfl)
  rw [hz, (Hom.gc _).l_bot, Cut.len_bot]

omit hx [SlotAPI] in
private theorem of_epi {T : Stage} [T.Full] [T.Bounded] {X Y W : T.Obj}
    {f : X ⟶ₒ Y} {g : X ⟶ₒ W}
    (hf : Surjective f) (hg : Surjective g) (h : f.ker ≤ g.ker)
    (hv : Y.vol = W.vol) :
    ∃ i : Y ≅ₒ W, i.hom ∘ₒ f = g := by
  have he : f.ker = g.ker := by
    refine eq_of_len_eq h (add_left_cancel (a := f.rk) ?_)
    rw [f.rk_add_len_ker, Hom.rk_eq_tgt.mpr hf, hv, ← Hom.rk_eq_tgt.mpr hg, g.rk_add_len_ker]
  refine ⟨(f.quotIso hf he).symm.trans (g.quotIso hg rfl), Hom.ext fun x => ?_⟩
  rw [Hom.comp_apply, ← f.quotIso_proj hf he]
  exact (congrArg _ ((f.quotIso hf he).symm_apply_apply _)).trans (g.quotIso_proj hg rfl _)

private theorem factor_step (hc : C = B.shift (logp p)) {f g}
    (hf : r.Leg x D B f) (hg : r.Leg x D C g)
    (ef : ∀ w, Surjective (f w)) (eg : ∀ w, Surjective (g w)) :
    ∃ i : ∀ w, r.P.obj (x.slot B w) ≅ₒ r.P.obj (x.slot C w),
      r.Leg x B C (fun w => (i w).hom) := by
  choose i hi using fun w => of_epi (ef w) (eg w) (ker_le hx hc hf hg w) (by
    rw [r.P.vol_obj, r.P.vol_obj, hx.slot_rank, hx.slot_rank, hc, Box.shift_m])
  refine ⟨i, ?_, ?_⟩
  · intro w
    rw [← hf.eval, ← Hom.assoc, hi, hg.eval]
  · intro q a b h
    apply (Hom.cancel_right (ef a)).mp
    rw [Hom.assoc, ← hf.rad, ← Hom.assoc, hi, hg.rad, Hom.assoc, hi]

variable (r)

omit hx [SlotAPI] in
theorem step_thick (q : Nat.Primes) (B : Box) :
    ∃ D : Box, B ≤ D ∧ ∃ t, 0 < t ∧ CrossAt q 1 t D (B.shift (logp q)) :=
  ⟨⟨B.band, B.h + 1, add_pos B.pos zero_lt_one⟩,
   ⟨le_rfl, (lt_add_one B.h).le⟩, one_cross rfl (lt_add_one B.h)⟩

theorem exists_step (B : Box) :
    ∃ i : ∀ w, r.P.obj (x.slot B w) ≅ₒ r.P.obj (x.slot (B.shift (logp p)) w),
      r.Leg x B (B.shift (logp p)) (fun w => (i w).hom) := by
  obtain ⟨D,hd,t,ht,a⟩ := step_thick p B
  have c := hx.hasCross p a.spec
  exact factor_step hx rfl (r.leg_res hx hd) (r.leg_cross ht c) (r.surj_res hx hd)
    (fun w => r.map_surjective ht _ _ (hx.cross_surjective c w))

/-- Residue slot identification with upper band at the same thickness. -/
def step (hx : x.Pre V) (B : Box) :=
  (r.exists_step hx B).choose

theorem leg_step (B : Box) :
    r.Leg x B (B.shift (logp p)) (fun w => (r.step hx B w).hom) :=
  (r.exists_step hx B).choose_spec

theorem step_res (h : C ≤ B) (w : ℝ) :
    (r.step hx C w).hom ∘ₒ r.P.map (x.res h w) =
      r.P.map (x.res ((Box.shift_le_shift (logp p)).mpr h) w) ∘ₒ (r.step hx B w).hom :=
  ((r.leg_step hx C).comp (r.leg_res hx h)).eq hx
    ((r.leg_res hx _).comp (r.leg_step hx B)) w

theorem rel_step {t} (ht : 0 < t) (h : B ≤ D)
    (hc : x.HasCross (V.place p) t D (B.shift (logp p))) (w : ℝ) :
    (r.link ht (x.slot D w)).relHom (r.link ht (x.slot (B.shift (logp p)) w))
      (x.cross (V.place p) t D (B.shift (logp p)) w)
      ((r.step hx B w).hom ∘ₒ r.P.map (x.res h w)) :=
  (r.leg_cross ht hc).eq hx ((r.leg_step hx B).comp (r.leg_res hx h)) w

theorem step_natural (hy : y.Pre V) (f : x ⟶ᴰ y) (B : Box) (w : ℝ) :
    (r.step hy B w).hom ∘ₒ r.P.map (f.slot B w) =
      r.P.map (f.slot (B.shift (logp p)) w) ∘ₒ (r.step hx B w).hom := by
  obtain ⟨D,hd,t,ht,a⟩ := step_thick p B
  apply (Hom.cancel_right (r.surj_res hx hd w)).mp
  have sq : r.P.map (f.slot B w) ∘ₒ r.P.map (x.res hd w) =
      r.P.map (y.res hd w) ∘ₒ r.P.map (f.slot D w) := by
    exact ((r.P.rel_map _).comp (r.P.rel_map _)).congr_eq
      ((r.P.rel_map _).comp (r.P.rel_map _)) (congrArg Bundle.Hom.obj (f.natural_res hd w))
  rw [Hom.assoc, Hom.assoc, sq, ← Hom.assoc]
  have xc := hx.hasCross p a.spec
  have yc := hy.hasCross p a.spec
  exact ((r.rel_step hy ht hd yc w).comp (r.rel_base ht _)).congr_eq
    ((r.rel_base ht _).comp (r.rel_step hx ht hd xc w))
    (hx.natural_cross hy f xc yc w).symm

end OAI.NumberTheory.BSD.AC.Place.Residue

/-! ## Equal-thickness API -/

namespace OAI.NumberTheory.BSD

open OrderDual

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {x : RDiag A pr} {p : pr} {ω : (V.place p).Eval}

namespace AC.Place.Residue

variable (r : (V.place p).Residue ω)

variable [SlotAPI]

open scoped HeckeWeil.AR.DualLen in
/-- At residue, `step` carries corresponding packet kernels to each other,
assuming the sector selector acts as identity after passage to residue. -/
theorem step_pkt (hx : x.Pre V)
    {rel : Relabel V} {a : ℝ}
    {y : (B : Box) → (w : ℝ) → Dyad → ℝ → (x.slot B w).Cutᵒᵈ}
    (hy : PacketLawOne V rel x a y)
    {ξ : A.BarePlace} {g g' : Dyad}
    (h : rel p 1 ξ g' g)
    (hs : ∀ (t : ℝ), 0 < t → ∀ J : A.Bundle,
      r.P.F.map (ξ.sel ((V.place p).R t J)) = (r.P.F.obj _).id)
    (B : Box) (w d : ℝ) :
    (r.step hx B w).hom.map (r.P.spec _ (ofDual (y B w g d))) =
      r.P.spec _ (ofDual (y (B.shift (logp p)) w g' d)) := by
  let U (C : Box) (u : Dyad) := r.P.spec _ (ofDual (y C w u d))
  let c := x.rho * (1 - min 1 (max d 0 / a))
  have hu (C : Box) (u : Dyad) : len (U C u) = c * C.m := by
    dsimp only [U]
    rw [r.P.len_spec]
    have he : (x.slot C w).rank - len (ofDual (y C w u d)) =
        (x.slot C w).rank * min 1 (max d 0 / a) := (hy.law C w).len_pkt u d
    rw [hx.slot_rank] at he
    dsimp only [c]
    linear_combination -he
  let C := B.shift (logp p)
  let I := (r.step hx B w).hom.map (U B g)
  change I = U C g'
  have bound : len (I ⊔ U C g') ≤ c * C.m := by
    apply r.len_le_of_res hx
    intro D hd hb hh
    rw [← hu D g']
    apply len_mono
    rw [(Hom.gc _).l_sup]
    refine sup_le ?_ (r.P.respect (x.res hd w) (hy.res hd w g' d))
    obtain ⟨t,ht,hc⟩ := one_cross (B := B) (q := p) hb hh
    unfold I
    rw [← Hom.comp_map, ((r.leg_res hx hd).comp (r.leg_step hx B)).eq hx
      (r.leg_cross ht (hx.hasCross p hc.spec)) w]
    have H := r.map_spec_le ht _ _ _ (hy.cross p ht hc w h d)
    have he : r.map ht (x.slot D w) (x.slot D w) (ξ.sel _) = Obj.id _ := by
      apply (AddFun.Link.relHom_iff _ _).mpr
      rw [hs _ ht, Hom.comp_id, Hom.id_comp]
    rw [r.map_comp ht _ (x.slot D w), he, Hom.id_comp] at H
    exact H
  rw [← hu C g'] at bound
  refine eq_of_len_eq ?_ ?_
  · exact le_sup_left.trans (eq_of_len_eq le_sup_right ((len_mono le_sup_right).antisymm bound)).ge
  · unfold I C
    rw [Hom.len_map_of_injective (r.step hx B w).injective, hu, hu, Box.shift_m]

end AC.Place.Residue

namespace Masks

variable {G : PhaseGroup} (M : Masks x G)

/-- Lower-band label. -/
abbrev lower (P : A.Point) (B : Box) (w : ℝ) :=
  (M.label B w).atPoint P _

section Upper

variable (r : (V.place p).Residue ω) [SlotAPI] (hx : x.Pre V)

/-- Upper label on the lower band. -/
def upper (hx : x.Pre V) (B : Box) (w : ℝ) :=
  (M.lower r.P (B.shift (logp p)) w).viaMono (r.step hx B w).hom (r.step hx B w).injective

theorem upper_intertwines (B : Box) (w : ℝ) :
    (M.upper r hx B w).Intertwines (r.step hx B w).hom
      (M.lower r.P (B.shift (logp p)) w) := by
  apply Label.Preserves.viaMono
  rw [Hom.range_eq_top.mpr (r.step hx B w).surjective]
  exact Label.preserves_top _

/-- Alignment test in the residue category. -/
def Exit (hx : x.Pre V) (g : G) : Prop :=
  ∀ B w, (M.lower r.P B w).map (· * Z.mk (logp p) g) = M.upper r hx B w

end Upper

namespace Special

variable {M} (m : M.Special V) (r : (V.place p).Residue ω)

include m

theorem step_at (B : Box) (w : ℝ) :
    (M.label B w).AtPoint r.P _ :=
  (r.good (vs := V.place) ⟨p, rfl⟩).atPoint (fun q => m.split_spec q B w)

theorem step_lower_res {B C : Box} (h : C ≤ B) (w : ℝ) :
    (M.lower r.P B w).Intertwines (r.P.map (x.res h w)) (M.lower r.P C w) :=
  (m.step_at r B w).intertwines (m.step_at r C w) (r.P.sync_map _) (m.res h w)

theorem step_lower_proj {d : ℝ} (hd : 0 < d) (B : Box) (w : ℝ) (s : Set (Z G)) :
    (r.link hd (x.slot B w)).relHom (r.link hd (x.slot B w))
      (M.sProj (V.place p) d B w s) ((M.lower r.P B w).proj s) :=
  have h : (M.label B w).Specializes (V.place p) _ := m.split_spec p B w
  r.rel_sync hd ((h.regular s).sync d) ((m.step_at r B w).sync_proj s)

omit m in
private theorem trip (q : Nat.Primes) (B : Box) :
    ∃ C D : Box, B.shift (logp q) ≤ C ∧ B ≤ D ∧
      ∃ d : ℝ, 0 < d ∧ CrossAt q 1 d D C ∧ CrossAt q (-1) d C B := by
  let C : Box := ⟨B.band.shift (logp q), B.h + 1, add_pos B.pos zero_lt_one⟩
  let D : Box := ⟨B.band, C.h + 1, add_pos C.pos zero_lt_one⟩
  have bc : B.h < C.h := lt_add_one _
  have cd : C.h < D.h := lt_add_one _
  refine ⟨C, D, ⟨le_rfl, bc.le⟩, ⟨le_rfl, bc.le.trans cd.le⟩,
    logp q * min B.band.lower C.band.lower,
    mul_pos (logp_pos q) (lt_min B.band.lower_pos C.band.lower_pos),
    ⟨by simp [C,D], cd, by simp [D]⟩, by simp [C], bc, ?_⟩
  rw [min_comm]
  simp [C]

variable [SlotAPI]

/-- The two residue phase projectors commute, pulled back via the step. -/
theorem step_comm (c : M.CrossComm V) (B : Box) (w : ℝ) :
    (M.lower r.P B w).Comm (M.upper r m.pre B w) := by
  obtain ⟨C,D,hc,hd,d,h,a,b⟩ := trip p B
  let f := r.map h _ _ (x.cross (V.place p) d D C w)
  let g := r.map h _ _ (x.cross (V.place p) d C B w)
  have lf := r.leg_cross h (m.pre.hasCross p a.spec)
  have lg := r.leg_cross h (m.pre.hasCross p b.spec)
  have gf : g ∘ₒ f = r.P.map (x.res hd w) :=
    (lg.comp lf).eq m.pre (r.leg_res m.pre hd) w
  have int : (M.lower r.P C w).Intertwines g (M.upper r m.pre B w) := by
    apply (M.upper_intertwines r m.pre B w).cancel_mono (r.step m.pre B w).injective
    unfold g
    rw [((r.leg_step m.pre B).comp lg).eq m.pre (r.leg_res m.pre hc) w]
    exact m.step_lower_res r hc w
  rw [Label.comm_iff_proj]
  intro s t hs ht
  have rel : (r.link h (x.slot D w)).relHom (r.link h (x.slot B w))
      (x.roundTrip (V.place p) d D C B w (M.sProj (V.place p) d C w t))
      (g ∘ₒ (M.lower r.P C w).proj t ∘ₒ f) :=
    (r.rel_map h _ _ _).comp ((m.step_lower_proj r h C w t).comp (r.rel_map h _ _ _))
  rw [← Hom.assoc, int.square, Hom.assoc, gf] at rel
  let P := (M.lower r.P B w).proj s
  let Q := (M.upper r m.pre B w).proj t
  change P ∘ₒ Q = Q ∘ₒ P
  apply (Hom.cancel_right (r.surj_res m.pre hd w)).mp
  unfold P Q
  rw [Hom.assoc, Hom.assoc, ← (m.step_lower_res r hd w).square, ← Hom.assoc (M.upper r m.pre B w |>.proj t)]
  exact ((m.step_lower_proj r h B w s).comp rel).congr_eq
    (rel.comp (m.step_lower_proj r h D w s)) (c p h a b w hs ht).symm

end Special
end Masks

end OAI.NumberTheory.BSD

/-! ## Whole intervals -/

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor]

namespace AC.Place.Residue

open BarePlace Filter

variable [EvalGap] {v : A.Place} {ω : v.Eval} (r : v.Residue ω)
    {X Y W : A.C.Obj}

/-- Nakayama by halving lengths. -/
theorem wt_zero_of_vol_zero (hx : v.IsLocal X)
    (h : (r.P.F.obj X).vol = 0) : ω.slice.wt X = 0 := by
  obtain ⟨t,ht,hxt⟩ := hx.exists_pos
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt t one_lt_two
  have hp : 0 < (2:ℝ)^j := ht.trans hj
  have lim := r.tendsto_vol X
  rw [h] at lim
  refine le_antisymm ?_ (ω.slice.wt_nonneg hx)
  rw [← zero_mul ((2:ℝ)^j), ← div_le_iff₀ hp]
  rw [ω.baseLaw.wt_iso hx (hxt.mono hj.le).projIso]
  apply ge_of_tendsto lim
  filter_upwards with n
  have hn := ω.midLaw.increasingDensity.monotone X hp (Nat.zero_le (j+n))
  have he : halve ((2:ℝ)^j) (j+n) = tick n := by
    rw [halve, tick, pow_add, div_mul_eq_div_div, div_self hp.ne', one_div, inv_pow]
  dsimp only at hn
  rw [he, halve_zero] at hn
  exact hn

/-- If precomposition with g keeps all the range of f (here expressed by
agreement with precomposition by an epi), vanishing of g in residue
forces the evaluated rank of f to vanish. Indeed precompose the factor
of f to its range. -/
theorem len_range_zero {f : Y ⟶ₒ W} {g b : X ⟶ₒ Y}
    (hW : v.IsLocal W) (hg : r.P.F.map g = 0)
    (he : f ∘ₒ g = f ∘ₒ b) (hb : Surjective b) :
    ω.slice.len f.range = 0 := by
  have he' : f.toRange ∘ₒ g = f.toRange ∘ₒ b :=
    Hom.ext fun z => f.range.incl_injective (DFunLike.congr_fun he z)
  have hs : Surjective (f.toRange ∘ₒ g) :=
    he'.symm ▸ (show Surjective (f.toRange ∘ₒ b) from f.toRange_surjective.comp hb)
  apply r.wt_zero_of_vol_zero (hW.sub _)
  rw [← Hom.rk_eq_tgt.mpr (r.P.F.map_surjective hs), r.P.F.map_comp, hg]
  simp

end AC.Place.Residue

open AC.Place.Residue
open AC.BarePlace (EvalGap)

namespace Masks

variable {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {x : RDiag A pr} {p : pr} {G : PhaseGroup} {M : Masks x G}

variable [SlotAPI]

namespace Exit

variable {ω : (V.place p).Eval} {r : (V.place p).Residue ω}
    {g : G} (m : M.Special V) (h : M.Exit r m.pre g)
include m h

/-- Phase transport for any shift, in residue. -/
theorem leg (i : ℤ) {B C : Box} {f}
    (hf : r.Leg x B C f)
    (hband : C.band = B.band.shift (i * logp p))
    (hh : C.h ≤ B.h) (w : ℝ) :
    ((M.lower r.P B w).map (· * (Z.mk (logp p) g)^i)).Intertwines (f w)
      (M.lower r.P C w) := by
  let a := Z.mk (logp p) g
  have hm (b : Z G) : Measurable (· * b) := by fun_prop
  have step (D : Box) :
      ((M.lower r.P D w).map (· * a)).Intertwines (r.step m.pre D w).hom
        (M.lower r.P (D.shift (logp p)) w) := by
    unfold a
    rw [h]
    exact M.upper_intertwines r m.pre D w
  induction i using Int.induction_on generalizing B C with
  | zero =>
      have le : C ≤ B := ⟨(by simpa using hband : C.band = B.band).le, hh⟩
      rw [hf.eq m.pre (r.leg_res m.pre le) w, zpow_zero,
        show (fun z : Z G => z * 1) = _root_.id from funext mul_one, Label.map_id]
      exact m.step_lower_res r le w
  | succ n ih =>
      have recStep := ih (hf.comp (r.leg_step m.pre B).symm) (by
        rw [hband, Box.shift_band, Band.shift_shift, Int.cast_add, Int.cast_one,
          add_mul, one_mul, add_comm (_ * _)]) hh
      have t := recStep.comp ((step B).map (hm _))
      rw [Hom.assoc, Iso.symm_hom_comp, Hom.comp_id,
        Label.map_map _ (hm _) (hm _)] at t
      rw [add_comm, zpow_add, zpow_one]
      simpa only [Function.comp_def, mul_assoc] using t
  | pred n ih =>
      have recStep := ih ((r.leg_step m.pre C).comp hf) (by
        rw [Box.shift_band, hband, Band.shift_shift, Int.cast_sub, Int.cast_one,
          sub_mul, one_mul, sub_add_cancel]) hh
      have t := recStep.map (hm a⁻¹)
      have s := (step C).map (hm a⁻¹)
      rw [Label.map_map _ (hm _) (hm _)] at t s
      rw [show (· * a⁻¹) ∘ (· * a) = _root_.id from funext (fun _ => mul_inv_cancel_right _ _),
        Label.map_id] at s
      rw [zpow_sub, zpow_one]
      simpa only [Function.comp_def, mul_assoc] using
        s.cancel_mono (r.step m.pre C w).injective t

variable {i : ℤ} {d : ℝ} {B C : Box}

private theorem resid_miss (hd : 0 < d) (hc : CrossAt p i d B C) (w : ℝ)
    {s t : Set (Z G)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (miss : ∀ z ∈ s, z * (Z.mk (logp p) g)^i ∉ t) :
    r.P.F.map (M.sProj (V.place p) d C w t ∘ₒ x.cross (V.place p) d B C w
      ∘ₒ M.sProj (V.place p) d B w s) = 0 := by
  let X := x.cross (V.place p) d B C w
  have rel := (m.step_lower_proj r hd C w t).comp
    ((r.rel_map hd (x.slot B w) (x.slot C w) X).comp (m.step_lower_proj r hd B w s))
  have int := (leg m h i (r.leg_cross hd (m.pre.hasCross p hc.spec)) hc.band hc.lt.le w).square t
  let u := (· * (Z.mk (logp p) g)^i) ⁻¹' t
  have proj : ((M.lower r.P B w).map (· * (Z.mk (logp p) g)^i)).proj t =
      (M.lower r.P B w).proj u := by
    unfold Label.proj
    rw [Label.cell_map _ (by fun_prop) ht]
  rw [proj] at int
  have eq : u ∩ s = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz => miss z hz.2 hz.1
  have e : (M.lower r.P B w).proj u ∘ₒ (M.lower r.P B w).proj s = 0 :=
    ((M.lower r.P B w).proj_inter (s := u) hs).symm.trans (by rw [eq, Label.proj_empty])
  rw [← Hom.assoc ((M.lower r.P C w).proj t), ← int, Hom.assoc, e, Hom.comp_zero,
    AddFun.Link.relHom_iff, Hom.zero_comp] at rel
  apply (Hom.cancel_left (r.link hd (x.slot C w)).iso.injective).mp
  rw [Hom.comp_zero]
  exact rel

omit [SlotAPI] m h in
private theorem back {q : Nat.Primes} (hc : CrossAt q i d B C) :
    ∃ D, CrossAt q (-i) d D B := by
  let D : Box := ⟨C.band, (B.h - C.h) + B.h, add_pos (sub_pos.mpr hc.lt) B.pos⟩
  refine ⟨D, ?_, lt_add_of_pos_left _ (sub_pos.mpr hc.lt), ?_⟩
  · dsimp only [D]
    rw [hc.band, Band.shift_shift, Int.cast_neg, neg_mul, add_neg_cancel, Band.shift_zero]
  · dsimp only [D]
    rw [min_comm, add_sub_cancel_right]
    exact hc.le

variable [EvalGap]

private theorem whole_miss (c : M.CrossComm V) (hd : 0 < d) (hc : CrossAt p i d B C)
    (w : ℝ) {s t : Set (Z G)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (miss : ∀ z ∈ s, z * (Z.mk (logp p) g)^i ∉ t) :
    ω.slice.gap
      ((x.cross (V.place p) d B C w).map (M.specPart (V.place p) d B w s))
      (M.specMask (V.place p) d C w t) = 0 := by
  let Q := M.sProj (V.place p) d B w s
  let P := M.sProj (V.place p) d C w t
  let X := x.cross (V.place p) d B C w
  have sp (E : Box) : (M.label E w).Specializes (V.place p) _ := m.split_spec p E w
  have hr : Q.range = M.specPart (V.place p) d B w s := ((sp B).isProj_rhom d s).range
  have hk : P.ker = M.specMask (V.place p) d C w t := (sp C).ker_rhom d t
  rw [← hr, ← hk, ← ω.slice.len_map ((V.place p).isLocal_R ..), ← Hom.range_comp,
    ← Hom.range_comp]
  obtain ⟨D, hb⟩ := back hc
  let P' := M.sProj (V.place p) d D w t
  let Y := x.cross (V.place p) d D B w
  apply r.len_range_zero (g := Q ∘ₒ Y ∘ₒ P') ((V.place p).isLocal_R ..) _ _
    (m.pre.cross_surjective (m.pre.hasCross p hb.spec) w)
  · apply resid_miss m h hd hb w ht hs
    intro z hz hzs
    apply miss _ hzs
    rwa [zpow_neg, inv_mul_cancel_right]
  · have hq : Q ∘ₒ Q = Q := ((sp B).isProj_rhom d s).sq
    have hp : P ∘ₒ P = P := ((sp C).isProj_rhom d t).sq
    have hc' : CrossAt p (- -i) d B C := by rwa [neg_neg]
    have comm : (X ∘ₒ Q ∘ₒ Y) ∘ₒ P' = P ∘ₒ X ∘ₒ Q ∘ₒ Y :=
      c p hd hb hc' w ht hs
    simp only [Hom.assoc] at comm ⊢
    rw [← Hom.assoc Q, hq, comm, ← Hom.assoc P, hp]

omit m h [SlotAPI] [EvalGap] in
private theorem spec_mask (B : Box) (w : ℝ) {s : Set (Z G)} (hs : MeasurableSet s) :
    M.specMask (V.place p) d B w s = M.specPart (V.place p) d B w sᶜ :=
  congrArg ((V.place p).spec d _) ((M.label B w).no_cell hs)

theorem aligned (c : M.CrossComm V) (hc : CrossAt p i d B C)
    (w : ℝ) {t : Set (Z G)} (ht : MeasurableSet t) :
    ω.slice.gap
      ((x.cross (V.place p) d B C w).map
        (M.specMask (V.place p) d B w ((· * (Z.mk (logp p) g)^i) ⁻¹' t)))
      (M.specMask (V.place p) d C w t) = 0 := by
  rcases le_or_gt d 0 with hd|hd
  · have : Subsingleton ((V.place p).R d (x.slot C w)) := (V.place p).subsingleton_red hd _
    apply Slice.gap_of_le
    intro z _
    rw [Subsingleton.elim z 0]
    exact Cut.zero_mem _
  have hs : MeasurableSet ((· * (Z.mk (logp p) g)^i) ⁻¹' t) := ht.preimage (by fun_prop)
  rw [spec_mask _ _ hs]
  exact whole_miss m h c hd hc w hs.compl ht (fun _ hz => hz)

private theorem gap_hit (c : M.CrossComm V) (hd : 0 < d) (hc : CrossAt p 1 d B C)
    (w : ℝ) {t : Set (Z G)} (ht : MeasurableSet t) (hp : 0 < len (M.part C w t)) :
    0 < ω.slice.gap
      ((x.cross (V.place p) d B C w).map
        (M.specPart (V.place p) d B w ((· * Z.mk (logp p) g) ⁻¹' t)))
      (M.specMask (V.place p) d C w t) := by
  let s := (· * Z.mk (logp p) g) ⁻¹' t
  let X := x.cross (V.place p) d B C w
  let U := M.specPart (V.place p) d B w s
  let W := M.specMask (V.place p) d B w s
  let Q := M.specMask (V.place p) d C w t
  let T := M.specPart (V.place p) d C w t
  have sp : (M.label B w).Specializes (V.place p) _ := m.split_spec p B w
  have hsup : U ⊔ W = ⊤ := (sp.isCompl d s).sup_eq_top
  have lt : 0 < ω.slice.gap T Q := by
    have hinf : T ⊓ Q = ⊥ := m.split_spec p C w d t ht
    rw [Slice.gap_eq, hinf, Slice.len_bot, sub_zero]
    exact ((V.place p).eval_len_spec ω d _ _).symm ▸ mul_pos (lt_max_of_lt_left hd) hp
  have hz : ω.slice.gap (X.map W) Q = 0 := by
    have hh := aligned m h c hc w ht
    rwa [zpow_one] at hh
  have ok := (V.place p).isLocal_R d (x.slot C w)
  have bd := ω.slice.gap_sup_le ok (X.map U) (X.map W) Q Q
  have hr : X.range = ⊤ :=
    Hom.range_eq_top.mpr (m.pre.cross_surjective (m.pre.hasCross p hc.spec) w)
  rw [sup_idem, hz, add_zero, ← X.gc.l_sup, hsup, Hom.map_top, hr] at bd
  exact lt.trans_le ((ω.slice.gap_mono_left ok le_top Q).trans bd)

end Exit

open MeasureTheory Filter Topology

omit [SlotAPI] in
private theorem small_window (m : M.Special V) (hrho : 0 < x.rho) (C : Box) (g : G)
    (U : Set G) (hU : U ∈ 𝓝 g) :
    ∃ t : Set (Z G), MeasurableSet t ∧
      (∀ y ∈ t, ∀ z ∈ t, g * y.g⁻¹ * z.g ∈ U) ∧
      0 < len (M.part C 0 t) := by
  by_contra! bad
  have pos : 0 < (M.label C 0).mass Set.univ := by
    rw [Label.mass_univ, ENNReal.ofReal_pos]
    change 0 < (x.slot C 0).rank
    rw [m.pre.slot_rank]
    exact mul_pos hrho C.m_pos
  apply pos.ne' (measure_null_of_locally_null _ ?_)
  intro z _
  let f : Z G × Z G → G := fun a => g * a.1.g⁻¹ * a.2.g
  have cf : Continuous f := by unfold f; fun_prop
  have mU : U ∈ 𝓝 (f (z, z)) := by simpa [f]
  obtain ⟨s, hs, t, ht, h⟩ := mem_nhds_prod_iff.mp (cf.continuousAt.preimage_mem_nhds mU)
  obtain ⟨W, hW, op, hz⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  refine ⟨W, mem_nhdsWithin_of_mem_nhds (op.mem_nhds hz), ?_⟩
  rw [← Label.ofReal_len_ev, ENNReal.ofReal_eq_zero]
  exact bad W op.measurableSet (fun a ha b hb => h (a := (a, b)) ⟨(hW ha).1,(hW hb).2⟩)

theorem Special.continuous_of_exit [EvalGap] (m : M.Special V) (c : M.CrossComm V)
    (hrho : 0 < x.rho) (p : pr) (g : (V.place p).Eval → G)
    (h : ∀ ω, ∃ r : (V.place p).Residue ω, M.Exit r m.pre (g ω)) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro ω U hU
  let C := (default : Box).shift (logp p)
  obtain ⟨B,_,d,hd,hc⟩ := step_thick p default
  obtain ⟨t,ht,hgap,hp⟩ := small_window m hrho C (g ω) U hU
  let a (e : (V.place p).Eval) := Z.mk (logp p) (g e)
  let s := (· * a ω) ⁻¹' t
  have hs : MeasurableSet s := ht.preimage (by fun_prop)
  let D := (x.cross (V.place p) d B C 0).map (M.specPart (V.place p) d B 0 s)
  let T := M.specMask (V.place p) d C 0 t
  obtain ⟨r,hr⟩ := h ω
  have pos : 0 < ω.slice.gap D T := Exit.gap_hit m hr c hd hc 0 ht hp
  change g ⁻¹' U ∈ 𝓝 ω
  filter_upwards [((V.place p).continuous_gap D T).continuousAt.eventually
    (lt_mem_nhds pos)] with e he
  obtain ⟨r',hr'⟩ := h e
  change g e ∈ U
  by_contra hn
  change 0 < e.slice.gap D T at he
  apply he.ne' (Exit.whole_miss m hr' c hd hc 0 hs ht ?_)
  intro z hz
  rw [zpow_one]
  intro hz'
  exact hn (by simpa [a,mul_assoc] using hgap (z * a ω) hz (z * a e) hz')

theorem Special.raw_of_exit [EvalGap] (m : M.Special V) (c : M.CrossComm V)
    (R : Rot V G)
    (h : ∀ (p : pr) (ω : (V.place p).Eval),
      ∃ r : (V.place p).Residue ω, M.Exit r m.pre (R.h p ω)) :
    M.Raw R where
  toSpecial := m
  align := by
    intro p i d B C hc w ω F hF
    obtain ⟨r,hr⟩ := h p ω
    exact Exit.aligned m hr c hc w hF

end Masks
end OAI.NumberTheory.BSD
