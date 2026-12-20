module

public import OAI.NumberTheory.BSD.C04.RF.Piece
public import OAI.NumberTheory.BSD.C04.RF.Price
public import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C03.Faithful
import OAI.NumberTheory.BSD.C03.TFree

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function Filter

namespace OAI.NumberTheory.BSD.BDiag
open AC

/-! ### Helpers -/

section

variable {C : Stage} {W X Y Z : C.Obj}
variable {f : W ⟶ₒ X} {g : Y ⟶ₒ Z} {i : W ⟶ₒ Y} {j : X ⟶ₒ Z}

private theorem inj (h : j ∘ₒ f = g ∘ₒ i) (hi : Injective i) (hg : Injective g) :
    Injective f :=
  have h' : Injective (j ∘ₒ f) := h.symm ▸ hg.comp hi
  Injective.of_comp (f := j) h'

private theorem surj (h : j ∘ₒ f = g ∘ₒ i) (hj : Surjective j) (hf : Surjective f) :
    Surjective g :=
  have h' : Surjective (g ∘ₒ i) := h ▸ hj.comp hf
  Surjective.of_comp (g := i) h'

private theorem prod_inj (hf : Injective f) (hg : Injective g) :
    Injective (f.prodMap g) :=
  fun _ _ e => Prod.ext (hf (congrArg Prod.fst e)) (hg (congrArg Prod.snd e))

private theorem pi_surj {ι : Type} [Finite ι] {L M : ι → C.Obj} {f : ∀ i, L i ⟶ₒ M i}
    (hf : ∀ i, Surjective (f i)) :
    Surjective (Obj.Hom.piMap f) := by
  intro y
  choose x hx using fun i => hf i (y i)
  exact ⟨x, funext hx⟩

end

section

variable {C : Stage} {T B D T' B' D' T'' : C.Obj}
variable {f : T ⟶ₒ B} {g : T ⟶ₒ D} {f' : T' ⟶ₒ B'} {g' : T' ⟶ₒ D'}
variable {i : T ⟶ₒ T'} {j : B ⟶ₒ B'} {k : D ⟶ₒ D'}

private theorem kernel_le_of_inj (h : j ∘ₒ f = f' ∘ₒ i)
    (h' : k ∘ₒ g = g' ∘ₒ i) (hk : Injective k) (hl : f'.ker ≤ g'.ker) :
    f.ker ≤ g.ker := by
  rintro x (hx : f x = 0)
  have hx' : f' (i x) = 0 :=
    (DFunLike.congr_fun h.symm x).trans (by rw [Obj.Hom.comp_apply, hx, map_zero])
  have he : k (g x) = 0 := (DFunLike.congr_fun h' x).trans (hl hx')
  exact hk (he.trans (map_zero k).symm)

private theorem kernel_le_of_surj (h : j ∘ₒ f = f' ∘ₒ i)
    (h' : k ∘ₒ g = g' ∘ₒ i) (hi : Surjective i) (hl : f.ker ≤ g.ker)
    {B'' : C.Obj} {f'' : T'' ⟶ₒ B''} {s : T'' ⟶ₒ T} {t : B'' ⟶ₒ B}
    (h'' : t ∘ₒ f'' = f ∘ₒ s) (hf : Surjective f'') (hs : s.Exact i) (ht : t.Exact j) :
    f'.ker ≤ g'.ker := by
  rintro x' (hx' : f' x' = 0)
  obtain ⟨x, rfl⟩ := hi x'
  have hx : f x ∈ t.range := ht.symm ▸ (show j (f x) = 0 from
    (DFunLike.congr_fun h x).trans hx')
  obtain ⟨b, hb⟩ := Obj.Hom.mem_range.mp hx
  obtain ⟨z, rfl⟩ := hf b
  have hz : f (x - s z) = 0 := by
    rw [map_sub, ← hb, sub_eq_zero]
    exact DFunLike.congr_fun h'' z
  have hg : g (x - s z) = 0 := hl hz
  have he : i (s z) = 0 :=
    show s z ∈ i.ker from hs ▸ s.range_mem z
  have hw := DFunLike.congr_fun h' (x - s z)
  rw [Obj.Hom.comp_apply, hg, map_zero, Obj.Hom.comp_apply, map_sub i, he, sub_zero] at hw
  exact hw.symm

end

private theorem critical_small (B : Box) :
    B.m ≤ B.h * Real.log (2 / B.band.ell) := by
  apply mul_le_mul_of_nonneg_left _ B.pos.le
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos
    (div_pos (by norm_num) B.band.ell_pos))
  rw [inv_div]
  linarith [B.band.ell_le]

variable {A : AC} {pr : Set Nat.Primes} {X : RDiag A pr}

/-- A bound only at critical width suffices once rates are known. -/
theorem degreeBound_of_critical {r C : ℝ} (hr : 0 ≤ r)
    (hrank : ∀ B w, (X.slot B w).rank = X.rho * B.m)
    (ha : ∀ B w, (X.slot B w).mass - (X.slot B B.m).mass = (w - B.m) * (X.rho * B.M))
    (hc : ∀ B, (X.slot B B.m).mass ≤ r * B.budget C B.m) :
    ∃ c, X.DegreeBound c := by
  rcases lt_or_eq_of_le X.rho_nonneg with h | h
  · let c := r * (1 + C) / X.rho
    have e : X.rho * c = r * (1 + C) := mul_div_cancel₀ _ h.ne'
    refine ⟨c, fun B w => ?_⟩
    have hb := hc B
    unfold Box.budget at *
    have hM := B.M_pos
    linear_combination
      ha B w + hb + r * B.M * critical_small B
      - B.M * B.h * Real.log (2 / B.band.ell) * e
      + mul_nonneg (mul_nonneg h.le hM.le) B.m_pos.le
  · refine ⟨0, fun B w => ?_⟩
    rw [← h, zero_mul]
    exact (A.degree_zero ((X.slot B w).free.subsingleton
      (by rw [Bundle.vol_obj, hrank, ← h, zero_mul]))).le

/-! ### Balanced pieces -/

namespace Piece

/-- The invariant: uniform rank at every vertex (up to the fixed
mass scaling), and clear tapes. -/
structure Balanced (c : X.Piece) : Prop where
  length (i) : len (c.cut i) = c.sub.rho * i.mass
  clear (w) : (X.tape w).Clear (c.cut (.tape w))

variable {c : X.Piece}

theorem rLaw_sub (hx : X.RLaw) : c.sub.RLaw :=
  RLaw.of_paths fun _ _ h =>
    c.incl.paths_of_mono (fun i => (c.short_fiber i).injective) (h hx)

theorem rLaw_quot (hx : X.RLaw) : c.quot.RLaw :=
  RLaw.of_paths fun _ _ h =>
    c.proj.paths_of_epi (fun i => (c.short_fiber i).surjective) (h hx)

theorem rho_add (c : X.Piece) : c.sub.rho + c.quot.rho = X.rho := c.rank_add (.tape 1)

variable (hc : c.Balanced)

namespace Balanced

include hc

theorem sub_rank (i : RV) :
    (c.sub.obj i).rank = c.sub.rho * i.mass :=
  (c.rank_sub i).trans (hc.length i)

variable [A.Tensor] {V : PlaceEnv A pr} (hx : X.Pre V)
include hx

theorem quot_rank (i : RV) :
    (c.quot.obj i).rank = c.quot.rho * i.mass := by
  rw [c.rank_quot, hx.rank, hc.length, ← c.rho_add, add_mul]
  abel

private theorem sub_tape : c.sub.tapeRad.IsTape := by
  refine tapeCriterion (rLaw_sub hx.toRLaw) (fun w => (hc.clear w).sub)
    (fun w => hc.sub_rank (.tape w)) ?_
  intro p q hpq a b w ha hb he
  exact .inl (inj (c.incl.natural_trad_desc_fiber p q _ _)
    (prod_inj (c.short_fiber _).injective (c.short_fiber _).injective)
    (hx.tape_ok.split_fiber_bijective hpq ha hb he).injective)

private theorem quot_tape : c.quot.tapeRad.IsTape := by
  refine tapeCriterion (rLaw_quot hx.toRLaw) (fun w => (hc.clear w).quot)
    (fun w => hc.quot_rank hx (.tape w)) ?_
  intro p q hpq a b w ha hb he
  exact .inr (surj (c.proj.natural_trad_desc_fiber p q _ _)
    (c.short_fiber _).surjective (hx.tape_ok.split_fiber_bijective hpq ha hb he).surjective)

private theorem sub_srad (B : Box) (p : pr) {a b} (h : a ≤ b) :
    Bijective (c.sub.srad B p h).fiber :=
  WeakBij.bij (.inl (inj (c.incl.natural_srad_fiber B p h) (c.short_fiber _).injective
    (hx.sharp B p h).bijective.injective))
    ((hc.sub_rank (.slot B a)).trans (hc.sub_rank (.slot B b)).symm)

private theorem quot_srad (B : Box) (p : pr) {a b} (h : a ≤ b) :
    Bijective (c.quot.srad B p h).fiber :=
  WeakBij.bij (.inr (surj (c.proj.natural_srad_fiber B p h) (c.short_fiber _).surjective
    (hx.sharp B p h).bijective.surjective))
    ((hc.quot_rank hx (.slot B a)).trans (hc.quot_rank hx (.slot B b)).symm)

omit hc hx [A.Tensor] in
private theorem image {i j : RV} {e : REdge pr i j}
    (h : Surjective (c.sub.map e).fiber) :
    (X.map e).fiber.map (c.cut i) = c.cut j := by
  have h' (k) : c.cut k = (c.incl.app k).fiber.range :=
    (c.cut k).range_incl.symm
  rw [h' i, ← Obj.Hom.range_comp, ← c.incl.natural_fiber, Obj.Hom.range_comp,
    Obj.Hom.range_eq_top.mpr h, h' j]
  rfl

private theorem follows (B : Box) (p : pr) :
    (X.slotRad B).Follows p (fun w => c.cut (.slot B w)) :=
  fun h => image (hc.sub_srad hx B p h).surjective

variable [SlotAPI]

private theorem sub_eval (B : Box) :
    Bijective (c.sub.eval B B.m).fiber := by
  refine WeakBij.bij (.inl (inj (c.incl.natural_eval_fiber B B.m)
    (c.short_fiber _).injective (hx.eval_fiber_injective le_rfl))) ?_
  refine (hc.sub_rank (.tape B.m)).trans (Eq.trans ?_ (hc.sub_rank (.slot B B.m)).symm)
  rw [show (RV.tape B.m).mass = B.m from max_eq_left B.m_pos.le]; rfl

private theorem quot_eval (B : Box) :
    Bijective (c.quot.eval B B.m).fiber := by
  refine WeakBij.bij (.inr (surj (c.proj.natural_eval_fiber B B.m)
    (c.short_fiber _).surjective (hx.eval_fiber_surjective le_rfl))) ?_
  refine (hc.quot_rank hx (.tape B.m)).trans (Eq.trans ?_ (hc.quot_rank hx (.slot B B.m)).symm)
  rw [show (RV.tape B.m).mass = B.m from max_eq_left B.m_pos.le]; rfl

private theorem res_image {B C : Box} (h : C ≤ B) :
    (X.res h B.m).fiber.map (c.cut (.slot B B.m)) = c.cut (.slot C B.m) := by
  obtain ⟨p⟩ := V.exists_prime
  have le := Box.m_mono h
  have hl : c.sub.RLaw := rLaw_sub hx.toRLaw
  have he : Surjective (c.sub.eval C B.m).fiber :=
    surj (congrArg Bundle.Hom.fiber (hl.eval_rad C p le).symm)
      (hc.sub_srad hx C p le).surjective (hc.sub_eval hx C).surjective
  apply image
  rw [← hl.res_eval h] at he
  exact Surjective.of_comp (g := (c.sub.eval B B.m).fiber) he

private theorem rate (B : Box) {p q : pr} (hpq : p ≠ q) :
    (X.slotRad B).rate (fun w => c.cut (.slot B w)) = c.sub.rho * B.M := by
  refine (hx.rate_uniform hpq (fun w => c.good _) (hc.follows hx B p) (hc.follows hx B q)
    B.m (c.sub.rho * B.h) ?_).trans ?_
  · intro C h e
    rw [hc.res_image hx h, hc.length]
    change _ * C.m = _
    rw [Box.m, e, mul_assoc]
  · rw [hc.length]
    exact (mul_assoc c.sub.rho B.m B.band.avg).trans (congrArg _ B.m_mul_avg)

variable [SharpAPI]

private theorem sub_rate (B : Box) (w : ℝ) :
    (c.sub.slot B w).mass - (c.sub.slot B B.m).mass =
      (w - B.m) * (c.sub.rho * B.M) := by
  obtain ⟨p⟩ := V.exists_prime
  obtain ⟨q, h⟩ := V.exists_ne p
  rw [c.mass_sub, c.mass_sub, ← hc.rate hx B h]
  exact (hx.isSharp B).price_affine h (fun w => c.good _) (hc.follows hx B q)
    (hc.follows hx B p) B.m w

private theorem quot_rate (B : Box) (w : ℝ) :
    (c.quot.slot B w).mass - (c.quot.slot B B.m).mass =
      (w - B.m) * (c.quot.rho * B.M) := by
  linear_combination hx.slot_mass B B.m w - hc.sub_rate hx B w + c.mass_add (.slot B w)
    - c.mass_add (.slot B B.m) - (w - B.m) * B.M * c.rho_add

theorem pre_sub : c.sub.Pre V where
  toRLaw := rLaw_sub hx.toRLaw
  tape_ok := hc.sub_tape hx
  slot_rank B w := hc.sub_rank (.slot B w)
  sharp B p _ _ h :=
    (hx.sharp B p h).sharp_sub (c.short _).injective (c.strict _)
      (c.short _).injective (c.strict _) (hc.sub_srad hx B p h)
      (c.incl.natural_srad B p h).symm
  lower B p _ b h := by
    apply (Obj.Hom.cancel_left (c.short_red (V.place p) _ (.slot B b)).injective).mp
    rw [c.incl.natural_srad_red, hx.lower, Obj.Hom.zero_comp, Obj.Hom.comp_zero]
  degree_bound := by
    obtain ⟨D,hD⟩ := hx.degree_bound
    apply degreeBound_of_critical (C := D) X.rho_nonneg
      (fun B w => hc.sub_rank (.slot B w)) (hc.sub_rate hx)
    intro B
    have hm := (c.quot.eval B B.m).mass_le (hc.quot_eval hx B)
    rw [((hc.quot_tape hx).neutral B.m).mass_zero] at hm
    exact (le_add_of_nonneg_right hm).trans ((c.mass_add _).le.trans (hD B B.m))
  period p _ _ hs _ hh t :=
    periodCriterion _ (fun w => hc.sub_rank (.tape w)) (fun B w => hc.sub_rank (.slot B w))
      p hs hh t (.inl (inj (c.incl.natural_jointRed _ _ _ _)
        (c.short_red _ _ _).injective (hx.period p hs hh t).injective))
  crossing p _ B D h :=
    (hx.crossing p h).mono fun w =>
      kernel_le_of_inj (c.incl.natural_eval_red _ _ B w) (c.incl.natural_eval_red _ _ D w)
        (c.short_red _ _ _).injective

theorem pre_quot : c.quot.Pre V where
  toRLaw := rLaw_quot hx.toRLaw
  tape_ok := hc.quot_tape hx
  slot_rank B w := hc.quot_rank hx (.slot B w)
  sharp B p _ _ h :=
    (hx.sharp B p h).sharp_quot (c.short _).surjective (c.short _).surjective
      (hc.quot_srad hx B p h) (c.proj.natural_srad B p h).symm
  lower B p a _ h := by
    apply (Obj.Hom.cancel_right (c.short_red (V.place p) _ (.slot B a)).surjective).mp
    rw [← c.proj.natural_srad_red, hx.lower, Obj.Hom.zero_comp, Obj.Hom.comp_zero]
  degree_bound := by
    obtain ⟨D,hD⟩ := hx.degree_bound
    apply degreeBound_of_critical (C := D) X.rho_nonneg
      (fun B w => hc.quot_rank hx (.slot B w)) (hc.quot_rate hx)
    intro B
    have hm := (c.sub.eval B B.m).mass_le (hc.sub_eval hx B)
    rw [((hc.sub_tape hx).neutral B.m).mass_zero] at hm
    exact (le_add_of_nonneg_left hm).trans ((c.mass_add _).le.trans (hD B B.m))
  period p _ _ hs _ hh t :=
    periodCriterion _ (fun w => hc.quot_rank hx (.tape w)) (fun B w => hc.quot_rank hx (.slot B w))
      p hs hh t (.inr (surj (c.proj.natural_jointRed _ _ _ _)
        (pi_surj fun _ => (c.short_red _ _ _).surjective) (hx.period p hs hh t).surjective))
  crossing p t B D h := by
    filter_upwards [hx.crossing p h, eventually_ge_atTop (B.h * logp p)] with w hw hw'
    exact kernel_le_of_surj (c.proj.natural_eval_red _ _ B w) (c.proj.natural_eval_red _ _ D w)
      (c.short_red _ _ _).surjective hw (c.incl.natural_eval_red _ _ B w)
      ((hc.pre_sub hx).eval_red_surjective p hw' t)
      (c.short_red _ _ _).exact (c.short_red _ _ _).exact

omit hx

variable [A.Ambient] [RFUnique]

theorem full_sub (h : X.Full V) : c.sub.Full V :=
  h.pass_piece (hc.pre_sub h.toPre) (hc.pre_quot h.toPre) c.rho_add fun _ _ => (c.mass_add _).le

theorem full_quot (h : X.Full V) : c.quot.Full V :=
  h.pass_piece (hc.pre_quot h.toPre) (hc.pre_sub h.toPre) ((add_comm ..).trans c.rho_add)
    fun _ _ => ((add_comm ..).trans (c.mass_add _)).le

end Balanced

end Piece

end OAI.NumberTheory.BSD.BDiag
