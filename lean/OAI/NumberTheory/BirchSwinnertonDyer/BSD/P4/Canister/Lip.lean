module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Clip

/-!
# Boundary of shallow lattices
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

open Local Filling P3.Paired _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H}

namespace Bulb

variable {P : Plan r j A} {R : CochainComplex C ℤ} {M L : ∀ i, Subobject (R.X i)} (B : Bulb P R M L)

namespace High

variable {B} {S : ℤ → ℝ} (h : B.High S)

/-- Use unweighted reference on shallow lanes for geometry. -/
def ref (i) := (P.dry i).push (h.q.f i)

/-- Use shoulder reference on shallow lanes for economics. -/
def gold (i) := (P.pot B.m i).push (h.q.f i)

/-- The (unpaired lattice in the) lattice complex. -/
def coin (n i) := (P.saucer B.m n i).push (h.q.f i)

lemma ref_gold (i) : h.ref i ≤ h.gold i := push_mono _ (P.dry_pot ..)

lemma gold_coin (n i) : h.gold i ≤ h.coin n i := push_mono _ (P.pot_saucer ..)

abbrev bank := std h.V.R

lemma notch_f (i) : h.notch.f i =
    (P.bin i).map (h.bank i) (h.q.f _) (h.q.f _) := rfl

lemma X_eq (i) : h.X i = h.bank.total (h.coin i) i := by
  rw [X, notch_f, BinSum.push_map]
  rfl

lemma gold_pair (i) :
    (P.Pot B.m i).push (h.notch.f i) = h.bank.total h.gold i := by
  rw [notch_f, BinSum.push_map]
  rfl

lemma gold_X (i) : h.bank.total h.gold i ≤ h.X i := by
  rw [← gold_pair]
  exact push_mono _ (B.more _)

lemma trim (i) : tail P S i ≤ kernelSubobject ((P.box i).mask (aft p (S i))ᶜ) := by
  rw [le_kernel_iff]
  have := (P.box i).mask_span (aft p (S i))ᶜ (aft p (S i))
  rw [Set.compl_inter_self, Carton.span_empty, MapsTo, le_bot_iff, push_eq_bot_iff,
    le_kernel_iff] at this
  exact this

def skim (i) : h.V.R i ⟶ P.Y i :=
  cokernel.desc _ _ (le_kernel_iff.mp (trim i))

@[reassoc]
lemma q_skim (i) :
    h.q.f i ≫ h.skim i = (P.box i).mask (aft p (S i))ᶜ :=
  cokernel.π_desc ..

@[reassoc]
lemma skim_q (i) : h.skim i ≫ h.q.f i = 𝟙 _ := by
  have e : (P.box i).mask (aft p (S i)) ≫ h.q.f i = 0 := by
    rw [← image_le_kernel_iff, q_ker]
    exact (P.box i).image_le_span.mpr (fun _ hi => (P.box i).mask_out hi)
  rw [← cancel_epi (h.q.f i), q_skim_assoc, comp_id, ← zero_add ((P.box i).mask _ ≫ _),
    ← e, ← add_comp, Carton.mask_add_compl, id_comp]

lemma skim_piece (i w) :
    ((P.shelf i w).push (h.q.f i)).push (h.skim i) =
      (P.box i).piece w (aft p (S i))ᶜ := by
  rw [← push_comp, q_skim]
  apply le_antisymm (Carton.mask_shelf_piece ..)
  refine le_trans ?_ (push_mono _ (Carton.piece_le_shelf (s := (aft p (S i))ᶜ) ..))
  simp only [push]
  rw [← push_top, Carton.mask_fixed _ (by rw [imageSubobject_mono, mk_arrow]; exact inf_le_right),
    push_top, imageSubobject_mono, mk_arrow]

instance (i) : Mono (h.skim i) := mono_of_mono_fac (h.skim_q i)

lemma rat (i) : IsIso ((p : ℕ) • 𝟙 (h.V.R i)) :=
  rat_retract _ _ (h.skim_q i) _ (P.rat_lane _)

lemma shave (i w) :
    ((P.box i).piece w (aft p (S i))ᶜ).push (h.q.f i) =
      (P.shelf i w).push (h.q.f i) := by
  rw [← skim_piece, ← push_comp, skim_q, push_id]

lemma coin_ref (n i) :
    scale p (⌊fast r * S i⌋+ B.m.swell (n - 1)) (h.coin n i) ≤ h.ref i := by
  apply (push_le_push_iff (h.skim i)).mp
  apply (push_scale_le ..).trans
  rw [ref, coin, h.skim_piece i (B.m.wide r n i), h.skim_piece i 0, Carton.scale_piece]
  refine Carton.piece_mono _ le_rfl fun k hk => ?_
  have f : wt (fast r) k ≤ ⌊fast r * S i⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left (le_of_not_ge hk) (fast_pos r).le)
  simp only [Pi.zero_apply]
  linarith [B.m.wide_le r n i k]

lemma gold_spans (i) : Frac.Spans (some (p : ℕ)) (h.gold i) :=
  (pot_spans B i).push _

lemma coin_spans (n i) : Frac.Spans (some (p : ℕ)) (h.coin n i) :=
  (h.gold_spans i).mono (h.gold_coin ..)

lemma ref_spans (i) : Frac.Spans (some (p : ℕ)) (h.ref i) :=
  ((h.coin_spans i i).scale _).mono (h.coin_ref i i)

/-! ## Comparison via actual depths -/

/-- From each disk stage into the shallow quotient. -/
def route (n i) : Stock.stage r (A.lane i) n ⟶ h.V.R i :=
  (P.lane i).draw n ≫ h.q.f i

lemma origin (i) : imageSubobject (h.route 0 i) = h.ref i := by
  rw [route, image_comp, Stock.draw_zero, Carton.range_lay]; rfl

@[reassoc]
lemma inc_route {n n'} (e : n ≤ n') (i) :
    Stock.inc (A.lane i) (r.high_mono e) ≫ h.route n' i = h.route n i := by
  rw [route, Stock.inc_draw_assoc _ e, route]

lemma square (n t i) :
    Square (U := A.U (r.high n) 0 i) (V := A.U (r.high (n + j)) 0 (t.dst i))
      (H.blocks.get t i) (h.V.blocks.get t i) (h.route n i) (h.route (n + j) (t.dst i)) :=
  ⟨P.pass n t i, by
    rw [route, assoc, h.q.comm.get t i, ← assoc, route, ← assoc]
    exact (P.drain_draw t i n).eqn =≫ _⟩

lemma cut_off {n i} {Z : C} {u : Z ⟶ Stock.stage r (A.lane i) n}
    (d : imageSubobject (u ≫ ((A.lane i).U (r.high n) 0).arrow) ≤
      (A.lane i).U (r.high n) (2 * S i)) :
    u ≫ h.route n i = 0 := by
  have e : imageSubobject u ≤ ((P.lane i).box (r.high n)).rest (aft p (S i)) := by
    rw [Carton.image_le_rest]
    rintro ⟨z, k⟩ hk
    have b : z.η * k < S i := not_le.mp hk
    exact cropped (P.film i) d z k (by linarith [h.large i, z.η_le])
  rw [route, ← assoc, ← image_le_kernel_iff, q_ker, Stock.draw, ← assoc, image_comp]
  refine ((P.lane i).ferry_tail n (S i)).mono_left ?_
  rw [image_comp, push_le_iff_le_pull]
  exact e

lemma start_kernel (i) :
    kernelSubobject (h.route 0 i) = (P.box i).rest (aft p (S i)) := by
  rw [route, Stock.draw_zero, ← pull_bot, pull_comp, pull_bot, q_ker]; rfl

lemma start_support {i} {Z : C} {u : Z ⟶ Stock.stage r (A.lane i) 0}
    (k : u ≫ h.route 0 i = 0) :
    imageSubobject (u ≫ ((A.lane i).U r.cut 0).arrow) ≤
      (A.lane i).U r.cut (0.99 * S i) := by
  rw [← image_le_kernel_iff, start_kernel, Carton.image_le_rest] at k
  rw [image_le_iff]
  exact (P.film i).zoom (fun z n g => k (z, n) (not_le.mpr g))

lemma start_section (i) :
    ∃ w, w ≫ h.route 0 i = (h.ref i).arrow := by
  obtain ⟨w, e⟩ := from_image
    (show imageSubobject ((h.ref i).arrow ≫ h.skim i) ≤ imageSubobject ((P.box i).lay) by
      rw [image_comp, imageSubobject_mono, mk_arrow, ref, h.skim_piece i 0, Carton.range_lay]
      exact Carton.piece_le_shelf ..)
  refine ⟨w, ?_⟩
  rw [route, Stock.draw_zero, ← assoc, e, assoc, skim_q, comp_id]

end High
end Bulb

section
open FM

omit [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

lemma left_elt [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {U V : C} (s : BinSum U V) {x : El s.pt} (hx : ap s.snd x = 0) :
    ∃ u, ap s.inl u = x := by
  refine ⟨ap s.fst x, ?_⟩
  have e := congrArg (fun f => ap f x) s.total
  simpa only [ap_add, ap_comp, ap_id, hx, map_zero, add_zero] using e

lemma split_bill [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {U V U' V' Z T : C} (s : BinSum U V) (s' : BinSum U' V')
    (u : U ⟶ U') (v : V ⟶ V') (j : s.pt ⟶ s'.pt) [Mono v]
    (l : s.inl ≫ j = u ≫ s'.inl)
    (r : j ≫ s'.snd = s.snd ≫ v)
    (p : U' ⟶ T) (hp : IsSES u p)
    (q : s'.pt ⟶ Z) (hq : IsSES j q) :
    ∃ (a : T ⟶ Z) (b : Z ⟶ cokernel v), IsSES a b := by
  have := hp.epi
  have := hq.epi
  obtain ⟨a, ha⟩ : ∃ a, p ≫ a = s'.inl ≫ q :=
    ⟨_, hp.g_desc _ (by rw [← assoc, ← l, assoc, hq.zero, comp_zero])⟩
  obtain ⟨b, hb⟩ : ∃ b, q ≫ b = s'.snd ≫ cokernel.π v :=
    ⟨_, hq.g_desc _ (by rw [← assoc, r, assoc, cokernel.condition, comp_zero])⟩
  have w : a ≫ b = 0 := by
    rw [← cancel_epi p, ← assoc, ha, assoc, hb]; simp
  refine ⟨a, b, ⟨w, (FM.exact_mk_iff ..).mpr ?_⟩, ?_, epi_of_epi_fac hb⟩
  · intro y ey
    obtain ⟨x, rfl⟩ := surjective_ap q y
    rw [← ap_comp, hb, ap_comp, cokernel_iff] at ey
    obtain ⟨k, e⟩ := ey
    obtain ⟨z, hz⟩ := surjective_ap s.snd k
    obtain ⟨d, hd⟩ := left_elt s' (x := x - ap j z)
      (by rw [map_sub, ← ap_comp, r, ap_comp, hz, e, sub_self])
    exact ⟨ap p d, by rw [← ap_comp, ha, ap_comp, hd, map_sub, ← ap_comp j, hq.zero, ap_zero, sub_zero]⟩
  · rw [FM.mono_iff_injective, injective_iff_map_eq_zero]
    intro x ex
    obtain ⟨y, rfl⟩ := surjective_ap p x
    rw [← ap_comp, ha, ap_comp] at ex
    obtain ⟨z, hz⟩ := (FM.exact_mk_iff ..).mp hq.exact _ ex
    have e : ap s.snd z = 0 := by
      apply injective_ap v
      rw [map_zero, ← ap_comp, ← r, ap_comp, hz, ← ap_comp, s'.inl_snd, ap_zero]
    obtain ⟨d, rfl⟩ := left_elt s e
    rw [← ap_comp, l, ap_comp] at hz
    rw [← injective_ap _ hz, ← ap_comp, hp.zero, ap_zero]

lemma trim_bill [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {U V : C} {L W : Subobject U} {A D : Subobject V}
    (f : U ⟶ V) (e : (W : C) ⟶ (D : C)) [Epi e]
    (c : e ≫ D.arrow = W.arrow ≫ f) (a : A = L.push f)
    (k : W ⊓ kernelSubobject f ≤ L)
    (l : L ≤ W) (d : A ≤ D) :
    IsSES (ofLE _ _ l) (e ≫ cokernel.π (ofLE _ _ d)) := by
  have step : kernelSubobject (cokernel.π (ofLE _ _ d)) = A.pull D.arrow := by
    rw [← (ShortComplex.exact_iff_image_eq_kernel _).mp
      (IsSES.cokernel (ofLE _ _ d)).exact]
    apply push_injective D.arrow
    rw [← image_comp, ofLE_arrow, push_pull, imageSubobject_mono, mk_arrow, imageSubobject_mono, mk_arrow,
      inf_eq_right.mpr d]
  apply Clip.ses
  apply push_injective W.arrow
  rw [← image_comp, ofLE_arrow, imageSubobject_mono, mk_arrow, ← pull_bot, pull_comp, pull_bot, step,
    ← pull_comp, c, pull_comp, push_pull, imageSubobject_mono, mk_arrow, a, pull_push]
  rw [sup_comm, inf_comm, sup_inf_assoc_of_le _ l, inf_comm (kernelSubobject f) W, sup_eq_left.mpr k]

end

namespace Bulb

variable {P : Plan r j A} {R : CochainComplex C ℤ} {M L : ∀ i, Subobject (R.X i)} (B : Bulb P R M L)

namespace High

variable {B} {S : ℤ → ℝ} (h : B.High S)

instance (i) : Epi (h.roll.f i) := inferInstanceAs (Epi ((Clip.roll _ _).f i))

lemma row (i) : IsSES (ofLE _ _ (B.more i)) (h.roll.f i ≫ cokernel.π (ofLE _ _ (h.gold_X i))) := by
  refine trim_bill (h.notch.f i) _ (Clip.roll_arrow ..) (h.gold_pair i).symm ?_ ..
  rw [Clip.notch_k]
  refine (h.lattice_eq i).le.trans ?_
  exact BinSum.subobj_mono _ inf_le_left inf_le_left

/-- Term bill of the last lattice enlargement. -/
theorem bill {Z : CochainComplex C ℤ} {q : B.G ⟶ Z} (hq : IsSES B.burst q) (i) :
    ∃ (a : cokernel (ofLE _ _ (h.gold_X (i + 1))) ⟶ Z.X i)
      (b : Z.X i ⟶ cokernel (ofLE _ _ (B.reaches i).2)), IsSES a b :=
  split_bill (B.fork i) (B.cord i) _ (ofLE _ _ (B.reaches i).2)
    (B.burst.f i) (B.burst_left i) (B.burst_snd i) _ (h.row _) _ (hq.f i)

end High
end Bulb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
