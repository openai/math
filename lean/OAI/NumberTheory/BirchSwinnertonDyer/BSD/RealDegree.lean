module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Joint.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Degrees and completeness on the display
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD

open SharedCat

namespace H2.Pred

/-! Split and transport of actual cuts. -/

variable {C G : Type} [SmallCategory C] [Preadditive C] [SmallCategory G] [Abelian G]
  {X Y Z : C} (F : C ⥤ G) [F.Additive] {i : X ≅ Y} {s : SumFrame X Y Z}

lemma trans_top : (subobject F).Trans ⊤ i ⊤ :=
  ⟨Subobject.MapsTo.top ..,Subobject.MapsTo.top ..⟩

lemma trans_bot : (subobject F).Trans ⊥ i ⊥ :=
  ⟨Subobject.MapsTo.bot ..,Subobject.MapsTo.bot ..⟩

lemma split_top : (subobject F).Split s ⊤ ⊤ ⊤ := by
  constructor <;> exact Subobject.MapsTo.top ..

lemma split_bot : (subobject F).Split s ⊥ ⊥ ⊥ := by
  constructor <;> exact Subobject.MapsTo.bot ..

variable {F}

lemma Trans.inf {a b a' b'} (h : (subobject F).Trans a i b)
    (k : (subobject F).Trans a' i b') :
    (subobject F).Trans (a ⊓ a') i (b ⊓ b') :=
  ⟨Subobject.MapsTo.inf h.hom k.hom, Subobject.MapsTo.inf h.inv k.inv⟩

lemma Split.inf {a b c a' b' c'} (h : (subobject F).Split s a b c)
    (k : (subobject F).Split s a' b' c') :
    (subobject F).Split s (a ⊓ a') (b ⊓ b') (c ⊓ c') :=
  ⟨Subobject.MapsTo.inf h.fst k.fst, Subobject.MapsTo.inf h.snd k.snd,
   Subobject.MapsTo.inf h.inl k.inl, Subobject.MapsTo.inf h.inr k.inr⟩

lemma Trans.sup {a b a' b'} (h : (subobject F).Trans a i b)
    (k : (subobject F).Trans a' i b') :
    (subobject F).Trans (a ⊔ a') i (b ⊔ b') :=
  ⟨Subobject.MapsTo.sup h.hom k.hom, Subobject.MapsTo.sup h.inv k.inv⟩

lemma Split.sup {a b c a' b' c'} (h : (subobject F).Split s a b c)
    (k : (subobject F).Split s a' b' c') :
    (subobject F).Split s (a ⊔ a') (b ⊔ b') (c ⊔ c') :=
  ⟨Subobject.MapsTo.sup h.fst k.fst, Subobject.MapsTo.sup h.snd k.snd,
   Subobject.MapsTo.sup h.inl k.inl, Subobject.MapsTo.sup h.inr k.inr⟩

lemma Trans.push_eq {a b} (h : (subobject F).Trans a i b) :
    a.push (F.map i.hom) = b :=
  ((subobjectChart F).trans_iff.mp h).symm

lemma Split.sum_eq {a b c} (h : (subobject F).Split s a b c) :
    (s.image F).bin.subobj a b = c :=
  ((subobjectChart F).split_iff.mp h).symm

lemma Split.left_eq {a b c} (h : (subobject F).Split s a b c) :
    c.push (F.map s.fst) = a := by
  rw [← h.sum_eq]
  exact (s.image F).bin.push_fst ..

lemma Split.right_eq {a b c} (h : (subobject F).Split s a b c) :
    c.push (F.map s.snd) = b := h.swap.left_eq

variable [Length G]

lemma Trans.size_eq {a b} (h : (subobject F).Trans a i b) : size b = size a := by
  rw [← h.push_eq,size_push_of_mono]

lemma Split.size_eq {a b c} (h : (subobject F).Split s a b c) :
    size c = size a + size b := by
  rw [← h.sum_eq]
  exact (len_iso (((s.image F).bin.subSum a b).iso (BinSum.std ..))).trans (len_biprod ..)

end H2.Pred

namespace H.Bundles.Joint.Display

open H2 Opposite
open _root_.Filter Filter Topology

private lemma sep {x y : WithBot ℝ} {r : ℝ} (h : x + y < r) :
    ∃ s : ℝ, x < s ∧ y < ↑(r-s) := by
  cases y with
  | bot =>
    cases x with
    | bot => exact ⟨0, WithBot.bot_lt_coe _, WithBot.bot_lt_coe _⟩
    | coe a => exact ⟨a+1, WithBot.coe_lt_coe.mpr (by linarith), WithBot.bot_lt_coe _⟩
  | coe b =>
    cases x with
    | bot => exact ⟨r-b-1, WithBot.bot_lt_coe _, WithBot.coe_lt_coe.mpr (by linarith)⟩
    | coe a =>
      rw [← WithBot.coe_add,WithBot.coe_lt_coe] at h
      exact ⟨(a+r-b)/2, WithBot.coe_lt_coe.mpr (by linarith),WithBot.coe_lt_coe.mpr (by linarith)⟩

private lemma closed_add {α : Type*} [TopologicalSpace α] {f g : α → WithBot ℝ}
    (hf : ∀ r : ℝ, IsClosed {a | ↑r ≤ f a})
    (hg : ∀ r : ℝ, IsClosed {a | ↑r ≤ g a}) (r : ℝ) :
    IsClosed {a | ↑r ≤ f a + g a} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a h
  obtain ⟨s,hs,ht⟩ := sep (lt_of_not_ge (show ¬ ↑r ≤ f a + g a from h))
  filter_upwards [(hf s).isOpen_compl.mem_nhds hs.not_ge,
    (hg (r-s)).isOpen_compl.mem_nhds ht.not_ge] with b h k
  have lh : f b < s := lt_of_not_ge h
  have lk : g b < ↑(r-s) := lt_of_not_ge k
  exact (show f b + g b < r by
    simpa only [← WithBot.coe_add, add_sub_cancel] using (add_le_add lh.le le_rfl).trans_lt
      ((WithBot.add_lt_add_iff_left WithBot.coe_ne_bot).mpr lk)).not_ge

private lemma retract {α β : Type*} [UniformSpace α] [UniformSpace β]
    [CompleteSpace β] {f : α → β} {g : β → α}
    (hf : UniformContinuous f) (hg : Continuous g)
    (e : Function.LeftInverse g f) : CompleteSpace α := by
  constructor
  intro l h
  obtain ⟨x,k⟩ := CompleteSpace.complete (h.map hf)
  have a : map g (map f l) ≤ 𝓝 (g x) := (map_mono k).trans (hg.tendsto x)
  exact ⟨_,by simpa [map_map,e.id] using a⟩

variable {P : Places} {R : Rig} {S : HSystem P R} {p : Seed S}
  (g : Display p) {X Y Z : p.C} {A B : Rᵒᵖ}

lemma dist_cut (x y : K S A) :
    dist (g.cut x) (g.cut y) = wt A.unop * dist x y := by
  rw [LengthLattice.dist_eq,LengthLattice.dist_eq,← g.cut.map_sup,← g.cut.map_inf,
    size_cut,size_cut,mass,mass,mul_sub]

lemma cut_uc : UniformContinuous (g.cut (A := A)) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨wt A.unop,(wt_pos _).le⟩)
    (fun _ _ => (g.dist_cut ..).le)).uniformContinuous

lemma inv_uc : UniformContinuous (g.cut (A := A)).symm :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_,inv_nonneg.mpr (wt_pos A.unop).le⟩)
    (fun x y => by
      change _ ≤ _⁻¹ * _
      rw [← mul_le_mul_iff_right₀ (wt_pos A.unop),
        mul_inv_cancel_left₀ (wt_pos A.unop).ne',← g.dist_cut]
      simp)).uniformContinuous

lemma completeSpace : ∀ X, CompleteSpace (Subobject (g.F.obj X)) := by
  refine g.induct _ ?_ ?_
  · intro A
    exact retract g.inv_uc g.cut_uc.continuous (g.cut.apply_symm_apply)
  · intro X Y Z s _ h _ _
    let t := (s.image g.F).bin
    refine retract ((lipschitzWith_push t.fst).uniformContinuous.prodMk
        (lipschitzWith_push t.snd).uniformContinuous)
      (g := fun p => t.subobj p.1 p.2) ?_ ?_
    · exact ((continuous_push _).comp continuous_fst).sup
        ((continuous_push _).comp continuous_snd)
    · intro c
      change t.subobj (c.push (g.F.map s.fst)) (c.push (g.F.map s.snd)) = c
      obtain ⟨_,_,e⟩ := h c
      rw [e.left_eq,e.right_eq]
      exact e.sum_eq

instance : Length.Complete g.G := by
  apply Length.Complete.of_completeSpace
  intro Y
  obtain ⟨X,Z,i,q,_,_⟩ := g.generates Y
  have := g.completeSpace X
  have := retract (lipschitzWith_push i).uniformContinuous (continuous_pull i)
    (Subobject.pull_push_of_mono i)
  exact retract (lipschitzWith_pull q).uniformContinuous (continuous_push q)
    (Subobject.push_pull_of_epi q)

private def HasDeg (X : p.C) : Prop :=
  ∀ z : p.Mark X, ∃ d : Degree (Subobject (g.F.obj X)), ∀ a, g.raw z a = d a

private lemma hasDeg_single (A : Rᵒᵖ) : g.HasDeg (p.J.obj A) := by
  intro z
  obtain ⟨w,rfl⟩ := p.mark.app.surjective z
  let d := primalDegree w
  refine ⟨{
    toFun := fun a => d (g.cut.symm a)
    bot := by simp
    top := by simpa using d.top
    bounded := d.bounded.imp fun _ h a => h _
    supermodular := fun a b => by
      rw [g.cut.symm.map_inf,g.cut.symm.map_sup]
      exact d.supermodular ..
    closed := fun r => (d.closed r).preimage g.inv_uc.continuous
    }, ?_⟩
  intro a
  change _ = d (g.cut.symm a)
  obtain ⟨x,rfl⟩ := g.cut.surjective a
  rw [g.cut.symm_apply_apply,g.raw_cut]

private lemma hasDeg_split (s : SumFrame X Y Z)
    (hm : p.m.Clear s) (hc : g.Pcut.Clear s) (hx : g.HasDeg X) (hy : g.HasDeg Y) :
    g.HasDeg Z := by
  intro z
  obtain ⟨x,y,hs⟩ := hm z
  obtain ⟨d,hd⟩ := hx x
  obtain ⟨e,he⟩ := hy y
  have r {a b c} (h : g.Pcut.Split s a b c) : g.raw z c = d a + e b := by
    rw [g.raw_split hs h,hd,he]
  have formula (c) :
      g.raw z c = d (c.push (g.F.map s.fst)) + e (c.push (g.F.map s.snd)) := by
    obtain ⟨_,_,h⟩ := hc c
    rw [h.left_eq,h.right_eq,r h]
  refine ⟨⟨g.raw z,?_,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · simp [r (Pred.split_bot g.F)]
  · rw [r (Pred.split_top _)]
    exact WithBot.add_ne_bot.mpr ⟨d.top,e.top⟩
  · obtain ⟨l,hl⟩ := d.bounded
    obtain ⟨m,hm⟩ := e.bounded
    exact ⟨l+m, fun c => by rw [formula,WithBot.coe_add]; exact add_le_add (hl _) (hm _)⟩
  · intro c t
    obtain ⟨_,_,h⟩ := hc c
    obtain ⟨_,_,k⟩ := hc t
    rw [r h,r k,r (h.inf k),r (h.sup k)]
    conv_lhs => rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    exact add_le_add (d.supermodular ..) (e.supermodular ..)
  · intro a
    simp only [formula]
    exact closed_add (fun t => (d.closed t).preimage (continuous_push _))
      (fun t => (e.closed t).preimage (continuous_push _)) a

private lemma hasDeg : ∀ X, g.HasDeg X :=
  g.induct _ g.hasDeg_single g.hasDeg_split

/-- Expression degree on the cuts, given a mark. -/
@[no_expose] def deg (z : p.Mark X) : Degree (Subobject (g.F.obj X)) := (g.hasDeg X z).choose

lemma deg_eq (z : p.Mark X) (a) :
    g.deg z a = g.raw z a := ((g.hasDeg X z).choose_spec a).symm

lemma deg_split {s : SumFrame X Y Z} {x y z a b c}
    (h : p.m.Split s x y z) (k : g.Pcut.Split s a b c) :
    g.deg z c = g.deg x a + g.deg y b := by
  simpa only [deg_eq] using g.raw_split h k

lemma deg_trans {i : X ≅ Y} {x y a b}
    (h : p.m.Trans x i y) (k : g.Pcut.Trans a i b) :
    g.deg y b = g.deg x a := by
  simpa only [deg_eq] using g.raw_trans h k

lemma deg_cut (z : M S A) (x : K S A) :
    g.deg (p.mark.app z) (g.cut x) = pay z (core x).val := by
  rw [deg_eq,raw_cut]
  rfl

lemma rat_cut (z : M S A) (x : K S A) :
    (g.deg (p.mark.app z)).Rat (g.cut x) ↔ S.h (core x).val ≠ ⊤ := by
  rw [Degree.Rat,deg_cut,Ne, pay_eq_bot]

lemma rat_split {s : SumFrame X Y Z} {x y z a b c}
    (h : p.m.Split s x y z) (k : g.Pcut.Split s a b c) :
    (g.deg z).Rat c ↔ (g.deg x).Rat a ∧ (g.deg y).Rat b := by
  rw [Degree.Rat,g.deg_split h k,WithBot.add_ne_bot]; rfl

lemma rat_iff (x y : p.Mark X) (a) : (g.deg x).Rat a ↔ (g.deg y).Rat a := by
  revert x y a
  induction X using g.induct with
  | a A =>
    intro x y a
    obtain ⟨_,rfl⟩ := p.mark.app.surjective x
    obtain ⟨_,rfl⟩ := p.mark.app.surjective y
    obtain ⟨_,rfl⟩ := g.cut.surjective a
    rw [rat_cut,rat_cut]
  | b s m c h k =>
    intro x y a
    obtain ⟨_,_,hx⟩ := m x
    obtain ⟨_,_,hy⟩ := m y
    obtain ⟨_,_,ha⟩ := c a
    rw [g.rat_split hx ha,g.rat_split hy ha]
    exact and_congr (h ..) (k ..)

end H.Bundles.Joint.Display

namespace H.Bundles.Joint
open H2

variable {P : Places} {R : Rig} {S : HSystem P R} {p : Seed S}
  (g : Display p) {X Y Z : p.C} {A B : Rᵒᵖ}

lemma Seed.split_zero (p : Seed S) {X Y Z : p.C} (s : SumFrame X Y Z) :
    p.m.Split s (p.zero _) (p.zero _) (p.zero _) :=
  ⟨p.carry_zero _,p.carry_zero _,p.carry_zero _,p.carry_zero _⟩

lemma Seed.trans_zero (p : Seed S) {X Y : p.C} (i : X ≅ Y) :
    p.m.Trans (p.zero _) i (p.zero _) :=
  ⟨p.carry_zero _,p.carry_zero _⟩

namespace Display

lemma base_top (X : p.C) : g.deg (p.zero X) ⊤ = 0 := by
  induction X using g.induct with
  | a A =>
    rw [← p.zero_spec, ← map_top (g.cut (A := A)), deg_cut,core_top,Inds.val_bot,pay_zero]
    change ↑(_ * -Refs.volume (0 : Refs S A.unop)) = (0 : WithBot ℝ)
    simp
  | b s _ _ h k =>
    rw [g.deg_split (p.split_zero s) (Pred.split_top _), h,k,zero_add]

lemma base_nonpos (X : p.C) (a) : g.deg (p.zero X) a ≤ 0 := by
  induction X using g.induct with
  | a A =>
    obtain ⟨_,rfl⟩ := g.cut.surjective a
    rw [← p.zero_spec, deg_cut]
    exact (pay_bound (0 : Refs S _) _).trans (by simp)
  | b s _ c h k =>
    obtain ⟨_,_,ha⟩ := c a
    rw [g.deg_split (p.split_zero s) ha]
    exact add_nonpos (h _) (k _)

end Display
end H.Bundles.Joint
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
