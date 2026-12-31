module

public import OAI.NumberTheory.Langlands.AG.Higher.Weight

/-!
# Weight calculations along fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology TopologicalSpace
open scoped RatTopology

variable {k : Type} [Field k] {X Y : Space k}
    {S T : Set X.Pt} {s t : Set X.BasePts}

lemma lift_unwt {d : WithBot ℤ} (hd : 0 ≤ d) :
    ∃ d' : WithBot ℕ∞, d' ≠ ⊤ ∧ unwt d' = d := by
  lift d to ℤ using (WithBot.bot_lt_coe (a:=0)).trans_le hd |>.ne'
  have h := WithBot.coe_le_coe.mp hd
  lift d to ℕ using h
  exact ⟨d, fun e => ENat.natCast_ne_top d (WithBot.coe_eq_coe.mp e), rfl⟩

lemma unwt_add_mono {a b c : WithBot ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    (unwt a + unwt b ≤ unwt c ↔ a + b ≤ c) ∧
    (unwt c ≤ unwt a + unwt b ↔ c ≤ a + b) := by
  have hn : a + b ≠ ⊤ := by
    cases a <;> cases b <;> simp
    rename_i a b
    rw [←WithBot.coe_add]
    intro e
    have := WithBot.coe_eq_coe.mp e
    cases a <;> cases b <;> contradiction
  rw [← unwt_add ha hb, unwt_le hn hc, unwt_le hc hn]; simp

variable [BM (Space k)] [PlotAPI k] [Good X] [Good Y]

lemma wt_fiber_tr (f : X ⟶ Y) (h : IsConstructible S) (y : Y.BasePts) :
    wt (tr S ∩ f.app ⁻¹' {y}) = unwt (dimSet (S ∩ ptMap f ⁻¹' {ratPt y})) := by
  rw [← tr_singleton, ← tr_pre]
  exact wt_tr (S:=S ∩ ptMap f ⁻¹' {ratPt y}) (h.inter ((PlotAPI.rat_closed _).cstr.pre_noeth (continuous_ptMap f)))

lemma fiber_upper (f : X ⟶ Y) (h : IsConstructible s) (d : WithBot ℤ)
    (bound : ∀ y ∈ f.app '' s, wt (s ∩ f.app ⁻¹' {y}) ≤ d) :
    wt s ≤ wt (f.app '' s) + d := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  have hd : 0 ≤ d := le_trans (b := wt (s ∩ f.app ⁻¹' {f.app x}))
    (wt_nonneg ⟨x,hx,rfl⟩) (bound _ ⟨x,hx,rfl⟩)
  obtain ⟨d,hd',rfl⟩ := lift_unwt hd
  rw [← tr_coat h, ← tr_image f (coat_c _)] at bound ⊢
  rw [wt_tr (coat_c _), wt_tr (PlotAPI.image f (coat_c _))]
  refine (unwt_add_mono (dim_ne_top (ptMap f '' coat s)) hd' (dim_ne_top (coat s))).2.mpr ?_
  apply PlotAPI.upper f (coat_c _)
  intro y hy hc
  obtain ⟨y,e⟩ := PlotAPI.enough hc.cstr (Set.singleton_nonempty y)
  obtain rfl := (e : ratPt y = _)
  apply (unwt_le (dim_ne_top _) hd').mp
  rw [← wt_fiber_tr f (coat_c _)]
  exact bound _ hy

lemma fiber_lower (f : X ⟶ Y) (h : IsConstructible s) (d : WithBot ℤ)
    (bound : ∀ y ∈ f.app '' s, d ≤ wt (s ∩ f.app ⁻¹' {y})) :
    wt (f.app '' s) + d ≤ wt s := by
  obtain ⟨e,he',eq⟩ := lift_unwt (le_max_left 0 d)
  have bound' : ∀ y ∈ f.app '' s, unwt e ≤ wt (s ∩ f.app ⁻¹' {y}) := by
    rintro y ⟨x,hx,rfl⟩
    rw [eq]
    exact max_le (wt_nonneg ⟨x,hx,rfl⟩) (bound _ ⟨x,hx,rfl⟩)
  refine le_trans (b := wt (f.app '' s) + unwt e)
    (add_le_add le_rfl (eq.symm ▸ le_max_right _ d)) ?_
  rw [← tr_coat h, ← tr_image f (coat_c _)] at bound' ⊢
  rw [wt_tr (coat_c _), wt_tr (PlotAPI.image f (coat_c _))]
  refine (unwt_add_mono (dim_ne_top (ptMap f '' coat s)) he' (dim_ne_top (coat s))).1.mpr ?_
  apply PlotAPI.lower f (coat_c _)
  intro y hy hc
  obtain ⟨y,p⟩ := PlotAPI.enough hc.cstr (Set.singleton_nonempty y)
  obtain rfl := (p : ratPt y = _)
  apply (unwt_le he' (dim_ne_top _)).mp
  rw [← wt_fiber_tr f (coat_c _)]
  exact bound' _ hy

lemma c_level (f : X ⟶ Y) (h : IsConstructible s) (P : WithBot ℤ → Prop) :
    IsConstructible { y | P (wt (s ∩ f.app ⁻¹' {y}))} := by
  rw [← tr_coat h]
  obtain ⟨T,c,e⟩ := PlotAPI.levels f (coat_c s) (P ∘ unwt)
  convert tc c using 1
  ext y
  rw [Set.mem_ofPred_eq, wt_fiber_tr _ (coat_c _)]
  exact (e _ (PlotAPI.rat_closed y)).symm

lemma fiber_count (f : X ⟶ Y) (h : IsConstructible s) (d : WithBot ℤ)
    (bound : ∀ y ∈ f.app '' s, wt (s ∩ f.app ⁻¹' {y}) = d) :
    wt s = wt (f.app '' s) + d :=
  (fiber_upper f h d fun _ hy => (bound _ hy).le).antisymm
    (fiber_lower f h d fun _ hy => (bound _ hy).ge)

lemma wt_inj (f : X ⟶ Y) (h : IsConstructible s) (hf : Set.InjOn f.app s) :
    wt (f.app '' s) = wt s := by
  refine (add_zero _).symm.trans (fiber_count f h 0 ?_).symm
  rintro y ⟨x,hx,rfl⟩
  rw [show s ∩ f.app ⁻¹' {f.app x} = {x} from Set.ext fun z =>
      ⟨fun h => hf h.1 hx h.2, by rintro rfl; exact ⟨hx,rfl⟩⟩,
    wt_singleton]

lemma wt_bij (f : X ⟶ Y) (h : IsConstructible s) {u} (hf : Set.BijOn f.app s u) :
    wt s = wt u := by rw [← hf.image_eq]; exact (wt_inj f h hf.injOn).symm

lemma wt_image (f : X ⟶ Y) (s : Set X.BasePts) :
    wt (f.app '' s) ≤ wt s := by
  rw [← wt_closure s]
  refine (wt_mono (Set.image_mono subset_closure)).trans ?_
  exact (add_zero _).symm.le.trans (fiber_lower f isClosed_closure.cstr 0 <| by
    rintro y ⟨x,hx,rfl⟩; exact wt_nonneg ⟨x,hx,rfl⟩)

lemma Thin.image {i} (f : X ⟶ Y) (h : Thin s i) : Thin (f.app '' s) i :=
  (wt_image f s).trans h

lemma thin_fiber {i a b : ℤ} (f : X ⟶ Y) (h : IsConstructible s)
    (h₁ : Thin (f.app '' s) a) (h₂ : ∀ y ∈ f.app '' s, Thin (s ∩ f.app ⁻¹' {y}) b)
    (hi : a+b ≤ i) : Thin s i := by
  refine (fiber_upper f h _ h₂).trans <| (add_le_add h₁ le_rfl).trans ?_
  rw [←WithBot.coe_add]
  exact WithBot.coe_le_coe.mpr hi

variable {D : Set (X ×ₛ Y).BasePts}

def part (D : Set (X ×ₛ Y).BasePts) (x : X.BasePts) : Set Y.BasePts :=
  {y | (x,y) ∈ D}

omit [BM (Space k)] [PlotAPI k] [Good X] [Good Y] in
lemma shift (x : X.BasePts) :
    part D x = (prod.lift (baseConst Y x) (𝟙 Y)).app ⁻¹' D := by
  ext y; simp [part]; rfl

omit [Good X] in
lemma c_part (h : IsConstructible D) (x : X.BasePts) :
    IsConstructible (part D x) := by rw [shift]; exact c_pre _ h

lemma wt_part (h : IsConstructible D) (x : X.BasePts) :
    wt (D ∩ prod.fst.app ⁻¹' {x}) = wt (part D x) := by
  refine wt_bij prod.snd (h.inter <| c_pre _ isClosed_singleton.cstr) ?_
  refine ⟨?_, ?_, fun y hy => ⟨(x,y), ⟨hy,rfl⟩, rfl⟩⟩
  · rintro ⟨x',y⟩ ⟨hx,e⟩
    obtain rfl : x' = x := e; exact hx
  · rintro z ⟨-,hz⟩ w ⟨-,hw⟩ e
    exact Prod.ext ((show z.1 = x from hz).trans (show w.1 = x from hw).symm) e

variable {u : Set Y.BasePts}

lemma wt_cross (hs : IsConstructible s) (hu : IsConstructible u) :
    wt (cross s u) = wt s + wt u := by
  rcases u.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · have : cross s (∅ : Set Y.BasePts) = ∅ := Set.prod_empty
    rw [this, wt_empty, wt_empty, WithBot.add_bot]
  have e : prod.fst.app '' cross s u = s := Set.ext fun x =>
    ⟨by rintro ⟨z,h,rfl⟩; exact h.1, fun hx => ⟨(x,y),⟨hx,hy⟩,rfl⟩⟩
  refine (fiber_count prod.fst (c_cross hs hu) (wt u) ?_).trans (by rw [e])
  rintro x ⟨z,h,rfl⟩
  rw [wt_part (c_cross hs hu)]
  congr 1
  exact Set.ext fun _ => ⟨fun t => t.2, fun t => ⟨h.1,t⟩⟩

lemma Thin.cross {a b} (ha : Thin s a) (hb : Thin u b) :
    Thin (cross s u) (a+b) := by
  rw [Thin, WithBot.coe_add]
  refine (wt_mono (show Higher.cross s u ⊆ Higher.cross (closure s) (closure u)
    from Set.prod_mono subset_closure subset_closure)).trans ?_
  rw [wt_cross isClosed_closure.cstr isClosed_closure.cstr,
    wt_closure, wt_closure]
  exact add_le_add ha hb
