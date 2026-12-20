module

public import OAI.NumberTheory.BSD.C04.LocalEval.Midpoint
public import OAI.NumberTheory.BSD.C07.Local.Residue.Defs
import OAI.NumberTheory.BSD.C07.Local.Residue.API
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Predicates in residue

Choose any arrow; the predicate means its kernel upon reduction.
Weights are limiting normalized evaluated lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place.Germ

open ShaFiniteness Stage Obj Function Filter BarePlace
open scoped Topology

/-- Limit of a sequence in units of the ticks. -/
def Has (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n => f n / tick n) atTop (𝓝 x)

namespace Has

variable {f g : ℕ → ℝ} {x y : ℝ}

theorem add (hf : Has f x) (hg : Has g y) :
    Has (fun n => f n + g n) (x + y) := by
  simpa only [Has, add_div] using Tendsto.add hf hg

theorem sub (hf : Has f x) (hg : Has g y) :
    Has (fun n => f n - g n) (x - y) := by
  simpa only [Has, sub_div] using Tendsto.sub hf hg

theorem congr (hf : Has f x) (h : ∀ n, f n = g n) : Has g x :=
  (funext h) ▸ hf

theorem zero : Has (fun _ => 0) 0 := by simp [Has]

theorem eq (hf : Has f x) (hg : Has g y) (h : ∀ n, f n = g n) : x = y :=
  tendsto_nhds_unique (hf.congr h) hg

theorem le (hf : Has f x) (hg : Has g y) (h : ∀ n, f n ≤ g n) : x ≤ y :=
  le_of_tendsto_of_tendsto' hf hg fun n =>
    div_le_div_of_nonneg_right (h n) (tick_pos n).le

theorem squeeze {f' : ℕ → ℝ} (hf : Has f x) (hf' : Has f' x)
    (h : ∀ n, f n ≤ g n) (h' : ∀ n, g n ≤ f' n) : Has g x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hf hf'
    (fun n => div_le_div_of_nonneg_right (h n) (tick_pos n).le)
    (fun n => div_le_div_of_nonneg_right (h' n) (tick_pos n).le)

end Has

section

variable {C D : Stage} (F : AddFun C D) {X Y Z : C.Obj}

private theorem mk_eq (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) (x : F.obj X) :
    F.prodIso Y Z (F.map (f.prod g) x) = (F.map f x, F.map g x) := by
  change (F.map (Obj.fst Y Z) (F.map _ x), F.map (Obj.snd Y Z) (F.map _ x)) = _
  rw [← Hom.comp_apply, ← Hom.comp_apply, ← F.map_comp, ← F.map_comp]
  rfl

theorem meet_kernel (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) :
    (F.map (f.prod g)).ker = (F.map f).ker ⊓ (F.map g).ker := by
  ext x
  change F.map (f.prod g) x = 0 ↔ F.map f x = 0 ∧ F.map g x = 0
  rw [← (F.prodIso Y Z).injective.eq_iff, mk_eq, map_zero]
  exact Prod.ext_iff

private theorem push_kernel [F.RExact] (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) :
    (F.map ((f.prod g).range.proj ∘ₒ inl Y Z)).ker =
      (F.map f).map (F.map g).ker := by
  rw [F.map_comp, Hom.ker_comp, ← (F.map_rexact (f.prod g).rexact_range).exact.range]
  ext y
  rw [Hom.mem_comap, Hom.mem_range, Hom.mem_map]
  change (∃ x, F.map (f.prod g) x = F.map (Y.id.prod 0) y) ↔
    ∃ x, F.map g x = 0 ∧ F.map f x = y
  apply exists_congr
  intro x
  rw [← (F.prodIso Y Z).injective.eq_iff, mk_eq, mk_eq, F.map_id, F.map_zero,
    Prod.mk.injEq]
  exact and_comm

variable {A B E : D.Obj}

theorem row_len (s : Slice D) [s.Law] (hb : s.ok B)
    {f : A ⟶ₒ B} {g : B ⟶ₒ E} (h : f.RExact g) :
    s.len f.range = s.wt B - s.wt E := by
  rw [h.exact.range]
  have e := s.len_map hb g ⊤
  rw [Hom.map_top, Hom.range_eq_top.mpr h.2, s.len_top (s.ok_surj hb g h.2),
    s.gap_eq, s.len_top hb, top_inf_eq] at e
  rw [e, sub_sub_cancel]

theorem ker_len (s : Slice D) [s.Law] (ha : s.ok A) (hb : s.ok B)
    {f : A ⟶ₒ B} {g : B ⟶ₒ E} (h : f.RExact g) :
    s.len f.ker = s.wt A - (s.wt B - s.wt E) := by
  rw [← row_len s hb h]
  have e := s.len_map ha f ⊤
  rw [Hom.map_top, s.gap_eq, s.len_top ha, top_inf_eq] at e
  rw [e, sub_sub_cancel]

end

variable {A : AC} [A.Tensor] {v : A.BarePlace} {ω : v.Eval}

def dens (ω : v.Eval) (X : A.C.Obj) : ℝ :=
  v.initDensity ω.slice.wt X 1

theorem tick_eq (n : ℕ) : tick n = halve 1 n := by
  simp [tick, halve]

abbrev R (v : A.BarePlace) (n : ℕ) : AddFun A.C A.C :=
  v.red (tick n)

theorem has_dens [EvalGap] [v.IsMonoidal] (ω : v.Eval) (X : A.C.Obj) :
    Has (fun n => ω.slice.wt ((R v n).obj X)) (dens ω X) := by
  simp only [Has, R, tick_eq]
  exact ω.baseLaw.tendsto_redDensity ω.midLaw.increasingDensity X zero_lt_one

/-- A predicate is represented by a kernel condition after reducing. -/
structure Test (ω : v.Eval) (X : A.C.Obj) where
  target : A.C.Obj
  f : X ⟶ₒ target

namespace Test

variable {X Y Z : A.C.Obj} (U V W : Test ω X)

def cut (n : ℕ) : ((R v n).obj X).Cut :=
  ((R v n).map U.f).ker

instance : Bot (Test ω X) := ⟨⟨_, X.id⟩⟩

instance : Top (Test ω X) := ⟨⟨X, 0⟩⟩

instance : Min (Test ω X) := ⟨fun U V => ⟨_, U.f.prod V.f⟩⟩

def pull (g : Y ⟶ₒ X) (U : Test ω X) : Test ω Y :=
  ⟨_, U.f ∘ₒ g⟩

def push (g : X ⟶ₒ Y) (U : Test ω X) : Test ω Y :=
  ⟨_, (g.prod U.f).range.proj ∘ₒ inl Y U.target⟩

@[simp] theorem cut_bot (n : ℕ) : (⊥ : Test ω X).cut n = ⊥ := by
  change ((R v n).map X.id).ker = _
  rw [AddFun.map_id]
  simp

@[simp] theorem cut_top (n : ℕ) : (⊤ : Test ω X).cut n = ⊤ := by
  change ((R v n).map (0 : X ⟶ₒ X)).ker = _
  simp

@[simp] theorem cut_inf (n : ℕ) : (U ⊓ V).cut n = U.cut n ⊓ V.cut n :=
  meet_kernel (R v n) U.f V.f

@[simp] theorem cut_pull (g : Y ⟶ₒ X) (n : ℕ) :
    (pull g U).cut n = ((R v n).map g).comap (U.cut n) := by
  change ((R v n).map (U.f ∘ₒ g)).ker = _
  rw [AddFun.map_comp, Hom.ker_comp, cut]

@[simp] theorem cut_push (g : X ⟶ₒ Y) (n : ℕ) :
    (push g U).cut n = ((R v n).map g).map (U.cut n) :=
  push_kernel (R v n) g U.f

def wt : ℝ :=
  dens ω X - (dens ω U.target - dens ω U.f.range.quot)

def dst (n : ℕ) : ℝ :=
  ω.slice.gap (U.cut n) (V.cut n)

theorem dst_nonneg (n : ℕ) : 0 ≤ U.dst V n :=
  ω.slice.gap_nonneg (v.isLocal_red _ _) _ _

instance : LE (Test ω X) :=
  ⟨fun U V => Has (U.dst V) 0⟩

variable {U V W}

theorem mk_le (h : ∀ n, U.cut n ≤ V.cut n) : U ≤ V :=
  Has.zero.congr fun n => (ω.slice.gap_of_le (h n)).symm

theorem aux_trans (h : Has (U.dst V) 0) (g : Has (V.dst W) 0) : U ≤ W := by
  have t := h.add g
  rw [zero_add] at t
  exact Has.zero.squeeze t (U.dst_nonneg W) fun n =>
    ω.slice.gap_triangle (v.isLocal_red _ _) _ _ _

instance : Preorder (Test ω X) where
  le_refl _ := mk_le fun _ => le_rfl
  le_trans _ _ _ := aux_trans

instance : BoundedOrder (Test ω X) where
  le_top _ := mk_le fun _ => by rw [cut_top]; exact le_top
  bot_le _ := mk_le fun _ => by rw [cut_bot]; exact bot_le

theorem le_inf : U ≤ V ⊓ W ↔ U ≤ V ∧ U ≤ W := by
  constructor
  · exact fun h => ⟨h.trans (mk_le fun n => (cut_inf V W n).le.trans inf_le_left),
      h.trans (mk_le fun n => (cut_inf V W n).le.trans inf_le_right)⟩
  · rintro ⟨h,g⟩
    have t := Has.add (f := U.dst V) (g := U.dst W) (x := 0) (y := 0) h g
    rw [zero_add] at t
    refine Has.zero.squeeze t (U.dst_nonneg (V ⊓ W)) fun n => ?_
    unfold dst
    rw [cut_inf]
    simpa only [inf_idem] using ω.slice.gap_inf_le (v.isLocal_red _ _)
      (U.cut n) (U.cut n) (V.cut n) (W.cut n)

theorem gc (f : X ⟶ₒ Y) : GaloisConnection (push (ω := ω) f) (pull f) := by
  intro U V
  change Has ((push f U).dst V) 0 ↔ Has (U.dst (pull f V)) 0
  have e : (push f U).dst V = U.dst (pull f V) := by
    funext n
    unfold dst
    rw [cut_push, cut_pull, ω.slice.gap_map (v.isLocal_red _ _)]
  rw [e]

theorem same (h : ∀ n, U.cut n = V.cut n) : U ≤ V ∧ V ≤ U :=
  ⟨mk_le fun n => (h n).le, mk_le fun n => (h n).ge⟩

theorem congr_le (h : ∀ n, V.cut n = W.cut n) : U ≤ V ↔ U ≤ W :=
  ⟨(·.trans (same h).1), (·.trans (same h).2)⟩

variable [EvalGap] [v.IsMonoidal] (U V)

theorem has_wt : Has (fun n => ω.slice.len (U.cut n)) U.wt := by
  apply ((has_dens ω X).sub
    ((has_dens ω U.target).sub (has_dens ω U.f.range.quot))).congr
  intro n
  exact (ker_len ω.slice (v.isLocal_red _ _) (v.isLocal_red _ _)
    ((R v n).map_rexact U.f.rexact_range)).symm

theorem wt_top : (⊤ : Test ω X).wt = dens ω X :=
  (has_wt _).eq (has_dens ω X) fun n => by
    rw [cut_top, ω.slice.len_top (v.isLocal_red _ _)]

theorem wt_bot : (⊥ : Test ω X).wt = 0 :=
  (has_wt _).eq Has.zero fun n => by rw [cut_bot, Slice.len_bot]

theorem wt_push (f : X ⟶ₒ Y) :
    (push f U).wt + (U ⊓ pull f ⊥).wt = U.wt := by
  apply ((has_wt _).add (has_wt _)).eq U.has_wt
  intro n
  rw [cut_push, cut_inf, cut_pull, cut_bot]
  exact ω.slice.rank (v.isLocal_red _ _) _ _

variable {U V}

theorem wt_mono (h : U ≤ V) : U.wt ≤ V.wt :=
  sub_nonpos.mp ((U.has_wt.sub V.has_wt).le (show Has (U.dst V) 0 from h)
    fun _ => ω.slice.sub_le_gap (v.isLocal_red _ _) _ _)

theorem le_iff_wt : U ≤ V ↔ U.wt = (U ⊓ V).wt := by
  have t : Has (U.dst V) (U.wt - (U ⊓ V).wt) :=
    (U.has_wt.sub (U ⊓ V).has_wt).congr fun n => by rw [cut_inf]; rfl
  rw [← sub_eq_zero]
  exact ⟨fun h => tendsto_nhds_unique t h, fun h => by rwa [h] at t⟩

theorem strict (h : U ≤ V) (e : U.wt = V.wt) : V ≤ U := by
  rw [le_iff_wt, ← e, le_iff_wt.mp h]
  exact (U ⊓ V).has_wt.eq (V ⊓ U).has_wt fun n => by rw [cut_inf, cut_inf, inf_comm]

end Test
end OAI.NumberTheory.BSD.AC.Place.Germ
