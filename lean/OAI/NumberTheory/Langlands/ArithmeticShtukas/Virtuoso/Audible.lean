module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Tone
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AF.AFProdSb
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.Cyc.CycloBasic

/-!
# Propagation and lifting of through graphs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open scoped Ac

section

variable {N C : Ac} [Abel C] [Measured C] {X Y : N}

theorem graph_iff (G : AF N C) (S : Sb (G (bip X Y))) :
    (∃ m, G.graphSb m = S) ↔
    (rk S = len C (G X)) ∧ (G.map bip.fst).push S = ⊤ := by
  constructor
  · rintro ⟨m,rfl⟩
    refine ⟨G.len_graphSb (len C) _, ?_⟩
    rw [← G.graphOver_top, G.fst_push_graphOver]
  · rintro ⟨h,hf⟩
    rw [Sb.rk_eq] at h
    apply G.of_complement <;> rw [← G.pull_fst, Mor.pull_bot]
    · apply (len_faithful C).sb_eq_zero.mp
      have e := (len C).sb_push_add (G.map bip.fst) S
      rw [hf, Length.sb_top, h] at e
      exact add_left_cancel (e.trans (add_zero _).symm)
    · rw [← Mor.pull_push, hf, Mor.pull_top]

end

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {N : Ac.{0}} [Tensor N] {S : WireSys N} {F : TFun N (FB C)}
  {p : ℕ} [Fact p.Prime] {X Y : N}

open Cyc
variable (f : Film p S F)

local notation "ev" t:max => AF.seq F.toAF (win t)

/-- All windows are graphs here. -/
def Audible (x : S.pred (bip X Y)) (z : K p) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ m, (ev t).graphSb m = f.cut z t x

variable {f} {x : S.pred (bip X Y)} {z w : K p}

theorem Audible.all (h : Audible f x z) (t : ℝ) :
    ∃ m, (ev t).graphSb m = f.cut z t x := by
  rcases lt_or_ge 0 t with ht | ht
  · exact h t ht
  refine ⟨0, ?_⟩
  ext a
  have ha : a = 0 := el_win_of_nonpos (F (bip X Y)) ht a
  rw [ha]
  exact iff_of_true (Sb.zero_mem _) (Sb.zero_mem _)

theorem Audible.mor (h : Audible f x z) :
    ∃ m : Mor (F X) (F Y), ∀ t, (ev t).graphSb ((win t).map m) = f.cut z t x := by
  choose u hu using h.all
  refine ⟨FB.mkMor u ?_, hu⟩
  intro t t' ht
  let g : AT (ev t') (ev t) :=
    ⟨fun a => down (F a) ht, fun a => (down_nat (F.map a) ht).symm⟩
  refine (g.graphSb_inc _ _).mp ?_
  rw [hu, hu]
  exact (genRed_down (f.genCut z x) ht).le

variable [Subsingleton (Eval C)]

theorem Audible.rank (h : Audible f x z) : rk x = S.mass X := by
  have e := ((graph_iff _ _).mp (h 1 one_pos)).1
  change _ = len C (win 1 (F X)) at e
  rw [rk_cut _ _ zero_le_one, len_win f zero_le_one, one_mul, one_mul] at e
  exact e

theorem Chord.audible (h : Chord x) : Audible f x z := by
  intro t ht
  refine (graph_iff _ _).mpr ⟨?_, h.fst (tone f z ht)⟩
  rw [rk_cut _ _ ht.le, h.rank]
  exact (len_win f ht.le _).symm

theorem Audible.move (h : Audible f x z) (law : f.Law) (hz : Good z) (hw : Good w) :
    Audible f x w := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = s * v w :=
    ⟨_, div_pos ht hw.vpos, (div_mul_cancel₀ t hw.vpos.ne').symm⟩
  refine (graph_iff _ _).mpr ⟨?_, ?_⟩
  · rw [rk_cut _ _ ht.le, h.rank]
    exact (len_win f ht.le _).symm
  · have hs' := mul_pos hs hz.vpos
    have e := law hw hz s (.map bip.fst (.cut x))
    change rk (((ev (s * v w)).map bip.fst).push (f.cut w _ x)) / v w =
      rk (((ev (s * v z)).map bip.fst).push (f.cut z _ x)) / v z at e
    rw [((graph_iff _ _).mp (h _ hs')).2, Sb.rk_top] at e
    apply eq_of_le_of_rk_ge le_top
    apply le_of_eq
    rw [Sb.rk_top]
    apply (div_left_inj' hw.vpos.ne').mp
    rw [e]
    change len C (win _ (F X)) / v w = len C (win _ (F X)) / v z
    rw [len_win f ht.le, len_win f hs'.le]
    field_simp [hw.vpos.ne', hz.vpos.ne']

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
