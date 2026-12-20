module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Spec
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Trial
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Coord

/-! Column presentation for trial scores. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open Sheet SectCode C11EC OAI.NumberTheory.HeckeWeil.AR
open Ob Hom

variable {C : Sheet} [C.Linear KB] {V : C.Ob}
  {I Λ : Type} (g : Grid V I Λ)

section
variable {J : Type} [Fintype J]

private abbrev columns (V : C.Ob) (J : Type) [Finite J] : V.Col :=
  ⟨J, V.colsStack J, fun _ ↦ rfl⟩

private lemma entries [DecidableEq J]
    (M : Matrix J J (GridBase I Λ → KB)) (hm : IsUnit M)
    {T} (x : T → I → Γ) (e : J → T) :
    let f := returns (fun t ↦ g.σ (x t)) e ⊚ₜ V.opM (M.map g.B)
    f.arr.Iso → (g.GridEntries (columns V J) f.arr ∧
      g.GridEntries (columns V J) f.arr.inv) := by
  intro f hf
  constructor
  · intro (i : J) (j : J)
    refine ⟨x (e i), M i j, ?_⟩
    change (V.cproj i ⊚ₜ f ⊚ₜ V.cinc j).arr = _
    dsimp only [f]
    rw [comp_assoc, ← comp_assoc, cproj_returns, comp_assoc, cproj_opM_cinc]
    rfl
  · obtain ⟨N,hl,-⟩ := isUnit_iff_exists.mp hm
    intro (i : J) (j : J)
    let a := -(x (e j))
    have eq : f.arr.inv ⊚ (V.cinc j).arr =
        (V.opM (N.map g.B) ⊚ₜ (V.cinc j ⊚ₜ g.σ a)).arr := by
      apply hf.mono.cancel (by wt) (by wt)
      rw [← Arr.comp_assoc, hf.comp_inv, Arr.id_comp (by wt), ← arr_comp]
      dsimp only [f]
      rw [comp_assoc, ← comp_assoc (g := V.opM (N.map g.B)),
        ← opM_mul, ← Matrix.map_mul, hl, Matrix.map_one _ (map_zero g.B) (map_one g.B),
        opM_one, one_comp]
      have dj : returns (fun t ↦ g.σ (x t)) e ⊚ₜ V.cinc j = V.cinc j ⊚ₜ g.σ (x (e j)) :=
        Hom.ext ((V.colsStack J).diag_inc (V.colsStack J) (fun i ↦ (g.σ (x (e i))).on) j)
      rw [← comp_assoc, dj, comp_assoc, ← mul_def, g.σ_mul_neg, comp_one]
    refine ⟨a, fun w ↦ N i j (w.1, w.2 + a), ?_⟩
    change (V.cproj i).arr ⊚ f.arr.inv ⊚ (V.cinc j).arr = _
    rw [eq, ← arr_comp, ← comp_assoc _ (V.cinc j), ← comp_assoc,
      cproj_opM_cinc, Matrix.map_apply, ← mul_def, g.B_mul_σ]

end

variable [C.Length] [C.Complete] [C.Reg] [Fintype I] [Fintype Λ] [CodeFacts]
  {A : Atlas I Λ} {x : I → ℤ}

lemma Trial.presentation (T : Trial A x) :
    ∃ (h : ℕ) (c : V.Col) (_ : Nonempty c.I) (X : c.total.Lat),
      g.EvalShape A x h c X ∧
      ∀ Y : V.Lat, T.score g Y = len (c.rep Y ⊓ X) - h * len Y := by
  classical
  let e : T.J → Γ := Subtype.val
  let s := g.sec A x T.H
  let c := columns V T.J
  have re : Set.range e = T.J := Subtype.range_val
  have hd : Separates (A.curveCode x 0 T.H.L) (Set.range e) := by
    rw [re]; exact A.curve_separates x 0 T.H.isTwist T.large
  have h := g.sec_model A x T.H
  refold_let s at h
  have hz := Int.toNat_of_nonneg T.nonneg
  refine ⟨T.H.deg.toNat,c,T.ne.to_subtype,⟨(s.evs e).im, (s.evs e).im_le_full⟩, ?_, ?_⟩
  case refine_2 =>
    intro Y
    change len (s.via _ _) - _ = len ((V.colsStack _).box (fun _ ↦ Y.val) ⊓ (s.evs e).im) - _
    rw [← re, via_range, ← (h.mono_evs hd).len_map (by wt), map_evs_tests, inf_comm]
    congr 2
    exact_mod_cast hz.symm
  have hex (i) : ∃ S : Finset T.J, (S.card : ℤ) = T.H.deg + A.width i x := by
    have hle : (T.H.deg + A.width i x).toNat ≤ (Finset.univ : Finset T.J).card := by
      simpa using (T.large i).le
    obtain ⟨S,-,hs⟩ := Finset.exists_subset_card_eq hle
    exact ⟨S, by rw [hs, Int.toNat_of_nonneg (T.rich i).le]⟩
  choose S hS using hex
  have hdims w : Module.finrank KB (A.curveCode x 0 T.H.L w) = (S w.1).card := by
    apply Int.ofNat_inj.mp
    rw [hS]
    exact_mod_cast A.curve_finrank x 0 T.H.isTwist T.rich w
  obtain ⟨M,mu,img⟩ := h.im_evs (fun w ↦ S w.1) hd hdims
  let f := returns (g.curveReturn x 0) e ⊚ₜ V.opM (M.map g.B)
  have hi : f.arr.Iso := by
    have im : (V.opMat (M.map g.B)).Iso :=
      (V.iso_opMat_iff_isUnit _).mpr (mu.map g.B.mapMatrix)
    exact (h.iso_returns e).comp im
      ((V.opMat_on _).tgt.trans (returns (g.curveReturn x 0) e).on.src.symm)
  have hh := entries g M mu (pathT 0 x) e hi
  exact ⟨S,f.arr,fun i ↦ by rw [hz]; exact hS i, f.on, hi, hh.1, hh.2, img⟩

theorem trial_scores (T : ∀ x, ℕ → Trial A x)
    (h : ∀ x, Trial.Seq g A x (T x)) :
    g.SurfaceScores A (fun x n ↦ (T x n).score g) where
  anti x _ _ _ _ hmn := (h x).anti hmn _
  endpoint x n := (T x n).endpoint g
  hypograph x _ hY _ := (lower_iff hY).symm.trans (h x).lower
  bot x n := (T x n).bot g
  lipschitz x _ :=
    (g.pay_lip A x _ _).imp fun _ hl ↦ hl.lipschitzOnWith
  presentation x n := (T x n).presentation g

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
