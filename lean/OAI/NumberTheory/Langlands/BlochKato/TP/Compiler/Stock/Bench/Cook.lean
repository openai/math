module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Recipe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Crown
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench.Elementary

/-!
# Paying rows for fixed recipes
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
open Binomial MPoly

variable {g : Speed} {ι R : Type} [CommRing R] (B : Bench g ι R)
   {f f' : Film} {X X' : Label} {u u' : ℝ}

def Cook (f : Film) (X : Label) (u : ℝ) : Prop :=
  B.shop.Earn (u*g.spend) ⊤ (B.row f X (u*g.degree) 0)

lemma prepared (h : Recipe f X u) (hb : env B.read X ≤ pad g.H) :
    B.Ready f X (u*g.degree) := by
  refine ⟨h.integral,h.raw,h.nonneg,hb.trans (pad_mono ?_),mul_nonneg h.size g.degree_pos.le⟩
  exact le_mul_of_one_le_left g.H_pos.le (by linarith only [g.N_one])

lemma cook_unit (h : Recipe f X 1) (hb : env B.read X ≤ pad g.H)
    (he : B.r.Particle B.D (B.v.write f 1) (env B.read (((1:ℚ):ℝ) • rawCost f))) :
    B.Cook f X 1 := by
  refine B.elementary (B.prepared h hb) g.H_pos.le hb zero_lt_one le_rfl B.match_one
    he ?_ ?_
  · rw [Rat.cast_one,one_mul,one_mul]
    linarith only [le_mul_of_one_le_left g.H_pos.le g.N_one,
      g.H_one, B.frame.tol_bound,g.spend_many]
  · rw [Rat.cast_one,one_mul,one_mul]
    linarith only [g.degree_deep]

lemma cook_mul (h : Recipe f X u) (h' : Recipe f' X' u')
    (hb : env B.read (X+X') ≤ pad g.H)
    (c : B.Cook f X u) (c' : B.Cook f' X' u') :
    B.Cook (f*f') (X+X') (u+u'+1) := by
  have ready := B.prepared (h.mul h') hb
  unfold Cook at c c' ⊢
  rw [add_mul (u+u') _ g.spend, add_mul u _ g.spend, one_mul g.spend]
  apply (c.combine c').trans
  apply Shop.Earn.mono _ (show (2:ℝ) ≤ g.spend by linarith only [g.spend_deep])
  refine issue_proxy (F := u*g.degree+u'*g.degree) ready zero_lt_one le_rfl B.match_one ?_ ?_
  · let P := B.row f X (u*g.degree) 0 ⊓ B.row f' X' (u'*g.degree) 0
    have p := proxy_in (P := P) h.integral B.match_one (fun _ _ h => h.1)
    have p' := proxy_in (P := P) h'.integral B.match_one (fun _ _ h => h.2)
    simpa only [add_zero] using p.mul p' h.integral h'.integral zero_le_one
  · rw [Rat.cast_one]
    linarith only [g.degree_deep]

lemma cook_add (h : Recipe f X u) (h' : Recipe f' X u')
    (hb : env B.read (X+arch 1) ≤ pad g.H)
    (hb' : env B.read X ≤ pad g.H)
    (c : B.Cook f X u) (c' : B.Cook f' X u') :
    B.Cook (f+f') (X+arch 1) (u+u'+1) := by
  let p : Plant B := ⟨f,f',h.integral,h'.integral,X,h.raw,h'.raw,hb',(u+u')*g.degree,
    mul_nonneg (add_nonneg h.size h'.size) g.degree_pos.le⟩
  have ready := B.prepared (h.add h') hb
  unfold Cook at c c' ⊢
  rw [add_mul (u+u'), one_mul] at ready
  rw [add_mul (u+u'), add_mul u _ g.spend, one_mul, add_mul (u+u'), one_mul]
  apply (c.combine c').trans
  apply ((p.add_row ready).plain.of ?_).imp
  · intro b W _ hp
    exact row_plain.mp hp
  · intro b W _ hp
    refine ⟨(row_plain (b := b)).mpr (row_mono le_rfl ?_ le_rfl hp.1),
      (row_plain (b := b)).mpr (row_mono le_rfl ?_ le_rfl hp.2)⟩
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h'.size) g.degree_pos.le
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h.size) g.degree_pos.le

public theorem cook (h : Recipe f X u) (hb : env B.read X ≤ pad g.H) :
    B.shop.Earn (u*g.spend) ⊤ (B.row f X (u*g.degree) 0) := by
  induction h with
  | scalar _ hc => exact B.cook_unit (.scalar _ hc) hb (B.v.scalar _ hc _ zero_lt_one)
  | axis j => exact B.cook_unit (.axis j) hb (B.v.marker j _ zero_lt_one)
  | mul h h' ih ih' =>
    refine B.cook_mul h h' hb (ih ?_) (ih' ?_)
    · exact (env_mono _ (le_add_of_nonneg_right h'.nonneg)).trans hb
    · exact (env_mono _ (le_add_of_nonneg_left h.nonneg)).trans hb
  | add h h' ih ih' =>
    have hb' := (env_mono _ (le_add_of_nonneg_right (arch_nonneg zero_le_one))).trans hb
    exact B.cook_add h h' hb hb' (ih hb') (ih' hb')
  | mono _ ha hu ih =>
    exact ((ih ((env_mono _ ha).trans hb)).imp (fun _ _ _ hp => row_mono ha
      (mul_le_mul_of_nonneg_right hu g.degree_pos.le) le_rfl hp)).mono
      (mul_le_mul_of_nonneg_right hu g.spend_pos.le)

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Bench
