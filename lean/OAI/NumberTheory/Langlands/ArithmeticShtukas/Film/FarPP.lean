module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Pair.PathJunction
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Far
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.HasAttain
import OAI.NumberTheory.Langlands.BL.BLInterval

/-! Late jumps are stable under PP by long-window approximation. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
  {X Y : N} {s : Soundcheck p S F}

namespace Film

open Filter Soundcheck

variable {f : Film p S F} [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}]
    {x : S.pred X} {y : S.pred Y}

lemma Late.pp (hx : f.Late x) (hy : f.Late y) (vS : s.Valid) (h : s.Shows f) (a : Mor X Y) :
    f.Late (S.map a x ⊔ y) ∧ f.Late (x ⊓ S.pre a y) := by
  let P : Pair s X Y := ⟨vS,a,x,y,_,_,h x,h y⟩
  obtain ⟨r,e,-,l⟩ := P.ratio
  have plus z : f.genCut z (S.map a x ⊔ y) = (P.j z).plus := by
    rw [genCut,Still.genCut,RawPP.Hom.app_sup,RawPP.Hom.app_map]; rfl
  have minus z : f.genCut z (x ⊓ S.pre a y) = (P.j z).minus := by
    rw [genCut,Still.genCut,RawPP.Hom.app_inf,RawPP.Hom.app_pre]; rfl
  have split {u v : ℝ → Prop} : (∃ R, u R ∧ v R) → (∃ R, u R) ∧ (∃ R, v R) :=
    fun ⟨R,hu,hv⟩ => ⟨⟨R,hu⟩,⟨R,hv⟩⟩
  refine forall_and.mp fun ε => forall_and.mp fun p => split ?_
  have q : 0 < ε/4 := by positivity
  obtain ⟨R,hR⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds q))
  obtain ⟨L,hL⟩ := hx _ q
  obtain ⟨T,hT⟩ := hy _ q
  refine ⟨max (max L T) R, forall_and.mp fun z => forall_and.mp fun z' =>
    forall_and.mp fun d => forall_and.mp fun k => ?_⟩
  have ex := hL (k.mono (le_max_of_le_left (le_max_left ..)))
  have ey := hT (k.mono (le_max_of_le_left (le_max_right ..)))
  have small u (hu : Good u) (same : Cyc.v z = Cyc.v u) : (P.j u).loss d * d ≤ ε/4*d := by
    have le := (k.mono (le_max_right ..)).late
    rw [same, ← le_div_iff₀ hu.vpos] at le
    have g := e u hu _ (div_pos k.pos hu.vpos).le
    rw [div_mul_cancel₀ _ hu.vpos.ne'] at g
    rw [g]
    exact mul_le_mul_of_nonneg_right (hR _ le).le k.pos.le
  have close {E : Type} [MetricSpace E] (u u' : E) {t t' : E}
      (m : dist u u' ≤ ε/4*d + ε/4*d)
      (i : dist t u = (P.j z).loss d*d) (j : dist t' u' = (P.j z').loss d*d) :
      dist t t' ≤ ε*d := by
    apply (dist_triangle4 _ u u' _).trans
    rw [i, dist_comm u', j]
    linarith [small z k.good rfl, small z' k.good' k.same]
  have ej : dist ((P.j z).join d) ((P.j z').join d) ≤ ε/4*d + ε/4*d := by
    refine (le_add_of_nonneg_right dist_nonneg).trans ((dist_sup_add_dist_inf ..).trans ?_)
    exact add_le_add ((Mor.dist_push_le ..).trans ex) ey
  have em : dist ((P.j z).meet d) ((P.j z').meet d) ≤ ε/4*d + ε/4*d := by
    refine (le_add_of_nonneg_left dist_nonneg).trans ((dist_sup_add_dist_inf ..).trans ?_)
    exact add_le_add ex ((Mor.dist_pull_le ..).trans ey)
  have pj u : dist (f.cut u d (S.map a x ⊔ y)) ((P.j u).join d) = (P.j u).loss d*d := by
    rw [← (P.j u).error_plus k.pos, ← plus]
    rfl
  have pm u : dist (f.cut u d (x ⊓ S.pre a y)) ((P.j u).meet d) = (P.j u).loss d*d := by
    rw [← (P.j u).error_minus k.pos, ← minus]
    rfl
  exact ⟨close _ _ ej (pj _) (pj _),close _ _ em (pm _) (pm _)⟩

section
omit [Rack.NatTransferWorks.{0,0}]
open BF

lemma dist_cut_cyl (f : Film p S F) (vS : s.Valid)
    (x : S.pred X) (Y : N) (z z') {d} (hd : 0 ≤ d) :
    dist (f.cut z d (S.ten.cyl Y x)) (f.cut z' d (S.ten.cyl Y x)) =
      S.mass Y * dist (f.cut z d x) (f.cut z' d x) := by
  have c z : BL.ofSb (f.cut z d (S.ten.cyl Y x)) = latCyl F Y (BL.ofSb (f.cut z d x)) := by
    rw [cut,Still.cut,Still.genCut,(f.view z).app_cyl]
    exact lamp_cyl F hd Y (f.genCut z x)
  rw [dist_eq_rdist, ← BL.rdist_ofSb hd, c,c, dist_eq_rdist, ← BL.rdist_ofSb hd,
    ← vS.length, ← Mixer.Tuneful.rdist_tensor_left _ _ (BL.base (F Y))]
  simp only [latCyl,rdist,BL.gap_eq_bGap,bGap_act]

lemma Late.cyl (h : f.Late x) (vS : s.Valid) (Y : N) : f.Late (S.ten.cyl Y x) := by
  intro ε p
  have m : 0 < S.mass Y + 1 := by linarith [S.mass_nonneg Y]
  obtain ⟨R,k⟩ := h _ (div_pos p m)
  refine ⟨R,fun z z' d g => ?_⟩
  rw [dist_cut_cyl f vS _ _ _ _ g.pos.le]
  apply (mul_le_mul (le_add_of_nonneg_right zero_le_one) (k g) dist_nonneg m.le).trans_eq
  rw [← mul_assoc, mul_div_cancel₀ _ m.ne']

lemma Late.of_cyl (h : f.Late (S.ten.cyl Y x)) (vS : s.Valid) (pos : 0 < S.mass Y) : f.Late x := by
  intro ε p
  obtain ⟨R,k⟩ := h _ (mul_pos pos p)
  refine ⟨R,fun z z' d g => (mul_le_mul_iff_right₀ pos).mp ?_⟩
  rw [← dist_cut_cyl f vS _ _ _ _ g.pos.le, ← mul_assoc]
  exact k g

end

omit [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] [LMS.CompletionTheory.{0}] in
lemma Late.top : f.Late (⊤ : S.pred X) :=
  .static (fun _ _ _ _ => by simp [genCut,Still.genCut])

omit [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] [LMS.CompletionTheory.{0}] in
lemma Late.bot : f.Late (⊥ : S.pred X) :=
  .static (fun _ _ _ _ => by simp [genCut,Still.genCut])

@[expose] def lates (vS : s.Valid) (h : s.Shows f) : S.Sub where
  mem x := f.Late x
  top := Late.top
  bot := Late.bot
  sup a b := by simpa using (Late.pp a b vS h (aid _)).1
  inf a b := by simpa using (Late.pp a b vS h (aid _)).2
  map g _ a := by simpa using (Late.pp a Late.bot vS h g).1
  pre g _ b := by simpa using (Late.pp Late.top b vS h g).2
  cyl _ _ _ a := Late.cyl a vS _

lemma lates_attain (vS : s.Valid) (h : s.Shows f) (b : S.Buffer) :
    (lates vS h).AttainClosed := by
  intro X x k
  obtain ⟨Y,pos,t⟩ := k.one_buffer b
  refine Late.of_cyl (Late.of_approx fun ε he => ?_) vS pos
  simpa only [dist_comm (S.ten.cyl Y x)] using! t ε he

end Film
end OAI.NumberTheory.Langlands.ArithmeticShtukas
