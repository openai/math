module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift.Weigh
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Integrality
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.EC.AG.PB
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.StackMaps
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op

open AG C11EC Sheet Lift

variable {I : Type} [Fintype I] [DecidableEq I]
variable {C : Sheet} [C.Linear KB] [C.Ab] {W : C.Ob} {S : Shell C}
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {P : Op W (mp I)} {c : (I → ℝ) → Chart S ℝ} {q : S.Shapes} {F : S.F}
variable {U : Bundle (mp I) ι} {V : Bundle (mp I) κ}
variable {f : Matrix κ ι (mp I).Fn}

namespace Liftable

/-- The realized metrics: quotients of models. -/
inductive Realizes (h : P.Liftable c q F) (z : I → ℝ) (a : Stage P U) (M : S.F) : Prop where
  | of {μ : Type} [Fintype μ] [DecidableEq μ] {T : Bundle (mp I) μ}
      (s : Stage P T) (A : Embed T) {p : Matrix ι μ (mp I).Fn}
      (mem : p ∈ T.hom U) (epi : Mat.SplitEpi p)
      (tight : (c z).Tight (h.met s A) M (s.arr a p))

variable (h : P.Liftable c q F) (z : I → ℝ)

theorem realizes_met (a : Stage P U) (A : Embed U) : h.Realizes z a (h.met a A) := by
  refine .of a A U.one_mem (.of_unit isUnit_one) ?_
  rw [a.one, ← h.eta_met a A]
  exact ((h.law z).isom_id (h.ok_met a A)).toTight

theorem realizes_obj [AmpleFacts] (a : Stage P U) :
    h.Realizes z a (P.obj q F a.s U a.mat) := by
  have hd := (AmpleFacts.presentable I).core U
  exact .of (base P _) ⟨_,_,hd.model.mem,hd.model.mono⟩ hd.mem hd.epi
    ((h.rational z).tight_objWith (h.law z) (h.full z) a.part a.frame hd)

variable {h z} {a : Stage P U} {b : Stage P V} {M N : S.F}

theorem Realizes.eta (ha : h.Realizes z a M) : S.η M = a.ob := by
  cases ha with | of _ _ _ _ ht => exact ht.on.tgt.symm

variable [AmpleFacts]

def Receives (h : P.Liftable c q F) (z : I → ℝ) (b : Stage P V) (N : S.F)
    (U : Bundle (mp I) ι) : Prop :=
  ∀ (a : Stage P U) (A : Embed U), ∀ f ∈ U.hom V,
    (c z).Integral (h.met a A) N (a.arr b f)

theorem Receives.double (hr : h.Receives z b N U) (A : Embed U) :
    h.Receives z b N (U.biprod U) := by
  intro d D g hg
  obtain ⟨h₁,h₂⟩ := Bundle.mem_biprod_left.mp hg
  have e : g = g.toCols₁ * Matrix.fromCols 1 0 + g.toCols₂ * Matrix.fromCols 0 1 := by
    rw [Matrix.mul_fromCols, Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_zero, Matrix.mul_zero]
    refine Matrix.ext fun i j => ?_
    cases j <;> simp
  let a := base P U
  rw [e, d.add b (Bundle.mul_mem h₁ (U.fst_mem U)) (Bundle.mul_mem h₂ (U.snd_mem U)),
    d.mul a b (U.fst_mem U) h₁, d.mul a b (U.snd_mem U) h₂]
  exact ((hr a A _ h₁).comp (h.law z) (h.integral z d a D A (U.fst_mem U))).add (h.law z)
    ((hr a A _ h₂).comp (h.law z) (h.integral z d a D A (U.snd_mem U)))

theorem Receives.step (n : ℕ) (i : I)
    (hr : h.Receives z b N (U.twist (-L n (e i)))) :
    h.Receives z b N U := by
  intro a A f hf
  obtain ⟨B,p,hp,ep,ht⟩ := h.pencil z a A n i
  apply (ht.integral_pre (h.law z) (Stage.epi _ _ hp ep) (h.eta_met a A).symm).mp
  rw [← Stage.mul _ _ _ hp hf]
  exact hr.double B _ _ _ (Bundle.mul_mem hf hp)

theorem Receives.iter (n : ℕ) (t : Finset I)
    (hr : h.Receives z b N (U.twist (-(∑ i ∈ t, L n (e i))))) :
    h.Receives z b N U := by
  induction t using Finset.induction_on with
  | empty => rwa [Finset.sum_empty, neg_zero, Bundle.twist_zero] at hr
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, neg_add_rev, ← Bundle.twist_twist] at hr
    exact ih (hr.step n i)

theorem Realizes.receives (hb : h.Realizes z b N) : h.Receives z b N U := by
  cases hb with
  | @of μ _ _ T s A p hp ep ht =>
    obtain ⟨n,hn⟩ := (AmpleFacts.lift axis U hp ep).exists
    apply Receives.iter n Finset.univ
    rw [show (∑ i : I, L n (e i)) = n • boxL axis by
      simp only [L, curveL, Line.pull_nsmul, e, row_axis, boxL, Finset.smul_sum]]
    intro a D f hf
    obtain ⟨g,hg,rfl⟩ := hn f hf
    rw [a.mul s b hg hp]
    exact ht.toIntegral.comp (h.law z) (h.integral z a s D A hg)

namespace Realizes

theorem integral (ha : h.Realizes z a M) (hb : h.Realizes z b N) (hf : f ∈ U.hom V) :
    (c z).Integral M N (a.arr b f) := by
  cases ha with
  | of s A hp ep ht =>
    apply (ht.integral_pre (h.law z) (s.epi a hp ep) ht.on.tgt).mp
    rw [← s.mul a b hp hf]
    exact hb.receives s A _ (Bundle.mul_mem hf hp)

theorem isom (ha : h.Realizes z a M) (hn : h.Realizes z a N) :
    (c z).Isom M N a.ob.id := by
  have i := ha.integral hn U.one_mem
  have j := hn.integral ha U.one_mem
  rw [a.one] at i j
  exact i.isom (h.law z) a.ob.iso_id (j.d_le (h.law z) a.ob.iso_id)

theorem tight_epi (ha : h.Realizes z a M) (hb : h.Realizes z b N)
    (hf : f ∈ U.hom V) (ef : Mat.SplitEpi f) :
    (c z).Tight M N (a.arr b f) := by
  cases ha with
  | of s A hp ep ht =>
    apply (ht.tight_pre (h.law z) (s.epi a hp ep) ht.on.tgt).mp
    rw [← s.mul a b hp hf]
    have i := hb.receives s A _ (Bundle.mul_mem hf hp)
    have t := (h.full z).range (h.law z) (s.epi b (Bundle.mul_mem hf hp) (ef.mul ep))
      i.on.src (i.ker (h.law z))
    exact t.change_tgt (h.law z) (isom (.of s A (Bundle.mul_mem hf hp) (ef.mul ep) t) hb)

omit [AmpleFacts] in
private theorem chain {G : Sheet} {R : Shell G} {d : Chart R ℝ} {A B D : R.F}
    {i p : G.Arr} (hc : d.Law) (hi : d.Tight A B i) (hp : d.Tight B D p) (he : p.ker ≤ i.im) :
    d.Tight A D (p ⊚ i) := by
  refine ⟨hp.toIntegral.comp hc hi.toIntegral, ?_⟩
  rw [Arr.ker_comp (hi.on.tgt.trans hp.on.src.symm), Arr.im_comp,
    hi.deg_comap hc (hp.ker hc) he, hp.deg_map hc (hi.im hc) he,
    add_assoc, add_sub_cancel, hi.deg_ker_im]

theorem tight_mono (ha : h.Realizes z a M) (hb : h.Realizes z b N)
    (hf : f ∈ U.hom V) (mf : Mat.SplitMono f) :
    (c z).Tight M N (a.arr b f) := by
  cases hb with
  | @of μ _ _ T s A p hp ep ht =>
    obtain ⟨n,Q,i,hi,j,hj,hpb⟩ := Bundle.exists_pb hp hf ep
    let d := base P Q
    let D := A.pre hi (hpb.mono mf)
    have tj := (h.realizes_met z d D).tight_epi ha hj (hpb.epi ep)
    apply (tj.tight_pre (h.law z) (d.epi a hj (hpb.epi ep)) ha.eta.symm).mp
    rw [← d.mul a b hj hf, ← hpb.comm, d.mul s b hi hp]
    apply chain (h.law z) (h.tight_mono z d s D A hi (hpb.mono mf)) ht
    obtain ⟨r,K,u,hu,he⟩ := Bundle.exists_ker hp ep
    obtain ⟨k,hk,rfl,_⟩ := Bundle.pb_ker hi hj hpb hu he
    rw [← ((base P K).exact s b hu hp he).eq, (base P K).mul d s hk hi, Arr.im_comp]
    exact Arr.map_le_im ..

end Realizes

variable (h z)

include h in
theorem isom_zero :
    (c z).Isom F (P.objL q F 0 1) W.id := by
  let U := Bundle.free (mp I) Unit
  let a : Stage P U := ⟨.single W, fun _ => rfl, 1, P.frame_one⟩
  rw [objL, Line.bundle_zero,
    show (Matrix.of fun _ _ => 1 : Matrix Unit Unit P.aff.Fn) = 1 by ext; simp]
  apply Realizes.isom _ (h.realizes_obj z a)
  let A := Embed.id (mp I) Unit
  refine .of a A U.one_mem (.of_unit isUnit_one) ?_
  let b := target P Unit
  have e : b.s.pr () ⊚ a.arr b 1 = a.arr a 1 := by
    have r : b.s.pr () ⊚ a.arr b 1 ⊚ a.ob.id = (P.mat a.mat a.mat 1 () ()).arr :=
      P.pr_arr_inc a.part b.part () ()
    rw [Arr.comp_id (a.src b), P.mat_one a.frame, Matrix.one_apply_eq] at r
    rw [a.one]
    exact r
  rw [← e]
  exact (((h.rational z).amp (h.law z) (h.full z) b.part).tight_pr (h.law z) ()).comp_epi
    (h.law z) (h.tight_met z a A) (a.epi b U.one_mem (.of_unit isUnit_one))

include h in
theorem good : P.Good (c z) q F where
  presentable := AmpleFacts.presentable I
  law := h.law z
  full := h.full z
  strict := h.strict
  ok := h.ok
  eta := h.eta
  isom_zero := h.isom_zero z
  integral hs ht he he' hf :=
    (h.realizes_obj z ⟨_,hs,_,he⟩).integral (h.realizes_obj z ⟨_,ht,_,he'⟩) hf
  tight hs ht he he' hf hor := by
    have ha := h.realizes_obj z ⟨_,hs,_,he⟩
    have hb := h.realizes_obj z ⟨_,ht,_,he'⟩
    exact hor.elim (ha.tight_mono hb hf) (ha.tight_epi hb hf)

end Liftable

public theorem liftService [AmpleFacts] : LiftService where
  good h z := h.good z

end OAI.NumberTheory.BSD.RADCOM.C11.Op
