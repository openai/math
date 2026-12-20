module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Align.Scene
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic

/-!
# Conditioning on a unary gauge label

From the pair gauge cocycle in the neutral category we obtain a
splitter (a unary gauge label). Its projectors extend on the frame
with a spectator: the witnessed identity solves the unary label as
a function of (the pair gauge, the spectator's unary label).
Thus we can cut the scene to the event where the unary gauge is in
a small set. In its square, the pair gauge is then confined to a
small neighborhood of the identity. Consequently its square pulses
are close to target.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet Arr Loop MeasureTheory Filter Topology
open scoped Quaternion

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Tensor] [C.Length]
  {F G P : Frame T C}

namespace Frame

variable {i j : Set Pos}

lemma Join.toTensor [T.BasicLaws] (h : Join i j F G P) {f}
    (e : P.Ent (i ∪ j) P f) :
    (F.tensor (G.obj 0)).Ent i (F.tensor (G.obj 0)) f := by
  have m : G.map 0 0 1 = (G.obj 0).id :=
    (h.right.ex (p:=∅) (by simp)).map_one Ok.zero
  have r : P.Ent i (F.tensor (G.obj 0)) (P.obj 0).id := by
    apply ent_strict
    · intro u hu; simpa using (h.obj hu .zero).symm
    · intro u v s hu hv hs
      have o : 1 ∈ T.H (0-0) := by simpa using Tower.one_mem (T:=T)
      simpa [m] using (h.map hu .zero hv .zero hs o).symm
    · intro x y u w hu; simpa using (h.sw_left w hu .zero).symm
  have a := (r.comp (e.mono Set.subset_union_left)).comp h.in_left
  rwa [id_comp e.on.tgt, comp_id e.on.src] at a

lemma extend_first [C.Ranked] [Laws T C] (r : F.Valid i)
    {L M N : Label (F.obj 0).End Gauge} (h : Label.IsProd L M N)
    (second : ∀ s, F.Ent i F (M.proj s)) (third : ∀ s, F.Ent i F (N.proj s)) (s) :
    F.Ent i F (L.proj s) := by
  obtain ⟨J,left,right,rfl⟩ := h.inv_right
  obtain ⟨t,e⟩ := J.event_map_mem (fun x => x.1 * x.2) s
  rw [Label.proj, ← e]
  refine J.event_induction_prod (fun x => F.Ent i F x.arr)
    ((Laws.closed_ent r r).preimage Ob.Hom.continuous_arr)
    (fun _ hx => Ent.id.sub hx) (fun _ _ hx hy => hx.comp hy) ?_ ?_ t
  · rw [left]; exact third
  · rw [right,Label.inv]
    intro u
    obtain ⟨v,eq⟩ := M.event_map_mem (·⁻¹) u
    rw [← eq]
    exact second v

end Frame
namespace Disintegration

open OAI.NumberTheory.BSD.RADCOM.SF.Frame

variable [C.Ranked] {D : Disintegration T C} {β : ℍ}

lemma pair_ent [T.BasicLaws] (sq : Square F P) (s) :
    (F.tensor (F.obj 0)).Ent (cloud {0}) (F.tensor (F.obj 0))
      ((D.pairLabel F P).proj s) := by
  rw [(D.pairLabel_same sq).proj_eq s, hue, Label.proj]
  obtain ⟨u,e⟩ := (D.label two P).event_map_mem (Sample.gauge two 0 1) s
  rw [← e]
  rw [← copy_zero F secondPerm]
  exact sq.toTensor (D.ent (c:=two) sq.ready u)

variable [C.Rectangle] [C.ProductLength] [Laws T C] {U : Label (F.obj 0).End Gauge}

lemma unary_ent [T.BasicLaws] (sq : Square F P)
    (sp : (D.pairLabel F P).Splits U) (s) :
    let A := F.obj 0
    (F.tensor A).Ent (cloud {0}) (F.tensor A) (U.proj s * A.id) := by
  dsimp only
  rw [← Label.proj_tensorRight]
  apply extend_first (sq.left.tensor _).valid sp (pair_ent sq) _ s
  suffices ∀ t, Ent (F.tensor (F.obj 0)) (cloud {0}) (F.tensor (F.obj 0))
      ((U.tensorLeft (F.obj 0)).proj t) from this
  intro t
  rw [Label.proj_tensorLeft]
  exact Ent.id.tensor (U.on_proj t)

open OAI.NumberTheory.HeckeWeil.AR

lemma split_scene (h : D.Scene {0} F β) {X : C.Ob} {e : C.Arr}
    (ent : (F.tensor X).Ent (cloud {0}) (F.tensor X) e)
    (idem : e ⊚ e = e) (one : len e = 1) :
    ∃ (G : Frame T C) (p : C.Arr), D.Scene {0} G β ∧
      (F.tensor X).Ent (cloud {0}) G p ∧ p.Epi ∧ p ⊚ e = p := by
  obtain ⟨G,i,p,r,u,v,pi,ip⟩ := D.split (h.ready.tensor X) ent idem
  have epi : p.Epi := Epi.of_comp (f:=i) (by simp [pi])
  have mono : i.Mono := Mono.of_comp (g:=p) (by simp [pi])
  refine ⟨G,p,⟨r,?_,h.inherit r v epi⟩,v,epi,?_⟩
  · rw [← ip, mono.len_comp (v.on.tgt.trans u.on.src.symm),
        epi.len_eq,v.on.tgt] at one
    exact one
  · rw [← ip,← comp_assoc,pi,id_comp v.on.tgt]

/-- Condition on a positive event of the unary gauge. -/
lemma condition [T.BasicLaws] [C.FullScale]
    (h : D.Scene {0} F β) (sq : Square F P) (sp : (D.pairLabel F P).Splits U)
    {B} (pos : 0 < len (U.proj B)) :
    ∃ (S : C.Ob) (G : Frame T C) (p : C.Arr), D.Scene {0} G β ∧
      (F.tensor S).Ent (cloud {0}) G p ∧ p.Epi ∧ p ⊚ (U.proj B * S.id) = p := by
  obtain ⟨X,hX⟩ := C.exists_rk_eq (inv_nonneg.mpr pos.le)
  refine ⟨F.obj 0 * X, split_scene h ?_ ?_ ?_⟩
  · rw [← tensor_tensor, Tensor.id_mul, ← mul_assoc]
    exact (unary_ent sq sp B).tensor ⟨rfl,rfl⟩
  · rw [← comp_mul_id (by simp), (U.isProj B).idem]
  · have r : (F.obj 0).rk = 1 := h.one
    rw [Arr.len_mul,Ob.len_id,Ob.rk_mul,r,hX,one_mul,mul_inv_cancel₀ pos.ne']

end Disintegration

omit [C.Linear KB] in
lemma double_event [C.Rectangle] [C.Ranked] [C.ProductLength] {A : C.Ob}
    {L : Label (A * A).End Gauge} {U : Label A.End Gauge} (sp : L.Splits U)
    {K B : Set Gauge} (k : MeasurableSet K) (b : MeasurableSet B)
    (inc : ∀ g ∈ B, ∀ h ∈ B, g⁻¹ * h ∈ K) :
    (U.proj B * U.proj B) ⊚ L.proj K = U.proj B * U.proj B := by
  obtain ⟨J,fst,rfl,mul⟩ := sp
  have eq : J.proj (Prod.fst ⁻¹' B ∩ (fun x => x.1*x.2) ⁻¹' B) =
      U.proj B * U.proj B := by
    rw [Label.proj_inter _ (measurable_fst b) (measurable_mul b),
        ← Label.proj_fst _ b, ← Label.proj_map _ measurable_mul b, fst,mul,
        Label.proj_tensorRight,Label.proj_tensorLeft,
        ← comp_mul_comp (by simp) (by simp)]
    simp
  rw [← eq, Label.proj_snd _ k,
      ← Label.proj_inter _ ((measurable_fst b).inter (measurable_mul b)) (measurable_snd k),
      Set.inter_eq_left.mpr]
  rintro ⟨g,h⟩ ⟨hg,hgh⟩
  simpa using inc g hg (g*h) hgh

section Weave
omit [C.Linear KB] [C.Length]

def doubleArrow (A S : C.Ob) (p : C.Arr) : C.Arr :=
  p * p ⊚ A.id * A.swap S * S.id

variable {A S : C.Ob} {p e : C.Arr}

lemma crossing (he : e :ₒ A ⟶ A) :
    A.id * A.swap S ⊚ e * e * S.id = e * S.id * e ⊚ A.id * A.swap S := by
  rw [mul_assoc e e, mul_assoc e S.id, ← comp_mul_comp,
      Ob.swap_nat_on he (show S.id :ₒ S ⟶ S from ⟨rfl,rfl⟩), id_comp he.tgt]
  symm
  rw [← comp_mul_comp, comp_id he.src]
  all_goals simp [he.src,he.tgt]

lemma cross (he : e :ₒ A ⟶ A) :
    A.id * A.swap S * S.id ⊚ e * e * (S*S).id =
      (e*S.id)*(e*S.id) ⊚ A.id * A.swap S * S.id := by
  rw [Tensor.id_mul, ← mul_assoc, ← comp_mul_id, crossing he, comp_mul_id,
      mul_assoc (e*S.id)]
  all_goals simp [he.src,he.tgt,mul_assoc]

lemma doubleArrow_absorb (he : e :ₒ A ⟶ A) (src : p.src = A*S) (h : p ⊚ e * S.id = p) :
    doubleArrow A S p ⊚ e * e * (S*S).id = doubleArrow A S p := by
  unfold doubleArrow
  rw [comp_assoc,cross he, ← comp_assoc, ← comp_mul_comp,h]
  all_goals simp [he.tgt,src]

lemma doubleArrow_epi [C.Rectangle] (epi : p.Epi) (src : p.src = A*S) :
    (doubleArrow A S p).Epi :=
  (epi.mul_of_rectangle epi).comp (Epi.mul_of_rectangle
    (Epi.mul_of_rectangle (by simp) (by simp)) (by simp)) (by simp [src,mul_assoc])

end Weave

omit [C.Linear KB] in
lemma concentrated [C.Rectangle] [C.Ranked] [C.ProductLength] {A S X : C.Ob}
    {L : Label (A * A).End Gauge} {M : Label X.End Gauge} {p : C.Arr}
    (comm : (L.tensorRight (S*S)).Intertwines M (doubleArrow A S p))
    (epi : p.Epi) (src : p.src = A*S)
    {e} (he : e :ₒ A ⟶ A) (h : p ⊚ e * S.id = p)
    {K} (k : MeasurableSet K) (g : e * e ⊚ L.proj K = e * e) :
    ∀ᵐ x ∂M.law, x ∈ K := by
  apply (M.cut_eq_full k).mp
  suffices M.proj K = X.id by simp [Label.cut,this]
  apply (doubleArrow_epi epi src).cancel (by simp [comm.on.tgt]) comm.on.tgt
  rw [← comm.comm,id_comp comm.on.tgt,Label.proj_tensorRight]
  have abs := doubleArrow_absorb he src h
  nth_rw 1 [← abs]
  rw [comp_assoc, ← comp_mul_id, g, abs]
  simp [he.src]

namespace Disintegration
open OAI.NumberTheory.BSD.RADCOM.SF.Frame OAI.NumberTheory.HeckeWeil.AR

variable [T.BasicLaws] [C.Rectangle] [C.Ranked] [C.ProductLength] [C.FullScale]
  [Laws T C] [JoinLaws T C]
  {D : Disintegration T C} {β : ℍ} {U : Label (F.obj 0).End Gauge}

lemma trap (h : D.Scene {0} F β) (sq : Square F P) (sp : (D.pairLabel F P).Splits U)
    {K B} (k : MeasurableSet K) (b : MeasurableSet B) (pos : 0 < len (U.proj B))
    (inc : ∀ g ∈ B, ∀ g' ∈ B, g⁻¹ * g' ∈ K) :
    ∃ G R, D.Scene {0} G β ∧ Square G R ∧
      ∀ᵐ s ∂(D.label two R).law, Sample.gauge two 0 1 s ∈ K := by
  obtain ⟨S,G,p,scene,ent,epi,abs⟩ := condition h sq sp pos
  obtain ⟨R,r⟩ := scene.ready.square
  have c : ((D.pairLabel F P).tensorRight (S*S)).Intertwines
      (D.hue two R 0 1) (doubleArrow (F.obj 0) S p) :=
    (D.see_hue (c:=two) sq.ready r.ready (sq.arrow r ent) 0 1).of_same
      ((D.pairLabel_same sq).tensorRight _) (.refl _)
  refine ⟨G,R,scene,r,((D.label two R).ae_map (Sample.measurable_gauge ..)).eventually ?_⟩
  exact concentrated c epi ent.on.src (U.on_proj _) abs k (double_event sp k b inc)

end Disintegration

omit [C.Linear KB] [C.Tensor] in
lemma little [C.Ranked] {A : C.Ob} (h : 0 < A.rk) (U : Label A.End Gauge)
    {K} (k : K ∈ 𝓝 (1 : Gauge)) :
    ∃ B, MeasurableSet B ∧ 0 < OAI.NumberTheory.HeckeWeil.AR.len (U.proj B) ∧
      ∀ g ∈ B, ∀ g' ∈ B, g⁻¹ * g' ∈ K := by
  have ne : U.law ≠ 0 := by
    intro eq
    have e := U.law_real_univ
    rw [eq,Ob.Hom.rr_one] at e
    exact h.ne (by simpa using e)
  obtain ⟨x,hx⟩ := Measure.nonempty_support ne
  have w : {z : Gauge × Gauge | z.1⁻¹ * z.2 ∈ K} ∈ 𝓝 (x,x) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt.preimage_mem_nhds (by simpa)
  obtain ⟨L,R,l,xl,r,xr,sub⟩ := mem_nhds_prod_iff'.mp w
  have m := (l.inter r).measurableSet
  refine ⟨_,m,?_,fun g a g' b => sub (show (g,g') ∈ _ from ⟨a.1,b.2⟩)⟩
  rw [Label.len_proj _ m,Measure.real]
  exact ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall _).mp hx _ ((l.inter r).mem_nhds ⟨xl,xr⟩)).ne'
    (measure_ne_top _ _)

namespace Disintegration

open OAI.NumberTheory.BSD.RADCOM.SF.Frame

variable [T.Laws] [C.Rectangle] [C.Ranked] [C.ProductLength] [C.FullScale]
  [Laws T C] [JoinLaws T C] [Splitting C] {D : Disintegration T C}

/-- Approximate alignment: cut to a new scene whose square pulses are close to target. -/
public theorem Scene.approximate {β} (h : D.Scene {0} F β) {ε : ℝ} (pos : 0 < ε) :
    ∃ G R, D.Scene {0} G β ∧ Square G R ∧
      ∀ r : Channel, |r.pulse 0 1 0 R.r - r.level β 1| ≤ ε := by
  have n : ∀ᶠ g in 𝓝 (1 : Gauge), ∀ r : Channel, |r.level β g - r.level β 1| ≤ ε := by
    refine eventually_all.mpr fun r => ?_
    filter_upwards [Metric.tendsto_nhds.mp ((r.continuous_level β).tendsto 1) ε pos]
      with g hg
    exact le_of_lt (by rwa [← Real.dist_eq])
  obtain ⟨K,sub,k,hk⟩ := mem_nhds_iff.mp n
  obtain ⟨P,sq⟩ := h.ready.square
  have rk : 0 < (F.obj 0).rk := show 0 < F.r 0 from h.one ▸ zero_lt_one
  obtain ⟨U,sp⟩ := Splitting.splits rk _ (h.isCocycle sq)
  obtain ⟨B,b,p,i⟩ := little rk U (k.mem_nhds hk)
  obtain ⟨G,R,g,s,a⟩ := trap h sq sp k.measurableSet b p i
  exact ⟨G,R,g,s,fun r => (g.square s).near (by simp [two]) (by simp [two])
    (by decide) r ε (a.mono fun _ m => sub m r)⟩

end Disintegration
end OAI.NumberTheory.BSD.RADCOM.SF
