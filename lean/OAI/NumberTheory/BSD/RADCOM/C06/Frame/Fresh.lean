module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Laws
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Limit
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-! Fresh probes for symmetric frames. Provider of basic frame theory. -/

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

open Filter Sheet Topology

variable {T : Tower} [T.Laws] {C : Sheet} [C.Linear KB] [C.Length]
variable {F : Frame T C} {c : Set ℕ} {p : Finset Pos}

/-- A pencil realized as default arrows between frozen frames. Rank agreement
is with the original frame; for a subcloud W only the indicated probes are
tested. -/
structure Freezes (F : Frame T C) (p : Finset Pos) (W : Set Pos)
    (Y : HMat ℕ → Frame T C) (P : Pen T C) : Prop where
  zero : Y 0 = F
  ready {u} : Ok p u → (Y u).Ready W
  rank {u} : Ok p u → ∀ {q : Finset Pos}, (↑q : Set Pos) ⊆ W →
    Disjoint p q → ∀ {v}, Ok q v → (Y u).r v = F.r (u+v)
  ex : P.Ex
  mem {u} : Ok p u → u ∈ P.dom
  obj (u) : P.obj u = (Y u).obj 0
  ent {u v s} : Ok p u → Ok p v → s ∈ T.H (v-u) →
    (Y u).Ent W (Y v) (P.map u v s)

lemma freezes_fin (h : F.Ready (cloud c)) (hp : (↑p : Set Pos) ⊆ cloud c)
    {b : Finset Pos} (hb : (↑b : Set Pos) ⊆ cloud c) :
    ∃ Y P, Freezes F p b Y P := by
  obtain ⟨f,hf,d⟩ := fresh_shift hp b
  refine ⟨fun u => F.freeze (u.ren (axisMap f)),
    (F.pen (p.image f)).ren (marks p) (axisMap f), {
    zero := by simp
    ready := fun hu => h.freeze hb hf.image_sub d.symm (hu.shift hf)
    rank := ?_
    ex := (h.ex hf.image_sub).ren (axisMap_color_on hf.src)
      (axisMap_mapsTo fun _ hx => Finset.mem_image_of_mem _ hx)
    mem := fun hu => ⟨hu.width, hu.shift hf⟩
    obj := fun u => (F.freeze_default _).symm
    ent := ?_ }⟩
  · intro u hu q hq hd v hv
    have hq' := hq.trans hb
    obtain ⟨a,ha,h1,h2⟩ := hf.glue (.same hq') hd
      (by simpa using d.mono_right (Finset.coe_subset.mp hq))
    change F.r (v + u.ren (axisMap f)) = _
    rw [add_comm, ← h.valid.r_shift (union_sub hp hq') ha (hu.add hv hd),
      HMat.ren_add, hu.ren_congr h1, hv.ren_congr h2, axisMap_id, HMat.ren_id]
  · intro u v s hu hv hs
    apply h.valid.freeze_ent hb hf.image_sub d.symm (hu.shift hf) (hv.shift hf)
    rw [← HMat.ren_sub]
    exact T.ren_mem_on hs (hv.width.sub hu.width).on (axisMap_color_on hf.src)

variable [UPTheory] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength]
  [C.Compatible KB] [C.Sat]

lemma freezes_cloud (h : F.Ready (cloud c)) (hp : (↑p : Set Pos) ⊆ cloud c) :
    ∃ Y P, Freezes F p (cloud c) Y P := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
  obtain ⟨b,hb,cv⟩ := covers_nat U (cloud c)
  choose Y P hf using fun i => freezes_fin h hp (hb i)
  have fit {u} (hu : Ok p u) : Fits U (fun i => Y i u) (cloud c) := by
    refine cv.fits (.of_forall fun i => (hf i).ready hu)
      ⟨F.r u, .of_forall fun i => ?_⟩
    change (Y i u).r 0 ≤ _
    simpa using ((hf i).rank hu (q := ∅) (by simp) (by simp) .zero).le
  have obj (u) : (fun i => (P i).obj u) = fun i => (Y i u).obj 0 :=
    funext fun i => (hf i).obj u
  have fp : Pen.ULFits U P (box p) := by
    refine ⟨fun hu => .of_forall fun i => (hf i).mem hu, fun hu => ?_⟩
    rw [obj]
    exact (fit hu).obj .zero
  obtain ⟨R,hr,e⟩ :=
    ((eventually_returns_linear U C KB).and (eventually_ulim_const U F)).exists
  refine ⟨fun u => ulim R (fun i => Y i u),
    (Pen.ul U P (marks p) (box p)).push R.φ, ?_⟩
  refine {
    zero := ((congrArg (ulim R) (funext fun i => (hf i).zero))).trans e
    ready := fun hu => (fit hu).ready R cv (.of_forall fun i => (hf i).ready hu)
    rank := ?_
    ex := (fp.ex (box_domain _) (.of_forall fun i => (hf i).ex)).push R.φ
      (fun _ _ => R.φ.dom_all _)
    mem := id
    obj := fun u => congrArg (ROb R) (obj u)
    ent := fun hu hv hs => (fit hu).ent R (fit hv) cv
      (.of_forall fun i => (hf i).ent hu hv hs)
  }
  intro u hu q hq d v hv
  exact tendsto_nhds_unique_of_eventuallyEq ((fit hu).rank R (hv.good hq))
    tendsto_const_nhds ((cv.sub hq).mono fun i hq => (hf i).rank hu hq d hv)

variable [Pen.Laws] {u : HMat ℕ}

lemma fresh_mono (h : F.Ready (cloud c)) (hp : (↑p : Set Pos) ⊆ cloud c) (hu : Ok p u) :
    ∃ (Y : Frame T C) (r : ℝ), Y.Ready (cloud c) ∧ 0 < r ∧
      F.Fresh (cloud c) p u Y r ∧ Y.Detected (cloud c) F := by
  obtain ⟨Y,P,hf⟩ := freezes_cloud h hp
  obtain ⟨t,ht,e⟩ := hu.exists_scale_nonpos
  have ok := hu.scale ht
  refine ⟨Y (scale p u t), (t:ℝ)^p.card, hf.ready ok, by positivity, ?_, ?_⟩
  · intro q hq d v hv
    rw [hf.rank ok hq d hv, h.rank_scale hp hq d hu hv ht]
  rw [← hf.zero]
  intro U hU ha
  rw [← hf.obj] at hU
  refine bot_unique fun x hx => Cut.mem_bot.mpr ?_
  exact hf.ex.eq_zero_of_map (hf.mem ok) (hf.mem .zero) e (hU hx) fun s hs =>
    (Arr.mem_ker.mp (ha _ (hf.ent ok .zero hs) hx)).2

lemma fresh_epi (h : F.Ready (cloud c)) (hp : (↑p : Set Pos) ⊆ cloud c) (hu : Ok p u) :
    ∃ (Y : Frame T C) (r : ℝ), Y.Ready (cloud c) ∧ 0 < r ∧
      F.Fresh (cloud c) p u Y r ∧ Y.Generated (cloud c) F := by
  obtain ⟨Y,P,hf⟩ := freezes_cloud h hp
  obtain ⟨t,ht,e⟩ := hu.exists_scale_nonneg
  have ok := hu.scale ht
  refine ⟨Y (scale p u t), (t:ℝ)^p.card, hf.ready ok, by positivity, ?_, ?_⟩
  · intro q hq d v hv
    rw [hf.rank ok hq d hv, h.rank_scale hp hq d hu hv ht]
  rw [← hf.zero]
  intro U hU ha
  rw [← hf.obj] at hU
  obtain ⟨_,_,s,hs,gen⟩ := hf.ex.exists_gen (hf.mem .zero) (hf.mem ok) e
  rw [← hf.obj]
  apply le_antisymm hU
  intro y hy
  obtain ⟨x,hx,rfl⟩ := gen y hy
  exact U.sum_mem fun i _ => ha _ (hf.ent .zero ok (hs i))
    (Arr.mem_im.mpr ⟨_, by simpa using hx i, rfl⟩)


end OAI.NumberTheory.BSD.RADCOM.SF.Frame

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

public theorem theory [Pen.Laws] : Theory := by
  constructor
  intro _ T _ C _ _ _ _ _ _ _ _ _ _
  exact {
    rank_mono := fun h => h.rank_mono
    rank_scale := fun h hp hq d hu hv _ ht => h.rank_scale hp hq d hu hv ht
    tame_of_le := tame_of_le
    hom_ext := fun hf hg ha hb e _ hu => anchor hf hg ha hb e hu
    closed_ent := fun _ _ => closed_ent _ _
    tensor_valid := tensor_valid
    tensor_ready := tensor_ready
    closed_sample := closed_sample
    fresh_mono := fresh_mono
    fresh_epi := fresh_epi
  }

end OAI.NumberTheory.BSD.RADCOM.SF.Frame
