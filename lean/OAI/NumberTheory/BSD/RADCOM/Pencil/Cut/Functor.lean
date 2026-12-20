module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-!
# Pull and push of cuts
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C D : Sheet} {F : Pen T C} {X : HMat ℕ → C.Cut}

section

variable [T.BasicLaws] {P : QMat ℕ ℕ}

lemma Stable.pull (h : F.Stable X) (S) (hp : P.Allowed) (b) :
    (F.pull S P b).Stable (fun u => X (u.pull P + b)) where
  le hu := h.le hu.2
  action hu hv hs := h.action hu.2 hv.2 (T.pull_mem_at hp hs b)

private lemma add_pull_add (u d : HMat ℕ) (P : QMat ℕ ℕ) (b) :
    (u + d).pull P + b = (u.pull P + b) + d.pull P := by
  rw [HMat.add_pull, add_right_comm]

lemma LexCut.pull (h : F.LexCut X) (S) (hp : P.Allowed) (b) :
    (F.pull S P b).LexCut (fun u => X (u.pull P + b)) where
  toStable := h.toStable.pull S hp b
  detect hu hv hd hj := by
    replace hv := hv.2
    simp only [Detect, pull_map, add_pull_add] at hv ⊢
    exact h.detect hu.2 hv (hd.pull hp) (hj.pull hp)

lemma FlatCut.pull (h : F.FlatCut X) (S) (hp : P.Allowed) (b) :
    (F.pull S P b).FlatCut (fun u => X (u.pull P + b)) where
  toLexCut := h.toLexCut.pull S hp b
  generate hu hv hw hd hj := by
    replace hv := hv.2
    replace hw := hw.2
    simp only [Generate, pull_map, add_pull_add] at hv hw ⊢
    exact h.generate hu.2 hv hw (hd.pull hp) (hj.pull hp)

lemma Separated.pull (h : F.Separated) {S} (hp : FitsPull S F.supp P) (b) :
    (F.pull S P b).Separated :=
  { h.toAct.pull S hp.allowed b, h.toDomain.pull hp b with
    mono hu hon hd hj := by
      rw [pull_col]
      exact h.mono hu.2 (hp.width ⟨hd.allowed, hon⟩).on
        (hd.pull hp.allowed) (hj.pull hp.allowed) }

end

lemma Separated.slice (h : F.Separated) {S} (hs : S ⊆ F.supp) (b) :
    (F.slice S b).Separated :=
  { h.toAct.slice S b, h.toDomain.slice hs b with
    mono hu hon hd hj := by
      rw [slice_col]
      exact h.mono hu.2 (hon.mono hs) hd hj }

lemma Separated.shift (h : F.Separated) (b) :
    (F.shift b).Separated :=
  h.slice (Finset.Subset.refl _) b

lemma Stable.shift (h : F.Stable X) (b) :
    (F.shift b).Stable (fun u => X (u+b)) := h.slice ..

lemma LexCut.shift (h : F.LexCut X) (b) :
    (F.shift b).LexCut (fun u => X (u+b)) := h.slice ..

lemma FlatCut.shift (h : F.FlatCut X) (b) :
    (F.shift b).FlatCut (fun u => X (u+b)) := h.slice ..

/-! ## Pushforward -/

variable (L : C.Map D)

lemma Separated.push [L.MidExact] (h : F.Separated) (hd : F.All L.Dom) :
    (F.push L).Separated :=
  { h.toAct.push L hd, h.toDomain with
    mono hu hon hs hp := by
      have hv := h.add_step hu hon hs
      rw [push_col_mono_iff L (hd hu) (hd hv)]
      rw [push_dom] at hu
      unfold All at hd
      exact L.mono_arr (h.mono hu hon hs hp) (by wt) (by wt) }

lemma Separated.pushT [L.MidExact] [L.Total] (h : F.Separated) :
    (F.push L).Separated :=
  h.push L (F.all_dom L)

variable [L.PP] {u v : HMat ℕ} {s t : T.A}

lemma Stable.push (h : F.Stable X) (hd : F.All L.Dom) :
    (F.push L).Stable (fun u => L.cut (X u)) where
  le hu := L.cut_le_full (hd hu) (h.le hu)
  action hu hv hs := by
    rw [push_dom] at hu hv
    have := h.le hu
    unfold All at hd
    rwₒ [push_map, ← L.cut_map]
    exact L.cut_mono (h.action hu hv hs)

section

variable (du : L.Dom (F.obj u)) (dv : L.Dom (F.obj v))
include du dv

private lemma push_detect' (hv : X v ≤ (F.obj v).full) :
    (F.push L).Detect (fun u => L.cut (X u)) u v s t ↔
    L.cut ((F.map u v s).comap (X v) ⊓ (F.map u v t).comap (X v)) ≤ L.cut (X u) := by
  rwₒ [L.cut_inf du, L.cut_comap, L.cut_comap]
  exact Iff.rfl

private lemma push_generate' (hu : X u ≤ (F.obj u).full) :
    (F.push L).Generate (fun u => L.cut (X u)) u v s t ↔
    L.cut (X v) ≤ L.cut ((F.map u v s).map (X u) ⊔ (F.map u v t).map (X u)) := by
  rwₒ [L.cut_sup, L.cut_map, L.cut_map]
  exact Iff.rfl

lemma Detect.push (hv : X v ≤ (F.obj v).full) (h : F.Detect X u v s t) :
    (F.push L).Detect (fun u => L.cut (X u)) u v s t :=
  (push_detect' L du dv hv).mpr (L.cut_mono h)

lemma Generate.push (hu : X u ≤ (F.obj u).full) (h : F.Generate X u v s t) :
    (F.push L).Generate (fun u => L.cut (X u)) u v s t :=
  (push_generate' L du dv hu).mpr (L.cut_mono h)

variable [L.Reflects]
variable (hu : X u ≤ (F.obj u).full) (hv : X v ≤ (F.obj v).full)
include hu hv

lemma push_detect :
    (F.push L).Detect (fun u => L.cut (X u)) u v s t ↔ F.Detect X u v s t :=
  (push_detect' L du dv hv).trans (L.cut_le_cut du (by wt) hu)

lemma push_generate :
    (F.push L).Generate (fun u => L.cut (X u)) u v s t ↔ F.Generate X u v s t :=
  (push_generate' L du dv hu).trans (L.cut_le_cut dv hv (by wt))

end

lemma LexCut.push (h : F.LexCut X) (hd : F.All L.Dom) :
    (F.push L).LexCut (fun u => L.cut (X u)) where
  toStable := h.toStable.push L hd
  detect hu hv hs hp :=
    (h.detect hu hv hs hp).push L (hd hu) (hd hv) (h.le hv)

lemma FlatCut.push (h : F.FlatCut X) (hd : F.All L.Dom) :
    (F.push L).FlatCut (fun u => L.cut (X u)) where
  toLexCut := h.toLexCut.push L hd
  generate hu hv hw hs hp :=
    (h.generate hu hv hw hs hp).push L (hd hv) (hd hw) (h.le hv)

lemma Stable.pushT [L.Total] (h : F.Stable X) :
    (F.push L).Stable (fun u => L.cut (X u)) := h.push L (F.all_dom L)

lemma LexCut.pushT [L.Total] (h : F.LexCut X) :
    (F.push L).LexCut (fun u => L.cut (X u)) := h.push L (F.all_dom L)

lemma FlatCut.pushT [L.Total] (h : F.FlatCut X) :
    (F.push L).FlatCut (fun u => L.cut (X u)) := h.push L (F.all_dom L)

section

variable [L.Reflects] (hd : F.All L.Dom)
include hd

lemma push_separated : (F.push L).Separated ↔ F.Separated := by
  refine ⟨fun h => ?_, fun h => h.push L hd⟩
  exact { h.toDomain, (push_act L hd).mp h.toAct with
    mono hu hon hs hp := by
      have hv : _ ∈ F.dom := h.add_step hu hon hs
      have := (push_col_mono_iff L (hd hu) (hd hv)).mp (h.mono hu hon hs hp)
      unfold All at hd
      exact (L.mono_arr_iff (by wt) (by wt)).mp this }

variable (hle : ∀ u ∈ F.dom, X u ≤ (F.obj u).full)
include hle

lemma push_stable :
    (F.push L).Stable (fun u => L.cut (X u)) ↔ F.Stable X := by
  refine ⟨fun h => ⟨fun hu => hle _ hu, ?_⟩, fun h => h.push L hd⟩
  intro u v s hu hv hs
  apply (L.cut_le_cut (hd hv) (by wt) (hle _ hv)).mp
  unfold All at hd
  rwₒ [L.cut_map]
  exact h.action hu hv hs

lemma push_lexCut :
    (F.push L).LexCut (fun u => L.cut (X u)) ↔ F.LexCut X := by
  refine ⟨fun h => ⟨(push_stable L hd hle).mp h.toStable, ?_⟩, fun h => h.push L hd⟩
  intro u d s t hu hv hs hp
  exact (push_detect L (hd hu) (hd hv) (hle _ hu) (hle _ hv)).mp (h.detect hu hv hs hp)

lemma push_flatCut :
    (F.push L).FlatCut (fun u => L.cut (X u)) ↔ F.FlatCut X := by
  refine ⟨fun h => ⟨(push_lexCut L hd hle).mp h.toLexCut, ?_⟩, fun h => h.push L hd⟩
  intro u d s t hu hv hw hs hp
  exact (push_generate L (hd hv) (hd hw) (hle _ hv) (hle _ hw)).mp (h.generate hu hv hw hs hp)

end

/-! ### Strict push of subquotients -/

lemma Stable.push_sub [C.Reg] [D.Reg] [L.StrictSub] (hx : F.Stable X)
    (hd : F.All L.Dom) (he : (F.sub X).All L.Dom) :
    ((F.sub X).push L).EqOn ((F.push L).sub (fun u => L.cut (X u))) F.dom where
  obj hu := L.ob_sub (hd hu) (he hu) (hx.le hu)
  map hu hv hs := by
    apply L.arr_subMap (hx.action hu hv hs)
    · rw [src_map]; exact hd hu
    · rw [tgt_map]; exact hd hv
    · rw [src_map]; exact he hu
    · rw [tgt_map]; exact he hv
    · rw [src_map]; exact hx.le hu
    · rw [tgt_map]; exact hx.le hv

lemma Stable.pushT_sub [C.Reg] [D.Reg] [L.StrictSub] [L.Total] (hx : F.Stable X) :
    ((F.sub X).push L).EqOn ((F.push L).sub (fun u => L.cut (X u))) F.dom :=
  hx.push_sub L (F.all_dom L) ((F.sub X).all_dom L)

lemma Stable.push_quot [C.Coker] [D.Coker] [L.StrictQuot] (hx : F.Stable X)
    (hd : F.All L.Dom) (he : (F.quot X).All L.Dom) :
    ((F.quot X).push L).EqOn ((F.push L).quot (fun u => L.cut (X u))) F.dom where
  obj hu := L.ob_quot (hd hu) (he hu) (hx.le hu)
  map hu hv hs := by
    apply L.arr_quotMap (hx.action hu hv hs)
    · rw [src_map]; exact hd hu
    · rw [tgt_map]; exact hd hv
    · rw [src_map]; exact he hu
    · rw [tgt_map]; exact he hv
    · rw [src_map]; exact hx.le hu
    · rw [tgt_map]; exact hx.le hv

lemma Stable.pushT_quot [C.Coker] [D.Coker] [L.StrictQuot] [L.Total] (hx : F.Stable X) :
    ((F.quot X).push L).EqOn ((F.push L).quot (fun u => L.cut (X u))) F.dom :=
  hx.push_quot L (F.all_dom L) ((F.quot X).all_dom L)

variable [C.Ab] [D.Ab] [L.StrictSub] [L.StrictQuot] {Y : HMat ℕ → C.Cut}

lemma Stable.push_cell (hx : F.Stable X) (hy : F.Stable Y)
    (hd : F.All L.Dom) (hs : (F.sub Y).All L.Dom) (hc : (F.cell X Y).All L.Dom) :
    ((F.cell X Y).push L).EqOn
      ((F.push L).cell (fun u => L.cut (X u)) (fun u => L.cut (Y u))) F.dom := by
  refine ((hx.comap_incl hy).push_quot L hs hc).trans
    ((hy.push_sub L hd hs).quot ?_)
  intro u hu
  change L.cut ((F.incl Y u).comap (X u)) =
    ((L.ob (F.obj u)).incl (L.cut (Y u))).comap (L.cut (X u))
  rw [L.cut_comap, ← L.arr_incl (hd hu) (hs hu) (hy.le hu)]
  · rfl
  · rw [src_incl]; exact hs hu
  · rw [tgt_incl]; exact hd hu
  · rw [tgt_incl]; exact hx.le hu

lemma Stable.pushT_cell [L.Total] (hx : F.Stable X) (hy : F.Stable Y) :
    ((F.cell X Y).push L).EqOn
      ((F.push L).cell (fun u => L.cut (X u)) (fun u => L.cut (Y u))) F.dom :=
  hx.push_cell L hy (F.all_dom L) ((F.sub Y).all_dom L) ((F.cell X Y).all_dom L)

end OAI.NumberTheory.BSD.RADCOM.Pen
