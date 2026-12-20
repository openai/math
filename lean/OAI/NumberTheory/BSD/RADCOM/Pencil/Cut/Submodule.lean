module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.SubMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Pencil submodules, quotient modules, cells

Here we address the action and linearity laws, and the obvious
transformations. For interactions with exactness see subsequent files.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet Arr

variable {T : Tower} {C : Sheet} {F G : Pen T C}
  {a : HMat ℕ → C.Arr} {X Y : HMat ℕ → C.Cut}
  {D : Set (HMat ℕ)} {u v : HMat ℕ}

/-! ## Transfer action laws -/

section
variable [T.BasicLaws]

private lemma hsca (q : KB) : algebraMap KB T.A q ∈ T.H (u-u) := by
  rw [sub_self, T.H_zero]
  exact ⟨q, by simp [Algebra.smul_def]⟩

private lemma hone : (1:T.A) ∈ T.H (u-u) := by
  simpa using hsca (T := T) (u := u) 1

private lemma hmul {s t : T.A} {w} (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (w-v)) :
    t*s ∈ T.H (w-u) := by
  simpa using T.mul_mem ht hs

lemma HomOn.act_of_mono (ha : F.HomOn G a F.dom)
    (hm : ∀ u ∈ F.dom, (a u).Mono) (hF : Widths F.supp F.dom)
    (hd : F.dom ⊆ G.dom) (hG : G.Act) : F.Act where
  toWidths := hF
  map_one hu := by
    apply (hm _ hu).cancel (by simp [(ha.on hu).src]) (by simp [(ha.on hu).src])
    rw [← ha.natural hu hu hone, hG.map_one (hd hu),
      id_comp (ha.on hu).tgt, comp_id (ha.on hu).src]
  map_add hu hv hs ht := by
    apply (hm _ hv).cancel (by simp [(ha.on hv).src]) (by simp [(ha.on hv).src])
    rw [← ha.natural hu hv (add_mem hs ht), hG.map_add (hd hu) (hd hv) hs ht,
      add_comp (by simp), comp_add _ (by simp), ha.natural hu hv hs, ha.natural hu hv ht]
  map_comp hu hv hw hs ht := by
    apply (hm _ hw).cancel (by simp [(ha.on hw).src]) (by simp [(ha.on hw).src])
    rw [← ha.natural hu hw (hmul hs ht), ← comp_assoc, ← ha.natural hv hw ht,
      comp_assoc, ← ha.natural hu hv hs, ← comp_assoc, hG.map_comp (hd hu) (hd hv) (hd hw) hs ht]

lemma HomOn.act_of_epi (ha : F.HomOn G a G.dom)
    (he : ∀ u ∈ G.dom, (a u).Epi) (hG : Widths G.supp G.dom)
    (hd : G.dom ⊆ F.dom) (hF : F.Act) : G.Act where
  toWidths := hG
  map_one hu := by
    apply (he _ hu).cancel (by simp [(ha.on hu).tgt]) (by simp [(ha.on hu).tgt])
    rw [ha.natural hu hu hone, hF.map_one (hd hu),
      comp_id (ha.on hu).src, id_comp (ha.on hu).tgt]
  map_add hu hv hs ht := by
    apply (he _ hu).cancel (by simp [(ha.on hu).tgt]) (by simp [(ha.on hu).tgt])
    rw [ha.natural hu hv (add_mem hs ht), hF.map_add (hd hu) (hd hv) hs ht,
      comp_add _ (by simp), add_comp (by simp), ha.natural hu hv hs, ha.natural hu hv ht]
  map_comp hu hv hw hs ht := by
    apply (he _ hu).cancel (by simp [(ha.on hu).tgt]) (by simp [(ha.on hu).tgt])
    rw [ha.natural hu hw (hmul hs ht), comp_assoc, ha.natural hu hv hs,
      ← comp_assoc, ha.natural hv hw ht, comp_assoc, hF.map_comp (hd hu) (hd hv) (hd hw) hs ht]

variable [C.Linear KB]

lemma HomOn.linear_of_mono (ha : F.HomOn G a F.dom)
    (hm : ∀ u ∈ F.dom, (a u).Mono) (hd : F.dom ⊆ G.dom) (hG : G.Linear) : F.Linear where
  map_sca hu q := by
    apply (hm _ hu).cancel (by simp [(ha.on hu).src]) (by simp [(ha.on hu).src])
    rw [← ha.natural hu hu (hsca q), hG.map_sca (hd hu),
      sca_comp _ (ha.on hu).tgt, comp_sca _ (ha.on hu).src]

lemma HomOn.linear_of_epi (ha : F.HomOn G a G.dom)
    (he : ∀ u ∈ G.dom, (a u).Epi) (hd : G.dom ⊆ F.dom) (hF : F.Linear) : G.Linear where
  map_sca hu q := by
    apply (he _ hu).cancel (by simp [(ha.on hu).tgt]) (by simp [(ha.on hu).tgt])
    rw [ha.natural hu hu (hsca q), hF.map_sca (hd hu),
      comp_sca _ (ha.on hu).src, sca_comp _ (ha.on hu).tgt]

end

/-! ## Submodule -/

section
variable [C.Reg]
section
variable (F X)

@[simp] lemma sub_supp : (F.sub X).supp = F.supp := rfl

@[simp] lemma sub_dom : (F.sub X).dom = F.dom := rfl

lemma sub_obj (u) : (F.sub X).obj u = (F.obj u).sub (X u) := rfl

lemma sub_map (u v s) : (F.sub X).map u v s = (F.map u v s).subMap (X u) (X v) := rfl

lemma over_sub (D) : (F.sub X).over D = (F.over D).sub X := rfl

lemma incl_on (u) : F.incl X u :ₒ (F.sub X).obj u ⟶ F.obj u :=
  ⟨Ob.src_incl .., Ob.tgt_incl ..⟩

@[simp] lemma src_incl (u) : (F.incl X u).src = (F.sub X).obj u := (F.incl_on X u).src

@[simp] lemma tgt_incl (u) : (F.incl X u).tgt = F.obj u := (F.incl_on X u).tgt

lemma mono_incl (u) : (F.incl X u).Mono := Ob.mono_incl ..

end

lemma Stable.im_incl (h : F.Stable X) (hu : u ∈ F.dom) :
    (F.incl X u).im = X u := Ob.im_incl (h.le hu)

lemma Stable.incl (h : F.Stable X) :
    (F.sub X).HomOn F (F.incl X) F.dom where
  on _ := F.incl_on ..
  natural hu hv hs := ((F.map_on ..).incl_subMap (h.action hu hv hs)).symm

lemma Act.sub [T.BasicLaws] (hF : F.Act) (h : F.Stable X) : (F.sub X).Act :=
  h.incl.act_of_mono (fun _ _ => F.mono_incl ..) hF.toWidths (fun _ h' => h') hF

lemma Linear.sub [T.BasicLaws] [C.Linear KB] (hF : F.Linear) (h : F.Stable X) :
    (F.sub X).Linear :=
  h.incl.linear_of_mono (fun _ _ => F.mono_incl ..) (fun _ h' => h') hF

/-- Equality on a restricted domain. -/
lemma EqOn.sub (h : F.EqOn G D) (h' : D.EqOn X Y) :
    (F.sub X).EqOn (G.sub Y) D where
  obj hu := by rw [sub_obj, sub_obj, h.obj hu, h' hu]
  map hu hv hs := by rw [sub_map, sub_map, h.map hu hv hs, h' hu, h' hv]

lemma HomOn.sub (ha : F.HomOn G a D)
    (hx : (F.over D).Stable X) (hy : (G.over D).Stable Y)
    (h : ∀ u ∈ D, (a u).map (X u) ≤ Y u) :
    (F.sub X).HomOn (G.sub Y) (fun u => (a u).subMap (X u) (Y u)) D where
  on hu := (ha.on hu).subMap ..
  natural {u v s} hu hv hs := by
    have hfx : (F.map u v s).map (X u) ≤ X v := hx.action hu hv hs
    have hgy : (G.map u v s).map (Y u) ≤ Y v := hy.action hu hv hs
    rw [sub_map, sub_map, ← subMap_comp _ (h _ hu) hgy, ← subMap_comp _ hfx (h _ hv),
      ha.natural hu hv hs] <;> simp [(ha.on hu).tgt, (ha.on hv).src]

lemma IsoOn.sub (ha : F.IsoOn G a D)
    (hx : (F.over D).Stable X) (hy : (G.over D).Stable Y)
    (h : ∀ u ∈ D, (a u).map (X u) = Y u) :
    (F.sub X).IsoOn (G.sub Y) (fun u => (a u).subMap (X u) (Y u)) D where
  toHomOn := ha.toHomOn.sub hx hy (fun _ hu => (h _ hu).le)
  isIso hu := (ha.isIso hu).subMap (h _ hu)

end

/-! ## Quotient -/

section
variable [C.Coker]
section
variable (F X)

@[simp] lemma quot_supp : (F.quot X).supp = F.supp := rfl

@[simp] lemma quot_dom : (F.quot X).dom = F.dom := rfl

lemma quot_obj (u) : (F.quot X).obj u = (F.obj u).quot (X u) := rfl

lemma quot_map (u v s) : (F.quot X).map u v s = (F.map u v s).quotMap (X u) (X v) := rfl

lemma over_quot (D) : (F.quot X).over D = (F.over D).quot X := rfl

lemma proj_on (u) : F.proj X u :ₒ F.obj u ⟶ (F.quot X).obj u :=
  ⟨Ob.src_proj .., Ob.tgt_proj ..⟩

@[simp] lemma src_proj (u) : (F.proj X u).src = F.obj u := (F.proj_on X u).src

@[simp] lemma tgt_proj (u) : (F.proj X u).tgt = (F.quot X).obj u := (F.proj_on X u).tgt

lemma epi_proj (u) : (F.proj X u).Epi := Ob.epi_proj ..

end

lemma Stable.ker_proj (h : F.Stable X) (hu : u ∈ F.dom) :
    (F.proj X u).ker = X u := Ob.ker_proj (h.le hu)

lemma Stable.proj (h : F.Stable X) :
    F.HomOn (F.quot X) (F.proj X) F.dom where
  on _ := F.proj_on ..
  natural hu hv hs := (F.map_on ..).quotMap_proj (h.action hu hv hs)

lemma Act.quot [T.BasicLaws] (hF : F.Act) (h : F.Stable X) : (F.quot X).Act :=
  h.proj.act_of_epi (fun _ _ => F.epi_proj ..) hF.toWidths (fun _ h' => h') hF

lemma Linear.quot [T.BasicLaws] [C.Linear KB] (hF : F.Linear) (h : F.Stable X) :
    (F.quot X).Linear :=
  h.proj.linear_of_epi (fun _ _ => F.epi_proj ..) (fun _ h' => h') hF

/-- Equality on a restricted domain. -/
lemma EqOn.quot (h : F.EqOn G D) (h' : D.EqOn X Y) :
    (F.quot X).EqOn (G.quot Y) D where
  obj hu := by rw [quot_obj, quot_obj, h.obj hu, h' hu]
  map hu hv hs := by rw [quot_map, quot_map, h.map hu hv hs, h' hu, h' hv]

lemma HomOn.quot (ha : F.HomOn G a D)
    (hx : (F.over D).Stable X) (hy : (G.over D).Stable Y)
    (h : ∀ u ∈ D, (a u).map (X u) ≤ Y u) :
    (F.quot X).HomOn (G.quot Y) (fun u => (a u).quotMap (X u) (Y u)) D where
  on hu := (ha.on hu).quotMap ..
  natural {u v s} hu hv hs := by
    have hfx : (F.map u v s).map (X u) ≤ X v := hx.action hu hv hs
    have hgy : (G.map u v s).map (Y u) ≤ Y v := hy.action hu hv hs
    rw [quot_map, quot_map, ← quotMap_comp _ (h _ hu) hgy, ← quotMap_comp _ hfx (h _ hv),
      ha.natural hu hv hs] <;> simp [(ha.on hu).tgt, (ha.on hv).src]

lemma IsoOn.quot (ha : F.IsoOn G a D)
    (hx : (F.over D).Stable X) (hy : (G.over D).Stable Y)
    (h : ∀ u ∈ D, (a u).map (X u) = Y u) :
    (F.quot X).IsoOn (G.quot Y) (fun u => (a u).quotMap (X u) (Y u)) D where
  toHomOn := ha.toHomOn.quot hx hy (fun _ hu => (h _ hu).le)
  isIso hu := (ha.isIso hu).quotMap (by rw [(ha.on hu).src]; exact hx.le hu) (h _ hu)

end

/-! ## Cell -/

section
variable [C.Reg]

lemma Stable.comap_incl (h : F.Stable X) (hy : F.Stable Y) :
    (F.sub Y).Stable (fun u => (F.incl Y u).comap (X u)) :=
  h.comap (fun _ h' => h') hy.incl

lemma LexCut.comap_incl (h : F.LexCut X) (hy : F.Stable Y) :
    (F.sub Y).LexCut (fun u => (F.incl Y u).comap (X u)) :=
  h.comap (fun _ h' => h') hy.incl

lemma FlatCut.comap_incl (h : F.FlatCut X) (hy : F.Stable Y)
    (hle : ∀ u ∈ F.dom, X u ≤ Y u) :
    (F.sub Y).FlatCut (fun u => (F.incl Y u).comap (X u)) :=
  h.comap_of_le (fun _ h' => h') hy.incl (fun _ _ => F.mono_incl ..)
    (fun _ hu => by rw [hy.im_incl hu]; exact hle _ hu)

end

section
variable [C.Ab]

section
variable (F X Y)

@[simp] lemma cell_supp : (F.cell X Y).supp = F.supp := rfl

@[simp] lemma cell_dom : (F.cell X Y).dom = F.dom := rfl

lemma cell_obj (u) : (F.cell X Y).obj u = (F.obj u).cell (X u) (Y u) := rfl

lemma over_cell (D) : (F.cell X Y).over D = (F.over D).cell X Y := rfl

lemma cls_on (u) : F.cls X Y u :ₒ (F.sub Y).obj u ⟶ (F.cell X Y).obj u :=
  ⟨Ob.src_cls .., Ob.tgt_cls ..⟩

@[simp] lemma src_cls (u) : (F.cls X Y u).src = (F.sub Y).obj u := (F.cls_on X Y u).src

@[simp] lemma tgt_cls (u) : (F.cls X Y u).tgt = (F.cell X Y).obj u := (F.cls_on X Y u).tgt

lemma epi_cls (u) : (F.cls X Y u).Epi := Ob.epi_cls ..

lemma ker_cls (u) : (F.cls X Y u).ker = (F.incl Y u).comap (X u) := Ob.ker_cls ..

end

lemma Stable.cls (h : F.Stable X) (hy : F.Stable Y) :
    (F.sub Y).HomOn (F.cell X Y) (F.cls X Y) F.dom :=
  (h.comap_incl hy).proj

lemma Act.cell [T.BasicLaws] (hF : F.Act) (h : F.Stable X) (hy : F.Stable Y) :
    (F.cell X Y).Act := (hF.sub hy).quot (h.comap_incl hy)

lemma Linear.cell [T.BasicLaws] [C.Linear KB] (hF : F.Linear) (h : F.Stable X) (hy : F.Stable Y) :
    (F.cell X Y).Linear := (hF.sub hy).quot (h.comap_incl hy)

lemma EqOn.cell {X' Y'} (h : F.EqOn G D) (hx : D.EqOn X X') (hy : D.EqOn Y Y') :
    (F.cell X Y).EqOn (G.cell X' Y') D := by
  apply (h.sub hy).quot
  intro u hu
  change (F.incl Y u).comap (X u) = (G.incl Y' u).comap (X' u)
  rw [incl, incl, hx hu, hy hu, h.obj hu]

end

end OAI.NumberTheory.BSD.RADCOM.Pen
