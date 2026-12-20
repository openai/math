module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.KernelRank
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {T : Tower} {C : Sheet} {F G : Frame T C} {Ω : Set Pos}
  {X Y : HMat ℕ → C.Cut} {a : HMat ℕ → C.Arr} {u v : HMat ℕ}


/-- Equivariant flat cut of a frame. -/
structure Flat (F : Frame T C) (Ω : Set Pos) (X : HMat ℕ → C.Cut) : Prop where
  pen {p : Finset Pos} : (↑p : Set Pos) ⊆ Ω → (F.pen p).FlatCut X
  sw {x y} {w} : Sw Ω x y → Good Ω w →
    (F.sw x y w).map (X w) = X (w.ren (swapAxes x y))

lemma Flat.le (hx : F.Flat Ω X) (hu : Good Ω u) : X u ≤ (F.obj u).full := by
  obtain ⟨p,hp,hu⟩ := hu
  exact (hx.pen hp).le hu

lemma Flat.congr (hx : F.Flat Ω X) (he : ∀ u, Good Ω u → X u = Y u) : F.Flat Ω Y where
  pen hp := (hx.pen hp).congr (fun _ hu => he _ ⟨_,hp,hu⟩)
  sw hs hu := by rw [← he _ hu, ← he _ (hu.swap hs), hx.sw hs hu]

lemma Flat.action (hx : F.Flat Ω X) (hu : Good Ω u) (hv : Good Ω v)
    {t} (ht : t ∈ T.H (v-u)) : (F.map u v t).map (X u) ≤ X v := by
  obtain ⟨p,hp,hu,hv⟩ := hu.pair hv
  exact (hx.pen hp).action hu hv ht

abbrev full (F : Frame T C) (u) := (F.obj u).full

lemma Valid.flat_full [C.Linear KB] (hf : F.Valid Ω) : F.Flat Ω F.full where
  pen hp := (hf.ex hp).flatCut_full
  sw hs hu := by simpa only [Arr.im, src_sw, tgt_sw] using (hf.sw_iso hs hu).epi.im

lemma Valid.flat_bot [C.Linear KB] (hf : F.Valid Ω) : F.Flat Ω ⊥ where
  pen hp := (hf.ex hp).toSeparated.flatCut_bot
  sw _ _ := Arr.map_bot _

section

variable [C.Ab] (F X)

/-- Restriction to a flat cut. -/
def sub : Frame T C where
  obj w := (F.obj w).sub (X w)
  map w z t := (F.map w z t).subMap (X w) (X z)
  sw x y w := (F.sw x y w).subMap (X w) (X (w.ren (swapAxes x y)))
  map_on _ _ _ := ⟨by simp, by simp⟩
  sw_on _ _ _ := ⟨by simp, by simp⟩

/-- Quotient by a flat cut. -/
def quot : Frame T C where
  obj w := (F.obj w).quot (X w)
  map w z t := (F.map w z t).quotMap (X w) (X z)
  sw x y w := (F.sw x y w).quotMap (X w) (X (w.ren (swapAxes x y)))
  map_on _ _ _ := ⟨by simp, by simp⟩
  sw_on _ _ _ := ⟨by simp, by simp⟩

abbrev incl (w) := (F.obj w).incl (X w)
abbrev proj (w) := (F.obj w).proj (X w)

variable {F X}

lemma Flat.incl (hx : F.Flat Ω X) : (F.sub X).Hom Ω F (F.incl X) where
  on _ := Ob.incl_on ..
  natural hu hv ht := by
    simpa only [src_map,tgt_map] using! (Arr.incl_subMap (hx.action hu hv ht)).symm
  comm hs hu := by simpa only [src_sw,tgt_sw] using! (Arr.incl_subMap (hx.sw hs hu).le).symm

lemma Flat.proj (hx : F.Flat Ω X) : F.Hom Ω (F.quot X) (F.proj X) where
  on _ := Ob.proj_on ..
  natural hu hv ht := by simpa only [src_map,tgt_map] using! Arr.quotMap_proj (hx.action hu hv ht)
  comm hs hu := by simpa only [src_sw,tgt_sw] using! Arr.quotMap_proj (hx.sw hs hu).le

lemma Flat.im_incl (hx : F.Flat Ω X) (hu : Good Ω u) : (F.incl X u).im = X u :=
  Ob.im_incl (hx.le hu)

lemma Flat.ker_proj (hx : F.Flat Ω X) (hu : Good Ω u) : (F.proj X u).ker = X u :=
  Ob.ker_proj (hx.le hu)

variable [C.Length]

lemma Flat.r_sub (hx : F.Flat Ω X) (hu : Good Ω u) : (F.sub X).r u = len (X u) :=
  Ob.rk_sub (hx.le hu)

lemma Flat.r_quot (hx : F.Flat Ω X) (hu : Good Ω u) : (F.quot X).r u = F.r u - len (X u) :=
  Ob.rk_quot (hx.le hu)

variable [T.Laws] [C.Linear KB] [C.Tensor] [Laws T C]

lemma Flat.sub (hx : F.Flat Ω X) (hf : F.Ready Ω) : (F.sub X).Ready Ω := by
  refine Valid.ready_of_le { ex := fun hp => (hx.pen hp).sub (hf.ex hp).toLex
                             linear := fun hp => (hf.linear hp).sub (hx.pen hp).toStable
                             sw_iso := fun hs hu => (hf.sw_iso hs hu).subMap (hx.sw hs hu)
                             sw_nat := ?_ } hf ?_
  · intro x y v z t hs hv hz ht
    have ht' := Tower.ren_mem ht hs.color
    rw [HMat.ren_sub] at ht'
    dsimp only [Frame.sub]
    rw [← Arr.subMap_comp (by simp) (hx.sw hs hv).le
          (hx.action (hv.swap hs) (hz.swap hs) ht'),
      ← Arr.subMap_comp (by simp) (hx.action hv hz ht) (hx.sw hs hz).le,
      hf.sw_nat hs hv hz ht]
  · intro w hw
    rw [hx.r_sub hw]
    exact len_mono (hx.le hw)

lemma Flat.quot (hx : F.Flat Ω X) (hf : F.Ready Ω) : (F.quot X).Ready Ω := by
  refine Valid.ready_of_le { ex := fun hp => (hx.pen hp).quot (hf.ex hp)
                             linear := fun hp => (hf.linear hp).quot (hx.pen hp).toStable
                             sw_iso := fun hs hu => (hf.sw_iso hs hu).quotMap
                               (by simpa using hx.le hu) (hx.sw hs hu)
                             sw_nat := ?_ } hf ?_
  · intro x y v z t hs hv hz ht
    have ht' := Tower.ren_mem ht hs.color
    rw [HMat.ren_sub] at ht'
    dsimp only [Frame.quot]
    rw [← Arr.quotMap_comp (by simp) (hx.sw hs hv).le
          (hx.action (hv.swap hs) (hz.swap hs) ht'),
      ← Arr.quotMap_comp (by simp) (hx.action hv hz ht) (hx.sw hs hz).le,
      hf.sw_nat hs hv hz ht]
  · intro w hw
    rw [hx.r_quot hw]
    exact sub_le_self _ (Cut.len_nonneg _)

end
section

variable [T.Laws] [Pen.Laws] [C.Ab] [C.Linear KB] [C.Tensor]
  [C.Length] [C.Ranked] [Laws T C]

lemma Hom.ker (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω) :
    F.Flat Ω (fun w => (a w).ker) where
  pen hp := ha.kernel_flat hf hg hp
  sw hs hu := by
    rw [← (hg.sw_iso hs hu).mono.ker_comp (by rw [(ha.on hu).tgt, src_sw]),
      ha.comm hs hu,
      Arr.ker_comp (by rw [tgt_sw, (ha.on (hu.swap hs)).src])]
    apply (hf.sw_iso hs hu).epi.map_comap
    rw [tgt_sw, ← (ha.on (hu.swap hs)).src]
    exact Arr.ker_le_full _

lemma Hom.im (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω) :
    G.Flat Ω (fun w => (a w).im) where
  pen {p} hp := by
    have he : (F.pen p).HomOn (G.pen p) a (G.pen p).dom := by
      simpa only [Pen.Hom, pen_dom, Set.inter_self] using ha.pen hp
    exact he.flatCut_im (hf.ex hp) (hg.ex hp).toLex (fun _ h => h) (ha.kernel_flat hf hg hp)
  sw hs hu := by
    rw [← Arr.im_comp, ha.comm hs hu]
    exact (hf.sw_iso hs hu).epi.im_comp (by rw [tgt_sw, (ha.on (hu.swap hs)).src])

lemma Hom.map (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω) (hx : F.Flat Ω X) :
    G.Flat Ω (fun w => (a w).map (X w)) :=
  ((ha.comp hx.incl).im (hx.sub hf) hg).congr fun _ hu => by rw [Arr.im_comp, hx.im_incl hu]

lemma Hom.comap (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω) (hy : G.Flat Ω Y) :
    F.Flat Ω (fun w => (a w).comap (Y w)) :=
  ((hy.proj.comp ha).ker hf (hy.quot hg)).congr fun _ hu => by
    rw [Arr.ker_comp (by rw [(ha.on hu).tgt, (hy.proj.on hu).src]), hy.ker_proj hu]

lemma Flat.inf (hx : F.Flat Ω X) (hy : F.Flat Ω Y) (hf : F.Ready Ω) :
    F.Flat Ω (X ⊓ Y) :=
  (hx.incl.map (hx.sub hf) hf (hx.incl.comap (hx.sub hf) hf hy)).congr fun _ hu => by
    rw [Arr.map_comap, hx.im_incl hu]
    rfl

lemma Flat.sup (hx : F.Flat Ω X) (hy : F.Flat Ω Y) (hf : F.Ready Ω) :
    F.Flat Ω (X ⊔ Y) :=
  (hx.proj.comap hf (hx.quot hf) (hx.proj.map hf (hx.quot hf) hy)).congr fun _ hu => by
    rw [Arr.comap_map, hx.ker_proj hu, (hx.proj.on hu).src, inf_eq_left.mpr (hy.le hu)]
    rfl

private lemma Flat.gap_le (hx : F.Flat Ω X) (hy : F.Flat Ω Y) (hf : F.Ready Ω)
    (hu : Good Ω u) {r : ℝ} (hr : ∀ H : Frame T C, H.Ready Ω → H.r u ≤ r * H.r 0) :
    OAI.NumberTheory.HeckeWeil.AR.gap (X u) (Y u) ≤ r * OAI.NumberTheory.HeckeWeil.AR.gap (X 0) (Y 0) := by
  have hg := hy.quot hf
  have hz := hy.proj.map hf hg hx
  have h := hr _ (hz.sub hg)
  rw [hz.r_sub hu, hz.r_sub .zero] at h
  simpa only [proj, Ob.len_map_proj (hy.le hu) (hx.le hu),
    Ob.len_map_proj (hy.le .zero) (hx.le .zero)] using h

lemma Flat.le_at (hx : F.Flat Ω X) (hy : F.Flat Ω Y) (hf : F.Ready Ω)
    (hu : Good Ω u) (hle : X 0 ≤ Y 0) : X u ≤ Y u := by
  obtain ⟨r,_,hr⟩ := exists_rank_bound T C hu
  have h := hx.gap_le hy hf hu hr
  rw [gap_eq_zero.mpr hle, mul_zero] at h
  exact gap_eq_zero.mp (h.antisymm (gap_nonneg ..))

lemma Flat.eq_at (hx : F.Flat Ω X) (hy : F.Flat Ω Y) (hf : F.Ready Ω)
    (hu : Good Ω u) (he : X 0 = Y 0) : X u = Y u :=
  (hx.le_at hy hf hu he.le).antisymm (hy.le_at hx hf hu he.ge)

private lemma Flat.dist_le (hx : F.Flat Ω X) (hy : F.Flat Ω Y) (hf : F.Ready Ω)
    (hu : Good Ω u) {r : ℝ} (hr : ∀ H : Frame T C, H.Ready Ω → H.r u ≤ r * H.r 0) :
    dist (X u) (Y u) ≤ r * dist (X 0) (Y 0) := by
  rw [Cut.dist_eq, Cut.dist_eq, d1, d1, mul_add]
  exact add_le_add (hx.gap_le hy hf hu hr) (hy.gap_le hx hf hu hr)

end

open Filter Topology

private lemma pen_limit [C.Length] [C.Ranked] {P : Pen T C} {x : ℕ → HMat ℕ → C.Cut}
    (hx : ∀ n, P.FlatCut (x n))
    (hl : ∀ ⦃w⦄, w ∈ P.dom → Tendsto (fun n => x n w) atTop (𝓝 (X w))) :

    P.FlatCut X := by
  have hm (f : C.Arr) {w} (hw : w ∈ P.dom) :
      Tendsto (fun n => f.map (x n w)) atTop (𝓝 (f.map (X w))) :=
    f.continuous_map.continuousAt.tendsto.comp (hl hw)
  have hc (f : C.Arr) {w} (hw : w ∈ P.dom) :
      Tendsto (fun n => f.comap (x n w)) atTop (𝓝 (f.comap (X w))) :=
    f.continuous_comap.continuousAt.tendsto.comp (hl hw)
  refine { le := fun hu => le_of_tendsto' (hl hu) (fun n => (hx n).le hu)
           action := fun hu hv hs => le_of_tendsto_of_tendsto' (hm _ hu) (hl hv)
             (fun n => (hx n).action hu hv hs)
           detect := ?_, generate := ?_ }
  · intro w d s t hu hv hd hp
    unfold Pen.Detect
    exact le_of_tendsto_of_tendsto'
      ((hc (P.map w (w+d) s) hv).inf_nhds (hc (P.map w (w+d) t) hv))
      (hl hu) (fun n => (hx n).detect hu hv hd hp)
  · intro w d s t hu hv hw hd hp
    unfold Pen.Generate
    exact le_of_tendsto_of_tendsto' (hl hw)
      ((hm (P.map (w+d) (w+d+d) s) hv).sup_nhds (hm (P.map (w+d) (w+d+d) t) hv))
      (fun n => (hx n).generate hu hv hw hd hp)

private lemma flat_limit [C.Length] [C.Ranked] {x : ℕ → HMat ℕ → C.Cut}
    (hx : ∀ n, F.Flat Ω (x n))
    (hl : ∀ ⦃w⦄, Good Ω w → Tendsto (fun n => x n w) atTop (𝓝 (X w))) :
    F.Flat Ω X where
  pen hp := pen_limit (fun n => (hx n).pen hp) (fun _ hu => hl ⟨_,hp,hu⟩)
  sw {a b w} hs hu := tendsto_nhds_unique_of_eventuallyEq
    ((F.sw a b w).continuous_map.continuousAt.tendsto.comp (hl hu)) (hl (hu.swap hs))
    (Eventually.of_forall fun n => (hx n).sw hs hu)

/-! ### Flat cuts viewed at default -/

/-- A cut at default lifts to a flat cut. -/
def Lifts (F : Frame T C) (Ω : Set Pos) (U : C.Cut) : Prop :=
  ∃ X, F.Flat Ω X ∧ X 0 = U

/-- Lift of a cut at default. -/
def lifted (F : Frame T C) (Ω : Set Pos) (U : C.Cut) :=
  Classical.epsilon (fun X => F.Flat Ω X ∧ X 0 = U)

lemma Flat.lifts (hx : F.Flat Ω X) : F.Lifts Ω (X 0) := ⟨X,hx,rfl⟩

variable {U V : C.Cut}

lemma Lifts.flat (h : F.Lifts Ω U) : F.Flat Ω (F.lifted Ω U) :=
  (Classical.epsilon_spec h).1

lemma Lifts.zero (h : F.Lifts Ω U) : F.lifted Ω U 0 = U :=
  (Classical.epsilon_spec h).2

lemma Lifts.le (h : F.Lifts Ω U) : U ≤ (F.obj 0).full := h.zero ▸ h.flat.le .zero

variable [T.Laws] [Pen.Laws] [C.Ab] [C.Linear KB] [C.Tensor]
  [C.Length] [C.Ranked] [Laws T C]

lemma Flat.lifted_eq (hx : F.Flat Ω X) (hf : F.Ready Ω) (hu : Good Ω u) :
    F.lifted Ω (X 0) u = X u :=
  hx.lifts.flat.eq_at hx hf hu hx.lifts.zero

lemma Lifts.sup (h : F.Lifts Ω U) (h' : F.Lifts Ω V) (hf : F.Ready Ω) :
    F.Lifts Ω (U ⊔ V) := by
  obtain ⟨X,hx,rfl⟩ := h
  obtain ⟨Y,hy,rfl⟩ := h'
  exact (hx.sup hy hf).lifts

lemma Lifts.inf (h : F.Lifts Ω U) (h' : F.Lifts Ω V) (hf : F.Ready Ω) :
    F.Lifts Ω (U ⊓ V) := by
  obtain ⟨X,hx,rfl⟩ := h
  obtain ⟨Y,hy,rfl⟩ := h'
  exact (hx.inf hy hf).lifts

lemma Ready.lipschitz_lifted (hf : F.Ready Ω) (hu : Good Ω u) :
    ∃ r, LipschitzOnWith r (fun W => F.lifted Ω W u) {W | F.Lifts Ω W} := by
  obtain ⟨r,hpos,hr⟩ := exists_rank_bound T C hu
  refine ⟨⟨r,hpos.le⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro A hA B hB
  change F.Lifts Ω A at hA
  change F.Lifts Ω B at hB
  exact (hA.flat.dist_le hB.flat hf hu hr).trans (by rw [hA.zero, hB.zero]; exact le_rfl)

omit [C.Ranked] in
lemma Ready.closed_lifts [C.Complete] (hf : F.Ready Ω) :
    IsClosed {W | F.Lifts Ω W} := by
  apply IsSeqClosed.isClosed
  intro A B h hlim
  change ∀ n, F.Lifts Ω (A n) at h
  have he (w) (hw : Good Ω w) : ∃ Z, Tendsto (fun n => F.lifted Ω (A n) w) atTop (𝓝 Z) := by
    obtain ⟨_,hl⟩ := hf.lipschitz_lifted hw
    have hc := hl.cauchySeq_comp hlim.cauchySeq (Set.range_subset_iff.mpr h)
    have hr : IsComplete (Set.Iic (F.obj w).full) :=
      completeSpace_coe_iff_isComplete.mp (Sheet.Complete.complete _)
    obtain ⟨Z,_,hz⟩ := cauchySeq_tendsto_of_isComplete hr
      (fun n => (h n).flat.le hw) hc
    exact ⟨_,hz⟩
  choose! Z hZ using he
  exact ⟨Z, flat_limit (fun n => (h n).flat) hZ,
    tendsto_nhds_unique_of_eventuallyEq (hZ _ .zero) hlim
      (Eventually.of_forall fun n => (h n).zero)⟩


/-- Projector for complementary lifting cuts. -/
lemma Lifts.project (h : F.Lifts Ω U) (h' : F.Lifts Ω V) (hf : F.Ready Ω)
    (hd : Disjoint U V) (hs : U ⊔ V = F.full 0) :
    F.Ent Ω F ((F.obj 0).project U V) := by
  obtain ⟨X,hx,rfl⟩ := h
  obtain ⟨Y,hy,rfl⟩ := h'
  have d {w} (hw : Good Ω w) : Disjoint (X w) (Y w) :=
    disjoint_iff.mpr ((hx.inf hy hf).eq_at hf.flat_bot hf hw (disjoint_iff.mp hd))
  have s {w} (hw : Good Ω w) : X w ⊔ Y w = F.full w :=
    (hx.sup hy hf).eq_at hf.flat_full hf hw hs
  let e w := (F.obj w).project (X w) (Y w)
  have p {w} (hw : Good Ω w) : (e w).ProjOn (F.obj w) (X w) :=
    Ob.projOn_project (d hw) (s hw)
  have k {w} (hw : Good Ω w) : (e w).ker = Y w :=
    Ob.ker_project (d hw) (s hw)
  refine ⟨e, ⟨fun hw => (p hw).toOn, ?_, ?_⟩, rfl⟩
  · intro w z t hw hz ht
    rw [(p hw).intertwine_iff (p hz).toProj (F.map_on ..), (p hw).im, (p hz).im, k hw, k hz]
    exact ⟨hx.action hw hz ht, hy.action hw hz ht⟩
  · intro x y w hxy hw
    have hz := hw.swap hxy
    rw [(p hw).intertwine_iff (p hz).toProj (F.sw_on ..), (p hw).im, (p hz).im, k hw, k hz]
    exact ⟨(hx.sw hxy hw).le, (hy.sw hxy hw).le⟩

lemma Hom.epi (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω) (he : (a 0).Epi)
    (hu : Good Ω u) : (a u).Epi := by
  have h0 : (a 0).im = G.full 0 := by rw [he.im, (ha.on .zero).tgt]
  have h : (a u).im = G.full u := (ha.im hf hg).eq_at hg.flat_full hg hu h0
  rw [Arr.Epi, (ha.on hu).tgt]
  exact h

lemma Hom.mono_at (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω)
    (hm : (a 0).Mono) (hu : Good Ω u) : (a u).Mono :=
  (ha.ker hf hg).eq_at hf.flat_bot hf hu hm

variable {f : C.Arr}

lemma Ent.im (h : F.Ent Ω G f) (hf : F.Ready Ω) (hg : G.Ready Ω) : G.Lifts Ω f.im := by
  obtain ⟨_,ha,rfl⟩ := h
  exact (ha.im hf hg).lifts

lemma Ent.ker (h : F.Ent Ω G f) (hf : F.Ready Ω) (hg : G.Ready Ω) : F.Lifts Ω f.ker := by
  obtain ⟨_,ha,rfl⟩ := h
  exact (ha.ker hf hg).lifts

lemma Ent.r_le_quot (h : F.Ent Ω G f) (hf : F.Ready Ω) (hg : G.Ready Ω)
    (he : f.Epi) (hx : F.Flat Ω X) (hker : X 0 ≤ f.ker) (hu : Good Ω u) :
    G.r u ≤ (F.quot X).r u := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [hx.r_quot hu, le_sub_iff_add_le, Frame.r, Frame.r,
    ← (ha.on hu).src, ← (ha.on hu).tgt,
    ← (a u).len_add_ker, ← Arr.len_im, (ha.epi hf hg he hu).im]
  exact add_le_add le_rfl (len_mono (hx.le_at (ha.ker hf hg) hf hu hker))

lemma Ent.r_le (h : F.Ent Ω G f) (hf : F.Ready Ω) (hg : G.Ready Ω)
    (hm : f.Mono) (hu : Good Ω u) : F.r u ≤ G.r u := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [Frame.r, Frame.r, ← (ha.on hu).src, ← (ha.on hu).tgt]
  exact (ha.mono_at hf hg hm hu).rk_le

lemma Ent.into {H : Frame T C} {i : C.Arr}
    (h : F.Ent Ω G f) (hi : H.Ent Ω G i)
    (hf : F.Ready Ω) (hg : G.Ready Ω) (hh : H.Ready Ω)
    (hm : i.Mono) (hle : f.im ≤ i.im) : F.Ent Ω H (f.into i) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := hi
  let z w := (a w).into (b w)
  have hon {w} (hw : Good Ω w) : z w :ₒ F.obj w ⟶ H.obj w :=
    ⟨by simp [z, (ha.on hw).src], by simp [z, (hb.on hw).src]⟩
  have he {w} (hw : Good Ω w) : b w ⊚ z w = a w :=
    Arr.comp_into (hb.mono_at hh hg hm hw)
      (by rw [(ha.on hw).tgt, (hb.on hw).tgt]) ((ha.im hf hg).le_at (hb.im hh hg) hg hw hle)
  refine ⟨z, ⟨fun hw => hon hw, ?_, ?_⟩, rfl⟩
  · intro w v t hw hv ht
    apply (hb.mono_at hh hg hm hv).cancel
      (by simp [(hb.on hv).src]) (by simp [(hb.on hv).src, (hon hv).tgt])
    rw [← Arr.comp_assoc, ← hb.natural hw hv ht, Arr.comp_assoc, he hw,
      ha.natural hw hv ht, ← Arr.comp_assoc, he hv]
  · intro x y w hs hw
    have hv := hw.swap hs
    apply (hb.mono_at hh hg hm hv).cancel
      (by simp [(hb.on hv).src]) (by simp [(hb.on hv).src, (hon hv).tgt])
    rw [← Arr.comp_assoc, ← hb.comm hs hw, Arr.comp_assoc, he hw,
      ha.comm hs hw, ← Arr.comp_assoc, he hv]

lemma Ent.split {e} (h : F.Ent Ω F e) (hf : F.Ready Ω) (he : e ⊚ e = e) :
    ∃ (H : Frame T C) (i p : C.Arr), H.Ready Ω ∧ H.Ent Ω F i ∧ F.Ent Ω H p ∧
      p ⊚ i = (H.obj 0).id ∧ i ⊚ p = e := by
  obtain ⟨Z,hz,h0⟩ := h.im hf hf
  let i := F.incl Z 0
  have hi : (F.sub Z).Ent Ω F i := hz.incl.ent
  have hm : i.Mono := Ob.mono_incl ..
  have hie : i.im = e.im := (hz.im_incl .zero).trans h0
  have hp := h.into hi hf hf (hz.sub hf) hm hie.ge
  have hc := Arr.comp_into hm (by rw [h.on.tgt, hi.on.tgt]) hie.ge
  refine ⟨_, _, _, hz.sub hf, hi, hp, ?_, hc⟩
  apply hm.cancel (by rw [Arr.tgt_comp, hp.on.tgt, hi.on.src])
    (by rw [hi.on.src]; simp)
  have hproj : e.Proj (F.obj 0) := ⟨h.on, he⟩
  rw [← Arr.comp_assoc, hc, (hproj.comp_eq_iff hi.on.tgt).mpr hie.le, ← hi.on.src]
  simp

end OAI.NumberTheory.BSD.RADCOM.SF.Frame
