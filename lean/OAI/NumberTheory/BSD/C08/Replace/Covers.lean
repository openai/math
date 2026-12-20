module
public import OAI.NumberTheory.BSD.C08.Replace.Bridge
public import OAI.NumberTheory.BSD.Cat.Ultra.Link
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Arrow.Metric

@[expose] public section
noncomputable section
open Function Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

section criterion

variable {D : Stage} {x y : D.Obj}

private theorem exists_iso_graph (R : (x ×ₒ y).Cut)
    (hf : (x.fst y).map R = ⊤)
    (hs : (x.snd y).map R = ⊤)
    (hf0 : (x.fst y).map (R ⊓ (x.snd y).ker) = ⊥)
    (hs0 : (x.snd y).map (R ⊓ (x.fst y).ker) = ⊥) :
    ∃ e : x ≅ₒ y, R = e.hom.graph := by
  have hker : R ⊓ (x.fst y).ker = ⊥ := by
    refine le_bot_iff.mp fun p hp => Cut.mem_bot.mpr (Prod.ext (Hom.mem_ker.mp hp.2) ?_)
    exact Cut.mem_bot.mp (Hom.map_le.mp hs0.le hp)
  obtain ⟨g,rfl⟩ := (Hom.exists_graph_iff R).mpr ⟨hf, hker⟩
  refine ⟨⟨g,?_,?_⟩,rfl⟩
  · rw [← Hom.ker_eq_bot]
    refine le_bot_iff.mp fun a ha => ?_
    have h : (a, g a) ∈ g.graph ⊓ (x.snd y).ker := ⟨g.graph_mem a,ha⟩
    exact Hom.map_le.mp hf0.le h
  · intro b
    obtain ⟨p,hp,rfl⟩ := Hom.mem_map.mp (hs.ge (Cut.mem_top (x := b)))
    exact ⟨p.1,hp⟩

end criterion

variable {I : Type*} {C : I → Stage} {D : Stage}
variable {A B X Y A' B' X' Y' : ∀ i, (C i).Obj}
variable (P : ∀ i, (A i).Pose (X i)) (Q : ∀ i, (B i).Pose (Y i))
variable (f : ∀ i, A i ⟶ₒ B i)

variable {T : Transport C D} [T.Exact]
variable {x y x' y' : D.Obj}
variable (l : T.Link X x) (m : T.Link Y y)

/-- Bridge transports to graph of iso. -/
def Covers (e : x ≅ₒ y) : Prop :=
  (l.prod m).relCut (fun i => (P i).bridge (Q i) (f i)) e.hom.graph

variable {P Q f l m} {e : x ≅ₒ y}

theorem Covers.graph (h : Covers P Q f l m e) :
    (l.prod m).relCut (fun i => (P i).bridge (Q i) (f i)) e.hom.graph := h

theorem Covers.unique {e' : x ≅ₒ y} (h : Covers P Q f l m e)
    (h' : Covers P Q f l m e') : e = e' := by
  have eq := h.graph.unique h'.graph
  ext a
  exact eq.ge (e'.hom.graph_mem a)

variable (P Q f)

/-- Image under transported bridge. -/
theorem rel_right {R}
    (h : (l.prod m).relCut (fun i => (P i).bridge (Q i) (f i)) R)
    {U u} (k : l.relCut U u) :
    m.relCut (fun i => (Q i).part ((f i).map ((P i).pre (U i))))
      ((x.snd y).map (R ⊓ (x.fst y).comap u)) :=
  ((l.rel_snd m).map (h.inf ((l.rel_fst m).comap k))).congr (fun _ => right_bridge ..)

/-- Preimage under transported bridge. -/
theorem rel_left {R}
    (h : (l.prod m).relCut (fun i => (P i).bridge (Q i) (f i)) R)
    {V v} (k : m.relCut V v) :
    l.relCut (fun i => (P i).part ((f i).comap ((Q i).pre (V i))))
      ((x.fst y).map (R ⊓ (x.snd y).comap v)) :=
  ((l.rel_fst m).map (h.inf ((l.rel_snd m).comap k))).congr (fun _ => left_bridge ..)

variable {P Q f}

theorem Covers.map (h : Covers P Q f l m e) {U u} (k : l.relCut U u) :
    m.relCut (fun i => (Q i).part ((f i).map ((P i).pre (U i)))) (e.hom.map u) := by
  have r := rel_right P Q f h.graph k
  rw [inf_comm, ← Hom.graphOn, Hom.snd_map_graphOn] at r
  exact r

variable (P Q f l m)
theorem exists_covers
    (h₁ : m.relCut (fun i => (Q i).part ((f i).map ((P i).pre ⊥))) ⊥)
    (h₂ : m.relCut (fun i => (Q i).part ((f i).map ((P i).pre ⊤))) ⊤)
    (h₃ : l.relCut (fun i => (P i).part ((f i).comap ((Q i).pre ⊥))) ⊥)
    (h₄ : l.relCut (fun i => (P i).part ((f i).comap ((Q i).pre ⊤))) ⊤) :
    ∃ e, Covers P Q f l m e := by
  have r := (l.prod m).rel_cut (fun i => (P i).bridge (Q i) (f i))
  apply exists_iso_graph
  · simpa using (rel_left P Q f r m.rel_top).unique h₄
  · simpa using (rel_right P Q f r l.rel_top).unique h₂
  · exact (rel_left P Q f r m.rel_bot).unique h₃
  · exact (rel_right P Q f r l.rel_bot).unique h₁

variable {P Q f l m}
variable {P' : ∀ i, (A' i).Pose (X' i)} {Q' : ∀ i, (B' i).Pose (Y' i)}
variable {f' : ∀ i, A' i ⟶ₒ B' i}
variable {l' : T.Link X' x'} {m' : T.Link Y' y'} {e' : x' ≅ₒ y'}

/-- Naturality under commuting maps of intervals. -/
theorem Covers.natural
    (h : Covers P Q f l m e) (h' : Covers P' Q' f' l' m' e')
    (g : ∀ i, A i ⟶ₒ A' i) (j : ∀ i, B i ⟶ₒ B' i)
    {G ga J jb} (rg : l.relHom l' G ga) (rj : m.relHom m' J jb)
    (dp : ∀ i, (P i).Desc (P' i) (g i) (G i))
    (dq : ∀ i, (Q i).Desc (Q' i) (j i) (J i))
    (sq : ∀ i, (j i).comp (f i) = (f' i).comp (g i)) :
    jb.comp e.hom = e'.hom.comp ga := by
  have r := (rg.prodMap rj).sends h.graph h'.graph fun i =>
    map_bridge_le _ _ _ (dp i) (dq i) (sq i)
  ext a
  exact (Hom.mem_graph.mp (Hom.map_le.mp r (e.hom.graph_mem a))).symm

theorem Covers.prod (h : Covers P Q f l m e) (h' : Covers P' Q' f' l' m' e') :
    Covers (fun i => (P i).prod (P' i)) (fun i => (Q i).prod (Q' i))
      (fun i => (f i).prodMap (f' i)) (l.prod l') (m.prod m') (e.prod e') := by
  have gg : ((x.fst x').prodMap (y.fst y')).comap e.hom.graph ⊓
      ((x.snd x').prodMap (y.snd y')).comap e'.hom.graph = (e.prod e').hom.graph :=
    Cut.ext fun _ => by
      rw [Cut.mem_inf, Hom.mem_graph]; rw [Prod.ext_iff]; rfl
  unfold Covers
  rw [← gg]
  refine ((((l.rel_fst l').prodMap (m.rel_fst m')).comap h.graph).inf
    (((l.rel_snd l').prodMap (m.rel_snd m')).comap h'.graph)).congr ?_
  intro i
  ext p
  rw [Cut.mem_inf, Hom.mem_comap, Hom.mem_comap, mem_bridge, mem_bridge, mem_bridge]
  simp only [prod_coin]
  constructor
  · rintro ⟨⟨a,hp,hq⟩,⟨a',hp',hq'⟩⟩
    exact ⟨(a,a'),⟨hp,hp'⟩,hq,hq'⟩
  · rintro ⟨a,⟨hp,hp'⟩,hq,hq'⟩
    exact ⟨⟨_,hp,hq⟩,⟨_,hp',hq'⟩⟩

/-- Change of coordinates in source/target poses. -/
theorem Covers.change (h : Covers P Q f l m e)
    (g : ∀ i, A' i ≅ₒ A i) (j : ∀ i, B' i ≅ₒ B i)
    {G ga J jb} (rg : l'.relIso l G ga) (rj : m'.relIso m J jb)
    (dp : ∀ i a b, (P i).Coin (g i a) (G i b) ↔ (P' i).Coin a b)
    (dq : ∀ i a b, (Q i).Coin (j i a) (J i b) ↔ (Q' i).Coin a b)
    (sq : ∀ i a, f i (g i a) = j i (f' i a))
    (eq : ∀ a : x', e (ga a) = jb (e' a)) :
    Covers P' Q' f' l' m' e' := by
  have gg : (ga.hom.prodMap jb.hom).comap e.hom.graph = e'.hom.graph := by
    ext p
    change e (ga p.1) = jb p.2 ↔ e' p.1 = p.2
    rw [eq, jb.injective.eq_iff]
  unfold Covers
  rw [← gg]
  refine ((rg.hom.prodMap rj.hom).comap h.graph).congr ?_
  intro i
  ext p
  rw [Hom.mem_comap]
  change (G i p.1, J i p.2) ∈ (P i).bridge (Q i) (f i) ↔ _
  rw [mem_bridge, mem_bridge, (g i).surjective.exists]
  simp only [sq, dp, dq]

/-- Relink the same source and target. -/
theorem Covers.relink (h : Covers P Q f l m e)
    {k : T.Link X x'} {n : T.Link Y y'} {a b}
    (r : l.relIso k (fun _ => .refl _) a) (s : m.relIso n (fun _ => .refl _) b)
    (eq : ∀ t : x, e' (a t) = b (e t)) :
    Covers P Q f k n e' := by
  have r' : k.relIso l (fun _ => .refl _) a.symm :=
    r.symm.congr (by intro; ext t; exact (Iso.refl _).apply_symm_apply t)
  have s' : n.relIso m (fun _ => .refl _) b.symm :=
    s.symm.congr (by intro; ext t; exact (Iso.refl _).apply_symm_apply t)
  refine h.change (fun _ => .refl _) (fun _ => .refl _) r' s'
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun t => b.injective ?_)
  simp [← eq]

theorem Covers.refl_left (h : Covers P Q f l m e) :
    Covers P Q f (l.relink e) m (.refl y) :=
  h.relink (l.rel_relink e) m.rel_refl (fun _ => rfl)

theorem Covers.refl_right (h : Covers P Q f l m e) :
    Covers P Q f l (m.relink e.symm) (.refl x) :=
  h.relink l.rel_refl (m.rel_relink _) (fun t => (e.symm_apply_apply t).symm)

/-! ## Rank limits -/

section
variable [∀ i, (C i).Full] [D.Strict] {u : Ultrafilter I} (lim : T.Limit u)
include lim

private theorem relCut_dist {U V : ∀ i, (X i).Cut} {t}
    (h : l.relCut U t)
    (h' : Tendsto (fun i => dist (U i) (V i)) u (𝓝 0)) :
    l.relCut V t :=
  ((lim.eq_iff h (l.rel_cut V)).mpr (by simpa [dist_eq_d1] using h')).symm

theorem Covers.close (h : Covers P Q f l m e) {U V}
    (hc : Close u P Q f U V) {t} (k : l.relCut U t) :
    m.relCut V (e.hom.map t) :=
  relCut_dist lim (h.map k) hc.right

private theorem relCut_dist' {U V : ∀ i, (X i).Cut} {t}
    (h : l.relCut U t)
    (h' : Tendsto (fun i => dist (V i) (U i)) u (𝓝 0)) :
    l.relCut V t :=
  relCut_dist lim h (h'.congr fun _ => dist_comm ..)

theorem Near.exists_covers (h : Near u P Q f)
    (l : T.Link X x) (m : T.Link Y y) :
    ∃ e, Covers P Q f l m e :=
  Pose.exists_covers _ _ _ _ _
    (relCut_dist' lim m.rel_bot h.bot.right)
    (relCut_dist' lim m.rel_top h.top.right)
    (relCut_dist' lim l.rel_bot (h.bot.left h))
    (relCut_dist' lim l.rel_top (h.top.left h))

theorem Near.exists_refl_left (h : Near u P Q f)
    (a : T.adm X) (m : T.Link Y y) :
    ∃ l, Covers P Q f l m (.refl y) := by
  obtain ⟨_,he⟩ := h.exists_covers lim (T.root a) m
  exact ⟨_, he.refl_left⟩

theorem Near.exists_refl_right (h : Near u P Q f)
    (l : T.Link X x) (b : T.adm Y) :
    ∃ m, Covers P Q f l m (.refl x) := by
  obtain ⟨_,he⟩ := h.exists_covers lim l (T.root b)
  exact ⟨_, he.refl_right⟩

end

/-! ## Further estimates -/

variable [∀ i, (C i).Full] {v : Filter I}

theorem Near.part (h : Near v P Q f)
    {U : ∀ i, (A i).Cut} {V : ∀ i, (B i).Cut}
    (k : Tendsto (fun i => dist ((f i).map (U i)) (V i)) v (𝓝 0)) :
    Close v P Q f (fun i => (P i).part (U i)) (fun i => (Q i).part (V i)) := by
  have b := h.hi.add (h.lo.add k)
  rw [add_zero, add_zero] at b
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ b
  filter_upwards [h.bij] with i hi
  have inf (S T) : (f i).map (S ⊓ T) = (f i).map S ⊓ (f i).map T := by
    rw [← Hom.map_inf_comap, Hom.comap_map_of_injective hi.1]
  rw [pre_part, pre_part, inf, Hom.map_sup]
  simp only [dist_eq_d1]
  exact (d1_inf_le ..).trans (add_le_add le_rfl (d1_sup_le ..))

private theorem len_sub (h : Near v P Q f)
    {U : ∀ i, (A i).Cut} {V : ∀ i, (B i).Cut}
    (k : Tendsto (fun i => dist ((f i).map (U i)) (V i)) v (𝓝 0)) :
    Tendsto (fun i => len (U i) - len (V i)) v (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ k
  filter_upwards [h.bij] with i hi
  simp only [Function.comp_apply]
  rw [← Hom.len_map_of_injective hi.1, dist_eq_d1]
  exact abs_sub_le_d1 ..

theorem Close.len {U V} (hc : Close v P Q f U V) (h : Near v P Q f) :
    Tendsto (fun i => len (U i) - len (V i)) v (𝓝 0) := by
  have t := (len_sub h hc).sub (len_sub h h.lo)
  rw [sub_zero] at t
  exact t.congr fun i => by rw [len_pre,len_pre]; ring

theorem Near.vol_sub (h : Near v P Q f) :
    Tendsto (fun i => (X i).vol - (Y i).vol) v (𝓝 0) :=
  h.top.len h

theorem Near.tendsto_vol_iff (h : Near v P Q f) {r : ℝ} :
    Tendsto (fun i => (X i).vol) v (𝓝 r) ↔ Tendsto (fun i => (Y i).vol) v (𝓝 r) :=
  ⟨fun t => by simpa using t.sub h.vol_sub,
   fun t => by simpa using h.vol_sub.add t⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose
