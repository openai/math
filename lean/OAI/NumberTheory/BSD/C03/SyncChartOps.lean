module
public import OAI.NumberTheory.BSD.C03.SyncChart
import OAI.NumberTheory.BSD.Cat.LinkCut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.SyncChart
open ShaFiniteness Stage Obj HeckeWeil.AR Function

variable {A : AC} {S : Stage} (Q : SyncChart A S)
variable (B D E : A.Bundle) {x y z : S.Obj} (l : Q.F.Link B.obj x)
  (m : Q.F.Link D.obj y) (n : Q.F.Link E.obj z)

@[simp] theorem spec'_link (U : B.Cut) :
    Q.spec' B (Q.link B) U = Q.spec B U := by simp [spec']

theorem change_spec' (l' : Q.F.Link B.obj y) (U : B.Cut) :
    (l.change l').hom.map (Q.spec' B l U) = Q.spec' B l' U := by
  rw [spec', ← Hom.comp_map, ← Iso.trans_hom, AddFun.Link.change_trans, spec']

variable [Q.Good]

/-! ### Size arguments -/

@[simp] theorem wt_bot : Q.wt (⊥ : x.Cut) = 0 := by
  have h := wt_rank (Q := Q) x.id ⊥
  simpa using h

theorem wt_map_of_injective {f : x ⟶ₒ y} (hf : Injective f) (U : x.Cut) :
    Q.wt (f.map U) = Q.wt U := by
  simpa [Hom.ker_eq_bot.mpr hf] using wt_rank (Q := Q) f U

@[simp] theorem wt_map_iso (e : x ≅ₒ y) (U : x.Cut) :
    Q.wt (e.hom.map U) = Q.wt U :=
  Q.wt_map_of_injective e.bijective.1 U

theorem wt_spec' (U : B.Cut) : Q.wt (Q.spec' B l U) = Q.scale * len U := by
  simp [spec', wt_spec]

theorem wt_graphOn (f : x ⟶ₒ y) (U : x.Cut) :
    Q.wt (f.graphOn U) = Q.wt U := by
  have h : (x.id.prod f).map U = f.graphOn U := by
    apply le_antisymm
    · exact Hom.map_le.mpr fun _ ha => Hom.mem_graphOn.mpr ⟨ha,rfl⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha, rfl⟩ := (show a ∈ U ∧ f a = b from Hom.mem_graphOn.mp hab)
      exact (x.id.prod f).map_mem ha
  rw [← h]
  exact Q.wt_map_of_injective (fun _ _ e => congrArg Prod.fst e) U

include l in
theorem eq_of_wt {U V : x.Cut} (h : U ≤ V) (he : Q.wt U = Q.wt V) : U = V := by
  by_contra hne
  exact (wt_strictMono (Q := Q) B l (h.lt_of_ne hne)).ne he

@[simp] theorem spec_top : Q.spec B ⊤ = ⊤ :=
  Q.eq_of_wt B (Q.link B) le_top (by rw [wt_spec, wt_total]; rfl)

@[simp] theorem spec_bot : Q.spec B ⊥ = ⊥ :=
  (Q.eq_of_wt B (Q.link B) bot_le (by simp [wt_spec])).symm

@[simp] theorem spec'_top : Q.spec' B l ⊤ = ⊤ := by simp [spec']

@[simp] theorem spec'_bot : Q.spec' B l ⊥ = ⊥ := by simp [spec']

theorem wt_spec'_graphOn (f : B.fiber ⟶ₒ D.fiber) (U : B.Cut) (g : x ⟶ₒ y) :
    Q.wt (Q.spec' (B ×ᵦ D) (l.prod m) (f.graphOn U)) =
      Q.wt (g.graphOn (Q.spec' B l U)) := by
  rw [wt_spec', wt_graphOn, wt_spec']
  exact congrArg _ (Hom.len_graphOn f U)

theorem wt_spec'_graph (f : B.fiber ⟶ₒ D.fiber) (g : x ⟶ₒ y) :
    Q.wt (Q.spec' (B ×ᵦ D) (l.prod m) f.graph) = Q.wt g.graph := by
  simpa [Hom.graphOn] using Q.wt_spec'_graphOn B D l m f ⊤ g

variable {B D E}

theorem respect' (f : B ⟶ᵦ D) (l : Q.F.Link B.obj x) (m : Q.F.Link D.obj y)
    {g : x ⟶ₒ y} (hg : l.relHom m f.obj g)
    {U : B.Cut} {V : D.Cut} (h : f.fiber.map U ≤ V) :
    g.map (Q.spec' B l U) ≤ Q.spec' D m V := by
  rw [← hg.eq, spec', spec', ← Hom.comp_map,
    ← (Q.link B).change_map (Q.link D), Hom.comp_map]
  exact Hom.map_mono _ (respect f h)

theorem spec'_mono (B) (l : Q.F.Link B.obj x) : Monotone (Q.spec' B l) := by
  intro U V h
  have hk : B.id.fiber.map U ≤ V := by simpa
  simpa using Q.respect' B.id l l l.rel_id hk

variable {Q l m n} {f : B.fiber ⟶ₒ D.fiber} {f' : x ⟶ₒ y}

theorem sync_of_le (h : Q.spec' (B ×ᵦ D) (l.prod m) f.graph ≤ f'.graph) :
    Q.Sync B D l m f f' :=
  Q.eq_of_wt (B ×ᵦ D) (l.prod m) h (Q.wt_spec'_graph ..)

theorem sync_of_ge (h : f'.graph ≤ Q.spec' (B ×ᵦ D) (l.prod m) f.graph) :
    Q.Sync B D l m f f' :=
  (Q.eq_of_wt (B ×ᵦ D) (l.prod m) h (Q.wt_spec'_graph ..).symm).symm

/-! ### Restricted graph and preservation of cuts -/

theorem Sync.graphOn (hf : Q.Sync B D l m f f') (U : B.Cut) :
    Q.spec' (B ×ᵦ D) (l.prod m) (f.graphOn U) = f'.graphOn (Q.spec' B l U) := by
  refine Q.eq_of_wt (B ×ᵦ D) (l.prod m) ?_ (Q.wt_spec'_graphOn ..)
  have hsub : f.graphOn U ≤ f.graph := inf_le_right
  have hsub' : Q.spec' (B ×ᵦ D) (l.prod m) (f.graphOn U) ≤ f'.graph :=
    (Q.spec'_mono (B ×ᵦ D) (l.prod m) hsub).trans_eq hf.eq
  have hp := Q.respect' (B.fst D) (l.prod m) l (l.rel_fst m) (f.fst_map_graphOn U).le
  exact le_inf (Hom.map_le.mp hp) hsub'

theorem Sync.respect' (hf : Q.Sync B D l m f f') {U : B.Cut} {V : D.Cut}
    (h : f.map U ≤ V) :
    f'.map (Q.spec' B l U) ≤ Q.spec' D m V := by
  rw [← Hom.snd_map_graphOn, ← hf.graphOn]
  exact Q.respect' (B.snd D) (l.prod m) m (l.rel_snd m) ((f.snd_map_graphOn U).trans_le h)

theorem Sync.respect {f' : Q.obj B ⟶ₒ Q.obj D}
    (hf : Q.Sync B D (Q.link B) (Q.link D) f f') {U : B.Cut} {V : D.Cut}
    (h : f.map U ≤ V) :
    f'.map (Q.spec B U) ≤ Q.spec D V := by simpa using hf.respect' h

/-! ### Test by a pair of bundle arrows -/

theorem Sync.test (hf : Q.Sync B D l m f f') (a : E ⟶ᵦ B) (b : E ⟶ᵦ D)
    {a' : z ⟶ₒ x} {b' : z ⟶ₒ y}
    (ha : n.relHom l a.obj a') (hb : n.relHom m b.obj b')
    {U : E.Cut} (h : ∀ v ∈ U, f (a.fiber v) = b.fiber v) {w : z}
    (hw : w ∈ Q.spec' E n U) :
    f' (a' w) = b' w := by
  have hs : (a.prod b).fiber.map U ≤ f.graph :=
    Hom.map_le.mpr fun _ hv => h _ hv
  have hs' := Q.respect' (a.prod b) n (l.prod m) (ha.prod hb) hs
  exact (hs'.trans_eq hf.eq) ((a'.prod b').map_mem hw)

theorem sync_of_test (h : ∀ (K : A.Bundle) (w : S.Obj) (k : Q.F.Link K.obj w) (U : K.Cut)
    (a : K ⟶ᵦ B) (b : K ⟶ᵦ D) (a' : w ⟶ₒ x) (b' : w ⟶ₒ y),
    k.relHom l a.obj a' → k.relHom m b.obj b' →
    (∀ v ∈ U, f (a.fiber v) = b.fiber v) →
    ∀ w0 ∈ Q.spec' K k U, f' (a' w0) = b' w0) :
    Q.Sync B D l m f f' :=
  sync_of_le fun w hw =>
    h (B ×ᵦ D) _ (l.prod m) f.graph (B.fst D) (B.snd D) _ _ (l.rel_fst m) (l.rel_snd m)
      (fun _ hv => hv) w hw

/-- Bundle maps specialize. -/
theorem sync_hom (Q : SyncChart A S) [Q.Good] (f : B ⟶ᵦ D)
    (l : Q.F.Link B.obj x) (m : Q.F.Link D.obj y)
    {f' : x ⟶ₒ y} (hf : l.relHom m f.obj f') :
    Q.Sync B D l m f.fiber f' := by
  apply sync_of_ge
  have h : (B.id.prod f).fiber.map ⊤ ≤ f.fiber.graph :=
    Hom.map_le.mpr fun _ _ => rfl
  have h' := Q.respect' (B.id.prod f) l (l.prod m) (l.rel_id.prod hf) h
  rintro ⟨u,v⟩ (huv : f' u = v)
  subst v
  exact h' ((x.id.prod f').map_mem (by simp : u ∈ Q.spec' B l ⊤))

section
variable (Q B D l m)

theorem sync_id : Q.Sync B B l l B.fiber.id x.id :=
  Q.sync_hom B.id l l l.rel_id

theorem sync_change (l' : Q.F.Link B.obj y) :
    Q.Sync B B l l' B.fiber.id (l.change l').hom :=
  Q.sync_hom B.id l l' (l.rel_change l').hom

theorem sync_zero : Q.Sync B D l m 0 0 :=
  Q.sync_hom (0 : B ⟶ᵦ D) l m (l.rel_zero m)

theorem sync_fst :
    Q.Sync (B ×ᵦ D) B (l.prod m) l (B.fiber.fst D.fiber) (x.fst y) :=
  Q.sync_hom (B.fst D) (l.prod m) l (l.rel_fst m)

theorem sync_snd :
    Q.Sync (B ×ᵦ D) D (l.prod m) m (B.fiber.snd D.fiber) (x.snd y) :=
  Q.sync_hom (B.snd D) (l.prod m) m (l.rel_snd m)

end

namespace Sync

private theorem pre (hf : Q.Sync B D l m f f') (g : E ⟶ᵦ B) {g' : z ⟶ₒ x}
    (hg : n.relHom l g.obj g') :
    Q.Sync E D n m (f ∘ₒ g.fiber) (f' ∘ₒ g') := by
  apply sync_of_test
  intro _ _ _ _ a b _ _ ha hb h _ hw
  exact hf.test (g ∘ᵦ a) b (hg.comp ha) hb h hw

theorem prod (hf : Q.Sync B D l m f f') {g : B.fiber ⟶ₒ E.fiber} {g' : x ⟶ₒ z}
    (hg : Q.Sync B E l n g g') :
    Q.Sync B (D ×ᵦ E) l (m.prod n) (f.prod g) (f'.prod g') := by
  apply sync_of_test
  intro _ _ _ U a b _ _ ha hb h _ hw
  apply Prod.ext
  · exact hf.test a (D.fst E ∘ᵦ b) ha ((m.rel_fst n).comp hb) (U := U)
      (fun _ hu => congrArg Prod.fst (h _ hu)) hw
  · exact hg.test a (D.snd E ∘ᵦ b) ha ((m.rel_snd n).comp hb) (U := U)
      (fun _ hu => congrArg Prod.snd (h _ hu)) hw

theorem prodMap (hf : Q.Sync B D l m f f') {K : A.Bundle} {w : S.Obj} {k : Q.F.Link K.obj w}
    {g : E.fiber ⟶ₒ K.fiber} {g' : z ⟶ₒ w} (hg : Q.Sync E K n k g g') :
    Q.Sync (B ×ᵦ E) (D ×ᵦ K) (l.prod n) (m.prod k) (f.prodMap g) (f'.prodMap g') :=
  (hf.pre (B.fst E) (l.rel_fst n)).prod (hg.pre (B.snd E) (l.rel_snd n))

theorem comp {g : D.fiber ⟶ₒ E.fiber} {g' : y ⟶ₒ z}
    (hg : Q.Sync D E m n g g') (hf : Q.Sync B D l m f f') :
    Q.Sync B E l n (g ∘ₒ f) (g' ∘ₒ f') := by
  apply sync_of_ge
  have h : (B.fiber.id.prodMap g).map f.graph ≤ (g ∘ₒ f).graph :=
    Hom.map_le.mpr fun _ hu => congrArg g (Hom.mem_graph.mp hu)
  have h' := ((Q.sync_id B l).prodMap hg).respect' h
  rw [hf.eq] at h'
  rintro ⟨u,v⟩ (huv : g' (f' u) = v)
  subst v
  exact h' ((x.id.prodMap g').map_mem (f'.graph_mem u))

theorem add (hf : Q.Sync B D l m f f') {g : B.fiber ⟶ₒ D.fiber} {g' : x ⟶ₒ y}
    (hg : Q.Sync B D l m g g') :
    Q.Sync B D l m (f + g) (f' + g') := by
  have hm : (m.prod m).relHom m ((D.obj.fst D.obj) + (D.obj.snd D.obj)) (y.fst y + y.snd y) := by
    rw [AddFun.Link.relHom, AddFun.Link.map_add, (m.rel_fst m).eq, (m.rel_snd m).eq]
  have s := (Q.sync_hom (D.fst D + D.snd D) (m.prod m) m hm).comp (hf.prod hg)
  exact s

theorem neg (hf : Q.Sync B D l m f f') : Q.Sync B D l m (-f) (-f') := by
  have hm : m.relHom m (-D.obj.id) (-y.id) :=
    (map_neg (m.mapAdd m) D.obj.id).trans (congrArg Neg.neg m.map_id)
  have s := (Q.sync_hom (-D.id) m m hm).comp hf
  exact s

theorem sub (hf : Q.Sync B D l m f f') {g : B.fiber ⟶ₒ D.fiber} {g' : x ⟶ₒ y}
    (hg : Q.Sync B D l m g g') :
    Q.Sync B D l m (f - g) (f' - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {g : ι → (B.fiber ⟶ₒ D.fiber)} {g' : ι → (x ⟶ₒ y)}
    (h : ∀ i ∈ s, Q.Sync B D l m (g i) (g' i)) :
    Q.Sync B D l m (∑ i ∈ s, g i) (∑ i ∈ s, g' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Q.sync_zero ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem change (hf : Q.Sync B D l m f f') {x' y' : S.Obj}
    (p : Q.F.Link B.obj x') (q : Q.F.Link D.obj y') :
    Q.Sync B D p q f ((m.change q).hom ∘ₒ f' ∘ₒ (p.change l).hom) := by
  have h := (Q.sync_change D m q).comp (hf.comp (Q.sync_change B p l))
  exact h

theorem symm {e : B.fiber ≅ₒ D.fiber} {e' : x ≅ₒ y}
    (h : Q.Sync B D l m e.hom e'.hom) :
    Q.Sync D B m l e.symm.hom e'.symm.hom := by
  apply sync_of_test
  intro _ _ _ U a b a' b' ha hb hab _ hw
  apply e'.bijective.1
  rw [show e'.hom (e'.symm.hom _) = _ from e'.apply_symm_apply _]
  symm
  refine h.test b a hb ha (U := U) (fun v hv => ?_) hw
  rw [← hab v hv]
  exact e.apply_symm_apply _

theorem bijective_of_symm {e : B.fiber ≅ₒ D.fiber} {g' : y ⟶ₒ x}
    (h : Q.Sync B D l m e.hom f') (k : Q.Sync D B m l e.symm.hom g') :
    Bijective f' := by
  have hw := (k.comp h).congr_eq (Q.sync_id B l) (Hom.ext e.symm_apply_apply)
  have hv := (h.comp k).congr_eq (Q.sync_id D m) (Hom.ext e.apply_symm_apply)
  exact bijective_iff_has_inverse.mpr
    ⟨g', fun a => DFunLike.congr_fun hw a, fun b => DFunLike.congr_fun hv b⟩

variable {ι : Type} [Finite ι] {K : ι → A.Bundle} {w : ι → S.Obj}
  {k : ∀ i, Q.F.Link (K i).obj (w i)}

theorem pi {g : ∀ i, B.fiber ⟶ₒ (K i).fiber} {g' : ∀ i, x ⟶ₒ w i}
    (h : ∀ i, Q.Sync B (K i) l (k i) (g i) (g' i)) :
    Q.Sync B (Bundle.pi K) l (.pi k) (Hom.pi g) (Hom.pi g') := by
  apply sync_of_test
  intro _ _ _ U a b _ _ ha hb hab _ hw
  exact funext fun i => (h i).test a (Bundle.eval K i ∘ᵦ b) ha
    ((AddFun.Link.rel_eval k i).comp hb) (U := U)
    (fun _ hu => congrFun (hab _ hu) i) hw

theorem piMap {J : ι → A.Bundle} {v : ι → S.Obj} {j : ∀ i, Q.F.Link (J i).obj (v i)}
    {g : ∀ i, (J i).fiber ⟶ₒ (K i).fiber} {g' : ∀ i, v i ⟶ₒ w i}
    (h : ∀ i, Q.Sync (J i) (K i) (j i) (k i) (g i) (g' i)) :
    Q.Sync (Bundle.pi J) (Bundle.pi K) (.pi j) (.pi k) (Hom.piMap g) (Hom.piMap g') :=
  pi fun i => (h i).pre (Bundle.eval J i) (AddFun.Link.rel_eval j i)

end Sync

/-! ### Exact specialization along a mono or epi -/

theorem Sync.spec'_map (hf : Q.Sync B D l m f f')
    (h : Injective f) (h' : Injective f') (U : B.Cut) :
    Q.spec' D m (f.map U) = f'.map (Q.spec' B l U) := by
  symm
  refine Q.eq_of_wt D m (hf.respect' le_rfl) ?_
  rw [Q.wt_map_of_injective h', wt_spec', wt_spec', Hom.len_map_of_injective h]

theorem Sync.spec'_ker (hf : Q.Sync B D l m f f')
    (h : Surjective f) (h' : Surjective f') :
    Q.spec' B l f.ker = f'.ker := by
  apply Q.eq_of_wt B l
  · rw [← f'.comap_bot, ← Hom.gc, ← Q.spec'_bot D m]
    exact hf.respect' ((f.gc ..).mpr le_rfl)
  · have hl := f.rank ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr h, top_inf_eq] at hl
    have hw := wt_rank (Q := Q) f' ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr h', top_inf_eq, ← Q.spec'_top B l] at hw
    rw [← Q.spec'_top D m, wt_spec', wt_spec', ← hl, mul_add] at hw
    rw [wt_spec']
    exact (add_left_cancel hw).symm

theorem Sync.spec'_comap (hf : Q.Sync B D l m f f')
    (h : Surjective f) (h' : Surjective f') (V : D.Cut) :
    Q.spec' B l (f.comap V) = f'.comap (Q.spec' D m V) := by
  apply Q.eq_of_wt B l
  · exact (f'.gc ..).mp (hf.respect' ((f.gc ..).mpr le_rfl))
  · rw [wt_spec', ← f.rank, Hom.map_comap_of_surjective h,
      inf_eq_right.mpr (f.ker_le_comap V), mul_add, ← wt_rank f',
      Hom.map_comap_of_surjective h', inf_eq_right.mpr (f'.ker_le_comap _),
      ← hf.spec'_ker h h', wt_spec', wt_spec']

/-! ### Existence criterion (vertical transversality) -/

private theorem top_map_iff {C : Stage} {X Y : C.Obj} (U : (X ×ₒ Y).Cut) :
    (X.fst Y).map U = ⊤ ↔ U ⊔ (X.fst Y).ker = ⊤ := by
  have hs : Surjective (X.fst Y) := fun x => ⟨(x,0),rfl⟩
  rw [sup_comm, ← Hom.comap_map]
  constructor
  · intro h; rw [h, Hom.comap_top]
  · intro h
    rw [← Hom.map_comap_of_surjective hs ((X.fst Y).map U), h,
      Hom.map_top, Hom.range_eq_top.mpr hs]

private theorem fst_map_graph {C : Stage} {X Y : C.Obj} (f : X ⟶ₒ Y) :
    (X.fst Y).map f.graph = ⊤ := by
  simpa [Hom.graphOn] using f.fst_map_graphOn ⊤

theorem exists_sync_of_fst
    (h : (x.fst y).map (Q.spec' (B ×ᵦ D) (l.prod m) f.graph) = ⊤) :
    ∃ g, Q.Sync B D l m f g := by
  let U := Q.spec' (B ×ᵦ D) (l.prod m) f.graph
  have hw : Q.wt U = Q.wt (⊤ : x.Cut) := by
    simpa [U, Hom.graphOn] using (Q.wt_spec'_graphOn B D l m f ⊤ 0).trans (Q.wt_graphOn ..)
  change (x.fst y).map U = ⊤ at h
  have hk : U ⊓ (x.fst y).ker = ⊥ := by
    have hr := wt_rank (Q := Q) (x.fst y) U
    rw [h, hw] at hr
    symm
    refine Q.eq_of_wt (B ×ᵦ D) (l.prod m) bot_le ?_
    simpa using (add_left_cancel ((add_zero _).trans hr.symm))
  let p := x.fst y ∘ₒ U.incl
  have hb : Bijective p := by
    constructor
    · apply Hom.ker_eq_bot.mp
      refine bot_unique fun a ha => Cut.mem_bot.mpr (U.incl_injective ?_)
      rw [map_zero, ← Cut.mem_bot, ← hk]
      exact Cut.mem_inf.mpr ⟨a.property,ha⟩
    · rw [← Hom.range_eq_top]
      unfold p
      rw [Hom.range_comp, U.range_incl, h]
  let e : U.sub ≅ₒ x := ⟨p,hb⟩
  refine ⟨x.snd y ∘ₒ U.incl ∘ₒ e.symm.hom, sync_of_le ?_⟩
  intro a ha
  let a' : U.sub := ⟨a,ha⟩
  exact congrArg (fun t => (U.incl t).2) (e.symm_apply_apply a')

omit [Q.Good] in
private theorem spec'_sup_iff (X Y : B.Cut) :
    Q.spec' B l X ⊔ Q.spec' B l Y = Q.spec' B l (X ⊔ Y) ↔
      Q.spec B X ⊔ Q.spec B Y = Q.spec B (X ⊔ Y) := by
  constructor
  · intro h
    replace h := congrArg ((l.change (Q.link B)).hom.map) h
    simpa only [Hom.map_sup, change_spec', spec'_link] using h
  · intro h
    rw [spec', spec', ← Hom.map_sup, h, spec']

theorem exists_sync_iff :
    (∃ g, Q.Sync B D l m f g) ↔
      Q.spec (B ×ᵦ D) f.graph ⊔ Q.spec (B ×ᵦ D) (B.fiber.fst D.fiber).ker =
        Q.spec (B ×ᵦ D) (f.graph ⊔ (B.fiber.fst D.fiber).ker) := by
  have hs := (Q.sync_fst B D l m).spec'_ker
    (fun b => ⟨(b,0),rfl⟩) (fun a => ⟨(a,0),rfl⟩)
  have hg := (top_map_iff _).mp (fst_map_graph f)
  rw [← spec'_sup_iff (l := l.prod m) (B := B ×ᵦ D), hg, hs, spec'_top, ← top_map_iff]
  exact ⟨by rintro ⟨g,h⟩; rw [h.eq, fst_map_graph], exists_sync_of_fst⟩

theorem Sync.symm_id {m : Q.F.Link B.obj y} {e : x ≅ₒ y}
    (h : Q.Sync B B l m B.fiber.id e.hom) :
    Q.Sync B B m l B.fiber.id e.symm.hom := by
  simpa using h.symm (e := Iso.refl B.fiber)

theorem Sync.of_src (hf : Q.Sync B D l m f f')
    {x' : S.Obj} {l' : Q.F.Link B.obj x'} {j : x' ⟶ₒ x}
    (h : Q.Sync B B l' l B.fiber.id j) :
    Q.Sync B D l' m f (f' ∘ₒ j) := by
  have hg := hf.comp h
  exact hg

theorem Sync.of_tgt (hf : Q.Sync B D l m f f')
    {y' : S.Obj} {m' : Q.F.Link D.obj y'} {j : y ⟶ₒ y'}
    (h : Q.Sync D D m m' D.fiber.id j) :
    Q.Sync B D l m' f (j ∘ₒ f') := by
  have hg := h.comp hf
  exact hg

end OAI.NumberTheory.BSD.AC.SyncChart
