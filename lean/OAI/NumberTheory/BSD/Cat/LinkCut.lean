module
public import OAI.NumberTheory.BSD.Cat.Link

/-!
# Transport through additive functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link
open Obj

variable {C D E : Stage} {F : AddFun C D}
variable {W X Y Z : C.Obj} {w x y z : D.Obj}
variable {k : F.Link W w} {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}
variable {f : X ⟶ₒ Y} {f' : x ⟶ₒ y}
variable {g : Y ⟶ₒ Z} {g' : y ⟶ₒ z}
variable {U U' : X.Cut} {u u' : x.Cut} {V : Y.Cut} {v : y.Cut}

section
variable (l m)

@[simp] theorem coe_mapAdd : ⇑(l.mapAdd m) = l.map m := rfl

@[simp] theorem map_neg (f : X ⟶ₒ Y) : l.map m (-f) = -l.map m f :=
  _root_.map_neg (l.mapAdd m) _

@[simp] theorem map_sub (f g : X ⟶ₒ Y) :
    l.map m (f-g) = l.map m f - l.map m g :=
  _root_.map_sub (l.mapAdd m) _ _

theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → X ⟶ₒ Y) :
    l.map m (∑ i ∈ s, f i) = ∑ i ∈ s, l.map m (f i) :=
  _root_.map_sum (l.mapAdd m) _ _

@[simp] theorem map_one : l.map l 1 = 1 := l.map_id
@[simp] theorem map_mul (f g : X ⟶ₒ X) : l.map l (f * g) = l.map l f * l.map l g :=
  l.map_comp l l f g

theorem map_bijective (h : Function.Bijective f) : Function.Bijective (l.map m f) :=
  (l.mapIso m ⟨f,h⟩).bijective

@[xfer] theorem rel_one : l.relHom l 1 1 := l.rel_id

end

@[xfer] theorem rel_sum {ι : Type*} {s : Finset ι}
    {f : ι → X ⟶ₒ Y} {f' : ι → x ⟶ₒ y}
    (h : ∀ i ∈ s, l.relHom m (f i) (f' i)) :
    l.relHom m (∑ i ∈ s, f i) (∑ i ∈ s, f' i) :=
  (l.map_sum m s f).trans (Finset.sum_congr rfl h)

namespace relHom

@[xfer] theorem neg (h : l.relHom m f f') : l.relHom m (-f) (-f') :=
  (l.map_neg m f).trans (congrArg _ h.eq)

@[xfer] theorem add {g : X ⟶ₒ Y} {g' : x ⟶ₒ y} (hf : l.relHom m f f') (hg : l.relHom m g g') :
    l.relHom m (f+g) (f'+g') := by rw [← hf.eq, ← hg.eq]; exact l.map_add m f g

@[xfer] theorem sub {g : X ⟶ₒ Y} {g' : x ⟶ₒ y} (hf : l.relHom m f f') (hg : l.relHom m g g') :
    l.relHom m (f-g) (f'-g') := by rw [← hf.eq, ← hg.eq]; exact l.map_sub m f g

@[xfer] theorem nsmul (h : l.relHom m f f') (a : ℕ) : l.relHom m (a • f) (a • f') := by
  rw [← h.eq]
  exact _root_.map_nsmul (l.mapAdd m) _ _

@[xfer] theorem zsmul (h : l.relHom m f f') (a : ℤ) : l.relHom m (a • f) (a • f') := by
  rw [← h.eq]
  exact _root_.map_zsmul (l.mapAdd m) _ _

@[xfer] theorem mul {f g : X ⟶ₒ X} {f' g' : x ⟶ₒ x}
    (hf : l.relHom l f f') (hg : l.relHom l g g') :
    l.relHom l (f*g) (f'*g') := hf.comp hg

@[xfer] theorem pow {f : X ⟶ₒ X} {f' : x ⟶ₒ x}
    (h : l.relHom l f f') (a : ℕ) :
    l.relHom l (f^a) (f'^a) := by
  induction a with
  | zero => simpa using l.rel_one
  | succ _ ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem bijective (h : l.relHom m f f') (hf : Function.Bijective f) :
    Function.Bijective f' := h.eq ▸ l.map_bijective m hf

theorem injective [F.LExact] (h : l.relHom m f f') (hf : Function.Injective f) :
    Function.Injective f' := h.eq ▸ l.map_injective m hf

theorem surjective [F.RExact] (h : l.relHom m f f') (hf : Function.Surjective f) :
    Function.Surjective f' := h.eq ▸ l.map_surjective m hf

theorem cancel_left (hg : m.relHom n g g') (i : Function.Injective g')
    (h : l.relHom n (g ∘ₒ f) (g' ∘ₒ f')) :
    l.relHom m f f' :=
  (Hom.cancel_left i).mp ((hg.comp (l.rel_map m f)).unique h)

theorem cancel_right (hf : l.relHom m f f') (i : Function.Surjective f')
    (h : l.relHom n (g ∘ₒ f) (g' ∘ₒ f')) :
    m.relHom n g g' :=
  (Hom.cancel_right i).mp (((m.rel_map n g).comp hf).unique h)

end relHom

/-! ## Products -/

theorem rel_into_prod {h : W ⟶ₒ X ×ₒ Y} {h' : w ⟶ₒ x ×ₒ y}
    (hf : k.relHom l (fst X Y ∘ₒ h) (fst x y ∘ₒ h'))
    (hs : k.relHom m (snd X Y ∘ₒ h) (snd x y ∘ₒ h')) :
    k.relHom (l.prod m) h h' := by
  have a := k.rel_map (l.prod m) h
  apply Hom.ext
  intro u
  exact Prod.ext (DFunLike.congr_fun (((l.rel_fst m).comp a).unique hf) u)
    (DFunLike.congr_fun (((l.rel_snd m).comp a).unique hs) u)

@[xfer] theorem relHom.prod {g : X ⟶ₒ Z} {g' : x ⟶ₒ z}
    (hf : l.relHom m f f') (hg : l.relHom n g g') :
    l.relHom (m.prod n) (f.prod g) (f'.prod g') :=
  rel_into_prod (by exact hf) (by exact hg)

@[xfer] theorem relHom.prodMap {g : W ⟶ₒ Z} {g' : w ⟶ₒ z}
    (hf : l.relHom m f f') (hg : k.relHom n g g') :
    (l.prod k).relHom (m.prod n) (f.prodMap g) (f'.prodMap g') :=
  (hf.comp (l.rel_fst k)).prod (hg.comp (l.rel_snd k))

section
variable (l m)
@[xfer] theorem rel_inl : l.relHom (l.prod m) (inl X Y) (inl x y) :=
  l.rel_id.prod (l.rel_zero m)

@[xfer] theorem rel_inr : m.relHom (l.prod m) (inr X Y) (inr x y) :=
  (m.rel_zero l).prod m.rel_id
end

section
variable {ι : Type} [Finite ι] {A B : ι → C.Obj} {a b : ι → D.Obj}
variable {s : ∀ i, F.Link (A i) (a i)} {t : ∀ i, F.Link (B i) (b i)}

theorem rel_into_pi {h : W ⟶ₒ C.pi A} {h' : w ⟶ₒ D.pi a}
    (he : ∀ i, k.relHom (s i) (eval A i ∘ₒ h) (eval a i ∘ₒ h')) :
    k.relHom (pi s) h h' := by
  apply Hom.ext
  intro u
  funext i
  exact DFunLike.congr_fun (((rel_eval s i).comp (k.rel_map (pi s) h)).unique (he i)) u

@[xfer] theorem rel_pi {h : ∀ i, W ⟶ₒ A i} {h' : ∀ i, w ⟶ₒ a i}
    (he : ∀ i, k.relHom (s i) (h i) (h' i)) :
    k.relHom (pi s) (Hom.pi h) (Hom.pi h') := rel_into_pi he

@[xfer] theorem rel_piMap {h : ∀ i, A i ⟶ₒ B i} {h' : ∀ i, a i ⟶ₒ b i}
    (he : ∀ i, (s i).relHom (t i) (h i) (h' i)) :
    (pi s).relHom (pi t) (Hom.piMap h) (Hom.piMap h') :=
  rel_pi (fun i => (he i).comp (rel_eval s i))

variable (s) [DecidableEq ι]

@[xfer] theorem rel_single (i : ι) :
    (s i).relHom (pi s) (single A i) (single a i) := by
  apply rel_into_pi
  intro j
  rcases eq_or_ne j i with rfl | hj
  · have p : eval A j ∘ₒ single A j = (A j).id := by ext; simp
    have q : eval a j ∘ₒ single a j = (a j).id := by ext; simp
    rw [p,q]
    exact (s j).rel_id
  · have p : eval A j ∘ₒ single A i = 0 := by ext; simp [hj]
    have q : eval a j ∘ₒ single a i = 0 := by ext; simp [hj]
    rw [p,q]
    exact (s i).rel_zero (s j)

end

/-! ## Incidence -/

theorem relHom.range_le (h : l.relHom m f f') (hv : m.relCut V v)
    (hf : f.range ≤ V) : f'.range ≤ v := by
  let k := F.root V.sub
  have t : k.map m V.incl ∘ₒ l.map k (f.restrict V hf) = f' :=
    ((k.rel_map m _).comp (l.rel_map k _)).unique h
  rw [← t,Hom.range_comp,← hv.eq,m.cut_eq_map_incl k]
  apply Hom.map_le_range

theorem relHom.map_le (h : l.relHom m f f')
    (hu : l.relCut U u) (hv : m.relCut V v) (hf : f.map U ≤ V) :
    f'.map u ≤ v := by
  let k := F.root U.sub
  rw [← hu.eq,l.cut_eq_map_incl k,← Hom.range_comp]
  exact (h.comp (k.rel_map l U.incl)).range_le hv (by simpa [Hom.range_comp])

theorem relCut.le (h : l.relCut U u) (h' : l.relCut U' u') (hu : U ≤ U') : u ≤ u' := by
  rw [← Hom.id_map u]
  exact l.rel_id.map_le h h' (by simpa)

section
variable (l)

theorem cut_mono : Monotone l.cut := fun _ _ => (l.rel_cut _).le (l.rel_cut _)

@[simp] theorem cut_top : l.cut ⊤ = ⊤ := by
  apply top_unique
  rw [← Hom.range_id]
  exact l.rel_id.range_le (l.rel_cut _) le_top

@[simp] theorem cut_bot : l.cut ⊥ = ⊥ := by
  rw [cut_eq_range]
  have : (⊥ : X.Cut).incl = 0 := by rw [← Hom.range_bot_iff, Cut.range_incl]
  rw [this]; simp

@[xfer] theorem rel_top : l.relCut ⊤ ⊤ := l.cut_top
@[xfer] theorem rel_bot : l.relCut ⊥ ⊥ := l.cut_bot

end

namespace relHom

theorem le_ker (h : l.relHom m f f') (hu : l.relCut U u)
    (hf : U ≤ f.ker) : u ≤ f'.ker :=
  Hom.map_le.mp (h.map_le hu m.rel_bot (Hom.map_le.mpr hf))

theorem range_of_injective (h : l.relHom m f f') (hf : Function.Injective f) :
    m.relCut f.range f'.range := by
  let k := F.root f.range.sub
  let e := f.subIso hf rfl
  have t : k.map m f.range.incl ∘ₒ l.map k e.hom = f' :=
    ((k.rel_map m _).comp (l.rel_map k _)).unique h
  unfold relCut
  rw [m.cut_eq_map_incl k,← t,Hom.range_comp,
    Hom.range_eq_top.mpr (l.map_bijective k e.bijective).2,Hom.map_top]

theorem map_of_injective (h : l.relHom m f f') (hf : Function.Injective f)
    (hu : l.relCut U u) : m.relCut (f.map U) (f'.map u) := by
  let k := F.root U.sub
  have t := (h.comp (k.rel_map l U.incl)).range_of_injective (hf.comp U.incl_injective)
  rwa [Hom.range_comp, Hom.range_comp, Cut.range_incl,
    ← l.cut_eq_map_incl k, hu.eq] at t

private theorem graphOn_eq (f : X ⟶ₒ Y) (U : X.Cut) :
    f.graphOn U = (X.id.prod f).map U := by
  ext p
  rw [Hom.mem_graphOn,Hom.mem_map]
  constructor
  · rintro ⟨hp,e⟩
    exact ⟨p.1,hp,Prod.ext rfl e⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨ha,rfl⟩

@[xfer] theorem graphOn (h : l.relHom m f f') (hu : l.relCut U u) :
    (l.prod m).relCut (f.graphOn U) (f'.graphOn u) := by
  rw [graphOn_eq,graphOn_eq]
  exact (l.rel_id.prod h).map_of_injective (fun _ _ he => congrArg Prod.fst he) hu

@[xfer] theorem graph (h : l.relHom m f f') :
    (l.prod m).relCut f.graph f'.graph := by
  simpa [Hom.graphOn] using h.graphOn l.rel_top

end relHom

@[xfer] theorem relCut.prod (hu : l.relCut U u) (hv : m.relCut V v) :
    (l.prod m).relCut (U.prod V) (u.prod v) := by
  have r := (l.prod m).rel_cut (U.prod V)
  apply le_antisymm
  · intro p hp
    have s := (l.rel_fst m).map_le r hu (by simp)
    have t := (l.rel_snd m).map_le r hv (by simp)
    exact ⟨Hom.map_le.mp s hp,Hom.map_le.mp t hp⟩
  · rintro ⟨a,b⟩ hp
    have s := (l.rel_inl m).map_le hu r (by rw [Hom.map_le]; intro a ha; exact ⟨ha,V.zero_mem⟩)
    have t := (l.rel_inr m).map_le hv r (by rw [Hom.map_le]; intro b hb; exact ⟨U.zero_mem,hb⟩)
    have : inl x y a + inr x y b = (a,b) := Prod.ext (add_zero _) (zero_add _)
    rw [← this]
    exact Cut.add_mem _ (Hom.map_le.mp s hp.1) (Hom.map_le.mp t hp.2)

@[xfer] theorem rel_pi_cut {ι : Type} [Finite ι] {A : ι → C.Obj} {a : ι → D.Obj}
    {s : ∀ i, F.Link (A i) (a i)}
    {P : ∀ i, (A i).Cut} {p : ∀ i, (a i).Cut}
    (h : ∀ i, (s i).relCut (P i) (p i)) :
    (pi s).relCut (Cut.pi P) (Cut.pi p) := by
  classical
  let := Fintype.ofFinite ι
  have r := (pi s).rel_cut (Cut.pi P)
  apply le_antisymm
  · intro b hb
    apply Cut.mem_pi.mpr; intro i
    exact Hom.map_le.mp ((rel_eval s i).map_le r (h i) (by simp)) hb
  · intro b hb
    rw [← sum_single b]
    apply ((pi s).cut (Cut.pi P)).sg.sum_mem
    intro i _
    have t : (single A i).map (P i) ≤ Cut.pi P := by
      rw [Hom.map_le]
      intro c hc
      apply Cut.mem_pi.mpr
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa
      · simp [hj]
    exact Hom.map_le.mp ((rel_single s i).map_le (h i) r t) (Cut.mem_pi.mp hb i)

/-! ## Exactness -/

private theorem lift_exact (hf : l.relHom m f f') (hg : m.relHom n g g')
    (h : (F.map f).Exact (F.map g)) : f'.Exact g' := by
  rw [Hom.exact_iff]
  intro a
  obtain ⟨b,rfl⟩ := m.iso.surjective a
  rw [← hg.apply]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨c,rfl⟩ := l.iso.surjective c
    rw [← hf.apply, m.iso.injective.eq_iff] at hc
    rw [← hc,h.apply_eq_zero,_root_.map_zero]
  · intro hb
    have hb' : F.map g b = 0 := n.iso.injective (by rw [hb,_root_.map_zero])
    obtain ⟨c,hc⟩ := h.exists_eq hb'
    exact ⟨l.iso c, by rw [← hf.apply,hc]⟩

section
variable [F.LExact]

theorem relHom.lexact (hf : l.relHom m f f') (hg : m.relHom n g g')
    (h : f.LExact g) : f'.LExact g' :=
  ⟨hf.injective h.1,lift_exact hf hg (F.map_lexact h).2⟩

@[xfer] theorem relHom.ker (h : l.relHom m f f') : l.relCut f.ker f'.ker :=
  let k := F.root f.ker.sub
  (l.cut_eq_map_incl k).trans
    ((k.rel_map l f.ker.incl).lexact h f.lexact_ker).exact.range

@[xfer] theorem relHom.comap (h : l.relHom m f f') (hv : m.relCut V v) :
    l.relCut (f.comap V) (f'.comap v) := by
  have t := m.rel_map (F.root V.quot) V.proj
  have e := t.ker.congr_eq hv V.ker_proj
  have k := (t.comp h).ker
  rwa [Hom.ker_comp, Hom.ker_comp, V.ker_proj, e] at k

@[xfer] theorem relCut.inf (h : l.relCut U u) (h' : l.relCut U' u') :
    l.relCut (U ⊓ U') (u ⊓ u') := by
  have t := l.rel_incl h
  have k := t.map_of_injective U.incl_injective (t.comap h')
  simpa [Hom.map_comap,inf_comm] using k

@[xfer] theorem relHom.restrict (h : l.relHom m f f') (hv : m.relCut V v)
    (hf : f.range ≤ V) :
    l.relHom (m.sub hv) (f.restrict V hf) (f'.restrict v (h.range_le hv hf)) :=
  (m.rel_incl hv).cancel_left v.incl_injective h

@[xfer] theorem relHom.subMap (h : l.relHom m f f') (hu : l.relCut U u)
    (hv : m.relCut V v) (hf : f.map U ≤ V) :
    (l.sub hu).relHom (m.sub hv) (f.subMap U V hf) (f'.subMap u v (h.map_le hu hv hf)) :=
  (m.rel_incl hv).cancel_left v.incl_injective (h.comp (l.rel_incl hu))

end

private theorem sup_as_map (U V : X.Cut) :
    U ⊔ V = (fst X X + snd X X).map (U.prod V) := by
  ext a
  rw [Cut.mem_sup,Hom.mem_map]
  constructor
  · rintro ⟨b,hb,c,hc,e⟩
    exact ⟨(b,c),⟨hb,hc⟩,e⟩
  · rintro ⟨⟨b,c⟩,⟨hb,hc⟩,e⟩
    exact ⟨b,hb,c,hc,e⟩

section
variable [F.RExact]

theorem relHom.rexact (hf : l.relHom m f f') (hg : m.relHom n g g')
    (h : f.RExact g) : f'.RExact g' :=
  ⟨lift_exact hf hg (F.map_rexact h).1,hg.surjective h.2⟩

@[xfer] theorem relHom.range (h : l.relHom m f f') :
    m.relCut f.range f'.range :=
  have t := m.rel_proj (m.rel_cut f.range)
  ((h.rexact t f.rexact_range).exact.range.trans (Cut.ker_proj _)).symm

@[xfer] theorem relHom.map (h : l.relHom m f f') (hu : l.relCut U u) :
    m.relCut (f.map U) (f'.map u) := by
  let k := F.root U.sub
  have t := (h.comp (k.rel_map l U.incl)).range
  rwa [Hom.range_comp, Hom.range_comp, Cut.range_incl,
    ← l.cut_eq_map_incl k, hu.eq] at t

@[xfer] theorem relCut.sup (h : l.relCut U u) (h' : l.relCut U' u') :
    l.relCut (U ⊔ U') (u ⊔ u') := by
  rw [sup_as_map,sup_as_map]
  exact ((l.rel_fst l).add (l.rel_snd l)).map (h.prod h')

@[xfer] theorem relHom.descend (h : l.relHom m f f') (hu : l.relCut U u)
    (hf : U ≤ f.ker) :
    (l.quot hu).relHom m (f.descend U hf) (f'.descend u (h.le_ker hu hf)) :=
  (l.rel_proj hu).cancel_right u.proj_surjective h

@[xfer] theorem relHom.quotMap (h : l.relHom m f f') (hu : l.relCut U u)
    (hv : m.relCut V v) (hf : f.map U ≤ V) :
    (l.quot hu).relHom (m.quot hv) (f.quotMap U V hf) (f'.quotMap u v (h.map_le hu hv hf)) :=
  (l.rel_proj hu).cancel_right u.proj_surjective ((m.rel_proj hv).comp h)

end

section
variable [F.LExact] [F.RExact]

theorem relHom.exact (hf : l.relHom m f f') (hg : m.relHom n g g')
    (h : f.Exact g) : f'.Exact g' :=
  hf.range.congr_eq hg.ker h

theorem relHom.short (hf : l.relHom m f f') (hg : m.relHom n g g')
    (h : f.Short g) : f'.Short g' :=
  ⟨hf.injective h.1,hf.rexact hg h.rexact⟩

@[xfer] theorem relHom.toRange (h : l.relHom m f f') :
    l.relHom (m.sub h.range) f.toRange f'.toRange :=
  h.restrict h.range le_rfl

@[xfer] theorem relHom.isoRange (h : l.relHom m f f') :
    (l.quot h.ker).relIso (m.sub h.range) f.isoRange f'.isoRange :=
  h.toRange.descend h.ker (by simp)

variable {N : X.Cut} {n' : x.Cut}

@[xfer] abbrev interval (l : F.Link X x) (hu : l.relCut U u) (hn : l.relCut N n') :
    F.Link (U.interval N) (u.interval n') :=
  (l.quot hu).sub ((l.rel_proj hu).map hn)

@[xfer] theorem rel_cls (hu : l.relCut U u) (hn : l.relCut N n') :
    (l.sub hn).relHom (l.interval hu hn) (U.cls N) (u.cls n') :=
  (l.rel_proj hu).subMap hn ((l.rel_proj hu).map hn) le_rfl

@[xfer] theorem relHom.intervalMap {M : Y.Cut} {m' : y.Cut} (h : l.relHom m f f')
    (hu : l.relCut U u) (hn : l.relCut N n') (hv : m.relCut V v) (hm : m.relCut M m')
    (hf : f.map U ≤ V) (hf' : f.map N ≤ M) :
    (l.interval hu hn).relHom (m.interval hv hm) (f.intervalMap U N V M hf hf')
      (f'.intervalMap u n' v m' (h.map_le hu hv hf) (h.map_le hn hm hf')) := by
  unfold Hom.intervalMap
  exact (h.quotMap hu hv hf).subMap _ _ _

@[xfer] theorem relHom.quotIso (h : l.relHom m f f') (hu : l.relCut U u)
    (hf : Function.Surjective f) (e : f.ker = U) :
    (l.quot hu).relIso m (f.quotIso hf e)
      (f'.quotIso (h.surjective hf) (h.ker.congr_eq hu e)) :=
  h.descend hu e.ge

end

@[xfer] theorem relHom.subIso [F.LExact] (h : l.relHom m f f') (hv : m.relCut V v)
    (hf : Function.Injective f) (e : f.range = V) :
    l.relIso (m.sub hv) (f.subIso hf e)
      (f'.subIso (h.injective hf) ((h.range_of_injective hf).congr_eq hv e)) :=
  h.restrict hv e.le

@[xfer] theorem relHom.mkIso (h : l.relHom m f f') (hf : Function.Bijective f) :
    l.relIso m (Iso.mk f hf) (Iso.mk f' (h.bijective hf)) := h

/-! ## Faithfulness -/

section
variable [F.Faithful]

theorem injective_map (l : F.Link X x) (m : F.Link Y y) : Function.Injective (l.map m) := by
  intro f g e
  unfold map at e
  rw [Hom.cancel_left m.iso.injective, Hom.cancel_right l.iso.symm.surjective] at e
  exact F.injective_map e

theorem relHom.eq_iff {g : X ⟶ₒ Y} {g' : x ⟶ₒ y}
    (hf : l.relHom m f f') (hg : l.relHom m g g') : f' = g' ↔ f = g := by
  rw [← hf.eq,← hg.eq]
  exact (l.injective_map m).eq_iff

theorem relHom.map_le_iff (h : l.relHom m f f')
    (hu : l.relCut U u) (hv : m.relCut V v) :
    f'.map u ≤ v ↔ f.map U ≤ V := by
  refine ⟨fun h' => ?_, h.map_le hu hv⟩
  let a := F.root U.sub
  let b := F.root V.quot
  have t := m.rel_map b V.proj
  have hv' := t.le_ker hv (by simp)
  have t' := t.comp (h.comp (a.rel_map l U.incl))
  have z : V.proj ∘ₒ f ∘ₒ U.incl = 0 := by
    rw [← t'.eq_iff (a.rel_zero b), ← Hom.range_le_ker, Hom.range_comp,
      ← l.cut_eq_map_incl a, hu.eq]
    exact h'.trans hv'
  simpa [← Hom.range_le_ker, Hom.range_comp] using z

theorem relCut.le_iff (h : l.relCut U u) (h' : l.relCut U' u') :
    u ≤ u' ↔ U ≤ U' := by simpa using l.rel_id.map_le_iff h h'

theorem relCut.eq_iff (h : l.relCut U u) (h' : l.relCut U' u') :
    u = u' ↔ U = U' := by rw [le_antisymm_iff, h.le_iff h', h'.le_iff h, ← le_antisymm_iff]

@[simp] theorem cut_le_cut (l : F.Link X x) : l.cut U ≤ l.cut U' ↔ U ≤ U' :=
  (l.rel_cut U).le_iff (l.rel_cut U')

theorem injective_cut (l : F.Link X x) : Function.Injective l.cut :=
  fun _ _ => ((l.rel_cut _).eq_iff (l.rel_cut _)).mp

theorem relHom.reflect_injective (h : l.relHom m f f') (hf : Function.Injective f') :
    Function.Injective f := by
  have t := h.le_ker (l.rel_cut f.ker) le_rfl
  rw [Hom.ker_eq_bot.mpr hf, ((l.rel_cut _).le_iff l.rel_bot)] at t
  exact Hom.ker_eq_bot.mp (bot_unique t)

theorem relHom.reflect_surjective (h : l.relHom m f f') (hf : Function.Surjective f') :
    Function.Surjective f := by
  have t := h.range_le (m.rel_cut f.range) le_rfl
  rw [Hom.range_eq_top.mpr hf, m.rel_top.le_iff (m.rel_cut _)] at t
  exact Hom.range_eq_top.mp (top_unique t)

-- faithful even reflects exact
theorem relHom.reflect_exact (hf : l.relHom m f f') (hg : m.relHom n g g')
    (h : f'.Exact g') : f.Exact g := by
  apply le_antisymm
  · rw [Hom.range_le_ker, ← (hg.comp hf).eq_iff (l.rel_zero n)]; exact h.comp_zero
  · apply m.cut_le_cut.mp
    exact (hg.le_ker (m.rel_cut _) le_rfl).trans
      (h.range.ge.trans (hf.range_le (m.rel_cut _) le_rfl))

end

open HeckeWeil.AR

theorem relCut.len [F.Vol] [F.LExact] (h : l.relCut U u) :
    len u = len U := by simpa using (l.sub h).vol

theorem relCut.len_of_rexact [F.Vol] [F.RExact] (h : l.relCut U u) :
    HeckeWeil.AR.len u = HeckeWeil.AR.len U := by simpa [l.vol] using (l.quot h).vol

theorem relCut.gap [F.Vol] [F.LExact] (h : l.relCut U u) (k : l.relCut U' u') :
    gap u u' = gap U U' := by unfold HeckeWeil.AR.gap; rw [h.len,(h.inf k).len]

section
variable (l m n)

theorem map_le_cut (h : f.map U ≤ V) :
    (l.map m f).map (l.cut U) ≤ m.cut V :=
  (l.rel_map m f).map_le (l.rel_cut _) (m.rel_cut _) h

theorem cut_map_of_injective (m : F.Link Y y) (l : F.Link X x) (h : Function.Injective f) (U : X.Cut) :
    m.cut (f.map U) = (l.map m f).map (l.cut U) :=
  ((l.rel_map m f).map_of_injective h (l.rel_cut U)).eq

theorem reflect_injective [F.Faithful] (h : Function.Injective (l.map m f)) :
    Function.Injective f :=
  (l.rel_map m f).reflect_injective h

theorem reflect_surjective [F.Faithful] (h : Function.Surjective (l.map m f)) :
    Function.Surjective f :=
  (l.rel_map m f).reflect_surjective h

theorem reflect_exact [F.Faithful]
    (h : (l.map m f).Exact (m.map n g)) : f.Exact g :=
  (l.rel_map m f).reflect_exact (m.rel_map n g) h

section
variable [F.LExact]

theorem cut_ker (f : X ⟶ₒ Y) : l.cut f.ker = (l.map m f).ker :=
  (l.rel_map m f).ker.eq

theorem cut_comap (f : X ⟶ₒ Y) (V : Y.Cut) :
    l.cut (f.comap V) = (l.map m f).comap (m.cut V) :=
  ((l.rel_map m f).comap (m.rel_cut V)).eq

@[simp] theorem cut_inf (U U' : X.Cut) :
    l.cut (U ⊓ U') = l.cut U ⊓ l.cut U' :=
  ((l.rel_cut U).inf (l.rel_cut U')).eq

@[simp] theorem len_cut [F.Vol] (U : X.Cut) : len (l.cut U) = len U :=
  (l.rel_cut U).len

@[simp] theorem gap_cut [F.Vol] (U U' : X.Cut) :
    gap (l.cut U) (l.cut U') = gap U U' :=
  (l.rel_cut U).gap (l.rel_cut U')

end

section
variable [F.RExact]

theorem cut_range (m : F.Link Y y) (l : F.Link X x) (f : X ⟶ₒ Y) : m.cut f.range = (l.map m f).range :=
  (l.rel_map m f).range.eq

theorem cut_map (m : F.Link Y y) (l : F.Link X x) (f : X ⟶ₒ Y) (U : X.Cut) :
    m.cut (f.map U) = (l.map m f).map (l.cut U) :=
  ((l.rel_map m f).map (l.rel_cut U)).eq

@[simp] theorem cut_sup (U U' : X.Cut) :
    l.cut (U ⊔ U') = l.cut U ⊔ l.cut U' :=
  ((l.rel_cut U).sup (l.rel_cut U')).eq

end

variable [F.LExact] [F.RExact]

theorem map_exact (h : f.Exact g) :
    (l.map m f).Exact (m.map n g) :=
  (l.rel_map m f).exact (m.rel_map n g) h

theorem map_short (h : f.Short g) :
    (l.map m f).Short (m.map n g) :=
  (l.rel_map m f).short (m.rel_map n g) h

end

theorem relCut.root_eq {u : (F.obj X).Cut} (h : (F.root X).relCut U u) : F.cut U = u :=
  (F.root_rel_cut U).unique h

theorem relHom.root_eq {f' : F.obj X ⟶ₒ F.obj Y}
    (h : (F.root X).relHom (F.root Y) f f') : F.map f = f' :=
  (F.root_rel_map f).unique h

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

open Obj HeckeWeil.AR
variable {C D : Stage} (F : AddFun C D)
variable {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
variable {U U' : X.Cut} {V : Y.Cut}

@[simp] theorem cut_top : F.cut (⊤ : X.Cut) = ⊤ := by simpa only [root_cut] using (F.root X).cut_top
@[simp] theorem cut_bot : F.cut (⊥ : X.Cut) = ⊥ := by simpa only [root_cut] using (F.root X).cut_bot

theorem cut_mono : Monotone (F.cut (X := X)) :=
  fun _ _ => (F.root_rel_cut _).le (F.root_rel_cut _)

@[simp] theorem cut_le_cut [F.Faithful] : F.cut U ≤ F.cut U' ↔ U ≤ U' :=
  (F.root_rel_cut _).le_iff (F.root_rel_cut _)

theorem injective_cut [F.Faithful] : Function.Injective (F.cut (X := X)) :=
  fun _ _ => ((F.root_rel_cut _).eq_iff (F.root_rel_cut _)).mp

theorem map_bijective (h : Function.Bijective f) :
    Function.Bijective (F.map f) :=
  (F.mapIso ⟨f,h⟩).bijective

section

theorem map_le_cut (h : f.map U ≤ V) :
    (F.map f).map (F.cut U) ≤ F.cut V :=
  (F.root_rel_map f).map_le (F.root_rel_cut _) (F.root_rel_cut _) h

theorem cut_map_of_injective (h : Function.Injective f) (U : X.Cut) :
    F.cut (f.map U) = (F.map f).map (F.cut U) :=
  ((F.root_rel_map f).map_of_injective h (F.root_rel_cut U)).root_eq

theorem reflect_injective [F.Faithful] (h : Function.Injective (F.map f)) :
    Function.Injective f :=
  (F.root_rel_map f).reflect_injective h

theorem reflect_surjective [F.Faithful] (h : Function.Surjective (F.map f)) :
    Function.Surjective f :=
  (F.root_rel_map f).reflect_surjective h

theorem reflect_exact [F.Faithful]
    (h : (F.map f).Exact (F.map g)) : f.Exact g :=
  (F.root_rel_map f).reflect_exact (F.root_rel_map g) h

section
variable [F.LExact]

theorem cut_ker (f : X ⟶ₒ Y) : F.cut f.ker = (F.map f).ker :=
  (F.root_rel_map f).ker.root_eq

theorem cut_comap (f : X ⟶ₒ Y) (V : Y.Cut) :
    F.cut (f.comap V) = (F.map f).comap (F.cut V) :=
  ((F.root_rel_map f).comap (F.root_rel_cut V)).root_eq

@[simp] theorem cut_inf (U U' : X.Cut) :
    F.cut (U ⊓ U') = F.cut U ⊓ F.cut U' :=
  ((F.root_rel_cut U).inf (F.root_rel_cut U')).root_eq

@[simp] theorem len_cut [F.Vol] (U : X.Cut) : len (F.cut U) = len U :=
  (F.root_rel_cut U).len

@[simp] theorem gap_cut [F.Vol] (U U' : X.Cut) :
    gap (F.cut U) (F.cut U') = gap U U' :=
  (F.root_rel_cut U).gap (F.root_rel_cut U')

end

section
variable [F.RExact]

theorem cut_range (f : X ⟶ₒ Y) : F.cut f.range = (F.map f).range :=
  (F.root_rel_map f).range.root_eq

theorem cut_map (f : X ⟶ₒ Y) (U : X.Cut) :
    F.cut (f.map U) = (F.map f).map (F.cut U) :=
  ((F.root_rel_map f).map (F.root_rel_cut U)).root_eq

@[simp] theorem cut_sup (U U' : X.Cut) :
    F.cut (U ⊔ U') = F.cut U ⊔ F.cut U' :=
  ((F.root_rel_cut U).sup (F.root_rel_cut U')).root_eq

end

variable [F.LExact] [F.RExact]

theorem map_exact (h : f.Exact g) :
    (F.map f).Exact (F.map g) :=
  (F.root_rel_map f).exact (F.root_rel_map g) h

theorem map_short (h : f.Short g) :
    (F.map f).Short (F.map g) :=
  (F.root_rel_map f).short (F.root_rel_map g) h

end

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
