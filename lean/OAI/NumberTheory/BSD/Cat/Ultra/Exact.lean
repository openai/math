module
public import OAI.NumberTheory.BSD.Cat.Ultra.Link
public import OAI.NumberTheory.BSD.Cat.FunDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}

variable [P.Exact]
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

namespace Link

theorem map_exact (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (h : ∀ i, (f i).Exact (g i)) : (l.map m f).Exact (m.map n g) := by
  have e := P.map_exact l.adm m.adm n.adm f g h
  rw [Hom.Exact, map, map]
  ext t
  rw [Hom.mem_range, Hom.mem_ker, Hom.comp_apply, Hom.comp_apply]
  rw [← _root_.map_zero n.iso.hom, n.iso.bijective.1.eq_iff,
    ← Hom.mem_ker, ← e, Hom.mem_range]
  simp only [Hom.comp_apply, Iso.hom_apply]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨_, (m.iso.symm_apply_apply _).symm⟩
  · rintro ⟨s, hs⟩
    refine ⟨l.iso s, ?_⟩
    rw [Iso.symm_apply_apply, hs, Iso.apply_symm_apply]

variable {l m n}
variable {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, Y i ⟶ₒ Z i}
variable {a : x ⟶ₒ y} {b : y ⟶ₒ z}

namespace relHom

theorem exact (h : l.relHom m f a) (k : m.relHom n g b)
    (he : ∀ i, (f i).Exact (g i)) : a.Exact b := by
  rw [← h.eq, ← k.eq]
  exact l.map_exact _ _ _ _ he

theorem injective (h : l.relHom m f a)
    (hf : ∀ i, Function.Injective (f i)) : Function.Injective a := by
  have e := (l.rel_zero l).exact h fun i => by
    rw [Hom.Exact, Hom.ker_eq_bot.mpr (hf i), Hom.range, Hom.zero_map]
  rw [Hom.Exact, Hom.range, Hom.zero_map] at e
  exact Hom.ker_eq_bot.mp e.symm

theorem surjective (h : l.relHom m f a)
    (hf : ∀ i, Function.Surjective (f i)) : Function.Surjective a := by
  have e := h.exact (m.rel_zero m) fun i => by
    rw [Hom.Exact, Hom.range_eq_top.mpr (hf i), Hom.ker, Hom.zero_comap]
  rw [Hom.Exact, Hom.ker, Hom.zero_comap] at e
  exact Hom.range_eq_top.mp e

theorem short (h : l.relHom m f a) (k : m.relHom n g b)
    (he : ∀ i, (f i).Short (g i)) : a.Short b :=
  ⟨h.injective fun i => (he i).1, h.exact k fun i => (he i).2.1, k.surjective fun i => (he i).2.2⟩

end relHom

variable {U U' : ∀ i, (X i).Cut} {V : ∀ i, (Y i).Cut}
variable {u u' : x.Cut} {v : y.Cut}

namespace relCut
theorem eq (h : l.relCut U u) : l.cut U = u := h
theorem unique (h : l.relCut U u) (k : l.relCut U u') : u = u' :=
  h.eq.symm.trans k

theorem congr (h : l.relCut U u) (e : ∀ i, U i = U' i) : l.relCut U' u :=
  (funext e) ▸ h
theorem congr_eq (h : l.relCut U u) (k : l.relCut U' u') (e : ∀ i, U i = U' i) : u = u' :=
  (h.congr e).unique k
end relCut

namespace relHom

@[xfer]
theorem ker (h : l.relHom m f a) :
    l.relCut (fun i => (f i).ker) a.ker := by
  let W i := (f i).ker
  have h' := P.root_rel_map (P.adm_sub l.adm W) l.adm (fun i => (W i).incl)
  have e := (l.root_rel.hom.comp h').exact h (fun i => (W i).range_incl)
  rwa [Hom.Exact, Hom.range, Hom.comp_map] at e

@[xfer]
theorem range (h : l.relHom m f a) :
    m.relCut (fun i => (f i).range) a.range := by
  let W i := (f i).range
  have k := m.rel_map (P.root (P.adm_quot m.adm W)) (fun i => (W i).proj)
  have e := h.exact k (fun i => (W i).ker_proj.symm)
  rw [Hom.Exact] at e
  rw [e]
  exact k.ker.congr fun i => (W i).ker_proj

end relHom

variable (l)

/-- Existence of the subobject link. -/
theorem exists_sub (h : l.relCut U u) :
    ∃ k : P.Link (fun i => (U i).sub) u.sub,
      k.relHom l (fun i => (U i).incl) u.incl := by
  obtain ⟨t, ⟨k⟩⟩ := P.has (P.adm_sub l.adm U)
  let p := k.map l (fun i => (U i).incl)
  have hp : k.relHom l _ p := k.rel_map _ _
  have r := hp.range.congr_eq h fun i => (U i).range_incl
  let e : t ≅ₒ u.sub := {
    hom := p.restrict u r.le
    bijective := by
      constructor
      · intro s s' he
        exact hp.injective (fun i => (U i).incl_injective) (congrArg u.incl he)
      · intro s
        obtain ⟨s', he⟩ := Hom.mem_range.mp (r.ge (u.incl_mem s))
        exact ⟨s', u.incl_injective he⟩
  }
  exact ⟨k.relink e, (k.rel_relink e).hom.of_comp_surjective e.surjective hp⟩

/-- Existence of the quotient link. -/
theorem exists_quot (h : l.relCut U u) :
    ∃ k : P.Link (fun i => (U i).quot) u.quot,
      l.relHom k (fun i => (U i).proj) u.proj := by
  obtain ⟨t, ⟨k⟩⟩ := P.has (P.adm_quot l.adm U)
  let p := l.map k (fun i => (U i).proj)
  have hp : l.relHom k _ p := l.rel_map _ _
  have r := hp.ker.congr_eq h fun i => (U i).ker_proj
  let e : u.quot ≅ₒ t := {
    hom := p.descend u r.ge
    bijective := by
      constructor
      · intro s s' he
        obtain ⟨s, rfl⟩ := u.proj_surjective s
        obtain ⟨s', rfl⟩ := u.proj_surjective s'
        apply (u.proj_eq_proj _ _).mpr
        rw [← r, Hom.mem_ker, _root_.map_sub, sub_eq_zero]
        exact he
      · intro s
        obtain ⟨s', he⟩ := hp.surjective (fun i => (U i).proj_surjective) s
        exact ⟨u.proj s', he⟩
  }
  have h' := (k.rel_relink e.symm).hom.comp hp
  rw [show e.symm.hom ∘ₒ p = u.proj from Hom.ext fun s => e.symm_apply_apply (u.proj s)] at h'
  exact ⟨_, h'⟩

@[xfer]
def sub (h : l.relCut U u) : P.Link (fun i => (U i).sub) u.sub :=
  (l.exists_sub h).choose

@[xfer]
def quot (h : l.relCut U u) : P.Link (fun i => (U i).quot) u.quot :=
  (l.exists_quot h).choose

@[xfer]
theorem rel_incl (h : l.relCut U u) :
    (l.sub h).relHom l (fun i => (U i).incl) u.incl :=
  (l.exists_sub h).choose_spec

@[xfer]
theorem rel_proj (h : l.relCut U u) :
    l.relHom (l.quot h) (fun i => (U i).proj) u.proj :=
  (l.exists_quot h).choose_spec

theorem eq_sub (h : l.relCut U u)
    {k : P.Link (fun i => (U i).sub) u.sub}
    (hk : k.relHom l (fun i => (U i).incl) u.incl) :
    k = l.sub h :=
  eq_of_mono hk (l.rel_incl h) u.incl_injective

theorem eq_quot (h : l.relCut U u)
    {k : P.Link (fun i => (U i).quot) u.quot}
    (hk : l.relHom k (fun i => (U i).proj) u.proj) :
    k = l.quot h :=
  eq_of_epi hk (l.rel_proj h) u.proj_surjective

@[xfer]
theorem rel_bot : l.relCut (fun _ => ⊥) ⊥ := by
  have h := (l.rel_zero l).range
  unfold Hom.range at h
  simp only [Hom.zero_map] at h
  exact h

@[xfer]
theorem rel_top : l.relCut (fun _ => ⊤) ⊤ := by
  have h := (l.rel_zero l).ker
  unfold Hom.ker at h
  simp only [Hom.zero_comap] at h
  exact h

variable {l}

@[xfer]
theorem relHom.map (h : l.relHom m f a) (k : l.relCut U u) :
    m.relCut (fun i => (f i).map (U i)) (a.map u) := by
  have g := (h.comp (l.rel_incl k)).range
  rw [Hom.range, Hom.comp_map, Hom.map_top, Cut.range_incl] at g
  exact g.congr fun i => by rw [Hom.range, Hom.comp_map, Hom.map_top, Cut.range_incl]

@[xfer]
theorem relHom.comap (h : l.relHom m f a) (k : m.relCut V v) :
    l.relCut (fun i => (f i).comap (V i)) (a.comap v) := by
  have g := ((m.rel_proj k).comp h).ker
  rw [Hom.ker, Hom.comp_comap, Hom.comap_bot, Cut.ker_proj] at g
  exact g.congr fun i => by rw [Hom.ker, Hom.comp_comap, Hom.comap_bot, Cut.ker_proj]

namespace relCut

@[xfer]
theorem inf (h : l.relCut U u) (k : l.relCut U' u') :
    l.relCut (fun i => U i ⊓ U' i) (u ⊓ u') := by
  have g := (l.rel_incl h).map ((l.rel_incl h).comap k)
  rw [Hom.map_comap, Cut.range_incl] at g
  exact g.congr fun i => by rw [Hom.map_comap, Cut.range_incl]

@[xfer]
theorem sup (h : l.relCut U u) (k : l.relCut U' u') :
    l.relCut (fun i => U i ⊔ U' i) (u ⊔ u') := by
  have g := (l.rel_proj h).comap ((l.rel_proj h).map k)
  rw [Hom.comap_map, Cut.ker_proj] at g
  exact g.congr fun i => by rw [Hom.comap_map, Cut.ker_proj]

theorem le (h : l.relCut U u) (k : l.relCut U' u')
    (hle : ∀ i, U i ≤ U' i) : u ≤ u' :=
  inf_eq_left.mp ((h.inf k).congr_eq h fun i => inf_eq_left.mpr (hle i))

@[xfer]
theorem prod (h : l.relCut U u) (k : m.relCut V v) :
    (l.prod m).relCut (fun i => (U i).prod (V i)) (u.prod v) :=
  ((l.rel_fst m).comap h).inf ((l.rel_snd m).comap k)

end relCut

section Finite

variable {κ : Type*} {s : Finset κ}
variable {W : κ → ∀ i, (X i).Cut} {w : κ → x.Cut}

@[xfer]
theorem rel_finset_inf (h : ∀ j ∈ s, l.relCut (W j) (w j)) :
    l.relCut (fun i => s.inf fun j => W j i) (s.inf w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using l.rel_top
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    exact (h j (Finset.mem_insert_self ..)).inf (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

@[xfer]
theorem rel_finset_sup (h : ∀ j ∈ s, l.relCut (W j) (w j)) :
    l.relCut (fun i => s.sup fun j => W j i) (s.sup w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using l.rel_bot
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    exact (h j (Finset.mem_insert_self ..)).sup (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Finite

private theorem pi_eq {κ : Type} [Fintype κ] {d : κ → D.Obj}
    (v : ∀ j, (d j).Cut) :
    Cut.pi v = Finset.univ.inf (fun j => (eval d j).comap (v j)) := by
  exact eq_of_forall_le_iff fun _ => by
    simp only [Finset.le_inf_iff, Finset.mem_univ, forall_true_left]
    exact ⟨fun h j _ ha => Cut.mem_pi.mp (h ha) j,
      fun h _ ha => Cut.mem_pi.mpr fun j => h j ha⟩

@[xfer]
theorem rel_pi_cut {κ : Type} [Finite κ]
    {A : κ → ∀ i, (C i).Obj} {d : κ → D.Obj} {k : ∀ j, P.Link (A j) (d j)}
    {W : ∀ j i, (A j i).Cut} {w : ∀ j, (d j).Cut}
    (h : ∀ j, (k j).relCut (W j) (w j)) :
    (pi k).relCut (fun i => Cut.pi fun j => W j i) (Cut.pi w) := by
  let := Fintype.ofFinite κ
  simp only [pi_eq]
  exact rel_finset_inf fun j _ => (rel_eval k j).comap (h j)

namespace relHom

private theorem graph_eq (a : x ⟶ₒ y) : a.graph = (x.id.prod a).range := by
  ext ⟨s,t⟩
  rw [Hom.mem_range]
  change a s = t ↔ ∃ p, (p, a p) = (s, t)
  simp

@[xfer]
theorem graph (h : l.relHom m f a) :
    (l.prod m).relCut (fun i => (f i).graph) a.graph := by
  simp only [graph_eq]
  exact (l.rel_id.prod h).range

theorem of_graph (h : (l.prod m).relCut (fun i => (f i).graph) a.graph) :
    l.relHom m f a := by
  have e := (l.rel_map m f).graph.unique h
  exact Hom.ext fun t => (Hom.mem_graph.mp (e.le ((l.map m f).graph_mem t))).symm

@[xfer]
theorem graphOn (h : l.relHom m f a) (k : l.relCut U u) :
    (l.prod m).relCut (fun i => (f i).graphOn (U i)) (a.graphOn u) :=
  ((l.rel_fst m).comap k).inf h.graph

@[xfer]
theorem restrict (h : l.relHom m f a) (k : m.relCut V v)
    (hle : ∀ i, (f i).range ≤ V i) :
    l.relHom (m.sub k) (fun i => (f i).restrict (V i) (hle i))
      (a.restrict v (h.range.le k hle)) :=
  (m.rel_incl k).of_comp_injective v.incl_injective h

@[xfer]
theorem descend (h : l.relHom m f a) (k : l.relCut U u)
    (hle : ∀ i, U i ≤ (f i).ker) :
    (l.quot k).relHom m (fun i => (f i).descend (U i) (hle i))
      (a.descend u (k.le h.ker hle)) :=
  (l.rel_proj k).of_comp_surjective u.proj_surjective h

theorem sends (h : l.relHom m f a) (hu : l.relCut U u) (hv : m.relCut V v)
    (hle : ∀ i, (f i).map (U i) ≤ V i) :
    a.map u ≤ v :=
  (h.map hu).le hv hle

@[xfer]
theorem subMap (h : l.relHom m f a) (hu : l.relCut U u) (hv : m.relCut V v)
    (hle : ∀ i, (f i).map (U i) ≤ V i) :
    (l.sub hu).relHom (m.sub hv) (fun i => (f i).subMap (U i) (V i) (hle i))
      (a.subMap u v (h.sends hu hv hle)) :=
  (m.rel_incl hv).of_comp_injective v.incl_injective (h.comp (l.rel_incl hu))

@[xfer]
theorem quotMap (h : l.relHom m f a) (hu : l.relCut U u) (hv : m.relCut V v)
    (hle : ∀ i, (f i).map (U i) ≤ V i) :
    (l.quot hu).relHom (m.quot hv) (fun i => (f i).quotMap (U i) (V i) (hle i))
      (a.quotMap u v (h.sends hu hv hle)) :=
  (l.rel_proj hu).of_comp_surjective u.proj_surjective ((m.rel_proj hv).comp h)

end relHom

variable (l)

/-- The interval link. -/
@[xfer]
abbrev interval (hu : l.relCut U u) (hu' : l.relCut U' u') :
    P.Link (fun i => (U i).interval (U' i)) (u.interval u') :=
  (l.quot hu).sub ((l.rel_proj hu).map hu')

@[xfer]
theorem rel_cls (hu : l.relCut U u) (hu' : l.relCut U' u') :
    (l.sub hu').relHom (l.interval hu hu')
      (fun i => (U i).cls (U' i)) (u.cls u') :=
  (l.rel_proj hu).subMap hu' ((l.rel_proj hu).map hu') (fun _ => le_rfl)

variable {l} {V' : ∀ i, (Y i).Cut} {v' : y.Cut}

@[xfer]
theorem relHom.intervalMap (h : l.relHom m f a)
    (hu : l.relCut U u) (hu' : l.relCut U' u') (hv : m.relCut V v) (hv' : m.relCut V' v')
    (hle : ∀ i, (f i).map (U i) ≤ V i) (hle' : ∀ i, (f i).map (U' i) ≤ V' i) :
    (l.interval hu hu').relHom (m.interval hv hv')
      (fun i => (f i).intervalMap (U i) (U' i) (V i) (V' i) (hle i) (hle' i))
      (a.intervalMap u u' v v' (h.sends hu hv hle) (h.sends hu' hv' hle')) :=
  (l.rel_cls hu hu').of_comp_surjective (u.cls_surjective u')
    ((m.rel_cls hv hv').comp (h.subMap hu' hv' hle'))

variable (l m)

theorem cut_mono : Monotone l.cut :=
  fun _ _ h => (l.rel_cut _).le (l.rel_cut _) h

@[simp]
theorem cut_bot : l.cut (fun _ => ⊥) = ⊥ := l.rel_bot
@[simp]
theorem cut_top : l.cut (fun _ => ⊤) = ⊤ := l.rel_top

variable (f U U' V)

theorem cut_inf : l.cut (fun i => U i ⊓ U' i) = l.cut U ⊓ l.cut U' :=
  (l.rel_cut U).inf (l.rel_cut U')
theorem cut_sup : l.cut (fun i => U i ⊔ U' i) = l.cut U ⊔ l.cut U' :=
  (l.rel_cut U).sup (l.rel_cut U')

theorem cut_map :
    m.cut (fun i => (f i).map (U i)) = (l.map m f).map (l.cut U) :=
  (l.rel_map m f).map (l.rel_cut U)

theorem cut_comap :
    l.cut (fun i => (f i).comap (V i)) = (l.map m f).comap (m.cut V) :=
  (l.rel_map m f).comap (m.rel_cut V)

theorem cut_ker : l.cut (fun i => (f i).ker) = (l.map m f).ker :=
  (l.rel_map m f).ker
theorem cut_range : m.cut (fun i => (f i).range) = (l.map m f).range :=
  (l.rel_map m f).range

end Link

variable (P)

theorem root_rel_cut (h : P.adm X) (U : ∀ i, (X i).Cut) :
    (P.root h).relCut U (P.cut h U) :=
  Hom.id_map _

@[simp]
theorem root_cut (h : P.adm X) (U : ∀ i, (X i).Cut) :
    (P.root h).cut U = P.cut h U :=
  P.root_rel_cut h U

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
