module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.BoxDom
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor

/-!
# Transformations from split grids

Künneth reduces naturality to split sections. `HomBox` requires
only separate naturality. If the box is cofinal,
`HomBox.extend`/`IsoBox.extend` give the unique extension.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Arr

variable {T : Tower} {C : Sheet} {F G : Pen T C}
variable {S U : Finset ℕ} {D E : Set (HMat ℕ)} {a : HMat ℕ → HMat ℕ → C.Arr}
variable {u u' v v' : HMat ℕ} {s t : T.A}

section Sections

/-- The difference-width of a split section. -/
theorem split_mul_mem [T.BasicLaws] (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
    s*t ∈ T.H (u'+v'-(u+v)) := by
  rw [add_sub_add_comm]
  exact T.mul_mem hs ht

theorem left_mem (v : HMat ℕ) (hs : s ∈ T.H (u'-u)) : s ∈ T.H (u'+v-(u+v)) := by
  simpa

theorem right_mem (u : HMat ℕ) (hs : s ∈ T.H (v'-v)) : s ∈ T.H (u+v'-(u+v)) := by
  simpa

/-- Additive (even semigroup) generating set. -/
structure Sections (T : Tower) (u v : HMat ℕ) (A : Set T.A) : Prop where
  mem {s : T.A} : s ∈ A → s ∈ T.H (v-u)
  ind (P : T.A → Prop) (gen : ∀ s ∈ A, P s)
      (add : ∀ s t, s ∈ T.H (v-u) → t ∈ T.H (v-u) → P s → P t → P (s+t)) :
    ∀ {s}, s ∈ T.H (v-u) → P s

theorem sections_all (T : Tower) (u v) : Sections T u v {s | s ∈ T.H (v-u)} :=
  ⟨fun hs => hs, fun _ gen _ _ => gen _⟩

variable {A B : Set T.A}

theorem Sections.mul [T.BasicLaws] (ha : Sections T u u' A) (hb : Sections T v v' B)
    (hw : (u'-u).Width S) (hz : (v'-v).Width U) (hd : Disjoint S U) :
    Sections T (u+v) (u'+v') {x | ∃ s ∈ A, ∃ t ∈ B, x = s*t} where
  mem := by
    rintro _ ⟨s,hs,t,ht,rfl⟩
    exact split_mul_mem (ha.mem hs) (hb.mem ht)
  ind P gen add x hx := by
    rw [add_sub_add_comm] at hx
    refine T.kunneth_induction hw hz hd (motive := fun y _ => P y) hx ?_ ?_
    · intro s t hs ht
      refine ha.ind (fun s => P (s*t)) ?_ ?_ hs
      · intro s hs
        refine hb.ind (fun t => P (s*t)) (fun t ht => gen _ ⟨s,hs,t,ht,rfl⟩) ?_ ht
        intro t t' ht ht' ih ih'
        rw [mul_add]
        exact add _ _ (split_mul_mem (ha.mem hs) ht) (split_mul_mem (ha.mem hs) ht') ih ih'
      · intro s s' hs hs' ih ih'
        rw [add_mul]
        exact add _ _ (split_mul_mem hs ht) (split_mul_mem hs' ht) ih ih'
    · simpa only [add_sub_add_comm] using add

theorem sections_split [T.BasicLaws] (hw : (u'-u).Width S) (hz : (v'-v).Width U)
    (hd : Disjoint S U) :
    Sections T (u+v) (u'+v') {x | ∃ s ∈ T.H (u'-u), ∃ t ∈ T.H (v'-v), x = s*t} :=
  (sections_all ..).mul (sections_all ..) hw hz hd

theorem Sections.map_eq (h : Sections T u v A) (hf : F.Act) (hg : G.Act)
    (hu : u ∈ F.dom ∩ G.dom) (hv : v ∈ F.dom ∩ G.dom)
    (he : ∀ z ∈ A, F.map u v z = G.map u v z)
    (hs : s ∈ T.H (v-u)) : F.map u v s = G.map u v s := by
  refine h.ind _ he ?_ hs
  intro s t hs ht ih ih'
  rw [hf.map_add hu.1 hv.1 hs ht, hg.map_add hu.2 hv.2 hs ht, ih, ih']

theorem Sections.natural (h : Sections T u v A) (hf : F.Act) (hg : G.Act)
    (hu : u ∈ F.dom ∩ G.dom) (hv : v ∈ F.dom ∩ G.dom) {f g : C.Arr}
    (he : ∀ z ∈ A, G.map u v z ⊚ f = g ⊚ F.map u v z)
    (hs : s ∈ T.H (v-u)) :
    G.map u v s ⊚ f = g ⊚ F.map u v s := by
  refine h.ind _ he ?_ hs
  intro s t hs ht ih ih'
  rwₒ [hf.map_add hu.1 hv.1 hs ht, hg.map_add hu.2 hv.2 hs ht,
    add_comp, comp_add, ih, ih']

end Sections

theorem Act.map_split (hf : F.Act)
    (h : u+v ∈ F.dom) (hm : u'+v ∈ F.dom) (h' : u'+v' ∈ F.dom)
    (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
    F.map (u+v) (u'+v') (s*t) =
      F.map (u'+v) (u'+v') t ⊚ F.map (u+v) (u'+v) s := by
  rw [hf.map_comp h hm h' (left_mem v hs) (right_mem u' ht), mul_comm]

theorem Act.map_split' (hf : F.Act)
    (h : u+v ∈ F.dom) (hm : u+v' ∈ F.dom) (h' : u'+v' ∈ F.dom)
    (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
    F.map (u+v) (u'+v') (s*t) =
      F.map (u+v') (u'+v') s ⊚ F.map (u+v) (u+v') t :=
  (hf.map_comp h hm h' (right_mem u ht) (left_mem v' hs)).symm

theorem HomBox.of_mul [T.BasicLaws] (on : ∀ {u v}, u ∈ D → v ∈ E →
      a u v :ₒ F.obj (u+v) ⟶ G.obj (u+v))
    (mul : ∀ {u u' v v' s t}, u ∈ D → u' ∈ D → v ∈ E → v' ∈ E →
      s ∈ T.H (u'-u) → t ∈ T.H (v'-v) →
      G.map (u+v) (u'+v') (s*t) ⊚ a u v = a u' v' ⊚ F.map (u+v) (u'+v') (s*t)) :
    F.HomBox G a D E where
  on := on
  natural_left hu hu' hv hs := by simpa using mul hu hu' hv hv hs (T.one_at _)
  natural_right hu hv hv' hs := by simpa using mul hu hu hv hv' (T.one_at _) hs

theorem HomOn.homBox {b : HMat ℕ → C.Arr} (h : F.HomOn G b (boxDom D E)) :
    F.HomBox G (fun u v => b (u+v)) D E where
  on hu hv := h.on (mem_boxDom hu hv)
  natural_left hu hu' hv hs :=
    h.natural (mem_boxDom hu hv) (mem_boxDom hu' hv) (left_mem _ hs)
  natural_right hu hv hv' hs :=
    h.natural (mem_boxDom hu hv) (mem_boxDom hu hv') (right_mem _ hs)

section

theorem HomBox.natural_split (ha : F.HomBox G a D E)
    (hf : F.Act) (hg : G.Act) (hD : boxDom D E ⊆ F.dom ∩ G.dom)
    (hu : u ∈ D) (hu' : u' ∈ D) (hv : v ∈ E) (hv' : v' ∈ E)
    (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
    G.map (u+v) (u'+v') (s*t) ⊚ a u v = a u' v' ⊚ F.map (u+v) (u'+v') (s*t) := by
  have h := hD (mem_boxDom hu hv)
  have hm := hD (mem_boxDom hu' hv)
  have h' := hD (mem_boxDom hu' hv')
  rwₒ [hg.map_split h.2 hm.2 h'.2 hs ht, hf.map_split h.1 hm.1 h'.1 hs ht,
    comp_assoc, ha.natural_left hu hu' hv hs, ← comp_assoc,
    ha.natural_right hu' hv hv' ht, comp_assoc]

variable [T.BasicLaws]
variable (hd : Widths S D) (he : Widths U E) (hdj : Disjoint S U)
variable (hf : F.Act) (hg : G.Act) (hD : boxDom D E ⊆ F.dom ∩ G.dom)
include hd he hdj hf hg hD

theorem HomBox.natural (ha : F.HomBox G a D E)
    (hu : u ∈ D) (hu' : u' ∈ D) (hv : v ∈ E) (hv' : v' ∈ E)
    (hs : s ∈ T.H (u'+v'-(u+v))) :
    G.map (u+v) (u'+v') s ⊚ a u v = a u' v' ⊚ F.map (u+v) (u'+v') s := by
  refine (sections_split ((hd.width hu').sub (hd.width hu))
    ((he.width hv').sub (he.width hv)) hdj).natural hf hg
    (hD (mem_boxDom hu hv)) (hD (mem_boxDom hu' hv')) ?_ hs
  rintro _ ⟨s,hs,t,ht,rfl⟩
  exact ha.natural_split hf hg hD hu hu' hv hv' hs ht

theorem HomBox.uncurryBox (ha : F.HomBox G a D E) :
    F.HomOn G (uncurryBox D E a) (boxDom D E) where
  on := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    rw [uncurryBox_add hd he hdj _ hu hv]
    exact ha.on hu hv
  natural := by
    rintro _ _ s ⟨u,hu,v,hv,rfl⟩ ⟨u',hu',v',hv',rfl⟩ hs
    rw [uncurryBox_add hd he hdj _ hu hv, uncurryBox_add hd he hdj _ hu' hv']
    exact ha.natural hd he hdj hf hg hD hu hu' hv hv' hs

theorem IsoBox.uncurryBox (ha : F.IsoBox G a D E) :
    F.IsoOn G (uncurryBox D E a) (boxDom D E) where
  toHomOn := ha.toHomBox.uncurryBox hd he hdj hf hg hD
  isIso := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    rw [uncurryBox_add hd he hdj _ hu hv]
    exact ha.isIso hu hv

theorem HomOn.of_box {b : HMat ℕ → C.Arr} (ha : F.HomBox G (fun u v => b (u+v)) D E) :
    F.HomOn G b (boxDom D E) := by
  apply (ha.uncurryBox hd he hdj hf hg hD).congr
  rintro _ ⟨u,hu,v,hv,rfl⟩
  rw [uncurryBox_add hd he hdj _ hu hv]

theorem EqOn.of_split
    (obj : ∀ {u v}, u ∈ D → v ∈ E → F.obj (u+v) = G.obj (u+v))
    (map : ∀ {u u' v v' s t}, u ∈ D → u' ∈ D → v ∈ E → v' ∈ E →
      s ∈ T.H (u'-u) → t ∈ T.H (v'-v) →
      F.map (u+v) (u'+v') (s*t) = G.map (u+v) (u'+v') (s*t)) :
    F.EqOn G (boxDom D E) where
  obj := by rintro _ ⟨u,hu,v,hv,rfl⟩; exact obj hu hv
  map := by
    rintro _ _ z ⟨u,hu,v,hv,rfl⟩ ⟨u',hu',v',hv',rfl⟩ hz
    refine (sections_split ((hd.width hu').sub (hd.width hu))
      ((he.width hv').sub (he.width hv)) hdj).map_eq hf hg
      (hD (mem_boxDom hu hv)) (hD (mem_boxDom hu' hv')) ?_ hz
    rintro _ ⟨s,hs,t,ht,rfl⟩
    exact map hu hu' hv hv' hs ht

end

section

variable [T.Laws] [Laws]

theorem HomBox.extend (ha : F.HomBox G a D E)
    (hd : Widths S D) (he : Widths U E) (hdj : Disjoint S U)
    (hf : F.Act) (hg : G.Lex)
    (hD : boxDom D E ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp (boxDom D E)) :
    F.Hom G (F.extendBox G a D E) ∧
      ∀ ⦃u v⦄, u ∈ D → v ∈ E → F.extendBox G a D E (u+v) = a u v := by
  obtain ⟨h,heq⟩ := (ha.uncurryBox hd he hdj hf hg.toAct hD).extend hf hg hD hc
  exact ⟨h, fun _ _ hu hv => (heq (mem_boxDom hu hv)).trans (uncurryBox_add hd he hdj _ hu hv)⟩

theorem IsoBox.extend (ha : F.IsoBox G a D E)
    (hd : Widths S D) (he : Widths U E) (hdj : Disjoint S U)
    (hf : F.Lex) (hg : G.Lex)
    (hD : boxDom D E ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp (boxDom D E)) :
    F.Iso G (F.extendBox G a D E) ∧
      ∀ ⦃u v⦄, u ∈ D → v ∈ E → F.extendBox G a D E (u+v) = a u v := by
  obtain ⟨h,heq⟩ := (ha.uncurryBox hd he hdj hf.toAct hg.toAct hD).extend hf hg hD hc
  exact ⟨h, fun _ _ hu hv => (heq (mem_boxDom hu hv)).trans (uncurryBox_add hd he hdj _ hu hv)⟩

end

theorem Hom.eq_of_box [T.Laws] [Laws] {b b' : HMat ℕ → C.Arr}
    (hb : F.Hom G b) (hb' : F.Hom G b') (hg : G.Lex)
    (hD : boxDom D E ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp (boxDom D E))
    (eq : ∀ u ∈ D, ∀ v ∈ E, b (u+v) = b' (u+v)) :
    Set.EqOn b b' (F.dom ∩ G.dom) := by
  apply hb.eq_of_cofinal hb' hg Set.inter_subset_right hD hc
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact eq u hu v hv

end OAI.NumberTheory.BSD.RADCOM.Pen
