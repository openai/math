module

public import OAI.NumberTheory.BSD.C06.Frame.Model
public import OAI.NumberTheory.BSD.C15.Correction.Positive
public import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC
open Function
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C06.Frame

variable {C : Stage} {A B A' B' : C.Obj} {E : Geo}
variable {ι κ : Type} {s t : Scope} {U V W D : Width}

private lemma desc {Z : C.Obj} {f : A ⟶ₒ B} {g : A ⟶ₒ Z} (hf : Surjective f)
    (h : f.ker ≤ g.ker) : ∃ j : B ⟶ₒ Z, j ∘ₒ f = g := by
  let i := f.quotIso hf rfl
  refine ⟨g.descend _ h ∘ₒ i.symm.hom, Hom.ext fun x => ?_⟩
  change g.descend _ h (i.symm (i (f.ker.proj x))) = g x
  rw [Iso.symm_apply_apply, Hom.descend_proj]

lemma row_square_iff [Finite ι] {f : A ⟶ₒ B} {g : A' ⟶ₒ B'}
    {u : ι → A ⟶ₒ A'} {v : ι → B ⟶ₒ B'} :
    g ∘ₒ Hom.descPi u = Hom.descPi v ∘ₒ Copy.arrow ι f ↔
      ∀ i, g ∘ₒ u i = v i ∘ₒ f := by
  classical
  rw [Hom.comp_descPi, Copy.arrow, Hom.descPi_piMap]
  constructor
  · intro h i
    simpa only [Hom.descPi_comp_single] using
      congrArg (· ∘ₒ single _ i) h
  · intro h
    exact congrArg Hom.descPi (funext h)

namespace Row

lemma ker_eq [Finite ι] (r : Row ι) (L : LexMod (widthChart E s) C)
    (h : r.D = V - U) :
    r.ker L U = (r.arrow L U V).ker := by
  rw [ker, h, add_sub_cancel]

def Epi (r : Row ι) (L : LexMod (widthChart E s) C) (U V : Width) : Prop :=
  JointEpi fun i => L.act U V (r.a i)

variable {r : Row ι} {L : LexMod (widthChart E s) C}

lemma epi_iff [Finite ι] : r.Epi L U V ↔ Surjective (r.arrow L U V) :=
  ⟨JointEpi.descPi_surjective, JointEpi.of_descPi⟩

lemma Epi.surjective [Finite ι] (h : r.Epi L U V) : Surjective (r.arrow L U V) :=
  epi_iff.mp h

lemma Epi.enlarge (h : r.Epi L U V) {p : Row κ}
    (j : ∀ i, ∃ k, p.a k = r.a i) : p.Epi L U V := by
  refine JointEpi.of_range h fun i => ?_
  obtain ⟨k, hk⟩ := j i
  exact ⟨k, by rw [hk]⟩

lemma exists_epi [LexPSD] (hL : L.GoodPD) (ad : AllDiv s) (h : Valid s U)
    (d : Inc s (V - U)) :
    ∃ (ι : Type) (_ : Finite ι) (r : Row ι),
      r.D = V - U ∧ r.Ok E s ∧ r.Epi L U V := by
  have hv : Valid s V := by simpa using h.add d
  obtain ⟨ι, _, _, a, ha, _, he⟩ :=
    hL.witness ad h.gin hv.gin h.pd (sub_nonneg.mp d.nonneg)
  exact ⟨ι, inferInstance, ⟨_, a⟩, rfl, ⟨d, ha⟩, he⟩

/-- Test rows, universally epi from default to target width. -/
structure Universal (r : Row ι) (E : Geo) (s : Scope) : Prop extends Ok r E s where
  epi {C : Stage} {L : LexMod (widthChart E s) C} :
    L.GoodPD → r.Epi L (dflt s) (dflt s + r.D)

lemma exists_universal_covering [LexPSD] (ad : AllDiv s) (d : Inc s D)
    [Finite ι] (b : ι → MarkVal) (hb : ∀ i, b i ∈ marks E D) (n : ℕ) :
    ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (p : Row κ),
      p.D = D ∧ p.Universal E s ∧ n ≤ Nat.card κ ∧
      ∀ i, ∃ k, p.a k = b i := by
  have hv := dflt_valid ad
  obtain ⟨μ, hfin, hne, a, ha, he⟩ :=
    LexPSD.witnessPD E ad hv.gin (hv.add d).gin hv.pd (le_add_of_nonneg_right d.nonneg)
  rw [add_sub_cancel_left] at ha
  let κ := Fin n ⊕ μ ⊕ ι
  let p : Row κ := ⟨D, Sum.elim (fun _ => 0) (Sum.elim a b)⟩
  have hu : p.Universal E s := by
    refine ⟨⟨d, ?_⟩, ?_⟩
    · rintro (_ | (i | i))
      · exact (marks E D).zero_mem
      · exact ha i
      · exact hb i
    · intro C L hL
      exact JointEpi.of_range ((he C L).2 hL) fun i =>
        ⟨.inr (.inl i), le_rfl⟩
  refine ⟨κ, inferInstance, ⟨.inr (.inl hne.some)⟩, p, rfl, hu, ?_, fun i =>
    ⟨.inr (.inr i), rfl⟩⟩
  simp [κ, Nat.card_sum]

lemma exists_universal [LexPSD] (E : Geo) (ad : AllDiv s) (d : Inc s D) (n : ℕ) :
    ∃ (κ : Type) (_ : Finite κ) (_ : Nonempty κ) (p : Row κ),
      p.D = D ∧ p.Universal E s ∧ n ≤ Nat.card κ := by
  obtain ⟨κ, hf, hn, p, a, b, c, _⟩ :=
    exists_universal_covering (E := E) ad d (fun i : Empty => i.elim) (fun i => i.elim) n
  exact ⟨κ, hf, hn, p, a, b, c⟩

end Row

section
variable (L N : LexMod (widthChart E s) C)

/-- A commutative square for every marker at the indicated width difference. -/
def Square {U V} (f : L.eval U ⟶ₒ N.eval U) (g : L.eval V ⟶ₒ N.eval V) : Prop :=
  ∀ a ∈ marks E (V - U), g ∘ₒ L.act U V a = N.act U V a ∘ₒ f

/-- A single map respecting the kernel of a row. -/
def Respects {U} (f : L.eval U ⟶ₒ N.eval U) [Finite ι] (r : Row ι) : Prop :=
  r.ker L U ≤ (Copy.arrow ι f).comap (r.ker N U)

variable {L N} {f : L.eval U ⟶ₒ N.eval U} {g : L.eval V ⟶ₒ N.eval V}
  {r : Row ι}

lemma square_hom (j : L.Hom N) (U V : Width) :
    Square L N (j.eval U) (j.eval V) := fun a _ => j.naturality_act U V a

lemma Square.arrow [Finite ι] (h : Square L N f g)
    (hr : r.Ok E t) (d : r.D = V - U) :
    g ∘ₒ r.arrow L U V = r.arrow N U V ∘ₒ Copy.arrow ι f :=
  row_square_iff.mpr fun i => h _ (d ▸ hr.mem i)

lemma Square.respects [Finite ι] (h : Square L N f g)
    (hr : r.Ok E t) (d : r.D = V - U) :
    Respects L N f r := by
  rw [Respects, Row.ker_eq _ L d, Row.ker_eq _ N d]
  intro x hx
  change Copy.arrow ι f x ∈ (r.arrow N U V).ker
  rw [Hom.mem_ker, ← Hom.comp_apply, ← h.arrow hr d,
    Hom.comp_apply, Hom.mem_ker.mp hx, map_zero]

lemma Respects.desc [Finite ι] (h : Respects L N f r) (d : r.D = V - U)
    (epi : r.Epi L U V) :
    ∃ g : L.eval V ⟶ₒ N.eval V,
      ∀ i, g ∘ₒ L.act U V (r.a i) = N.act U V (r.a i) ∘ₒ f := by
  rw [Respects, Row.ker_eq _ L d, Row.ker_eq _ N d] at h
  obtain ⟨g, eq⟩ := Frame.desc (g := r.arrow N U V ∘ₒ Copy.arrow ι f) epi.surjective h
  exact ⟨g, row_square_iff.mp eq⟩

variable [LexPSD]

lemma ext_on_marks (ad : AllDiv s) (hL : L.GoodPD) (hu : Valid s U) (d : Inc s (V - U))
    {g g' : L.eval V ⟶ₒ B}
    (h : ∀ a ∈ marks E (V - U), g ∘ₒ L.act U V a = g' ∘ₒ L.act U V a) :
    g = g' := by
  obtain ⟨ι, _, r, hr, hok, epi⟩ := Row.exists_epi hL ad hu d
  exact JointEpi.ext epi fun i => h _ (hr ▸ hok.mem i)

lemma Square.unique (h : Square L N f g) {g'} (k : Square L N f g')
    (ad : AllDiv s) (hL : L.GoodPD) (hu : Valid s U) (d : Inc s (V - U)) :
    g = g' :=
  ext_on_marks ad hL hu d fun a ha => (h a ha).trans (k a ha).symm

/-- Respecting all (sufficiently large) universal row kernels gives
a commutative square on sections. -/
lemma exists_square_universal (ad : AllDiv s) (hL : L.GoodPD) (hu : Valid s U)
    (sub : t ⊆ s) (d : Inc t (V - U)) (n : ℕ)
    (h : ∀ {ι} [Finite ι] [Nonempty ι] (r : Row ι),
      r.D = V - U → r.Universal E t → n ≤ Nat.card ι → Respects L N f r) :
    ∃ g : L.eval V ⟶ₒ N.eval V, Square L N f g := by
  obtain ⟨ι, hfin, r, hr, hok, epi⟩ := Row.exists_epi hL ad hu (d.mono sub)
  let sq (g : L.eval V ⟶ₒ N.eval V) (a : MarkVal) :=
    g ∘ₒ L.act U V a = N.act U V a ∘ₒ f
  have pull (a : MarkVal) (ha : a ∈ marks E (V - U)) :
      ∃ g, (∀ i, sq g (r.a i)) ∧ sq g a := by
    let b (i : Option ι) := i.elim a r.a
    have hb (i) : b i ∈ marks E (V - U) := by
      cases i with
      | none => exact ha
      | some i => exact hr ▸ hok.mem i
    obtain ⟨κ, _, _, p, dp, hp, k, cover⟩ :=
      Row.exists_universal_covering (ad.mono sub) d b hb n
    obtain ⟨g, hg⟩ := (h p dp hp k).desc dp (epi.enlarge fun i => cover (some i))
    have eq (i) : sq g (b i) := by obtain ⟨j, e⟩ := cover i; rw [← e]; exact hg j
    exact ⟨g, fun i => eq (some i), eq none⟩
  obtain ⟨g, hg, _⟩ := pull 0 (marks ..).zero_mem
  refine ⟨g, fun a ha => ?_⟩
  obtain ⟨g', hg', eq⟩ := pull a ha
  have same : g = g' := JointEpi.ext epi (fun i => (hg i).trans (hg' i).symm)
  exact same.symm ▸ eq

lemma exists_square (ad : AllDiv s) (hL : L.GoodPD) (hu : Valid s U)
    (sub : t ⊆ s) (d : Inc t (V - U))
    (h : ∀ {ι} [Finite ι] (r : Row ι), r.Ok E t → Respects L N f r) :
    ∃ g : L.eval V ⟶ₒ N.eval V, Square L N f g :=
  exists_square_universal ad hL hu sub d 0 fun r _ hr _ => h r hr.toOk
end

namespace Row

variable {r : Row ι} {f g : Axis → Axis}

lemma rename_congr (r : Row ι) (h : Set.EqOn f g s) :
    r.rename s f = r.rename s g := by
  have eq : graphW s f = graphW s g :=
    Finset.sum_congr rfl fun i hi => by rw [h hi]
  unfold rename renameW
  rw [eq]

lemma rename_comp (r : Row ι) (hf : Renames s f) (hg : Renames (s.image f) g) :
    r.rename s (g ∘ f) = (r.rename s f).rename (s.image f) g := by
  apply Row.ext (renameW_comp s f g _)
  funext i
  dsimp only [rename]
  rw [pullM_pullM hf.goodSubst.toRatBlock hg.goodSubst.toRatBlock]
  unfold graphW
  rw [FMat.graph_mul_graph (fun _ hi => Finset.mem_image_of_mem _ hi)]

variable [MarkAPI]

lemma Ok.rename (h : r.Ok E s) (hf : Renames s f) :
    (r.rename s f).Ok E (s.image f) :=
  ⟨h.inc.rename hf,
    fun i => pullM_mem_marks hf.goodSubst h.inc.valid.1 (h.mem i)⟩

lemma Ok.rename_edge (e : Edge) (h : r.Ok E e.scope) (hf : Renames e.scope f) :
    (r.rename e.scope f).Ok E (e.rename f).scope := by
  rw [Edge.scope_rename hf]
  exact h.rename hf

lemma Ok.rename_id (h : r.Ok E s) : r.rename s id = r := by
  apply Row.ext h.inc.supp.pullW_proj
  funext i
  exact pullM_proj_of_mem_sections (h.mem i) h.inc.supp

lemma Ok.rename_subscope (h : r.Ok E t) (sub : t ⊆ s) (hf : Renames s f) :
    r.rename s f = r.rename t f := by
  apply Row.ext (renameW_subscope sub _ h.inc.supp)
  funext i
  exact (in_of_mem_sections (h.mem i) h.inc.supp).pullM_congr
    hf.goodSubst.toRatBlock (hf.mono sub).goodSubst.toRatBlock
    fun j hj _ => by simp [graphW, FMat.graph_apply, hj, sub hj]

lemma Ok.relocate {e b : Edge} (h : r.Ok E e.scope) (c : e.a.color = b.a.color) :
    (r.rename e.scope (loc e b)).Ok E b.scope := by
  obtain ⟨hf, he⟩ := loc_rename c
  simpa only [he] using h.rename_edge e hf

end Row

namespace Model

open Copy

variable {R : RankStage} {X Y Z : R.C.Obj} (m : Model E R s X) (n : Model E R s Y)

def move (f : X ⟶ₒ Y) :
    m.lex.eval (dflt s) ⟶ₒ n.lex.eval (dflt s) :=
  n.point.hom ∘ₒ f ∘ₒ m.point.symm.hom

lemma move_point (f : X ⟶ₒ Y) :
    m.move n f ∘ₒ m.point.hom = n.point.hom ∘ₒ f := by
  simp [move, Hom.assoc]

lemma move_comp (p : Model E R s Z) (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) :
    m.move p (g ∘ₒ f) = n.move p g ∘ₒ m.move n f := by
  conv => rhs; rhs; unfold move
  rw [← Hom.assoc, move_point, Hom.assoc, ← Hom.assoc g]
  rfl

lemma move_id : m.move m X.id = (m.lex.eval (dflt s)).id := by simp [move]

lemma respects_move [Finite ι] (f : X ⟶ₒ Y) (r : Row ι) :
    Respects m.lex n.lex (m.move n f) r ↔
      m.kernel r ≤ (arrow ι f).comap (n.kernel r) := by
  have eq : arrow ι (m.move n f) ∘ₒ arrow ι m.point.hom =
      arrow ι n.point.hom ∘ₒ arrow ι f :=
    congrArg (arrow ι) (m.move_point n f)
  constructor
  · intro h x hx
    change (arrow ι n.point.hom ∘ₒ arrow ι f) x ∈ r.ker _ _
    rw [← eq]
    exact h hx
  · intro h y hy
    obtain ⟨x, rfl⟩ := arrow_surjective ι m.point.surjective y
    change (arrow ι (m.move n f) ∘ₒ arrow ι m.point.hom) x ∈ r.ker _ _
    rw [eq]
    exact h hy

/-- A map on anchors is extended by a Lex morphism. -/
def Extends (f : X ⟶ₒ Y) (g : m.lex.Hom n.lex) : Prop :=
  g.eval (dflt s) = m.move n f

lemma extends_iff (f : X ⟶ₒ Y) (g : m.lex.Hom n.lex) :
    m.Extends n f g ↔
      g.eval (dflt s) ∘ₒ m.point.hom = n.point.hom ∘ₒ f := by
  rw [← move_point m n f, Hom.cancel_right m.point.surjective]
  rfl

variable {m n} {f : X ⟶ₒ Y} {g : m.lex.Hom n.lex}

lemma Extends.point (h : m.Extends n f g) :
    g.eval (dflt s) ∘ₒ m.point.hom = n.point.hom ∘ₒ f :=
  (extends_iff ..).mp h

lemma Extends.comp {p : Model E R s Z} {f' : Y ⟶ₒ Z} {g' : n.lex.Hom p.lex}
    (k : n.Extends p f' g') (h : m.Extends n f g) :
    m.Extends p (f' ∘ₒ f) (g'.comp g) := by
  rw [Extends, move_comp _ n, ← h, ← k]
  rfl

lemma extends_id (m : Model E R s X) : m.Extends m X.id m.lex.id := m.move_id.symm

lemma Extends.kernel (h : m.Extends n f g) [Finite ι] {r : Row ι} (hr : r.Ok E t) :
    m.kernel r ≤ (arrow ι f).comap (n.kernel r) := by
  rw [← respects_move, ← h]
  exact (square_hom g _ (dflt s + r.D)).respects hr (add_sub_cancel_left ..).symm

lemma profile_cut_rename [Finite ι] (m : Model E R s X)
    {e : Edge} {k : Axis → Axis} (hk : Renames e.scope k)
    {r : Row ι} (hr : r.Ok E e.scope) :
    (m.profile (e.rename k)).cut e r = m.kernel (r.rename e.scope k) := by
  rw [profile_cut m (Edge.rename_color hk).symm hr, r.rename_congr (loc_eq hk)]

variable [MarkAPI]

lemma profile_here [Finite ι] (m : Model E R s X) {e : Edge} {r : Row ι}
    (hr : r.Ok E e.scope) :
    (m.profile e).cut e r = m.kernel r := by
  simpa only [Edge.rename_id, hr.rename_id] using m.profile_cut_rename (.id _) hr

lemma maps_profile_iff (m : Model E R s X) (p : Model E R t Y)
    (f : X ⟶ₒ Y) (e : Edge) :
    (m.profile e).Maps f (p.profile e) ↔
      ∀ {ι} [Finite ι] {r : Row ι}, r.Ok E e.scope →
        m.kernel r ≤ (arrow ι f).comap (p.kernel r) := by
  constructor
  · intro h ι _ r hr
    simpa only [profile_here _ hr] using h e r
  · intro h ι _ b r
    by_cases k : b.a.color = e.a.color ∧ r.Ok E b.scope
    · rw [profile_cut _ k.1 k.2, profile_cut _ k.1 k.2]
      exact h (k.2.relocate k.1)
    · rw [profile_cut_bad _ k, profile_cut_bad _ k]
      exact le_top

lemma profile_eq_of_kernel_eq (m : Model E R s X) (p : Model E R t X) (e : Edge)
    (h : ∀ {ι} [Finite ι] (r : Row ι), r.Ok E e.scope → m.kernel r = p.kernel r) :
    m.profile e = p.profile e := by
  apply Profile.ext
  intro ι _ b r
  by_cases k : b.a.color = e.a.color ∧ r.Ok E b.scope
  · rw [profile_cut _ k.1 k.2, profile_cut _ k.1 k.2]
    exact h _ (k.2.relocate k.1)
  · rw [profile_cut_bad _ k, profile_cut_bad _ k]

lemma Extends.profile (h : m.Extends n f g) (e : Edge) :
    (m.profile e).Maps f (n.profile e) :=
  (maps_profile_iff ..).mpr (fun hr => h.kernel hr)

lemma profile_rename (m : Model E R s X) (p : Model E R t X)
    (e : Edge) {k : Axis → Axis} (hk : Renames e.scope k)
    (h : ∀ {ι} [Finite ι] (r : Row ι), r.Ok E e.scope →
      p.kernel (r.rename e.scope k) = m.kernel r) :
    p.profile (e.rename k) = m.profile e := by
  apply Profile.ext
  intro ι _ b r
  by_cases l : b.a.color = e.a.color ∧ r.Ok E b.scope
  · obtain ⟨hf, he⟩ := loc_rename l.1
    have eq : b.scope.image (loc b e) = e.scope := by rw [← Edge.scope_rename hf, he]
    have hg : Renames (b.scope.image (loc b e)) k := by rwa [eq]
    have eq' : b.rename (k ∘ loc b e) = e.rename k := by rw [Edge.rename_comp hf hg, he]
    rw [profile_cut m l.1 l.2, ← eq', profile_cut_rename p (hg.comp hf) l.2,
      Row.rename_comp r hf hg, eq]
    exact h _ (l.2.relocate l.1)
  · rw [profile_cut_bad m l]
    apply profile_cut_bad
    rwa [Edge.rename_color hk]

end Model

end OAI.NumberTheory.BSD.C06.Frame
