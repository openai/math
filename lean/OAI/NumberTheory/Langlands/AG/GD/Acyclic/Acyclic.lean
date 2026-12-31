module
import OAI.NumberTheory.Langlands.AG.Glue

public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.EO.Discrete
public import OAI.NumberTheory.Langlands.AG.CycleAPI
import OAI.NumberTheory.Langlands.AG.GD.Cone
import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-! # Equivariant operations on an acyclic groupoid

Restriction to its object space is bijective.
-/



noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD.Acyclic
open Space Op

section
variable {k : Type} [CommRing k] {X Y U V S T : Space k} {G : GD X} {H : GD Y}

variable {s : Set X.Pt} {q : Set Y.Pt} {r : Set T.Pt}
  {f : Y ⟶ X} {g : T ⟶ Y} {u : T ⟶ X}

section pull

abbrev Cart (f : Y ⟶ X) (q s) := ptMap f ⁻¹' s = q

lemma Cart.comp (hf : Cart f q s) (hg : Cart g r q) : Cart (g ≫ f) r s := by
  subst q; subst r
  ext t
  simp [ptMap_comp]

lemma Cart.id (s : Set X.Pt) : Cart (𝟙 _) s s := by
  ext; simp

variable [BM (Space k)] [Biv (Space k)]

def pull (hf : Cart f q s) : Op (locus.incl s) → Op (locus.incl q) :=
  baseₗ (EO.change _ hf)

lemma twice (hf : Cart f q s) (hg : Cart g r q)
    (α : Op (locus.incl s)) :
    pull hg (pull hf α) = pull (hf.comp hg) α :=
  (base_base ..).trans (EO.same_base α _ _ rfl)

lemma same {f' : Y ⟶ X} (e : f = f') {hf : Cart f q s} {hf' : Cart f' q s}
    {α : Op (locus.incl s)} :
    pull hf α = pull hf' α := by subst f'; rfl

lemma pull_id (α : Op (locus.incl s)) : pull (.id s) α = α :=
  (EO.same_base α (EO.change ..) (.id_horiz _) rfl).trans (base_id _)

lemma pull_ext {α β : Op (locus.incl s)}
    (e : ∀ ⦃T : Space k⦄ [Good T] (u : T ⟶ X) ⦃r⦄ (h : Cart u r s),
      pull h α = pull h β) :
    α = β := by
  apply Op.ext
  intro T U _ u _ _ b x
  have hb := EO.change u (s := ptMap u ⁻¹' s) rfl
  have ee := e u rfl
  apply_fun rebase b hb (Category.id_comp u) at ee
  simp only [pull, baseₗ_apply, rebase_base] at ee
  rw [← base_eval, ← β.base_eval,ee]

omit [BM (Space k)] [Biv (Space k)] in
lemma Cart.of_comp (hf : Cart f q s) (hk : Cart (g ≫ f) r s) : Cart g r q :=
  (hf.comp (g := g) rfl).symm.trans hk

lemma pull_degree {α : Op (locus.incl s)} {i}
    (e : ∀ ⦃T : Space k⦄ [Good T] (u : T ⟶ X) ⦃r⦄ (h : Cart u r s),
      (pull h α).HasDegree i) :
    α.HasDegree i := by
  intro T U _ u _ _ b _ _ hx
  have hb := EO.change u (s := ptMap u ⁻¹' s) rfl
  have ee := (e u rfl).rebase b hb (Category.id_comp u)
  simp only [pull, baseₗ_apply, rebase_base] at ee
  rw [← base_eval]
  exact ee.eval hx

lemma pull_rebase (hf : Cart f q s) (hg : Cart g r q)
    (α : Op (locus.incl q)) :
    pull hg α = rebase (EO.change _ (hf.comp hg)) (EO.change _ hf) rfl α := by
  rw [rebase_eq (EO.change _ (hf.comp hg)) (EO.change _ hf) rfl (EO.change _ hg) rfl]; rfl

lemma glue
    (F : ∀ ⦃T : Space k⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃r⦄ (_ : Cart u r s), Op (locus.incl r))
    (compat : ∀ ⦃Y T : Space k⦄ [Good Y] [Good T] ⦃f : Y ⟶ X⦄ ⦃g : T ⟶ Y⦄
      ⦃q r⦄ (hf : Cart f q s) (hg : Cart g r q), F (hf.comp hg) = pull hg (F hf)) :
    ∃ α, ∀ ⦃T : Space k⦄ [Good T] ⦃u : T ⟶ X⦄ ⦃r⦄ (h : Cart u r s), pull h α = F h := by
  let H : Family (locus.incl s) := fun _ _ _ u _ _ b =>
    rebase b (EO.change u rfl) (Category.id_comp u) (F rfl)
  have hh : H.Coherent := by
    intro _ _ _ _ _ _ f _ _ g _ _ b d
    have hf : Cart f _ s := rfl
    have hg := hf.of_comp (g := g) rfl
    unfold H
    rw [compat hf hg, pull_rebase hf hg, ← baseₗ_apply,
      ← rebase_eq (d.paste_horiz b) b rfl d rfl]
    simp only [rebase_rebase,Category.id_comp,Category.comp_id]
  refine ⟨H.glue, ?_⟩
  intro T _ u r h
  subst r
  exact (hh.glue_base (EO.change u rfl)).trans (rebase_id ..)

end pull


variable (hs : G.Stable s)

include hs in
lemma arrow_set {a : Y ⟶ G.arr} {f' : Y ⟶ X}
    (e : a ≫ G.src = f) (e' : a ≫ G.tgt = f') :
    ptMap f ⁻¹' s = ptMap f' ⁻¹' s := by
  subst f; subst f'; ext x
  simp only [Set.mem_preimage,ptMap_comp]
  exact hs _

include hs in
lemma cone_set {t : EO.Test G s} {p : Y ⟶ t.space} (hp : Cart p q t.locus)
    (z : Cone t.map p f) :
    Cart f q s := by
  subst q; ext x
  obtain ⟨x,rfl⟩ := (Cone.cover t.surj p).fpqc.pt x
  rw [Set.mem_preimage,Set.mem_preimage,← ptMap_comp,← ptMap_comp,
    ← pb.condition,ptMap_comp (pb.fst ..)]
  change x ∈ ptMap _ ⁻¹' s ↔ ptMap (pb.fst ..) x ∈ ptMap t.cover ⁻¹' t.locus
  rw [← arrow_set hs z.src z.tgt,t.cart]
  simp [ptMap_comp]

include hs in
lemma over_set {t t' : EO.Test G s} {p : t.space ⟶ t'.space} (h : t.Over t' p) :
    Cart p t.locus t'.locus := by
  obtain ⟨v,e,⟨σ⟩⟩ := h
  have es := arrow_set hs (a := σ.obj) (f := t.f) (f' := v ≫ t'.f)
    (hom_ext fun _ x => (σ.edge x).src) (hom_ext fun _ x => (σ.edge x).tgt)
  ext x
  obtain ⟨x,rfl⟩ := t.surj.fpqc.pt x
  rw [Set.mem_preimage,← ptMap_comp,← e,ptMap_comp]
  change ptMap v x ∈ ptMap t'.cover ⁻¹' t'.locus ↔ x ∈ ptMap t.cover ⁻¹' t.locus
  rw [t.cart,t'.cart,es]
  simp [ptMap_comp]

def byCone (t : EO.Test G s) {p : Y ⟶ t.space} (hp : Cart p q t.locus) : EO.Test G s where
  space := Y
  U := pb t.cover p
  cover := pb.snd ..
  surj := Cone.cover t.surj p
  f := pb.fst .. ≫ t.f
  map := (pairMap (pb.condition t.cover p)).trans t.map
  locus := q
  cart := by
    subst q; ext
    rw [Set.mem_preimage,Set.mem_preimage,← ptMap_comp,← pb.condition,
      Set.mem_preimage,ptMap_comp,ptMap_comp]
    exact Set.ext_iff.mp t.cart _

lemma byCone_left {t : EO.Test G s} {p : Y ⟶ t.space} (hp : Cart p q t.locus) :
    (byCone t hp).Over t p :=
  ⟨pb.fst .., pb.condition .., ⟨.ofEq rfl rfl⟩⟩

lemma byCone_right {t : EO.Test G s} {p : Y ⟶ t.space} (hp : Cart p q t.locus)
    (z : Cone t.map p f) :
    (byCone t hp).Over (EO.atlas G s) f := by
  refine ⟨pb.snd .. ≫ f,rfl,⟨⟨z.mor,fun _ => z.edge ..,?_⟩⟩⟩
  rintro A ⟨⟨⟨⟨a,x⟩,h⟩,⟨⟨b,y⟩,i⟩⟩,(rfl : x = y)⟩
  exact (G.comp_id ..).trans (z.comp a b _ (h.trans i.symm) i).symm

end

variable {k : Type} [Field k] [ChowBM k] [BMLaws (Space k)] [CycleAPI k] [Biv (Space k)]
  {X Y U V S T : Space k} {G : GD X}
  {s : Set X.Pt} {q : Set Y.Pt} {r : Set T.Pt}
  (h : Acyclic G) (hs : G.Stable s) (hc : IsClosed s)

variable {f : Y ⟶ X} {g : T ⟶ Y} (α : Op (locus.incl s))

omit [Biv (Space k)] in
lemma rep (h : IsClosed s) : BRep (locus.incl s) := (CycleAPI.bproper_locus h).rep

include hc in
omit [Biv (Space k)] in
lemma rep_t {t : EO.Test G s} {p : Y ⟶ t.space} (hp : Cart p q t.locus) :
    BRep (locus.incl q) := by
  have h' : IsClosed t.locus := t.surj.fpqc.quotient_pt.isClosed_preimage.mp (by
    rw [t.cart]; exact hc.preimage (continuous_ptMap _))
  exact (rep h').base (EO.change _ hp)

omit [BMLaws (Space k)] [CycleAPI k] in
lemma inj (hf : BAcyclic f) (hr : BRep (locus.incl s)) (he : Cart f q s) :
    Function.Injective (pull he) :=
  (hf.bijective hr (EO.change ..)).1


include h hs hc

lemma invariant : pull (f := G.src) rfl α =
    pull (f := G.tgt) (q := ptMap G.src ⁻¹' s) (Set.ext fun a => (hs a).symm) α := by
  let cs : Cart G.src _ s := rfl
  let ct : Cart G.tgt (ptMap G.src ⁻¹' s) s := Set.ext fun a => (hs a).symm
  have es : G.id ≫ G.src = 𝟙 _ := hom_ext fun _ x => G.src_id x
  have et : G.id ≫ G.tgt = 𝟙 _ := hom_ext fun _ x => G.tgt_id x
  have ci := cs.of_comp (es.symm ▸ Cart.id s)
  obtain ⟨β, e : pull cs _ = _⟩ := (h.src.bijective (rep hc)
    (EO.change _ cs)).2 (pull ct α)
  have old := e
  apply_fun pull ci at e
  rw [twice,twice,same es (hf' := .id s),same et (hf' := .id s),pull_id,pull_id] at e
  subst β
  assumption

variable {t : EO.Test G s} {p : Y ⟶ t.space}

lemma agree {f' : Y ⟶ X} (hf : Cart f q s) (hf' : Cart f' q s)
    (z : Cone t.map p f) (z' : Cone t.map p f') :
    pull hf α = pull hf' α := by
  have := h.arr; have := h.obj
  obtain ⟨a,rfl,rfl⟩ := z.compare t.surj z'
  have cs : Cart G.src _ s := rfl
  let ca := cs.of_comp hf
  have e := congrArg (pull ca) (invariant h hs hc α)
  rwa [twice,twice] at e

omit h hs hc

def OK (p : Y ⟶ t.space) (β : Op (locus.incl q)) : Prop :=
  ∀ ⦃T : Space k⦄ ⦃g : T ⟶ Y⦄ ⦃r⦄ (cg : Cart g r q) ⦃x : T ⟶ X⦄ (cx : Cart x r s),
    Cone t.map (g ≫ p) x → pull cg β = pull cx α

variable {α} {β β' : Op (locus.incl q)}

omit [BMLaws (Space k)] [CycleAPI k] in
lemma OK.base (ok : OK α p β) (cg : Cart g r q) :
    OK α (g ≫ p) (pull cg β) := by
  intro _ a _ ca x cx z
  rw [twice]
  exact ok _ cx z


include h hs hc

lemma detect (cp : Cart p q t.locus)
    (e : ∀ ⦃T : Space k⦄ ⦃g : T ⟶ Y⦄ ⦃r⦄ (cg : Cart g r q) ⦃x : T ⟶ X⦄ (_ : Cart x r s),
      Cone t.map (g ≫ p) x → pull cg β = pull cg β') :
    β = β' := by
  apply pull_ext
  intro T _ g r cg
  obtain ⟨_,a,x,ha,⟨z⟩⟩ := h.lift t.surj t.map (g ≫ p)
  apply inj ha (rep_t hc (cp.comp cg)) rfl
  rw [twice,twice]
  exact e _ (cone_set hs ((cp.comp cg).comp rfl) z) z

lemma unique (cp : Cart p q t.locus)
    (ok : OK α p β) (ok' : OK α p β') :
    β = β' :=
  detect h hs hc cp fun _ _ _ cg _ cx z => (ok cg cx z).trans (ok' cg cx z).symm

variable (α)

lemma local_ok [Good Y] (cp : Cart p q t.locus) :
    ∃ β : Op (locus.incl q), OK α p β := by
  obtain ⟨V,a,x,ha,⟨z⟩⟩ := h.lift t.surj t.map p
  have ca : Cart a _ q := rfl
  have cx := cone_set hs (cp.comp ca) z
  obtain ⟨β,e : pull ca _ = _⟩ :=
    (ha.bijective (rep_t hc cp) (EO.change _ ca)).2 (pull cx α)
  refine ⟨β, ?_⟩
  intro T g r cg y cy w
  have cr : Cart (pb.snd a g) _ r := rfl
  have t' := pb.isPullback a g
  have cl := ca.of_comp (g := pb.fst a g) (r := ptMap (pb.snd a g) ⁻¹' r)
    (by rw [t'.w]; exact cg.comp cr)
  apply inj (ha.base t') (rep_t hc (cp.comp cg)) cr
  rw [twice,twice,same t'.w.symm (hf' := ca.comp cl),← twice ca cl,e,twice]
  apply agree h hs hc _ _ _ (z.pre _)
  rw [← Category.assoc,t'.w,Category.assoc]
  exact w.pre _

lemma global_ok (t : EO.Test G s) :
    ∃ β : Op (locus.incl t.locus), OK (t := t) α (𝟙 _) β := by
  choose F hF using fun {Y} [Good Y] {p : Y ⟶ t.space} {q} (cp : Cart p q t.locus) =>
    local_ok h hs hc α cp
  obtain ⟨β,hβ⟩ := glue @F (by
    intro _ _ _ _ _ _ _ _ cp cg
    exact unique h hs hc (cp.comp cg) (hF (cp.comp cg)) ((hF cp).base cg))
  refine ⟨β, ?_⟩
  intro _ p _ cp x cx z
  apply pull_ext
  intro T _ g _ cg
  rw [twice,twice,hβ]
  exact (pull_id _).symm.trans (hF (cp.comp cg) (.id _) (cx.comp cg) (z.pre g))

omit h hs hc
variable {α}

omit [BMLaws (Space k)] [CycleAPI k] in
lemma eval_ok (x : EO G s) (t : EO.Test G s) :
    OK (t := t) (EO.op x) (𝟙 _) (EO.eval t x) := by
  intro _ _ _ cg _ cx z
  exact (EO.base x (byCone_left cg) (EO.change _ cg)).trans
    (EO.base x (byCone_right cg z) (EO.change _ cx)).symm

omit [BMLaws (Space k)] [CycleAPI k] in
lemma atlas {β : Op (locus.incl s)}
    (ok : OK (t := EO.atlas G s) α (𝟙 _) β) :
    β = α := by
  rw [← pull_id β, ← pull_id α]
  refine ok _ _ ?_
  exact {
    leg := fun u _ _ => G.id.app u
    edge := by rintro A u v (rfl : u = v); exact G.edge_id _
    natural := fun _ _ _ _ => (G.id.naturality ..).symm
    comp := fun _ _ _ _ _ => G.comp_id .. }

include h hs hc

public lemma bijective_op : Function.Bijective (EO.op (G := G) (s := s)) := by
  constructor
  · intro x y e
    refine EO.ext fun t => unique h hs hc (.id _) (eval_ok x t) ?_
    rw [e]
    exact eval_ok y t
  intro α
  choose F hF using global_ok h hs hc α
  refine ⟨EO.mk F ?_, atlas (hF _)⟩
  intro t t' f hf _ b
  have cf := over_set hs hf
  apply Eq.trans (EO.same_base _ _ (EO.change _ cf) rfl)
  change pull cf _ = _
  apply detect h hs hc cf
  obtain ⟨v,e,⟨σ⟩⟩ := hf
  intro _ _ _ cg _ cx z
  rw [twice]
  exact (hF t' _ cx z).trans (hF t cg cx (z.restrict e σ)).symm

public lemma degree_op (x : EO G s) {i} :
    EO.HasDegree x i ↔ (EO.op x).HasDegree i := by
  refine ⟨fun h => h (EO.atlas ..), fun hx t => ?_⟩
  apply pull_degree
  intro T _ p q cp
  obtain ⟨V,a,y,ha,⟨z⟩⟩ := h.lift t.surj t.map p
  have ca : Cart a _ q := rfl
  have cy := cone_set hs (cp.comp ca) z
  apply (ha.degree_iff (rep_t hc cp) (EO.change _ ca) ..).mp
  change (pull ca _).HasDegree _
  rw [twice, eval_ok x t _ cy z]
  exact hx.base _

end OAI.NumberTheory.Langlands.AG.GD.Acyclic
