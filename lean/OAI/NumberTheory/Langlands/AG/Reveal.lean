module

public import OAI.NumberTheory.Langlands.AG.EO.Profile.Rect
public import OAI.NumberTheory.Langlands.AG.ChowFlat

/-!
# Comparing bivariant ops on a profile by passing to rectangles

If the profile goes into an acyclic GD, compare after arbitrary base
changes realizing a global representative. We also use excision for
supported ops, i.e. may first compare on an open neighborhood of
the support.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y S T : Space k}

lemma Op.same_base {f : Y ⟶ X} {α β : Op f}
    {g : S ⟶ X} {k : T ⟶ Y} {p : T ⟶ S} {sq : IsPullback k p f g}
    (h : α.base sq = β.base sq)
    {U : Space _} {k' : U ⟶ Y} {p' : U ⟶ S} (t : IsPullback k' p' f g) :
    α.base t = β.base t := by
  rw [← rebase_base t sq (Category.id_comp _), h, rebase_base]

lemma Op.equal_rect {G : GD X} (P : EO.Profile G S)
    {f : Y ⟶ S} (hf : BRep f) (hg : G.Acyclic) {α β : Op f}
    (test : ∀ {T} (u : T ⟶ S) (b : T ⟶ X), (P.base u).Rect b →
      ∀ {U} {k : U ⟶ Y} {p : U ⟶ T} (sq : IsPullback k p f u),
        α.base sq = β.base sq) :
    α = β := by
  apply Op.ext
  intro T U ht u k p sq x
  obtain ⟨V,a,b,ha,⟨z⟩⟩ := hg.lift P.surj P.map u
  have eq : α.base sq = β.base sq := by
    apply (ha.bijective (hf.base sq) (pb.isPullback ..)).1
    rw [baseₗ_apply, baseₗ_apply, base_base, base_base]
    exact test _ _ (.cone z) _
  rw [← base_eval, ← base_eval, eq]

lemma A.equal_rect {G : GD X} (P : EO.Profile G S)
    (hg : G.Acyclic) {α β : A S}
    (test : ∀ {T} (u : T ⟶ S) (b : T ⟶ X), (P.base u).Rect b →
      A.pull u α = A.pull u β) :
    α = β :=
  Op.equal_rect P (.iso _) hg (fun u b h _ _ _ => Op.same_base (test u b h))

lemma SupOp.equal_rect {G : GD X} (P : EO.Profile G S)
    {s : Set S.Pt} (hf : BRep (locus.incl s)) (hg : G.Acyclic) {α β : SupOp s}
    (test : ∀ {T} (u : T ⟶ S) (b : T ⟶ X), (P.base u).Rect b →
      SupOp.pull u rfl α = SupOp.pull u rfl β) :
    α = β :=
  Op.equal_rect P hf hg (fun u b h _ _ _ => Op.same_base (test u b h))

variable [Orientation k] [FlatBasic k]

lemma SupOp.equal_open {s : Set S.Pt} (hf : BRep (locus.incl s))
    {u : T ⟶ S} (hu : OpenImm u) (hr : s ⊆ Set.range (ptMap u))
    {α β : SupOp s} (h : SupOp.pull u rfl α = SupOp.pull u rfl β) :
    α = β := by
  have : Mono u := hu.mono
  obtain ⟨g,e⟩ := hu.exists_lift (locus.incl s)
    (by rw [locus.incl, range_ptMap_onSet]; exact hr)
  have sq : IsPullback (𝟙 _) g (locus.incl s) u :=
    .of_horiz_isIso_mono ⟨(Category.id_comp _).trans e.symm⟩
  have hh := hu.bsmooth.flat
  have recov (x : SupOp s) : (flatOp u).thenAs (x.base sq) e = x := by
    rw [Op.interchange _ _ hf hh.rep sq (Category.id_comp _) e,
      flatOp_base hh, flatOp_id, Op.thenAs_unit _ hf]
  rw [← recov α, Op.same_base h sq, recov]

end OAI.NumberTheory.Langlands.AG
