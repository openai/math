module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Null
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Principal

/-!
# Admissible rules of nullity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {e : Expr d} {ff ff' : Prop}

omit [Points k] in
/-- Pull a free extension. -/
lemma free_pull (hf : PositiveFree f.op) (g : R ⟶ T) :
    ∃ (U : CommAlgCat.{0} k) (p : T ⟶ U) (q : S ⟶ U),
      PositiveFree p.op ∧ f ≫ q = g ≫ p := by
  have h := IsPullback.of_hasPullback g.op f.op
  exact ⟨_, Quiver.Hom.unop _, Quiver.Hom.unop _, hf.baseChange h,
    congrArg Quiver.Hom.unop h.w.symm⟩

omit [Points k] in
lemma free_split (hf : PositiveFree f.op) (g : R ⟶ T) (ht : FppfClosed T) :
    ∃ r : S ⟶ T, f ≫ r = g := by
  obtain ⟨U, p, q, hp, he⟩ := free_pull hf g
  obtain ⟨l, hl⟩ := hp.section_of_fppfClosed ht
  have hl' : p ≫ l.unop = 𝟙 T := congrArg Quiver.Hom.unop hl
  exact ⟨q ≫ l.unop, by rw [← Category.assoc, he, Category.assoc, hl', Category.comp_id]⟩

namespace NullRel

lemma map' (h : NullRel ff d e) (hf : d.Hom d' f) (hc : ff → ¬ ff' → FppfClosed S) :
    NullRel ff' d' (Expr.map hf e) := by
  induction h generalizing S with
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ih jh => rw [map_add]; exact .add (ih hf hc) (jh hf hc)
  | smul a _ ih => rw [Expr.map_reals_smul]; exact .smul _ (ih hf hc)
  | @free R S₁ d g x hg on _ ih =>
    by_cases b : ff'
    · obtain ⟨U, p, q, hp, he⟩ := free_pull hg f
      have hq : (d.push g).Hom (d'.push p) q :=
        .of_comp (by rw [he]; exact hf.comp (d'.hom_push _))
      apply free hp b
      have := ih hq (by simp [b])
      rw [← Expr.map_comp] at this ⊢
      have he' : Expr.map ((d.hom_push _).comp hq) = Expr.map (hf.comp (d'.hom_push _)) := by
        congr 1
      rwa [← he']
    · obtain ⟨r, rfl⟩ := free_split hg f (hc on b)
      rw [Expr.map_comp (d.hom_push g) hf.of_comp]
      exact ih hf.of_comp hc
  | @approx R d b N x hb p _ ih =>
    apply approx (hb.map hf) (fun n => (p n).map hf)
    intro n i
    have hc' : ff → ¬ ff' → FppfClosed (away S (f ((p n).x i))) :=
      fun a b => (principal_toAway ..).fppfClosed (hc a b)
    have := ih n i (hf.away _) hc'
    rw [map_sub, ← Expr.restrict_map] at this
    exact this

lemma map (h : NullRel ff d e) (hf : d.Hom d' f) :
    NullRel ff d' (Expr.map hf e) := h.map' hf (fun a b => (b a).elim)

lemma mono (h : NullRel ff d e) (hf : ff → ff') : NullRel ff' d e := by
  rw [← Expr.map_id e]
  exact h.map' _ (fun a b => (b (hf a)).elim)

lemma closed (h : Null d e) (hc : FppfClosed R) : NullRel False d e := by
  rw [← Expr.map_id e]
  exact h.map' _ (fun _ _ => hc)

lemma post {g : R ⟶ T} (hg : d.Hom d'' g)
    (h : NullRel ff _ (Expr.map (d.hom_push f) e)) {r : S ⟶ T} (hr : f ≫ r = g) :
    NullRel ff d'' (Expr.map hg e) := by
  subst g
  rw [Expr.map_comp (d.hom_push _) hg.of_comp]
  exact h.map _

lemma neg (h : NullRel ff d e) : NullRel ff d (-e) := by
  rw [← neg_one_smul (Reals R)]
  exact .smul _ h

lemma sub (h : NullRel ff d e) {x} (hx : NullRel ff d x) :
    NullRel ff d (e - x) := by
  rw [sub_eq_add_neg]
  exact h.add hx.neg

lemma rotate (h : NullRel ff d e) : NullRel ff d (Expr.i e) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ih jh => rw [map_add]; exact ih.add jh
  | smul _ _ ih => rw [map_smul]; exact .smul _ ih
  | free hf on _ ih =>
    apply free hf on
    rw [Expr.map_i]
    exact ih
  | @approx _ d b N x hb p _ ih =>
    apply approx hb.turn (N := N) (fun n =>
      { p n with
        e := fun i => Expr.i ((p n).e i)
        tiny := fun i => ((p n).tiny i).turn })
    intro n i
    rw [Expr.restrict, Expr.map_i]
    simpa only [map_sub] using! ih n i

lemma principal {ι : Type} [Finite ι] {u : ι → R}
    (hu : Ideal.span (Set.range u) = ⊤)
    (h : ∀ i, NullRel ff _ (e.restrict (u i))) : NullRel ff d e := by
  apply approx (Budget.valid_bot d) (N := Nat.card ι)
    (fun _ => ⟨ι, le_rfl, u, hu, fun _ => 0, fun _ => .zero⟩)
  intro n i
  simpa only [sub_zero] using h i

lemma push (he : d.push f = d') (hf : d.Hom d' f)
    (h : NullRel ff d' (Expr.map hf e)) :
    NullRel ff _ (Expr.map (d.hom_push f) e) := by
  subst d'; exact h

end NullRel

namespace Null

variable {X : (Deco.display k).Test} {x : Expr (Deco.obj X)}

lemma basic (c : BasicCover X) (h : ∀ i, Null _ (Expr.map (Deco.arrow_hom (c.f i)) x)) :
    Null _ x := by
  have hi (i) := NullRel.push ((Deco.cartesian_iff _).mp (c.cartesian i)) _ (h i)
  rcases c.basic with ⟨u, hu, hp⟩|⟨⟨⟨i⟩, _⟩, hp⟩
  · apply NullRel.principal hu
    intro i
    obtain ⟨r, hr⟩ := IsPrincipal.exists_lift (f := (baseMap (c.f i)).unop)
      (hp i) _ (toAway_unit ..)
    exact NullRel.post _ (hi i) hr
  · exact NullRel.free (hp i) trivial (hi i)

lemma locally
    (h : Locally X (fun _ f => Null _ (Expr.map (Deco.arrow_hom f) x))) :
    Null _ x := by
  rw [← Expr.map_id x]
  refine h.descend fun _ f _ c hc => basic c fun i => ?_
  rw [← Expr.map_comp]
  exact hc i

end Null
