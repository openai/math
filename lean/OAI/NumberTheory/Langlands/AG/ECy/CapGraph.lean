module

public import OAI.NumberTheory.Langlands.AG.ECy.Cap
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-!
# Relational calculus for non-top capping

We use `ECy.CapGraph`, the relation specifying the cap result on
pullback charts, even in cases where there may be no uniqueness and
no general existence result.

* Compatibility with push, composition and post.
* For operations on the identity we can always use `ECy.cap`,
  independent of top degree.

Building on (and adapting arguments from) `Cap`.

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace ECy

open Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
variable {X Y Z : Space k} {f : Y ⟶ X}
variable {m n : ℤ} {α : Op f} {x x' : ECy X n} {y y' : ECy Y m}

namespace CapGraph

lemma zero (α : Op f) : CapGraph α (0 : ECy X n) (0 : ECy Y m) := by
  intro _ _ _ _ _ _ _ _
  simp

lemma add (hx : CapGraph α x y) (hx' : CapGraph α x' y') :
    CapGraph α (x + x') (y + y') := by
  intro _ _ _ _ _ _ hu s
  rw [map_add, map_add, map_add, hx hu s, hx' hu s]

lemma add_op {β : Op f} (hx : CapGraph α x y) (hx' : CapGraph β x y') :
    CapGraph (α + β) x (y + y') := by
  intro _ _ _ _ _ _ hu s
  rw [map_add, hx hu s, hx' hu s, Op.add_act]
  rfl

lemma smul (hx : CapGraph α x y) (q : ℚ) :
    CapGraph α (q • x) (q • y) := by
  intro _ _ _ _ _ _ hu s
  rw [map_smul, map_smul, map_smul, hx hu s]

variable [ChartedAPI k] [ChartChowAPI k]

lemma push {X' Y' : Space k} {q : X' ⟶ X} {r : Y' ⟶ Y} {g : Y' ⟶ X'}
    (hf : PQPRep f) (hq : PQPProper q) (w : IsPullback r g f q)
    {x : ECy X' n} {y : ECy Y' m} (h : CapGraph (α.base w) x y) :
    CapGraph α (push q x) (push r y) := by
  intro U V _ u v p hu s
  have t := pb.isPullback q u
  have t' := pb.isPullback g (pb.fst q u)
  have sq := t'.paste_horiz w
  have w' := sq.w.trans (congrArg _ t.w)
  -- cast right association
  rw [← Category.assoc] at w'
  let a := s.lift _ _ w'
  have e₁ := s.lift_fst _ _ w'
  have e₂ := s.lift_snd _ _ w'
  have sq' : IsPullback (pb.fst ..) a r v := by
    refine .of_bot ?_ e₁.symm s
    rw [e₂,w.w]
    exact t'.paste_vert t
  have hu' := hu.base hq.rep t
  have := hu'.good
  rw [eval_push (hq.base w.flip) (hu.base hf s) sq',
    eval_push hq hu t, h hu' t', Op.base_act]
  exact (α.natural sq s ((hq.base t).bproper_of_target hu.domain)
    t.w.symm e₁ e₂ _).symm

variable [HasPullbacks (Space k)] {g : Z ⟶ Y} {i : Z ⟶ X} {l : ℤ}

lemma thenAs (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    (hf : PQPRep f) (hg : PQPRep g)
    {β : Op g} {z : ECy Z l} (ha : CapGraph α x y) (hb : CapGraph β y z)
    (e : g ≫ f = i) : CapGraph (α.thenAs β e) x z := by
  subst i
  intro _ _ _ u w q hu t
  have s := pb.isPullback f u
  have e' : (w ≫ g) ≫ f = q ≫ u := by rw [Category.assoc,t.w]
  have r : IsPullback w (s.lift _ _ e') g (pb.fst f u) := by
    apply IsPullback.of_bot _ (s.lift_fst ..).symm s
    rwa [s.lift_snd]
  have hv := hu.base hf s
  have := hv.good
  rw [hb hv r, ha hu s]
  exact (α.thenAs_act β (hf.brep hy hx) (hg.brep hz hy) s r (s.lift_snd ..) t _).symm

lemma post (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    (hf : PQPRep f) (hg : PQPProper g)
    {a : Op i} {z : ECy Z m} (ha : CapGraph a x z)
    (e : g ≫ f = i) : CapGraph (a.post g e) x (ECy.push g z) := by
  subst i
  intro _ _ _ u v _ hu s
  have t := pb.isPullback g v
  rw [eval_push hg (hu.base hf s) t, ha hu (t.paste_vert s)]
  exact (a.post_act (hg.bproper hz hy) (hf.brep hy hx) s t rfl _ _).symm

end CapGraph

section

variable [ChartedAPI k] [ChartChowAPI k] {a : Op (𝟙 X)} {b b' : ECy X m}

omit [ChartedAPI k] in
lemma CapGraph.unique_id (h : CapGraph a x b) (h' : CapGraph a x b') : b = b' := by
  apply ext
  intro U u hu
  have := hu.good
  rw [h hu (.id_vert u), h' hu (.id_vert u)]

lemma cap_id_graph (ha : a.HasDegree (n - m)) (x : ECy X n) :
    CapGraph a x (cap a m x) := by
  refine byGraph_spec (CapGraph a) ?_ (fun _ _ _ _ => CapGraph.add)
    (fun _ _ => CapGraph.smul) x
  intro z
  let c {U : Space k} (u : U ⟶ X) (hu : PQPChart u) :=
    letI := hu.good
    a.act (.id_vert u) (eval u z)
  have hc {U : Space k} (u : U ⟶ X) (hu : PQPChart u) : c u hu ∈ grade U m := by
    have := hu.good
    have e := ha (.id_vert u) (eval_grade u z)
    rwa [sub_sub_cancel] at e
  obtain ⟨b,hb⟩ := exists_eval c @hc (by
    intro U V u v hu hv g e
    subst u
    have := hu.good
    have := hv.good
    unfold c
    rw [etPull_act hv.domain hv.domain hu.domain _ _ (hu.etale_of hv rfl) (.id_vert g),
      compat hu hv g rfl])
  suffices h : CapGraph a z b from ⟨b,h,fun _ h' => CapGraph.unique_id h' h⟩
  intro U V _ u v g hu s
  have hv := hu.base (.of_isIso _) s
  obtain rfl : v = g ≫ u := by simpa using s.w
  have t : IsPullback g g (𝟙 U) (𝟙 U) := by
    apply IsPullback.of_right _ rfl (.id_vert u)
    exact s
  rw [← compat hv hu g rfl b, hb u hu]
  unfold c
  rw [etPull_act hu.domain hu.domain hu.domain _ _
    (ChartedAPI.etale_isIso _) t, compat hu hu _ (Category.id_comp _) z]

end

variable [ChartDimAPI k] [ECyAPI k]

lemma CapGraph.unique (hx : Charted X) (hy : Charted Y) (hf : PQPRep f) (hd : DimLE Y m)
    (h : CapGraph α x y) (h' : CapGraph α x y') : y = y' := by
  apply ext_above hx hy hf hd
  intro _ _ _ _ _ _ hu s
  rw [h hu s,h' hu s]

/-- Projected uniqueness. If cycles can be pushed to a space of the right
dimension and the cap graph is specified upstairs, the projected cycle
is determined (given a common base). -/
lemma CapGraph.unique_push {O : Space k} {g : X ⟶ O} {p : Y ⟶ Z} {i : Z ⟶ O}
    (ho : Charted O) (hz : Charted Z) (hd : DimLE Z m)
    (hg : PQPRep g) (hi : PQPRep i) (hp : PQPProper p) (e : f ≫ g = p ≫ i)
    (h : CapGraph α x y) (h' : CapGraph α x y') :
    ECy.push p y = ECy.push p y' := by
  apply ext_above ho hz hi hd
  intro U V _ u v q hu s
  have t := pb.isPullback p v
  rw [eval_push hp (hu.base hi s) t, eval_push hp (hu.base hi s) t]
  have r := pb.isPullback g u
  have hu' := hu.base hg r
  have := hu'.good
  have S := t.paste_vert s
  rw [← e] at S
  have e' : (pb.fst p v ≫ f) ≫ g = _ := (Category.assoc ..).trans S.w
  have R : IsPullback (pb.fst p v) (r.lift _ _ e') f (pb.fst g u) :=
    .of_bot (by rw [r.lift_snd]; exact S) (r.lift_fst ..).symm r
  rw [h hu' R, h' hu' R]

end ECy
end OAI.NumberTheory.Langlands.AG
