module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ECy

/-! # Étale pull and proper push of étale cycles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable (k : Type) [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]

/-- Chow-theoretic input for étale cycles, part I (independent of dimension). -/
class ChartChowAPI : Prop where
  good {X : Space k} : PerfectQP X → Good X
  brep {X Y : Space k} {f : X ⟶ Y} : PQPRep f → Charted X → Charted Y → BRep f
  bproper {X Y : Space k} {f : X ⟶ Y} : PQPProper f → Charted X → Charted Y → BProper f
  id {X : Space k} (hx : PerfectQP X) (z : CH X) : etPull (𝟙 X) z = z
  comp {X Y Z : Space k} (hx : PerfectQP X) (hy : PerfectQP Y) (hz : PerfectQP Z)
    {a : X ⟶ Y} {b : Y ⟶ Z} (ha : Etale a) (hb : Etale b) (z : CH Z) :
    etPull (a ≫ b) z = etPull a (etPull b z)
  /-- Étale pullback is universally given on perfect-QP tests by a single operation. -/
  exists_op {X Y : Space k} (hx : PerfectQP X) (hy : PerfectQP Y)
    {f : Y ⟶ X} (hf : Etale f) :
    ∃ α : Op f, α.HasDegree 0 ∧ ∀ ⦃U V : Space k⦄ [Good U] (_ : PerfectQP U)
      ⦃u : U ⟶ X⦄ ⦃v : V ⟶ Y⦄ ⦃g : V ⟶ U⦄
      (s : IsPullback v g f u), α.act s = etPull g

alias PerfectQP.good := ChartChowAPI.good
alias PQPRep.brep := ChartChowAPI.brep
alias PQPProper.bproper := ChartChowAPI.bproper
alias etPull_id := ChartChowAPI.id
alias etPull_comp := ChartChowAPI.comp

variable {k} {X Y Z T U V W : Space k} {n : ℤ} [ChartChowAPI k]

lemma PQPChart.good {u : U ⟶ X} (hu : PQPChart u) : Good U := hu.domain.good

lemma etPull_grade (hx : PerfectQP X) (hy : PerfectQP Y)
    {f : Y ⟶ X} (hf : Etale f) {z : CH X} (hz : z ∈ grade X n) :
    etPull f z ∈ grade Y n := by
  have := hx.good
  obtain ⟨α, hα, h⟩ := ChartChowAPI.exists_op hx hy hf
  have s : IsPullback (𝟙 Y) f f (𝟙 X) := .of_id_fst
  rw [← h hx s]
  simpa using hα s hz

lemma etPull_push (hx : PerfectQP X) (hy : PerfectQP Y) (hu : PerfectQP U)
    {f : Y ⟶ X} (hf : Etale f) {a : U ⟶ X} {b : V ⟶ Y} {g : V ⟶ U}
    (s : IsPullback b g f a) (ha : BProper a) (z : CH U) :
    etPull f (BM.push a z) = BM.push b (etPull g z) := by
  have := hx.good
  have := hu.good
  obtain ⟨α, -, h⟩ := ChartChowAPI.exists_op hx hy hf
  rw [← h hx .of_id_fst, ← h hu s]
  exact α.natural _ _ ha (Category.comp_id _) (Category.comp_id _) s.w z

lemma etPull_act (hu : PerfectQP U) (hv : PerfectQP V) (ht : PerfectQP T)
    [Good U] [Good T]
    {f : Y ⟶ X} (α : Op f)
    {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U} (s : IsPullback v g f u)
    {a : T ⟶ U} (ha : Etale a) {b : W ⟶ V} {p : W ⟶ T}
    (t : IsPullback b p g a) (z : CH U) :
    etPull b (α.act s z) = α.act (t.paste_horiz s) (etPull a z) := by
  have := hv.good
  obtain ⟨β, -, h⟩ := ChartChowAPI.exists_op hu ht ha
  have r : IsPullback (𝟙 T) a a (𝟙 U) := .of_id_fst
  rw [← h hu r, α.comm β (BMLaws.rep_good _) s r t, h hv]

variable [ChartedAPI k]

lemma PQPProper.bproper_of_target {f : Y ⟶ X} (h : PQPProper f) (hx : PerfectQP X) :
    BProper f :=
  h.bproper (h.rep.domain hx).charted hx.charted

namespace ECy

section Pull
variable {f : Y ⟶ X}

omit [Biv (Space k)] [ChartChowAPI k] in
lemma pull_graph (hf : Etale f) (x : ECy X n) : PullGraph f x (pull f x) := by
  refine byGraph_spec (PullGraph f) ?_ ?_ ?_ x
  · intro z
    obtain ⟨y, hy⟩ := exists_eval (fun v _ => eval (v ≫ f) z) (fun _ _ _ => eval_grade ..)
      (fun _ _ _ _ hu hv a e => compat (hu.comp hf) (hv.comp hf) a (by rw [← Category.assoc, e]) z)
    refine ⟨y, hy, fun y' (h : PullGraph ..) => ?_⟩
    exact ext fun V v hv => by rw [h v hv, hy v hv]
  · intro _ _ _ _ h h' _ v hv
    rw [map_add, map_add, h v hv, h' v hv]
  · intro _ _ h _ _ v hv
    rw [map_smul, map_smul, h v hv]

omit [Biv (Space k)] [ChartChowAPI k]

lemma eval_pull (hf : Etale f) {v : V ⟶ Y} (hv : PQPChart v) (z : ECy X n) :
    eval v (pull f z) = eval (v ≫ f) z :=
  pull_graph hf z v hv

@[simp] lemma pull_id (z : ECy X n) : pull (𝟙 X) z = z := by
  refine ext fun _ u hu => ?_
  rw [eval_pull (ChartedAPI.etale_isIso _) hu, Category.comp_id]

lemma pull_comp {g : Z ⟶ Y} (hg : Etale g) (hf : Etale f) (z : ECy X n) :
    pull (g ≫ f) z = pull g (pull f z) := by
  refine ext fun _ v hv => ?_
  rw [eval_pull (ChartedAPI.etale_comp hg hf) hv, eval_pull hg hv,
    eval_pull hf (hv.comp hg), Category.assoc]

end Pull

section Push
variable {f : Y ⟶ X}

/-- Any two charts of X related by a morphism a, and any two choices
of pullback square: the proposed evaluation formula for the push is
compatible with étale pullback along a. Includes a=id. -/
private lemma push_compat (hf : PQPProper f) (y : ECy Y n)
    {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U} (hu : PQPChart u) (s : IsPullback v g f u)
    {t : T ⟶ X} {w : W ⟶ Y} {p : W ⟶ T} (ht : PQPChart t) (r : IsPullback w p f t)
    (a : T ⟶ U) (e : a ≫ u = t) :
    etPull a (BM.push g (eval v y)) = BM.push p (eval w y) := by
  subst e
  have hv := hu.base hf.rep s
  have hw := ht.base hf.rep r
  let b := s.lift w (p ≫ a) (by rw [Category.assoc, r.w])
  have hb : b ≫ v = w := s.lift_fst ..
  have st : IsPullback b p g a := .of_right (by rwa [hb]) (s.lift_snd ..) s
  rw [etPull_push hu.domain ht.domain hv.domain (ht.etale_of hu rfl) st.flip
    ((hf.base s).bproper_of_target hu.domain), compat hw hv b hb]

lemma push_graph (hf : PQPProper f) (y : ECy Y n) : PushGraph f y (push f y) := by
  refine byGraph_spec (PushGraph f) ?_ ?_ ?_ y
  · intro z
    obtain ⟨x, hx⟩ := exists_eval
      (fun u _ => BM.push (pb.snd f u) (eval (pb.fst f u) z))
      (n := n) (by
        intro U u hu
        have s := pb.isPullback f u
        have := hu.good
        have := (hu.base hf.rep s).good
        exact BMLaws.push_grade ((hf.base s).bproper_of_target hu.domain) (eval_grade ..))
      (fun _ _ _ _ hu hv => push_compat hf z hv (pb.isPullback ..) hu (pb.isPullback ..))
    refine ⟨x, ?_, fun x' (h : PushGraph ..) => ext fun _ u hu => ?_⟩
    · intro U V u v g hu s
      rw [hx u hu]
      refine (etPull_id hu.domain _).symm.trans ?_
      exact push_compat hf z hu (pb.isPullback ..) hu s _ (Category.id_comp _)
    · rw [hx u hu, h hu (pb.isPullback ..)]
  · intro _ _ _ _ h h' U V u v g hu s
    rw [map_add, map_add, map_add, h hu s, h' hu s]
  · intro _ _ h _ U V u v g hu s
    rw [map_smul, map_smul, map_smul, h hu s]

lemma eval_push (hf : PQPProper f) {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U}
    (hu : PQPChart u) (s : IsPullback v g f u) (y : ECy Y n) :
    eval u (push f y) = BM.push g (eval v y) :=
  push_graph hf y hu s

lemma push_comp {g : Z ⟶ Y} (hg : PQPProper g) (hf : PQPProper f) (z : ECy Z n) :
    push (g ≫ f) z = push f (push g z) := by
  refine ext fun U u hu => ?_
  have s := pb.isPullback f u
  have t := pb.isPullback g (pb.fst f u)
  have hv := hu.base hf.rep s
  have := hu.good
  have := hv.good
  have := (hv.base hg.rep t).good
  rw [eval_push (hg.comp hf) hu (t.paste_vert s), eval_push hf hu s,
    eval_push hg hv t, BMLaws.push_comp ((hg.base t).bproper_of_target hv.domain)
      ((hf.base s).bproper_of_target hu.domain)]

@[simp] lemma push_id (x : ECy X n) : push (𝟙 X) x = x := by
  refine ext fun U u hu => ?_
  have := hu.good
  rw [eval_push (.of_isIso _) hu .of_id_snd, BMLaws.push_id]

lemma pull_push (hf : PQPProper f) {a : Z ⟶ X} (ha : Etale a)
    {b : T ⟶ Y} {g : T ⟶ Z} (s : IsPullback b g f a) (y : ECy Y n) :
    pull a (push f y) = push g (pull b y) := by
  have hg := hf.base s
  refine ext fun U u hu => ?_
  have t := pb.isPullback g u
  rw [eval_pull ha hu, eval_push hf (hu.comp ha) (t.paste_horiz s), eval_push hg hu t,
    eval_pull (ChartedAPI.etale_base ha s.flip) (hu.base hg.rep t)]

end Push

section Iso
variable (f : Y ⟶ X) [IsIso f]

@[simp] lemma pull_push_iso (y : ECy Y n) : pull f (push f y) = y := by
  have s : IsPullback (𝟙 Y) (𝟙 Y) f f := .of_vert_isIso ⟨rfl⟩
  rw [pull_push (.of_isIso f) (ChartedAPI.etale_isIso _) s, pull_id, push_id]

lemma pull_inv : pull (inv f) = push f (n := n) := by
  refine LinearMap.ext fun y => ?_
  calc
    _ = pull (inv f) (pull f (push f y)) := by rw [pull_push_iso]
    _ = _ := by rw [← pull_comp (ChartedAPI.etale_isIso _) (ChartedAPI.etale_isIso _),
      IsIso.inv_hom_id, pull_id]

@[simp] lemma push_pull_iso (x : ECy X n) : push f (pull f x) = x := by
  rw [← pull_inv, ← pull_comp (ChartedAPI.etale_isIso _) (ChartedAPI.etale_isIso _),
    IsIso.inv_hom_id, pull_id]

lemma bijective_pull_iso : Function.Bijective (pull f (n := n)) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, push_pull_iso f, pull_push_iso f⟩

lemma bijective_push_iso : Function.Bijective (push f (n := n)) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, pull_push_iso f, push_pull_iso f⟩

end Iso

section PerfectQP

omit [Biv (Space k)] [ChartChowAPI k] in
lemma etPull_eval_id (hx : PerfectQP X) {u : U ⟶ X} (hu : PQPChart u) (x : ECy X n) :
    etPull u (eval (𝟙 X) x) = eval u x :=
  compat hu hx.chart u (Category.comp_id _) x

omit [Biv (Space k)] [ChartChowAPI k] in
lemma eval_id_injective (hx : PerfectQP X) : Function.Injective (eval (𝟙 X) (n := n)) :=
  fun _ _ e => ext fun _ _ hu => by rw [← etPull_eval_id hx hu, ← etPull_eval_id hx hu, e]

lemma exists_eval_id (hx : PerfectQP X) {c : CH X} (hc : c ∈ grade X n) :
    ∃ x : ECy X n, eval (𝟙 X) x = c := by
  obtain ⟨x, h⟩ := exists_eval (fun u _ => etPull u c)
    (fun _ u hu => etPull_grade hx hu.domain hu.etale hc) (by
      intro U V u v hu hv a e
      rw [← etPull_comp hu.domain hv.domain hx (hu.etale_of hv e) hv.etale, e])
  exact ⟨x, (h _ hx.chart).trans (etPull_id hx _)⟩

/-- For perfect-QP schemes, étale cycles are Chow classes. -/
def equivCH (hx : PerfectQP X) (n : ℤ) : ECy X n ≃ₗ[ℚ] grade X n :=
  LinearEquiv.ofBijective ((eval (𝟙 X)).codRestrict _ (eval_grade (𝟙 X))) ⟨
    fun _ _ e => eval_id_injective hx (congrArg Subtype.val e),
    fun z => (exists_eval_id hx z.property).imp fun _ h => Subtype.ext h⟩

end PerfectQP

end ECy
end OAI.NumberTheory.Langlands.AG
