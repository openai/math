module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Bare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Feedback

/-!
# Opening a literal connection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)

namespace Env
variable {M Z : Bundle s}

abbrev right (Z : Bundle s) (f : Block F A B) : Block F (A ⊗ᵦ Z) (B ⊗ᵦ Z) :=
  fun n y x => f n y.1 x.1 * (if x.2 = y.2 then 1 else 0)

lemma delta_allow (Z : Bundle s) : Allowed e.p Z Z (fun _ y x => if x = y then 1 else 0) :=
  .of_bool rfl (by intros; split <;> simp)

lemma link_id (z : Mount Z) :
    e.link z z (fun _ y x => if x = y then 1 else 0) = aid _ := by
  refine Eq.trans (congrArg (e.send _ _) ?_) (e.compat.incarnation.id _)
  funext n y x
  rw [OC.Mat.id, OC.Mat.ofFn_apply]
  exact if_congr (z.row n).injective.eq_iff rfl rfl

lemma linked (a : Mount A) (b : Mount B) (z : Mount Z) {f} (h : Allowed e.p A B f) :
    e.link (a.pair z) (b.pair z) (right Z f) = e.link a b f ▷ₐ (e.mp z).obj := by
  refine (e.link_tensor a b z z h (e.delta_allow _)).trans ?_
  rw [e.link_id]


abbrev obj (m : Mount M) := (e.mp m).obj

lemma pre_assoc (m : Mount M) (z : Mount Z) (b : Mount B) {f}
    (h : Allowed e.p (M ⊗ᵦ Z ⊗ᵦ Z) B f) :
    (tAssoc (e.obj m) (e.obj z) (e.obj z)).hom ≫ₐ e.link (m.pair (z.pair z)) b f =
    e.link ((m.pair z).pair z) b (fun n y x => f n y (x.1.1,x.1.2,x.2)) := by
  let c := m.pair (z.pair z)
  let d := (m.pair z).pair z
  let i := (Iso.assoc M Z Z).route
  refine Eq.trans ?_ (e.pre c b d i h).symm
  refine congrArg (fun t => t ≫ₐ e.link c b f) ?_
  symm
  refine Eq.trans (congrArg (e.send d.X c.X) ?_) (e.compat.incarnation.assoc ..)
  funext n y x
  have eq : ((d.i.trans i).trans c.j).row n x = (x.1.1,x.1.2,x.2) :=
    Prod.ext (m.right ..) (Prod.ext (z.right ..) (z.right ..))
  rw [fwd, eq]
  rfl


set_option backward.isDefEq.respectTransparency.types false in
lemma pre_braid (m : Mount M) (z : Mount Z) (b : Mount B) {f}
    (h : Allowed e.p (M ⊗ᵦ Z ⊗ᵦ Z) B f) :
    (e.obj m ◁ₐ (tBraid (e.obj z) (e.obj z)).hom) ≫ₐ e.link (m.pair (z.pair z)) b f =
    e.link (m.pair (z.pair z)) b (fun n y x => f n y (x.1,x.2.2,x.2.1)) := by
  let c := m.pair (z.pair z)
  let i := (Route.refl M).pair (Iso.comm Z Z).route
  refine Eq.trans ?_ (e.pre c b c i h).symm
  refine congrArg (fun t => t ≫ₐ e.link c b f) ?_
  have id := e.compat.incarnation.id m.X.wire
  have br := e.compat.incarnation.braid z.X.wire z.X.wire
  symm
  refine Eq.trans ?_ (show _ = _ from congrArg₂ (· ⊗ₐ ·) id br)
  have w := e.send_tensor (e.free_fwd (X := m.X) (.refl _)).allow
    (e.free_fwd (X := z.X ⋈ z.X) (Y := z.X ⋈ z.X)
      (Iso.comm (ofSlots z.X) (ofSlots z.X)).route).allow
  refine Eq.trans (congrArg (e.send _ _) ?_) w
  funext n y x
  have eq : ((c.i.trans i).trans c.j).row n x = (x.1,x.2.2,x.2.1) :=
    Prod.ext (m.right ..) (Prod.ext (z.right ..) (z.right ..))
  rw [fwd, eq, mul_comm]
  obtain ⟨_,_⟩ := y
  simp [fwd,Iso.route,Iso.comm,Route.refl]
  rw [← ite_and]
  split_ifs with h k k
  · rfl
  · exact (k (Prod.ext_iff.mp h)).elim
  · exact (h (Prod.ext_iff.mpr k)).elim
  · rfl


lemma pre_swap (m : Mount M) (z : Mount Z) (b : Mount B) {f}
    (h : Allowed e.p ((M ⊗ᵦ Z) ⊗ᵦ Z) B f) :
    (tAssoc (e.obj m) (e.obj z) (e.obj z)).hom ≫ₐ
      (e.obj m ◁ₐ (tBraid (e.obj z) (e.obj z)).hom) ≫ₐ
      (tAssoc (e.obj m) (e.obj z) (e.obj z)).inv ≫ₐ
      e.link ((m.pair z).pair z) b f =
    e.link ((m.pair z).pair z) b (fun n y x => f n y ((x.1.1,x.2),x.1.2)) := by
  have h' := h.pull (Iso.assoc M Z Z).symm.route (.refl _)
  have w := e.pre_assoc m z b h'
  change _ = e.link ((m.pair z).pair z) b f at w
  rw [← w, IsoA.inv_hom_seq, e.pre_braid m z b h']
  exact e.pre_assoc m z b (h'.pull ((Route.refl M).pair (Iso.comm Z Z).route) (.refl _))


abbrev cross (p : Block F A (M ⊗ᵦ Z)) (q : Block F (M ⊗ᵦ Z) B) :
    Block F (A ⊗ᵦ Z) (B ⊗ᵦ Z) :=
  fun n y x => ∑ᶠ r, q n y.1 (r,x.2) * p n (r,y.2) x.1

lemma link_cross (a : Mount A) (b : Mount B) (m : Mount M) (z : Mount Z)
    {p q} (h : Allowed e.p A (M ⊗ᵦ Z) p) (k : Allowed e.p (M ⊗ᵦ Z) B q) :
    e.link (a.pair z) (b.pair z) (cross p q) =
    Directed.opened (e.link a (m.pair z) p) (e.link (m.pair z) b q) := by
  have hr := h.tensor (e.delta_allow Z)
  have kr := k.tensor (e.delta_allow Z)
  rw [Directed.opened, ← e.linked a (m.pair z) z h, ← e.linked (m.pair z) b z k,
    e.pre_swap m z (b.pair z) kr]
  have ks := kr.pull ((Iso.assoc M Z Z).route.trans
    (((Route.refl M).pair (Iso.comm Z Z).route).trans (Iso.assoc ..).symm.route)) (.refl _)
  change Allowed e.p ((M ⊗ᵦ Z) ⊗ᵦ Z) (B ⊗ᵦ Z) (fun n y x => right Z q n y ((x.1.1,x.2),x.1.2)) at ks
  symm
  refine Eq.trans (e.link_seq _ _ _ hr ks).symm (congrArg _ ?_)
  funext n y x
  rw [finsum_prod, finsum_prod]
  refine finsum_congr fun r => ?_
  let := Fintype.ofFinite (Z.Row n)
  simp [right, finsum_eq_sum_of_fintype]


abbrev traceZ (Z : Bundle s) (f : Block F (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z)) :
    Block F A B :=
  fun n y x => ∑ᶠ t, f n (y,t) (x,t)

abbrev op (z : Mount Z) : Mount Z.opp := z.rescore _

lemma loop (a : Mount A) (b : Mount B) (z : Mount Z)
    {f} (hf : Allowed e.p (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) f) (u : Returns e.p A B Z f) :
    Allowed e.p A B (traceZ Z f) ∧
    Directed.Feedback (e.obj z)
      (e.link (a.pair (op z)) (b.pair z) f) (e.link a b (traceZ Z f)) := by
  obtain ⟨M,p,q,h,k,w⟩ := u
  have eq : ∀ᶠ n in s.U, ∀ y x, (∑ᶠ t, q n y t * p n t x) = traceZ Z f n y x := by
    filter_upwards [w] with n hn y x
    rw [finsum_prod, flip_finsum]
    exact finsum_congr fun t => (hn _ _ _ _).symm
  let m := Mount.any M
  refine ⟨(h.seq k).congr eq, e.obj m, e.link a (m.pair z) p, e.link (m.pair z) b q,
    ?_, (e.link_congr a b (h.seq k) eq).symm.trans (e.link_seq _ _ _ h k)⟩
  refine Eq.trans ?_ (e.link_cross a b m z h k)
  exact e.link_congr _ _ hf (w.mono fun _ hw _ _ => hw ..)


lemma feedback_sum [Finite L] {J : Type} [Finite J]
    (f : J → Entries F L (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) T) {t}
    (k : Valid e.p A B T t)
    (h : ∀ j, Valid e.p (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) T (f j))
    (r : ∀ j l i, Returns e.p A B Z (f j l i))
    (w : ∀ l i, ∀ᶠ n in s.U, ∀ y x,
      t l i n y x = ∑ᶠ j, traceZ Z (f j l i) n y x) :
    e.bare A B T t ≤
      e.bare (A ⊗ᵦ Z.opp) (B ⊗ᵦ Z) T (fun l i n y x => ∑ᶠ j, f j l i n y x) := by
  let a := Mount.any A
  let b := Mount.any B
  let z := Mount.any Z
  have grade : (A ⊗ᵦ Z.opp).grade = (B ⊗ᵦ Z).grade := by simp [k.grade]
  have v := Valid.sum grade f h
  rw [e.mounted a b k, e.mounted (a.pair (op z)) (b.pair z) v]
  refine e.q.token_feedback (Z := e.mp z)
    (e.legal (a.pair (op z)) (b.pair z) v) (e.legal a b k) (fun l i => ?_)
  have hf j := ((h j).runs l i).allowed
  have g j := e.loop a b z (hf j) (r j l i)
  rw [e.link_sum _ _ grade _ hf, e.link_congr _ _ (k.runs l i).allowed (w l i),
    e.link_sum a b k.grade _ (fun j => (g j).1)]
  exact Directed.Feedback.finsum fun j => (g j).2

end Env
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
