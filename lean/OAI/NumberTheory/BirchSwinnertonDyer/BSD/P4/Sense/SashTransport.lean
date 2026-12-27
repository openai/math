module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EtaTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SkyTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SquareSky

/-! # Constructing sashes -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open LegTwist
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K] (S : Sense R p I)
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

omit [R.World] [Finite I] [LinearOrder I] in
private lemma clearPair (x y : Wrd I) :
    ∃ k, (S.basis x).Clears k ∧ (S.basis y).Clears k := by
  obtain ⟨k,hk⟩ := (S.basis x).clear
  obtain ⟨l,hl⟩ := (S.basis y).clear
  exact ⟨k⊔l,hk.mono le_sup_left,hl.mono le_sup_right⟩

private lemma η_proj (x ps k hx a v) :
    (S.η x ps k hx a).pt (projPt ps v) =
      projPt ps (((S.eta x).out k hx a).pt v) := by
  unfold projPt
  rw [← Sat.pt_prepend, ← Sat.pt_append]
  congr 1
  exact Sat.ext (((S.eta x).out k hx a).π_qslot ps)

/-- Reduce tap formula to ambient formula. -/
private lemma tap
    {T : Sense R p J} {D : Type} {x : Wrd I} {x' : Wrd J}
    {rs : List (Cut (STw p I))} {us : List (Cut (STw p J))}
    {a : x'.ι ≃ x.ι × D} {c : D}
    {X : Pt (S.X x) → Pt (T.X x')}
    {k k'} {hx : (S.basis x).Clears k} {hx' : (T.basis x').Clears k'}
    {H : Pt (S.slot 1 rs) → Pt (T.slot 1 us)}
    (H₀ : Pt (S.X 1) → Pt (T.X 1))
    (desc : ∀ v, H (projPt rs v) = projPt us (H₀ v))
    (eq : ∀ v i, ((T.eta x').out k' hx' (a.symm (i,c))).pt (X v) =
      H₀ (((S.eta x).out k hx i).pt v)) :
    Tapped a c X hx hx' H := by
  intro v i
  rw [η_proj, η_proj, desc, eq]

lemma sash_red {n} (h : n ≤ S.n)
    {ps qs} (x y)
    (dx : (S.red h x).Descends ps qs)
    (dy : (S.red h y).Descends ps qs) :
    Nonempty (Sash (S:=S) (T:=S.withN n)
      (.refl I) (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm
      ((S.red h x).qslot dx).pt ((S.red h y).qslot dy).pt) := by
  obtain ⟨k,hx,hy⟩ := clearPair S x y
  refine ⟨⟨h, id, fun d d' => congrArg (d + ·) (extend_refl d').symm,
    Txn.flow _ (.id _), Txn.flow _ (.id _), fun _ => rfl, fun _ => rfl,
    (S.red h x).pt, (S.red h y).pt, Txn.pt_mono _,
    Txn.qslot_pt _ dx, Txn.qslot_pt _ dy,
    k, k, hx, hy, S.red_basis h hx, S.red_basis h hy, ?_⟩⟩
  intro rs us rp rq cuts _
  have e : us = rs := cuts.trans <|
    (List.map_congr_left (fun q _ => Subtype.ext (extend_refl q.val))).trans (List.map_id rs)
  clear cuts
  subst us
  let t := S.red h 1
  have d := S.red_descends h 1 rp rq
  refine ⟨_, ⟨(t.qslot d).pt_mono, Txn.pt_additive _, ?_⟩,
    tap S t.pt (t.qslot_pt d) (fun v i => S.red_eta_pt h x v _ hx i),
    tap S t.pt (t.qslot_pt d) (fun v i => S.red_eta_pt h y v _ hy i)⟩
  intro i c hs ht v
  exact ((S.red_sky h 1 i c rp rq (hs.live _) (ht.live _) (t.natRel_π d)).pt v).symm

omit [R.World] [Finite I] [LinearOrder I] in
lemma sash_reduceA (c : S.per.A) :
    S.reduceA le_rfl c = c := by
  ext
  exact WInt.reduce_refl _

lemma sash_grow (e : I ↪ J) (h : S.B.Sub e B)
    {ps qs} (x y)
    (dx : (S.grow e h x).Descends ps qs)
    (dy : (S.grow e h y).Descends ps qs) :
    Nonempty (Sash (S:=S) (T:=S.withB B)
      (x':=x.reaxis e) (y':=y.reaxis e)
      e (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm
      ((S.grow e h x).qslot dx).pt ((S.grow e h y).qslot dy).pt) := by
  obtain ⟨k,hx,hy⟩ := clearPair S x y
  refine ⟨⟨le_rfl, inflateTMap S.ref e, (inflateTMap S.ref e).add,
    Txn.flow _ (inflateTMap_rays (atlas _) _ _),
    Txn.flow _ (inflateTMap_rays (atlas _) _ _), fun _ => rfl, fun _ => rfl,
    (S.grow e h x).pt, (S.grow e h y).pt, Txn.pt_mono _,
    Txn.qslot_pt _ dx, Txn.qslot_pt _ dy,
    k, _, hx, hy, S.carry_basis B e hx, S.carry_basis B e hy, ?_⟩⟩
  intro rs us rp rq cuts _
  let t := S.grow e h 1
  have d := S.grow_descends e h 1 rp rq (fun _ => by rw [cuts]; rfl)
  refine ⟨_, ⟨(t.qslot d).pt_mono, Txn.pt_additive _, ?_⟩,
    tap S t.pt (t.qslot_pt d) (fun v i => S.grow_eta_pt e h x v _ hx i),
    tap S t.pt (t.qslot_pt d) (fun v i => S.grow_eta_pt e h y v _ hy i)⟩
  intro i c hs ht v
  rw [S.sash_reduceA c]
  exact ((S.grow_sky e h 1 i c rp rq (hs.live _) (ht.live _) (t.natRel_π d)).pt v).symm

variable (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C)
  (hd : Disjoint S.B.s B.s)

lemma sash_stack_left {ps ms qs} (x y z)
    (dx : (S.stack e l h k hd x z).Descends ps ms qs)
    (dy : (S.stack e l h k hd y z).Descends ps ms qs)
    (w : Pt ((S.withB B).X z)) :
    Nonempty (Sash (S:=S) (T:=S.withB C)
      (x:=x) (y:=y) (x':=x.reaxis e * z.reaxis l) (y':=y.reaxis e * z.reaxis l)
      (D:=z.ι) e (Equiv.refl _) (Equiv.refl _)
      (fun v => ((S.stack e l h k hd x z).qslot dx).pt v (projPt ms w))
      (fun v => ((S.stack e l h k hd y z).qslot dy).pt v (projPt ms w))) := by
  obtain ⟨d,hx,hy⟩ := clearPair S x y
  obtain ⟨d',hz⟩ := ((S.withB B).basis z).clear
  refine ⟨⟨le_rfl, (joinMap S.ref e l).right w.deg, ((joinMap S.ref e l).right w.deg).add,
    Stack.flow_right _ _ (joinMap_right_rays _ _ _ (atlas _) _),
    Stack.flow_right _ _ (joinMap_right_rays _ _ _ (atlas _) _),
    fun _ => rfl, fun _ => rfl,
    (fun v => (S.stack e l h k hd x z).pt v w), (fun v => (S.stack e l h k hd y z).pt v w),
    fun _ _ hv => Stack.pt_mono _ hv le_rfl,
    fun v => Stack.qslot_pt _ dx v w, fun v => Stack.qslot_pt _ dy v w,
    d, _, hx, hy, S.join_basis B C e l hx hz, S.join_basis B C e l hy hz, ?_⟩⟩
  intro rs us rp rq cuts c
  let t := S.square e l h k hd
  have rn : QSlot.Regular ((S.withB B).X 1) [] := by simp
  have dn : t.Descends rs [] us :=
    S.square_descends e l h k hd rp rn rq fun _ => by
      rw [cuts, List.map_nil, List.append_nil]
      rfl
  let r := (((S.withB B).eta z).out d' hz c).pt w
  refine ⟨(fun v => (t.qslot dn).pt v (projPt [] r)),
    ⟨(fun _ _ hv => Stack.pt_mono _ hv le_rfl), Stack.pt_additive_right _ _, ?_⟩,
    tap S (fun v => t.pt v r) (fun v => t.qslot_pt dn v r)
      (fun v i => S.stack_eta_pt e l h k hd x z v w _ _ hx hz i c),
    tap S (fun v => t.pt v r) (fun v => t.qslot_pt dn v r)
      (fun v i => S.stack_eta_pt e l h k hd y z v w _ _ hy hz i c)⟩
  intro i a hs ht v
  rw [S.sash_reduceA a]
  have eq := (S.square_sky_left e l h k hd rp rn rq (t.natRel_π dn) i a
    (hs.live _) (ht.live _)).pt v (projPt [] r)
  rw [Pt.ap_id] at eq
  exact eq.symm

lemma sash_stack_right {ps ms qs} (x y z)
    (dx : (S.stack e l h k hd z x).Descends ms ps qs)
    (dy : (S.stack e l h k hd z y).Descends ms ps qs)
    (w : Pt (S.X z)) :
    Nonempty (Sash (S:=S.withB B) (T:=S.withB C)
      (x:=x) (y:=y) (x':=z.reaxis e * x.reaxis l) (y':=z.reaxis e * y.reaxis l)
      (D:=z.ι) l (Equiv.prodComm ..) (Equiv.prodComm ..)
      (((S.stack e l h k hd z x).qslot dx).pt (projPt ms w))
      (((S.stack e l h k hd z y).qslot dy).pt (projPt ms w))) := by
  obtain ⟨d,hx,hy⟩ := clearPair (S.withB B) x y
  obtain ⟨d',hz⟩ := (S.basis z).clear
  refine ⟨⟨le_rfl, (joinMap S.ref e l).left w.deg, ((joinMap S.ref e l).left w.deg).add,
    Stack.flow_left _ _ (joinMap_left_rays _ _ _ (atlas _) _),
    Stack.flow_left _ _ (joinMap_left_rays _ _ _ (atlas _) _),
    fun _ => rfl, fun _ => rfl,
    (S.stack e l h k hd z x).pt w, (S.stack e l h k hd z y).pt w,
    fun _ _ hv => Stack.pt_mono _ le_rfl hv,
    Stack.qslot_pt _ dx w, Stack.qslot_pt _ dy w,
    d, _, hx, hy, S.join_basis B C e l hz hx, S.join_basis B C e l hz hy, ?_⟩⟩
  intro rs us rp rq cuts c
  let t := S.square e l h k hd
  have rn : QSlot.Regular (S.X 1) [] := by simp
  have dn : t.Descends [] rs us :=
    S.square_descends e l h k hd rn rp rq fun _ => by
      rw [cuts, List.map_nil, List.nil_append]
      rfl
  let r := ((S.eta z).out d' hz c).pt w
  refine ⟨(t.qslot dn).pt (projPt [] r),
    ⟨(fun _ _ hv => Stack.pt_mono _ le_rfl hv), Stack.pt_additive_left _ _, ?_⟩,
    tap (S.withB B) (t.pt r) (t.qslot_pt dn r)
      (fun v i => S.stack_eta_pt e l h k hd z x w v _ _ hz hx c i),
    tap (S.withB B) (t.pt r) (t.qslot_pt dn r)
      (fun v i => S.stack_eta_pt e l h k hd z y w v _ _ hz hy c i)⟩
  intro i a hs ht v
  rw [(S.withB B).sash_reduceA a]
  have eq := (S.square_sky_right e l h k hd rn rp rq (t.natRel_π dn) i a
    (hs.live _) (ht.live _)).pt (projPt [] r) v
  rw [Pt.ap_id] at eq
  exact eq.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
