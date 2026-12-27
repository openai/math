module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Toll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ContactDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT

/-!
# Returning after the toll

A finite CRT, then taking a window slot, gives a splitting up to
the toll for the color restriction of a contact. This costs
the same guard for all colors at once. We obtain a rank bound
for operators on the original contact by those on colors at
a wider window.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot
open scoped Cut

section CRT
variable {T C : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {F : T ⥤ C} {ι : Type*} {a b p g : Cut T}

private lemma down (F : T ⥤ C) (x : T) (h : a ≤ b) :
    Step F x [b] x [a] := Step.self.mpr <| by
  simp only [Restr,List.mem_singleton]
  rintro _ rfl
  exact (killed F (by simp)).mono h

private lemma joinStep (he : p = a+b) (hr : Reg (QSlot F [a]) b)
    (x : T)
    (pa : Step F x [p] x [a]) (pb : Step F x [p] x [b])
    (ac : Step F x [a] x [b,a]) (bc : Step F x [b] x [b,a]) :
    IsPullback pa.hom pb.hom ac.hom bc.hom := by
  subst p
  rw [pa.hom_eq_res,pb.hom_eq_res,ac.hom_eq_res,bc.hom_eq_res]
  exact (isPullback_shrink F hr).map ((evaluation _ _).obj x)

private lemma downJoint {A B : ι → Cut T} {p₀ : Cut T}
    (hab : ∀ i, p₀ = A i + B i) (hr : ∀ i, Reg (QSlot F [A i]) (B i))
    (s : Finset ι) (hs : p = ∑ i ∈ s, A i) (hle : p ≤ p₀)
    {x : T} {Y : C} {f g : Y ⟶ (QSlot F [p]).obj x}
    (he : ∀ i ∈ s, ∀ r : Step F x [p] x [A i], f ≫ r.hom = g ≫ r.hom) :
    f = g := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
      rw [Finset.sum_empty] at hs
      have r := Step.refl F x [p]
      have hz := r.hom_eq_zero (p := p) (killed F (by simp)) (by simp [hs])
      rw [r.hom_id] at hz
      rw [← Category.comp_id f, ← Category.comp_id g,hz,comp_zero,comp_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi] at hs
      let q := ∑ j ∈ s, A j
      have hq : q ≤ B i := by
        rw [hs,hab i] at hle
        exact le_of_add_le_add_left hle
      have hap : A i ≤ p := by rw [hs]; exact self_le_add_right ..
      have hqp : q ≤ p := by rw [hs]; exact le_add_self
      apply (joinStep hs ((hr i).of_le hq) x (down F x hap) (down F x hqp)
        (Step.self.mpr (killed_of_subset F (by simp)))
        (Step.self.mpr (killed_of_subset F (by simp)))).hom_ext (he i (by simp) _)
      refine ih rfl (hqp.trans hle) (fun j hj r => ?_)
      rw [Category.assoc,Category.assoc,Step.hom_trans]
      exact he j (by simp [hj]) _

private lemma toMore (F : T ⥤ C) (x : T) (a d : Cut T) :
    Step F x [a] x [a,d] := Step.self.mpr (killed_of_subset F (by simp))

private lemma proj {x : T} {ps qs : List (Cut T)} (s : Step F x ps x qs) :
    IsProjection (QSlot F ps) qs s.hom := by
  rw [s.hom_eq_res]; exact res_isQuotient _ x

private lemma singleReturn (he : p = a+b) (ha : a ≤ p) (hb : b ≤ p)
    (hr : Regular F [a,b]) (hg : Killed (QSlot F [a,b]) g)
    (d : Cut T) {x y : T} (le : x ≤ y) (h : x + g.val ≤ y) :
    ∃ (u : (QSlot F [a]).obj x ⟶ (QSlot F [p]).obj y)
      (v : (QSlot F [a,d]).obj x ⟶ (QSlot F [p,d]).obj y),
      u ≫ (down F y ha).hom = (Step.inc le).hom ∧
      u ≫ (down F y hb).hom = 0 ∧
      (toMore F x a d).hom ≫ v = u ≫ (toMore F y p d).hom := by
  rw [add_comm] at he
  have pb z := (joinStep he hr.head z (down F z hb) (down F z ha)
    (Step.self.mpr (killed_of_subset F (by simp))) (toMore F z a b)).flip
  have lift {x y} (e : x ≤ y) (h : x+g.val ≤ y) :=
    (pb y).exists_lift (Step.inc e).hom 0
      (by rw [Step.hom_trans,zero_comp]; exact Step.hom_eq_zero _ hg h)
  obtain ⟨u,ua,ub⟩ := lift le h
  have ex := sub_le_self x d.property
  have ey := sub_le_self y d.property
  obtain ⟨u',ua',ub'⟩ := lift (sub_le_sub_right le d.val) (by
    rw [sub_add_eq_add_sub]; exact sub_le_sub_right h _)
  have square : (Step.inc ex).hom ≫ u = u' ≫ (Step.inc ey).hom := by
    apply (pb y).hom_ext
    · rw [Category.assoc,ua,Category.assoc,Step.hom_trans,Step.hom_trans,
        ← (down F (y-d) ha).hom_trans (Step.inc ey), ← Category.assoc,ua',Step.hom_trans]
    · rw [Category.assoc,ub,Category.assoc,Step.hom_trans,
        ← (down F (y-d) hb).hom_trans (Step.inc ey), ← Category.assoc,ub',zero_comp,comp_zero]
  obtain ⟨v,hv⟩ := (proj (toMore F x a d)).factors (u ≫ (toMore F y p d).hom) (by
    simp only [Kills,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · rw [killed F (by simp),zero_comp]
    · rw [show inc _ _ _ = (Step.inc ex).hom from (Step.hom_eq_map _).symm,
        ← Category.assoc,square,Category.assoc,Step.hom_trans,
        Step.hom_eq_zero _ (killed F (by simp)) (sub_add_cancel y _).le,comp_zero])
  exact ⟨u,v,ua,ub,hv⟩

private lemma crt [Fintype ι] {A B : ι → Cut T}
    (hs : p = ∑ i, A i) (hab : ∀ i, p = A i + B i)
    (hr : ∀ i, Regular F [A i,B i]) (hg : ∀ i, Killed (QSlot F [A i,B i]) g)
    (d : Cut T) {x y : T} (le : x ≤ y) (h : x + g.val ≤ y) :
    ∃ (r : ∀ i, Step F x [p,d] x [A i,d])
      (v : ∀ i, (QSlot F [A i,d]).obj x ⟶ (QSlot F [p,d]).obj y),
      (Step.inc le).hom = ∑ i, (r i).hom ≫ v i := by
  classical
  have ha i : A i ≤ p := by rw [hab i]; exact self_le_add_right ..
  have hb i : B i ≤ p := by rw [hab i]; exact le_add_self
  choose u v ua ub hv using fun i => singleReturn (hab i) (ha i) (hb i) (hr i) (hg i) d le h
  have e : (Step.inc le).hom = ∑ i, (down F x (ha i)).hom ≫ u i := by
    apply downJoint hab (fun i => hr i _ _ (List.Perm.swap ..).subperm) _ hs le_rfl
    intro i _ ri
    rw [Preadditive.sum_comp,Finset.sum_eq_single i,Category.assoc,ua,
      Step.hom_trans,Step.hom_trans]
    · intro j _ ne
      have hi : A i ≤ B j := by
        rw [← add_le_add_iff_left (A j), ← hab, hs,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        exact add_le_add le_rfl (Finset.single_le_sum (by simp)
          (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ i⟩))
      rw [Category.assoc, ← (down F y (hb j)).hom_trans (down F y hi),
        ← Category.assoc (u j),ub,zero_comp,comp_zero]
    · simp
  refine ⟨fun i => (down F x (ha i)).append [d],v,?_⟩
  have := (proj (toMore F x p d)).epi
  rw [← cancel_epi (toMore F x p d).hom,Preadditive.comp_sum,Step.hom_trans,
    ← (Step.inc le).hom_trans (toMore F y p d),e,Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Category.assoc, ← hv, Step.hom_trans_assoc,Step.hom_trans_assoc]

end CRT

variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Apart P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C D : Type*} [Category* C] [Abelian C] [HasColimitsOfShape (Cut ℝ) C]
  [HasExactColimitsOfShape (Cut ℝ) C] [Category* D] [Abelian D] [LengthInf D]
  {Q : C ⥤ D} {c : ℝ} [Q.Additive]
variable {X : Sh I (Twist I P Seam) C} (S : Sounder X Q c)
local notation "T" => Twist I P Seam
variable {p : Nat.Primes} {ps : List (Cut (Twist I P Seam))}

private lemma map_sum_gauge {C D : Type*} [Category* C] [Abelian C] [HasColimitsOfShape (Cut ℝ) C]
    [HasExactColimitsOfShape (Cut ℝ) C] [Category* D] [Abelian D] [LengthInf D] {Q : C ⥤ D}
    [Q.Additive]
    {A B : C} (h : Gauge Q A) (k : Gauge Q B)
    {ι : Type*} [Fintype ι] (f : ι → (A ⟶ B)) :
    h.map k (∑ i, f i) = ∑ i, h.map k (f i) :=
  map_sum (⟨⟨_, h.map_zero k⟩, h.map_add k⟩ : (A ⟶ B) →+ (h.read ⟶ k.read)) _ _

attribute [local instance] TowerEnd.add_sections

set_option backward.isDefEq.respectTransparency false in
private lemma rk_split {ι : Type*} [Fintype ι] {a b : List (Cut T)} {u : ι → List (Cut T)}
    (ra : Regular X a) (rb : Regular X b) (ru : ∀ i, Regular X (u i))
    {t z : T} (h : Step X t a z b) (f : ∀ i, Step X t a t (u i))
    (v : ∀ i, (QSlot X (u i)).obj t ⟶ (QSlot X b).obj z)
    (e : h.hom = ∑ i, (f i).hom ≫ v i)
    (la : Live X ps a) (lu : ∀ i, Live X ps (u i)) (M : TowerEnd X ps) :
    rk ((S.listen _ ra t _ la M).coeHom ≫ S.send ra rb h) ≤
      ∑ i, rk (S.listen _ (ru i) t _ (lu i) M).coeHom := by
  have eq := congrArg (fun m => (S.gauge _ ra t).map (S.gauge _ rb z)
    ((sections I C).map m)) e
  rw [Functor.map_sum,map_sum_gauge] at eq
  change S.send ra rb h = _ at eq
  rw [eq,Preadditive.comp_sum]
  refine (rk_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Functor.map_comp, Gauge.map_comp _ (S.gauge _ (ru i) t), ← Category.assoc]
  refine (rk_comp_le_left ..).trans ?_
  change rk (_ ≫ S.send ra (ru i) (f i)) ≤ _
  rw [← S.send_listen ra (ru i) (f i) M la (lu i)]
  exact rk_comp_le_right ..

variable [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

private lemma stripe_shift_rank {a b c' : List (Cut T)} {x y z : T}
    (ra : Regular X a) (rb : Regular X b) (rc : Regular X c')
    (r : Stripe x y c' a b) (t : Stripe y z b a c')
    (hc : Concentrated (QSlot X c') x) (h : Step X y a z a)
    (la : Live X ps a) (lb : Live X ps b) (M : TowerEnd X ps) :
    rk ((S.listen _ ra y _ la M).coeHom ≫ S.send ra ra h) =
      rk (S.listen _ rb y _ lb M).coeHom := by
  have := (S.stripe_ses r rc ra rb hc).epi
  have := S.stripe_mono t rb ra rc
  rw [← S.send_trans ra rb ra r.snd.step t.fst.step, ← Category.assoc,rk_comp_mono,
    ← S.send_listen ra rb _ M la lb,rk_epi_comp]

attribute [local irreducible] QSlot

variable (xy : Twins x y)
variable {E : Cut Seam} {w d : NNReal}

private lemma shift_rank (cl : CleanContact S p xy) (hE : E.val.Compact)
    {u : Cut P} (hu : apart (windowPole P p 1).val u.val) {t z : T}
    (hz : t + (window p x d + unaryCut x u : Cut T).val = z)
    (r : Step X t (contactCuts p x y E (w+d)) z (contactCuts p x y E (w+d)))
    (lw : Live X ps (contactCuts p x y E w))
    (ll : Live X ps (contactCuts p x y E (w+d))) (M : TowerEnd X ps) :
    let reg := S.regular_contact p xy.ne E
    rk ((S.listen _ (reg _) t _ ll M).coeHom ≫ S.send (reg _) (reg _) r) =
      rk (S.listen _ (reg _) t _ lw M).coeHom := by
  intro reg
  let a := (contactCuts p x y E (w+d) : List (Cut T))
  let cut := (window p x : NNReal →+o Cut T)
  let y' := t + (cut d).val
  have eq : y' + (unaryCut x u : Cut T).val = z := (add_assoc ..).trans hz
  have s : Step X t a y' a := .inc (le_add_of_nonneg_right (cut d).property)
  have s' : Step X y' a z a := .inc (by rw [← eq]; apply le_add_of_nonneg_right; exact Subtype.property _)
  have un : UnitCut (QSlot X a) (unaryCut x u) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (cl.iso_apart hE _ _ u hu)
  have := S.send_unit (reg _) s' eq un
  rw [← S.send_trans _ (reg _) _ s s', ← Category.assoc,rk_comp_mono]
  refine stripe_shift_rank S (reg (w+d)) (reg w) (reg d) ?_ ?_
    (cl.concentrated hE d (t - (cut w).val)) s ll lw M
  · exact .perm (.tail (sub_add_cancel ..)
        (show cut d + cut w = cut (w+d) by rw [map_add,add_comm]))
      (List.Perm.swap ..) (List.Perm.swap ..) (List.Perm.swap ..)
  · exact .perm (.tail rfl (_root_.map_add cut w d).symm) (List.Perm.swap ..)
      (List.Perm.swap ..) (List.Perm.swap ..)

/-- Rank splitting once the toll is paid. -/
public theorem rank_sum_shard {K : Level} (cl : CleanContact S p xy) (hE : E.val.Compact)
    (ht : Toll P p x y E K d)
    (lw : ∀ s, Live X ps (contactCuts p x y E s))
    (li : ∀ i, Live X ps (contactCuts p x y (shard E K i) (w+d)))
    (M : TowerEnd X ps) (t : T) :
    rk (S.listen _ (S.regular_contact p xy.ne E w) t _ (lw _) M).coeHom ≤
      ∑ i, rk (S.listen _ (S.regular_contact p xy.ne _ _) t _ (li i) M).coeHom := by
  obtain ⟨u,hu,h⟩ := ht
  let g : Cut T := window p x d + unaryCut x u
  have l : t ≤ t + g.val := le_add_of_nonneg_right g.property
  let e : Cut Seam →+ Cut T := {
    toFun := seamCut x y
    map_zero' := Subtype.ext (map_zero (Twist.pairHom x y))
    map_add' := fun _ _ => Subtype.ext (map_add (Twist.pairHom x y) _ _)
  }
  have hs : e E = ∑ i, e (shard E K i) := by rw [← map_sum,sum_shard]
  have es (i) : e E = e (shard E K i) + e (rest E K i) := by rw [← map_add,add_rest]
  change seamCut (P := P) x y E = ∑ i, seamCut x y (shard E K i) at hs
  change ∀ i, seamCut (P := P) x y E = seamCut x y (shard E K i) + seamCut x y (rest E K i) at es
  obtain ⟨f,v,hv⟩ := crt hs es (fun i => S.frame.regular_pair S.sheaf (h i))
    (fun i => S.frame.killed_pair S.sheaf (h i)) (window p x (w+d)) l le_rfl
  refine (shift_rank S xy cl hE hu (z := t + g.val) rfl (Step.inc l) (lw w) (lw _) M).symm.trans_le
    ?_
  exact rk_split S (S.regular_contact p xy.ne E (w+d)) (S.regular_contact p xy.ne E (w+d))
    (fun i => S.regular_contact p xy.ne (shard E K i) (w+d)) (Step.inc l) f v hv (lw _) li M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
