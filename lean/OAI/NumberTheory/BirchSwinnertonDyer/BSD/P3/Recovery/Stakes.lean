module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Schedule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.ActDecay

/-!
# Laurent degree one recovery
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)}

/-! ## Return from a single campaign -/

section

variable {i j : B.J} {w : Window}

open scoped NNReal

variable {v : PlacesOf S} {see : Sees (.glob S) F}

abbrev throwIn (D : Sheet C) (B : Block C) (M : FRep (GalS ℚ S)) (v) :=
  (Seats D B.J M).ι v

abbrev notes (F : Level) {v : Place ℚ} (x : El ((Laur D B.J M v).X 1)) :=
  (QL S M v).readings (F:=F) (B:=B) sees_local x

section

variable {c : El ((Laur D B.J M v).X 1)}
  {x : El ((Host D B.J M).X 0)}
  {z : El ((Mer D B.J M).X 1)}

private lemma Rings.holds
    (k : Rings z (ap ((throwIn D B M v).f 1) c) x)
    (t : Tuned (B:=B) F v x) (h : Through M F)
    (s : Short (.glob S) w) {a}
    (fit : Fits (notes (B:=B) F c) w a) :
    Holds v ((QG S M).readings (B:=B) see z) s a := by
  intro i j ij γ
  exact k.regular t.deep see h ij γ s _ fun u => by
    obtain rfl | ne := eq_or_ne v u
    · rw [view,throwIn,pickup_ι]
      exact fit ij γ
    rw [view,throwIn,pickup_ne _ ne,map_zero,map_zero]
    exact deep_zero

end

private lemma heard_d {v : Place ℚ} (x)
    (s : Heard 1 (ap ((RoomW D M v).d 0 1) x)) : Heard 0 x := by
  obtain ⟨A,_,z,p,h⟩ := s
  let d := (RoomAt M v).d 0 1
  have pb := IsPullback.of_hasPullback d p
  obtain ⟨u,e,_⟩ := (pb.map D.PW).ex_el x z h.symm
  let f := pullback.fst d p
  let l := pullback.snd d p
  refine ⟨_,Finite.of_injective (fun w => (l w, char M v 0 1 ![1] (f w))) ?_,u,f,e⟩
  intro a b s
  have k : l a = l b := congrArg Prod.fst s
  refine ((Types.isPullback_iff ..).mp (pb.map (forget _))).2.1 a b ⟨?_,k⟩
  change f a = f b
  let C i := char M v 0 1 ![i]
  have n : C 1 (f a) = C 1 (f b) := congrArg Prod.snd s
  refine Subtype.ext (ContinuousMap.ext fun g => ?_)
  have delta (w) : C (g 0) (f w) - C 1 (f w) =
      char M v 1 1 ![1,g 0] (p (l w)) :=
    (ConcreteCategory.congr_hom (char_d0 M v 1 1 (g 0)).symm (f w)).trans
      (congrArg (char M v 1 1 ![1,g 0]) (ConcreteCategory.congr_hom pb.w w))
  have t := delta a
  rw [k, ← delta,n,sub_left_inj] at t
  change (shift M 1).hom _ = (shift M 1).hom _ at t
  rw [shift_one, show ![g 0] = g by ext i; fin_cases i; rfl] at t
  exact t

variable {N : FAb}

abbrev reprise (D : Sheet C) (B : Block C) {v : Place ℚ}
    (list : N.obj ⟶ (RoomAt M v).cycles 1) :=
  sound D list ≫ (sing D B.J M v).f 1

def Hit (D : Sheet C) (B : Block C) (F : Level) {v : Place ℚ}
    (list : N.obj ⟶ (RoomAt M v).cycles 1) (w : Window) (d : ℝ≥0) (x : El ((Laur D B.J M v).X 1)) : Prop :=
  ∃ a z,
    (∀ i : B.J, Deep (-d) ((QL S M v).vert i z)) ∧
    ∀ i j : B.J, i ≠ j → ∀ γ : F.G,
      strike i j γ w (x - ap (reprise D B list) a - ap ((Laur D B.J M v).d 0 1) z) = 0

private lemma chapter (list : N.obj ⟶ (RoomAt M v).cycles 1)
    (e : Epi (list ≫ (RoomAt M v).homologyπ 1))
    (see : Sees (.glob S) F)
    (h : Through M F)
    (r : F.G → Thread D M.ab)
    (mul : ∀ γ η, r (η*γ) = r γ + dye (h.twist γ) (r η)) :
    ∃ a z,
      (∀ i : B.J, Deep 0 ((QL S M v).vert i z)) ∧
      ∀ i j : B.J, i ≠ j → ∀ γ w,
        strike i j γ w (ap (reprise D B list) a + ap ((Laur D B.J M v).d 0 1) z) =
          tap _ (r γ) := by
  obtain ⟨y,k⟩ := relative_read see r
  obtain ⟨s,w⟩ := k v
  have cy := read_cycle s fun g h' l => by
    rw [w,w,w,← color,← color,← color,← color_mul _ g h' l,mul,h.twist_color]
  obtain ⟨b,hb⟩ := cy.exists_class
  have := record_epi D e
  obtain ⟨a,rfl⟩ := surjective_ap (record D list) b
  obtain ⟨z,ez⟩ := (isBoundary_iff _ 0 1 (by simp) _).mp
    ((hb.eq_iff (sound_class D list a)).mp rfl)
  have hz : Heard 0 z := heard_d z (by rw [ez]; exact s.sub ((supported _ _).map _))
  refine ⟨a,_,vertex_deep hz,fun i j ij γ p => ?_⟩
  erw [reprise,ap_comp,ap_comm,ez,map_sub,add_sub_cancel]
  exact verse_tap s cy r w ij γ p

private lemma beat_lower {D' : Sheet C} (e : D ≤ D') (b : Beat B D' F w) :
    Beat B D F w := by
  have le := B.bound_mono e
  obtain ⟨⟨p,m,c,r⟩,span,⟨T,x,y,z⟩⟩ := b
  exact ⟨⟨p,m,c,fun i => le.trans_lt (r i)⟩,span,T,x,le.trans_lt y,z⟩

theorem return_one (size : 4 ≤ B.J.card)
    (list : N.obj ⟶ (RoomAt M v).cycles 1) (e : Epi (list ≫ (RoomAt M v).homologyπ 1))
    (see : Sees (.glob S) F) (h : Through M F)
    {c y} (hc : IsClass (Laur D B.J M v) 1 c y)
    (d : Campaign B D F v)
    (s : Short (.glob S) d.large)
    (fit : Fits (notes (B:=B) F c) d.small d.h ∧ Fits (notes (B:=B) F c) d.large d.k)
    (zero : ap ((rational S).toCompactAt D B.J M v 1) y = 0) :
    Hit D B F list d.test d.h c := by
  have introClass := hc.map (throwIn D B M v)
  rw [Atlas.toCompactAt, Atlas.toCompact, ap_comp] at zero
  have g : ∃ x, Solves (quot D B.J M) (ap ((throwIn D B M v).f 1) c) x := by
    rw [solves_iff, ← (introClass.map _).zero_iff,
      ← δ_principalArrow (packSES D B.J M) 1 (1+1) rfl, ap_comp]
    rw [zero,map_zero]
  obtain ⟨x,hx⟩ := g
  obtain ⟨l,q⟩ := tune B D M F v
  rw [← (q x).2] at hx
  obtain ⟨z,k⟩ := (solves_local (packSES D B.J M)).mp hx
  have cycle := local_cycle (packSES D B.J M) introClass.isCycle k
  obtain ⟨r,mul,u,dep,f⟩ := peel size h.twist h.twist_one h.twist_mul _
    (h.mark.accord see cycle) d s
    (Rings.holds k (q x).1 h _ fit.1) (Rings.holds k (q x).1 h _ fit.2)
  obtain ⟨a,h₀,hz,ch⟩ := chapter (B:=B) list e see h r mul
  obtain ⟨b,hb⟩ := (QL S M v).exists_vert u
  -- z = c + d(view x) = w + d(h₀ + b)
  refine ⟨a,h₀ + b - view v (ap l x), fun i => ?_, fun i j ij γ => ?_⟩
  · rw [map_sub,map_add,hb]
    exact ((hz i).weaken (by simp) |>.add (dep i)).sub
      (((q x).1.deep v i).weaken (by simp))
  have mesh := f ij γ
  rw [Post.readings,strike_place,← view_loc,k,map_add, view_d,
    show view v (ap ((throwIn D B M v).f 1) c) = c from pickup_ι ..,
    ← ch i j ij γ d.test] at mesh
  have move : strike i j γ d.test (ap ((Laur D B.J M v).d 0 1) b) =
      coeff (h.twist γ) (step (tip ij) (u j)) - step (ltoe ..) (u i) := by
    rw [strike,(h.mark_local v).edge_d ij,hb,hb]
  have turn (x y a b c : El ((Laur D B.J M v).X 1)) :
      x-y-(a+b-c) = x+c - (y+a+b) := by abel
  rw [map_sub (ap _),map_add (ap _),turn,map_sub,mesh,map_add _ (_ + _),move,sub_self]

end

/-! ## Fixing correction representatives and pole bounds -/

section

open scoped NNReal
variable {v : Place ℚ}

attribute [-instance] AddCommGroup.toIntModule

lemma roster (M : FRep (GalS ℚ S)) (v : Place ℚ) :
    ∃ (N : FAb) (c : N.obj ⟶ (RoomAt M v).cycles 1),
      Epi (c ≫ (RoomAt M v).homologyπ 1) := by
  let K := RoomAt M v
  choose y hy using (ModuleCat.epi_iff_surjective (K.homologyπ 1)).mp inferInstance
  have : Finite (K.homology 1) := finite_room ..
  let A := Submodule.span ℤ (Set.range y)
  have : Module.Finite ℤ A := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Finite (A →ₗ[ℤ] M.ab.obj) := by
    obtain ⟨s,h⟩ := Module.Finite.fg_top (R:=ℤ) (M:=A)
    exact Finite.of_injective (fun f => fun x : s => f x) (fun f g e =>
      LinearMap.ext_on h (fun x hx => congrFun e ⟨x,hx⟩))
  have : Finite A := by
    refine Finite.of_injective (fun a : A => fun f : A →ₗ[ℤ] M.ab.obj => f a)
      (fun a b e => Subtype.ext ?_)
    apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
    refine Subtype.ext (ContinuousMap.ext fun p => ?_)
    have w := congrFun e (((K.iCycles 1) ≫ char M v 1 1 p).hom ∘ₗ A.subtype)
    change (shift M 1).hom _ = (shift M 1).hom _ at w
    rw [shift_one] at w
    exact w
  refine ⟨⟨ModuleCat.of ℤ A,this⟩, ModuleCat.ofHom A.subtype,
    (ModuleCat.epi_iff_surjective _).mpr (fun x =>
      ⟨⟨_,Submodule.subset_span ⟨x,rfl⟩⟩,hy x⟩)⟩

variable {N : FAb} (B : Block C)
variable (c : N.obj ⟶ (RoomAt M v).cycles 1)

abbrev correction (D : Sheet C) (a : Thread D N) :=
  ap ((sing D B.J M v).f 1) (ap (sound D c) a)

open Filter

lemma cost (D : Sheet C) (F : Level) (w : Window) :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ a,
      AllDeep ((QL S M v).readings (B:=B) (F:=F) sees_local (correction B c D a)) w (-t) := by
  suffices b : ∀ (i j : B.J) (γ : F.G),
      ∀ᶠ t : ℝ≥0 in atTop, ∀ a, i ≠ j →
        Deep (-t) (strike i j γ w (correction B c D a)) by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr (b i j)] with _ h a i j ij γ
    exact h i j γ a ij
  intro i j γ
  let f := c ≫ (RoomAt M v).iCycles 1
  obtain ⟨r,h⟩ := D.depth_act (B.localArc i j γ w) (lyric_label (N:=N) f)
  filter_upwards [eventually_ge_atTop r.toNNReal] with t le a ij
  rw [correction,sound,lyric_song f _ ij]
  · have : -(t:ℝ) ≤ 0-r := by rw [zero_sub]; exact neg_le_neg (Real.toNNReal_le_iff_le_coe.mp le)
    refine Deep.weaken ?_ this
    rw [Deep, ← asP_pull]
    exact asP_le.mpr (h 0) (deep_arc_tap ..)
  · rw [Category.assoc, iCycles_d,Limits.comp_zero]

end

/-! ## Paying pole costs and choosing S -/

section

open scoped NNReal
open Stable Filter

variable {v : PlacesOf S} {N : FAb}

private lemma Correct.adjust (corr : Correct D B.J M v)
    (c : N.obj ⟶ (RoomAt M v).cycles 1) (e : Epi (c ≫ (RoomAt M v).homologyπ 1))
    (y) :
    ∃ a y', IsClass (Laur D B.J M v) 1 (correction B c D a) y' ∧
      ap ((rational S).toCompactAt D B.J M v 1) (y - y') = 0 := by
  obtain ⟨b,k⟩ := corr y
  rw [Atlas.laurentAlpha,transfer,ap_comp _ _ b] at k
  obtain ⟨z,k⟩ : ∃ z, ap ((rational S).toCompactAt D B.J M v 1) y =
      ap ((rational S).toCompactAt D B.J M v 1) (ap (homologyMap (sing D B.J M v) 1) z) :=
    ⟨_,k⟩
  have := record_epi D e
  obtain ⟨a,rfl⟩ := surjective_ap (record D c) z
  exact ⟨a,_,(sound_class D c a).map (sing ..), by rw [map_sub,k,sub_self]⟩

def Paid (F : Level) {v : Place ℚ}
    (x : El ((Laur D B.J M v).X 1)) (w : Window) (t : ℝ≥0) : Prop :=
  AllDeep (notes (B:=B) F x) w (-t)

private lemma paid_sub {w : Window} {v : Place ℚ} {x y : El ((Laur D B.J M v).X 1)} {t t'}
    (hx : Paid (B:=B) F x w t) (hy : Paid (B:=B) F y w t') (le : t ≤ t') :
    Paid (B:=B) F (x-y) w t' := by
  intro i j ij γ
  unfold notes Post.readings
  rw [map_sub]
  exact ((hx ij γ).weaken (neg_le_neg (by exact_mod_cast le))).sub (hy ij γ)

/-- Two lists of bounds to request, one chosen after seeing the other.
Only then is S chosen. -/
theorem stakes (D : Sheet C) (B : Block C) (size : 4 ≤ B.J.card)
    (M : FRep (GalS ℚ S)) (h : Through M F) (v : PlacesOf S)
    (c : N.obj ⟶ (RoomAt M v).cycles 1) (e : Epi (c ≫ (RoomAt M v).homologyπ 1)) :
    ∃ A : Finset Window, ∀ t : ℝ≥0, ∃ w : Window, ∀ t' : ℝ≥0,
      ∃ d : ℝ≥0, Beat B D F w ∧
      ∀ᶠ T in atTop, ∀ s : S ⊆ T, Correct D B.J (inflateRep s M) (SPlace.inclusion s v) →
      ∀ x, IsCycle (Laur D B.J M v) 1 x →
        (∀ p ∈ A, Paid (B:=B) F x p t) → Paid (B:=B) F x w t' → Hit D B F c w d x := by
  obtain ⟨A,k⟩ := schedule B D F v
  refine ⟨A,fun t => ?_⟩
  obtain ⟨t₁,l₁,w₁⟩ := ((eventually_ge_atTop t).and (eventually_all.mpr
    (fun p : A => cost B c D F p))).exists
  obtain ⟨w,k⟩ := k t₁
  refine ⟨w,fun t' => ?_⟩
  obtain ⟨t₂,l₂,w₂⟩ := ((eventually_ge_atTop t').and (cost B c D F w)).exists
  obtain ⟨d,rfl,k⟩ := k t₂
  refine ⟨d.h,beat_lower (B.le_widen _ _ _) d.beat,?_⟩
  filter_upwards [sees_big F, short_big d.large] with T see brief s corr x hy p q
  obtain ⟨y,hx⟩ := hy.exists_class
  obtain ⟨a,y',hc,zero⟩ := corr.adjust (B:=B) c e y
  change El ((Laur D B.J M v).homology 1) at y'
  have expr : IsClass (Laur D B.J M v) 1 (x - correction B c D a) (y-y') :=
    hx.sub hc
  have fit := k _ ((h.mark_local v).accord sees_local expr.isCycle)
    (fun w hw => paid_sub (p w hw) (w₁ ⟨w,hw⟩ a) l₁)
    (paid_sub q (w₂ a) l₂)
  have ret : Hit D B F c d.test d.h (x - correction B c D a) :=
    return_one (v:=SPlace.inclusion s v) size (M:=inflateRep s M) c
      (by exact e) see (h.inflate s) expr d brief fit zero
  obtain ⟨b,z,dz,m⟩ := ret
  change El (D.PW.obj N.obj) at a
  refine ⟨a+b,z,dz,fun i j ij γ => ?_⟩
  rw [map_add, ← sub_sub]
  have r : ap (reprise D B c) a = correction B c D a := ap_comp ..
  rw [r]
  exact m _ _ ij γ

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
