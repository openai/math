module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Fusion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Construction

/-!
# Flatness through modifications

Given a short exact sequence and its modification, prove the latter exact.
After completing at a unary axis and dividing by the local matrix this
follows by preservation of the original sequence on completion (regularity).
That's enough because we have bounded isogenies supported on that axis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}


variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {N : Net I T} {a b : Cut T} {P : Period}

namespace Space

structure SES (f : Map X Y) (g : Map Y Z) : Prop where
  inj : Injective f
  mid : Exact f g
  surj : Surjective g

namespace SES

variable {f : Map X Y} {g : Map Y Z}

theorem slot (h : SES f g) (hi : Injective (Z.shift a)) :
    SES (f.slot [a]) (g.slot [a]) := by
  refine ⟨?_, fun y => ?_, Map.surjective_slot h.surj _⟩
  · rw [injective_iff_map_eq_zero]
    intro v
    obtain ⟨x,rfl⟩ := X.surjective_π _ v
    rw [Map.slot_π, ← range_shift, ← range_shift]
    rintro ⟨y,hy⟩
    have e : g y = 0 :=
      hi (by rw [← g.map_shift,hy,map_zero]; exact (h.mid _).mpr ⟨x,rfl⟩)
    obtain ⟨v,rfl⟩ := (h.mid y).mp e
    exact ⟨v,h.inj (by rw [f.map_shift,hy])⟩

  · constructor
    · obtain ⟨y,rfl⟩ := Y.surjective_π _ y
      rw [Map.slot_π, ← range_shift]
      rintro ⟨z,hz⟩
      obtain ⟨v,rfl⟩ := h.surj z
      obtain ⟨x,hx⟩ := (h.mid (y-Y.shift a v)).mp (by rw [map_sub,g.map_shift,hz,sub_self])
      exact ⟨X.π _ x, by rw [Map.slot_π,hx,map_sub,
        (range_shift _ _).mp ⟨v,rfl⟩,sub_zero]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := X.surjective_π _ x
      rw [Map.slot_π,Map.slot_π,(h.mid _).mpr ⟨x,rfl⟩,map_zero]


theorem compAt (h : SES f g) (hi : Injective (Z.shift a)) :
    SES (f.compAt a) (g.compAt a) := by
  have hs n := h.slot (injective_shift_nsmul hi n)
  refine ⟨Map.injective_compAt (fun n => (hs n).inj), fun y => ?_, Map.surjective_compAt h.surj a⟩
  constructor
  · intro hy
    choose x hx using fun n => ((hs n).mid (Y.ev a n y)).mp
      (by rw [← Map.ev_compAt,hy,map_zero])
    exact ⟨X.compMk a x (fun m n h => (hs m).inj (by rw [Map.slot_res,hx,hx,res_ev h])),
      comp_ext fun n => (f.ev_compAt ..).trans (hx n)⟩
  · rintro ⟨x,rfl⟩
    exact comp_ext fun n => by
      rw [map_zero, Map.ev_compAt, Map.ev_compAt]
      exact ((hs n).mid _).mpr ⟨_,rfl⟩

theorem arr (h : SES f g) (ι : Type*) : SES (f.arr ι) (g.arr ι) := by
  refine ⟨Map.injective_arr h.inj _, fun y => ?_, Map.surjective_arr h.surj _⟩
  constructor
  · intro hy
    choose x hx using fun i => (h.mid (proj i y)).mp (congrArg (proj i) hy)
    exact ⟨piMk _ x, pi_ext hx⟩
  · rintro ⟨x,rfl⟩
    exact pi_ext fun i => (h.mid _).mpr ⟨proj i x,rfl⟩


variable {X' : Space C T} {Y' : Space C T} {Z' : Space C T}
variable {f' : Map X' Y'} {g' : Map Y' Z'}
variable {η : Map X X'} {θ : Map Y Y'} {ι : Map Z Z'}

theorem of_iso (h : SES f' g') (hx : Bijective η) (hy : Bijective θ) (hz : Bijective ι)
    (hf : ∀ x, θ (f x) = f' (η x)) (hg : ∀ y, ι (g y) = g' (θ y)) :
    SES f g := by
  refine ⟨fun _ _ e => hx.1 (h.inj (by rw [← hf, ← hf,e])), fun y => ?_, fun z => ?_⟩
  · rw [← map_eq_zero_iff _ hz.1,hg,h.mid]
    exact ⟨fun ⟨x',e⟩ => by obtain ⟨x,rfl⟩ := hx.2 x'; exact ⟨x,hy.1 ((hf x).trans e)⟩,
      fun ⟨x,e⟩ => ⟨η x,by rw [← hf,e]⟩⟩
  · obtain ⟨y',e⟩ := h.surj (ι z)
    obtain ⟨y,rfl⟩ := hy.2 y'
    exact ⟨y,hz.1 ((hg y).trans e)⟩

def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Map.CoversAt (η : Map X X') (a : Cut T) : Prop :=
  Injective η ∧ ∃ n : ℕ, Set.range (X'.shift (n • a)) ⊆ Set.range η

theorem descend (h : SES f' g') (hi : Injective (Y.shift a))
    (hc : SES (f.compAt a) (g.compAt a))
    (hx : η.CoversAt a) (hy : θ.CoversAt a) (hz : ι.CoversAt a)
    (hf : ∀ x, θ (f x) = f' (η x)) (hg : ∀ y, ι (g y) = g' (θ y)) :
    SES f g := by
  refine ⟨fun _ _ e => hx.1 (h.inj (by rw [← hf, ← hf,e])), fun y => ?_, fun z => ?_⟩
  · constructor
    · intro e
      obtain ⟨x',ex'⟩ := (h.mid (θ y)).mp (by rw [← hg,e,map_zero])
      obtain ⟨v,ev⟩ := (hc.mid (Y.toComp a y)).mp (by rw [Map.compAt_toComp,e,map_zero])
      obtain ⟨n,hn⟩ := hx.2
      obtain ⟨x,ex⟩ := hn ⟨x',rfl⟩
      have ee : f x = Y.shift (n • a) y :=
        hy.1 (by rw [hf,ex,f'.map_shift,ex',θ.map_shift])
      obtain ⟨w,ew⟩ := (toComp_range_shift x a n).mp
        ⟨v,hc.inj (by rw [Map.map_shift,ev,Map.compAt_toComp,ee,Map.map_shift])⟩
      exact ⟨w,injective_shift_nsmul hi n (by rw [← f.map_shift,ew,ee])⟩
    · rintro ⟨x,rfl⟩
      exact hz.1 (by rw [hg,hf,map_zero]; exact (h.mid _).mpr ⟨_,rfl⟩)
  · obtain ⟨n,hn⟩ := hy.2
    obtain ⟨v,ev⟩ := hc.surj (Z.toComp a z)
    obtain ⟨y,ey⟩ := Y.surjective_π _ (Y.ev a n v)
    obtain ⟨u,eu⟩ := (range_shift (z-g y) (n • a)).mpr (by
      rw [map_sub, ← Map.slot_π,ey, ← Map.ev_compAt,ev,ev_toComp,sub_self])
    obtain ⟨y',ey'⟩ := h.surj (ι u)
    obtain ⟨w,ew⟩ := hn ⟨y',rfl⟩
    have e : g w = Z.shift (n • a) u :=
      hz.1 (by rw [hg,ew,g'.map_shift,ey',ι.map_shift])
    exact ⟨w+y,by rw [map_add,e,eu,sub_add_cancel]⟩

end SES

namespace IsPatch
variable [Finite I] {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s} {k : I → ℕ} {i : I}
variable {u : Win N X} {η : Map Y (X.arr s)}

theorem covers (p : IsPatch u B k η)
    (hi : B.Unary i) (hk : ∀ j, j ≠ i → k j = 0) : η.CoversAt (N.c i) := by
  classical
  obtain ⟨l,hl⟩ := hi.inv.clear
  refine ⟨p.injective,k i + l,?_⟩
  rintro _ ⟨x,rfl⟩
  have e : Pi.single i (k i) = k := by ext j; by_cases h : j = i <;> simp [h,hk]
  exact ⟨p.back hl x, by rw [p.apply_back,Net.cost_add,Net.cost_single,add_nsmul,
    ← Net.cost_single N i (k i), e]⟩


variable {X' : Space C T} {Y' : Space C T} {u' : Win N X'} {η' : Map Y' (X'.arr s)}

theorem norm_natural (p : IsPatch u B k η) (p' : IsPatch u' B k η')
    {f : Map X X'} (h : u.Respects u' f) {g : Map Y Y'}
    (he : ∀ y, η' (g y) = f.arr s (η y)) (i y) :
    p'.norm i (g.compAt _ y) = (f.compAt _).arr s (p.norm i y) := by
  have h' : (u.desk i).Respects (u'.desk i) _ := h i
  apply (u'.desk i).injective_cleared (p.clears i)
  rw [← h'.cleared]
  refine pi_ext fun a => ?_
  have e : ((proj a).comp η').comp g = f.comp ((proj a).comp η) :=
    Map.ext fun y => congrArg (proj a) (he y)
  rw [Map.proj_arr, p'.proj_cleared_norm, p.proj_cleared_norm,
    ← Map.comp_apply, ← Map.compAt_comp,e, Map.compAt_comp, Map.comp_apply]

end IsPatch

end Space


section
variable {D : Type*} [Category* D]

theorem ses_testNat_iff {F G H : T ⥤ C ⥤ D} (f : F ⟶ G) (g : G ⟶ H)
    (r : D ⥤ AddCommGrpCat) :
    SES (testNat f r) (testNat g r) ↔
      ∀ t i, IsSES (r.map ((f.app t).app i)) (r.map ((g.app t).app i)) :=
  ⟨fun h _ _ => ⟨(exact_testNat_iff ..).mp h.mid _ _,
    (injective_testNat_iff ..).mp h.inj _ _,(surjective_testNat_iff ..).mp h.surj _ _⟩,
   fun h => ⟨(injective_testNat_iff ..).mpr (fun _ _ => (h _ _).mono),
    (exact_testNat_iff ..).mpr (fun _ _ => (h _ _).toExactPair),
    (surjective_testNat_iff ..).mpr (fun _ _ => (h _ _).epi)⟩⟩

theorem ses_testLE_iff (F : T ⥤ C ⥤ D) {r s t : D ⥤ AddCommGrpCat} (f : r ⟶ s) (g : s ⟶ t) :
    SES (testLE F f) (testLE F g) ↔
      ∀ d i, IsSES (f.app ((F.obj d).obj i)) (g.app ((F.obj d).obj i)) :=
  ses_testNat_iff
    (F.whiskerLeft ((CategoryTheory.Functor.whiskeringRight C D _).map f))
    (F.whiskerLeft ((CategoryTheory.Functor.whiskeringRight C D _).map g))
    (𝟭 _)

end


open BSD.P2

variable {Q : Type*} [Category* Q] [Preadditive Q] {F G H : T ⥤ C ⥤ Obj Q}

theorem ses_test_iff (f : F ⟶ G) (g : G ⟶ H) :
    (∀ r, SES (testNat f (Obj.eval r)) (testNat g (Obj.eval r))) ↔ IsSES f g := by
  constructor
  · intro h
    exact ⟨(exactPair_iff_test ..).mpr fun r => (h r).mid,
      (mono_iff_test ..).mpr fun r => (h r).inj,
      (epi_iff_test ..).mpr fun r => (h r).surj⟩
  · intro h r
    rw [ses_testNat_iff]
    exact fun _ _ => ((h.app _).app _).map (Obj.eval r)

/-- Flat values on every chart. -/
def FlatValues (F : T ⥤ C ⥤ Obj Q) : Prop :=
  ∀ {R S U : TestAb Q} {f : R ⟶ S} {g : S ⟶ U}, IsSES f g →
    ∀ d i, IsSES (((F.obj d).obj i).obj.map f) (((F.obj d).obj i).obj.map g)

theorem flatValues_test : FlatValues F ↔
    ∀ {R S U : TestAb Q} {f : R ⟶ S} {g : S ⟶ U}, IsSES f g →
      SES (testLE F (evalMap f)) (testLE F (evalMap g)) := by
  simp only [ses_testLE_iff]
  rfl


namespace Splice
variable [Finite I] {s : Type} [Fintype s] [DecidableEq s]
variable {u : Skylight N F} {v : Skylight N G} {B : Grid I N.P s}

theorem natural_testOut (η : Splice u v B) (k hk)
    {r t : Obj Q ⥤ AddCommGrpCat} (f : r ⟶ t) (x) :
    η.testOut k hk t (testLE G f x) = (testLE F f).arr s (η.testOut k hk r x) :=
  pi_ext fun _ => testMap_le ..

private theorem flat_unary {i} (hi : B.Unary i) (η : Splice u v B)
    (h : FlatValues F) : FlatValues G := by
  classical
  rw [flatValues_test] at h ⊢
  obtain ⟨k,hk⟩ := hi.clear
  let p := η.patch _ hk
  have hz j (hj : j ≠ i) : (Pi.single i k : I → ℕ) j = 0 := Pi.single_eq_of_ne hj _
  have cov t := (p t).covers hi hz
  have iso t := (p t).bijective_norm hi hz
  intro r s' t f g e
  refine ((h e).arr s).descend ((v.eval s').box.one i) ?_
    (cov r) (cov s') (cov t) (η.natural_testOut _ hk _) (η.natural_testOut _ hk _)
  exact (((h e).compAt ((u.eval t).box.one i)).arr s).of_iso
    (iso r) (iso s') (iso t)
    ((p r).norm_natural (p s') (u.respects_testLE _) (η.natural_testOut _ hk _) i)
    ((p s').norm_natural (p t) (u.respects_testLE _) (η.natural_testOut _ hk _) i)


private theorem flat_one (η : Splice u v (1 : Grid I N.P s))
    (h : FlatValues F) : FlatValues G := by
  rw [flatValues_test] at h ⊢
  intro r s' t f g e
  have b r := (η.patch 0 .one r).bijective_one
  exact ((h e).arr s).of_iso (b r) (b s') (b t) (η.natural_testOut 0 .one _) (η.natural_testOut 0 .one _)

theorem flatValues (η : Splice u v B) (hb : B.Built)
    (h : FlatValues F) : FlatValues G :=
  η.preserves (fun {F} _ => FlatValues F) flat_one flat_unary
    hb h

end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
