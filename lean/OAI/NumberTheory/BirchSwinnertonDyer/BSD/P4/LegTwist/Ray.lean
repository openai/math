module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 SharedCat Filter

variable {I J P P' S S' L L' : Type*} {W W' : Type}
  [AddCommGroup P] [PartialOrder P] [AddCommGroup P'] [PartialOrder P']
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [AddCommGroup S'] [PartialOrder S'] [SeamFlip S']
  [AddCommGroup L] [PartialOrder L] [AddCommGroup L'] [PartialOrder L']
  [AddCommGroup W] [PartialOrder W] [AddCommGroup W'] [PartialOrder W']
  (r : RayData I W (Twist I P S))

/-- Chart rays on leg twists. -/
def rays (L : Type*) [AddCommGroup L] [PartialOrder L] :
    RayData I W (LegTwist I P S L) where
  ray i c := plain.comp (r.ray i c)

@[simp] theorem ray_rays (i : I) (c : Bool) (w : W) :
    (rays r L).ray i c w = plain (r.ray i c w) := rfl

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid L]
  [IsOrderedAddMonoid P'] [IsOrderedAddMonoid S'] [IsOrderedAddMonoid L']

theorem slice_rays (l : I → L) : (slice l).Rays r (rays r L) :=
  fun i x y => ⟨i,x,y,rfl,rfl⟩


theorem mkTMap_rays {r' : RayData J W' (Twist J P' S')}
    {f : TMap (Twist I P S) (Twist J P' S')} (g : TMap (I → L) (J → L'))
    (hf : f.Rays r r') :
    (mkTMap f g).Rays (rays r L) (rays r' L') := by
  intro i x y
  obtain ⟨j,x',y',hx,hy⟩ := hf i x y
  exact ⟨j,x',y',Subtype.ext (LegTwist.ext (congrArg Subtype.val hx) (map_zero g.lin)),
    Subtype.ext (LegTwist.ext (congrArg Subtype.val hy) (map_zero g.lin))⟩

variable [Finite I]

@[simp] theorem bump_rays (c : Chart I) (w : W) :
    (rays r L).bump c w = plain (r.bump c w) := by
  let := Fintype.ofFinite I
  simp [RayData.bump_eq]

theorem high_iff {p : LegTwist I P S L → Prop} :
    (∀ᶠ d in (rays r L).high, p d) ↔ ∀ l, ∀ᶠ d in r.high, p (slice l d) := by
  simp only [RayData.eventually_high, bump_rays]
  constructor
  · intro h l d c; simpa only [← slice_lin l, ← TMap.add] using h (slice l d) c
  · rintro h ⟨d,l⟩ c; simpa only [TMap.add] using! h l d c

theorem slice_tendsto (l : I → L) : Tendsto (slice l) r.high (rays r L).high :=
  fun _ h => (high_iff r).mp h l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
