module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Coil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.String
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.LogF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Cohomology

/-!
# The smooth log filtration on the direct image
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

open Stage Scene

theorem wire_sub (p) :
    ((K.air r).jPre (K.rise r)).IsSub
      (fun a x => K.Spiral r x a ∧ K.Tall r x p a) where
  good h := h.1.above
  eventually h := h.1.persist.and h.2.persist
  nul h := by
    rw [jPre_null] at h
    exact ⟨(K.spiral_zero ..).congr h.symm, tall_zero.congr h.symm⟩
  add h k := ⟨h.1.add k.1,h.2.add k.2⟩
  neg h := ⟨h.1.neg,h.2.neg⟩
  part h i := ⟨h.1.part i,h.2.part i⟩
  d h := ⟨h.1.d,h.2.d h.1.above⟩

/-- Smooth logarithmic forms in Hodge step p. -/
def wire (p : ℤ) : (K.J r).Sub := (K.wire_sub r p).sub

instance (p) : (K.wire r p).Linear ℂ :=
  (K.wire_sub r p).linear_iff.mpr fun z _ _ h => ⟨h.1.smul z,h.2.smul z⟩

theorem wire_anti : Antitone (K.wire r) :=
  fun _ _ le => Pre.IsSub.mono _ _ fun _ _ h => ⟨h.1,h.2.down le⟩

variable {p : ℤ} {a : (K.air r).Form}

theorem spark_mem_wire (ha : K.Above r a x) :
    K.spark r x a ∈ K.wire r p x ↔ K.Spiral r x a ∧ K.Tall r x p a :=
  (K.wire_sub r p).germ_mem ha

variable {K} in
theorem wire_pull (u : K ⟶ L) (p) :
    (u.jPull r).Maps (L.wire r p) (K.wire r p) := by
  refine ((L.wire_sub r p).maps_iff _ _).mpr fun x a h => ?_
  have hs := h.1.pull u
  change (u.square r).map x (L.spark r (u.roof r x) a) ∈ _
  rw [(u.square r).on_spark h.1.above]
  exact (K.spark_mem_wire r hs.above).mpr
    ⟨hs,h.2.pull (u.tendsto r x) (.of_forall (u.gust_hol r))⟩

theorem wire_sound (x z) :
    K.sound r x z ∈ K.wire r p x ↔ z ∈ (K.Lyric r).tail p x := by
  obtain ⟨a,ha,e⟩ := Stage.exists_spark _ _ (K.sound r x z)
  have g := (K.shines_iff r ha).mpr ⟨z,e.symm⟩
  rw [K.sound_tail r ha e.symm,← e,K.spark_mem_wire r ha,and_iff_right g.spiral]

theorem sound_wire (p) : (K.sound r).Maps ((K.Lyric r).tail p) (K.wire r p) :=
  fun _ _ => (K.wire_sound r ..).mpr

/-- An injective map is QI if every cochain closed modulo its image
has a primitive modulo its image. -/
private theorem criterion {A B : DG} {f : A.Hom B}
    (inj : Function.Injective f)
    (h : ∀ x y, f x = B.d y → ∃ z w, f z = y - B.d w) :
    f.QI := by
  have lift (x y) (e : f x = B.d y) : ∃ z, A.d z = x ∧ B.Boundary (y - f z) := by
    obtain ⟨z,w,k⟩ := h x y e
    refine ⟨z,inj ?_,w,?_⟩
    · rw [← DG.Hom.d_apply₀,k,map_sub,DG.d_d,sub_zero,e]
    · rw [k,sub_sub_cancel]
  rw [DG.Hom.qi_iff,DG.Hom.H_injective_iff,DG.Hom.H_surjective_iff]
  exact ⟨fun x _ ⟨y,e⟩ => let ⟨_,a,_⟩ := lift x y e.symm; ⟨_,a⟩,
    fun y hy => lift 0 y (by rw [map_zero,hy.eq])⟩

abbrev feed (p) := (K.sound r).subMap _ _ (K.sound_wire r p)

theorem feed_injective (p) : (K.feed r p).Injective :=
  fun x _ _ e => Subtype.ext (K.sound_injective r x (congrArg Subtype.val e))

theorem feed_qi [GoodBase R] (p) : (K.feed r p).QI := by
  intro x
  apply criterion (K.feed_injective r p x)
  rintro z ⟨y,hy⟩ e
  obtain ⟨a,⟨s,t⟩,rfl⟩ := (K.wire_sub r p).exists_germ hy
  have k : K.sound r x z.val = K.spark r x ((K.air r).d a) := by
    rw [spark, ← d_spark s.above]
    exact congrArg Subtype.val e
  obtain ⟨b,sb,tb,f⟩ := (K.whorl r x).sweep p a s t ((K.shines_iff r s.above.d).mpr ⟨_,k⟩)
  obtain ⟨c,g⟩ := (K.shines_iff r f.above).mp f
  refine ⟨⟨c,(K.sound_tail r f.above g).mpr (t.sub (tb.d sb.above))⟩,
    ⟨_,(K.spark_mem_wire r sb.above).mpr ⟨sb,tb⟩⟩,Subtype.ext ?_⟩
  rw [spark,spark_sub s.above sb.above.d,← d_spark sb.above] at g
  exact g

abbrev castAir := (K.air r).dRToJ (K.rise r)

theorem castAir_mem (a) :
    K.castAir r a ∈ (K.wire r p).Γ ↔ a ∈ K.directF r p := by
  rw [Sheaf.Sub.mem_Γ,K.mem_directF,← tall_all (j := K.rise r),and_comm,← forall_and]
  exact forall_congr' fun x => K.spark_mem_wire r ((K.air r).dR_above _ _ _)

/-- Ordinary smooth action preserves the smooth log step. -/
theorem action_wire (p x c) {a} (ha : a ∈ K.wire r p x) :
    K.jCup r x (K.jPlain r x c) a ∈ K.wire r p x := by
  obtain ⟨b,g,rfl⟩ := (K.dome r).exists_germ c
  obtain ⟨a,⟨s,t⟩,rfl⟩ := (K.wire_sub r p).exists_germ ha
  rw [K.jPlain_germ r g]
  change (K.air r).jCup _ x ((K.air r).spark _ _ _) ((K.air r).spark _ _ _) ∈ _
  rw [jCup_spark (K.above_float r g) s.above]
  exact (K.spark_mem_wire r (s.float_mul g).above).mpr ⟨s.float_mul g,t.mul_left _⟩

def wireAction (p) :
    (K.dome r).deRham.Pair (K.wire r p).sheaf (K.wire r p).sheaf :=
  ((K.jCup r).comp (K.jPlain r) (K.wire r p).ι).codRestrict _
    fun x c a => K.action_wire r p x c a.prop

theorem wireAction_one (p x a) :
    K.wireAction r p x ((K.dome r).germ x 1) a = a := by
  apply Subtype.ext
  change K.jCup r x (K.jPlain r x ((K.dome r).germ x 1)) a.val = _
  rw [K.jPlain_germ r (K.dome r).good_one,map_one]
  exact jCup_one_left ..

theorem wire_cup (p q) :
    (K.jCup r).Maps (K.wire r p) (K.wire r q) (K.wire r (p+q)) := by
  intro x a ha b hb
  obtain ⟨a,⟨s,t⟩,rfl⟩ := (K.wire_sub r p).exists_germ ha
  obtain ⟨b,⟨u,v⟩,rfl⟩ := (K.wire_sub r q).exists_germ hb
  change (K.air r).jCup _ x ((K.air r).spark _ _ _) ((K.air r).spark _ _ _) ∈ _
  rw [jCup_spark s.above u.above]
  exact (K.spark_mem_wire r (s.above.mul u.above)).mpr ⟨s.mul u,t.mul v⟩

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
