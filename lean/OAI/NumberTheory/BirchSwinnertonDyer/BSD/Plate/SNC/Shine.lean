module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Lyric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHSTint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgebraicSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Holo

/-!
# Recognition of holomorphic logarithmic forms via skyline germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

open Stage Scene

abbrev lyrOpen :
    (K.Lyric r).Map (K.rise r) ((Boundary.none K.U).forms (.hol r)) :=
  (Boundary.none K.U).formsPull _ _ _ K.good.mapsTo

theorem sound_open :
    (K.jOpen r).comp (K.sound r) = (K.U.holSmooth r).comp (K.lyrOpen r) := by
  ext y a
  obtain ⟨a,h,rfl⟩ := K.exists_lyrGerm r a
  have k := (Boundary.none K.U).actsPull _ (.hol r) _ K.good.mapsTo
  exact (K.sound_open_germ r h).trans ((congrArg _ (k.germ h)).trans
    (K.U.holSmooth_germ r (k.valid h))).symm

abbrev Glow := (K.air r).Glow (K.rise r)
abbrev Tall := (K.air r).Tall (K.rise r)

theorem glow_glide {a} (h : K.Reads r a x) : K.Glow r x (K.glide r a) := by
  rw [K.glide_slice]
  have g : ∀ᶠ z in 𝓝 x, K.Reads r a z := h.eventually
  filter_upwards [((K.rise r).tendsto_up x).eventually g] with y hy
  exact (((Boundary.none K.U).actsPull _ _ _ K.good.mapsTo).valid hy).holo

/-- Recognized by a holomorphic logarithmic germ. -/
def Shines (x : K.X.space.pt r) (a : (K.air r).Form) : Prop :=
  ∃ b, K.Reads r b x ∧ K.Twins r x (K.glide r b) a

theorem shines_glide {b} (h : K.Reads r b x) : K.Shines r x (K.glide r b) :=
  ⟨_,h,.refl _⟩

theorem shines_zero (x) : K.Shines r x 0 :=
  map_zero (K.glide r) ▸ K.shines_glide r .zero

theorem shines_one (x) : K.Shines r x 1 :=
  map_one (K.glide r) ▸ K.shines_glide r .one

namespace Shines

variable {K r} {a b : (K.air r).Form} (h : K.Shines r x a)
include h

theorem glow : K.Glow r x a :=
  let ⟨_,ha,e⟩ := h; (K.glow_glide r ha).congr e

theorem above : K.Above r a x := h.glow.above

theorem congr (f : K.Twins r x a b) : K.Shines r x b :=
  let ⟨_,ha,e⟩ := h; ⟨_,ha,e.trans f⟩

theorem add (k : K.Shines r x b) : K.Shines r x (a + b) :=
  let ⟨_,ha,e⟩ := h; let ⟨_,hb,f⟩ := k
  ⟨_,ha.add hb,by rw [map_add]; exact e.add f⟩

theorem sub (k : K.Shines r x b) : K.Shines r x (a - b) :=
  let ⟨_,ha,e⟩ := h; let ⟨_,hb,f⟩ := k
  ⟨_,ha.sub hb,by rw [map_sub]; exact e.sub f⟩

theorem mul (k : K.Shines r x b) : K.Shines r x (a * b) :=
  let ⟨_,ha,e⟩ := h; let ⟨_,hb,f⟩ := k
  ⟨_,ha.mul hb,by rw [map_mul]; exact e.mul f⟩

theorem part (p) : K.Shines r x ((K.air r).part p a) :=
  let ⟨_,ha,e⟩ := h; ⟨_,ha.part p,by rw [K.glide_part]; exact e.part p⟩

theorem left (p) : K.Shines r x ((K.air r).left p a) :=
  (h.part p).congr (h.glow.left p).symm

theorem d : K.Shines r x ((K.air r).d a) :=
  let ⟨_,ha,e⟩ := h; ⟨_,ha.d,(K.d_glide r ha).symm.trans e.d⟩

omit h in
theorem sum {I : Type*} {s : Finset I} {a : I → (K.air r).Form}
    (k : ∀ i ∈ s, K.Shines r x (a i)) : K.Shines r x (∑ i ∈ s, a i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (K.shines_zero ..) k

end Shines

variable {a : (K.air r).Form}

theorem shines_iff (ha : K.Above r a x) :
    K.Shines r x a ↔ K.spark r x a ∈ range (K.sound r x) := by
  constructor
  · rintro ⟨b,h,e⟩; exact ⟨_, (K.sound_germ r h).trans e.spark⟩
  · rintro ⟨z,e⟩
    obtain ⟨b,h,rfl⟩ := K.exists_lyrGerm r z
    rw [K.sound_germ r h,spark_eq (K.above_glide r h) ha] at e
    exact ⟨_,h,e⟩

/-- Tail detected by high bidegree. -/
theorem sound_tail {z p} (ha : K.Above r a x)
    (ez : K.sound r x z = K.spark r x a) :
    z ∈ (K.Lyric r).tail p x ↔ K.Tall r x p a := by
  have h := (K.shines_iff r ha).mpr ⟨z,ez⟩
  rw [Tall,h.glow.tall_iff]
  change z ∈ ((K.Lyric r).stalk x).tail p ↔ _
  rw [← (K.sound r x).mem_tail_iff₀ (K.sound_injective r x),ez,DG.mem_tail]
  refine forall₂_congr fun i _ => ?_
  rw [part_spark ha,spark_zero (ha.part i)]

theorem sound_sep_first (z w) (e : K.sound r x z + K.jBar r x (K.sound r x w) = 0)
    (p : ℤ) (hp : p ≠ 0) :
    ((K.Lyric r).stalk x).part p z = 0 := by
  obtain ⟨a,ha,ea⟩ := Stage.exists_spark _ _ (K.sound r x z)
  obtain ⟨b,hb,eb⟩ := Stage.exists_spark _ _ (K.sound r x w)
  have ga := (K.shines_iff r ha).mpr ⟨_,ea.symm⟩
  have gb := (K.shines_iff r hb).mpr ⟨_,eb.symm⟩
  rw [← ea,← eb,jBar,jBar_spark hb,← spark_add ha hb.bar,spark_zero (ha.add hb.bar)] at e
  apply K.sound_injective r x
  rw [← DG.Hom.part_apply₀,map_zero,← ea,part_spark ha,spark_zero (ha.part p)]
  exact ga.glow.separate gb.glow e hp

theorem sound_sep {p z w} (hp : p ≠ 0)
    (hz : ((K.Lyric r).stalk x).Deg p z)
    (e : K.sound r x z + K.jBar r x (K.sound r x w) = 0) :
    z = 0 ∧ w = 0 := by
  have g := K.sound_sep_first r z w e p hp
  rw [hz.eq] at g
  rw [g,map_zero,zero_add] at e
  refine ⟨g,K.sound_injective r x ?_⟩
  rw [map_zero,← jBar_involutive _ _ _ (K.sound r x w)]
  rw [jBar] at e
  rw [e,map_zero]

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
