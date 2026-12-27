module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.SlantSeq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops

/-!
# Sliding a cast across a family of correspondences

A cast is an extension of a unit object: it uses
a slant, a spark (an ordered product of two Betti classes),
and a map from the space in which the cup product lands.

We relate scaled sums on two sides by moving a family of
pullbacks across a cast.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

namespace Lantern

open CategoryTheory Plate Sing ProdCat Cord

variable {X Y : QP ℚ} {l : Lantern X} {m : Lantern Y}

/-- The square and the mass condition for sliding. -/
structure Glides (m : Lantern Y) (l : Lantern X) (f : Y ⟶ X) : Prop where
  mass : m.mass = l.mass
  square : m.slant ≫ᵈ Dia.ofHom (pm f f) = Dia.ofHom f ≫ᵈ l.slant

private lemma spark_pull {f : Y ⟶ X} (hf : Glides m l f) (a b) :
    (pm f f).B here ℚ (l.spark a b) = m.spark (f.B here ℚ a) (f.B here ℚ b) := by
  rw [spark, map_rat_smul, QP.Hom.B_bCup]
  rw [← DG.Hom.comp_apply, ← DG.Hom.comp_apply, ← QP.Hom.B_comp, ← QP.Hom.B_comp,
      pm_fst, pm_snd, QP.Hom.B_comp, QP.Hom.B_comp, spark, hf.mass]
  rfl

private lemma twisted (n) (f : Y ⟶ X) :
    (X.cordQ.twist n).HomQ (Y.cordQ.twist n) (f.B here ℚ).overQ :=
  (f.cord_bPull placeQ).twist n

private lemma shift (f : Y ⟶ X) (hf : Glides m l f) (hd : l.Dark) (hd' : m.Dark) (n) :
    (twisted n f).push (hd.slantSeq n).cls = (twisted n (pm f f)).pull (hd'.slantSeq n).cls := by
  have sq := hf.square
  let T := (Sing ℚ).pre (QP.ptFunctor here)
  refine Seq.naturality _ _ _ (((Dia.coneMap _ _ sq).cord_B placeQ).twist n) _ (fun _ x ↦ ?_) (fun _ y ↦ ?_)
  · have h := congrArg (fun p ↦ p.ev T x) (Dia.coneMap_π _ _ sq)
    simp only [Dia.Hom.ev_pre, Dia.Hom.ev_post] at h
    exact h
  · have h := congrArg (fun p ↦ p.ev T y) (Dia.ι_coneMap _ _ sq)
    simp only [Dia.Hom.ev_post] at h
    exact h

variable {ι : Type*} [Fintype ι]

private def agg (c : ι → ℚ) (f : ι → (Y ⟶ X)) :=
  ∑ i, c i • ((f i).B here ℚ).overQ

private lemma hom_agg (c : ι → ℚ) (f : ι → (Y ⟶ X)) (n) :
    (X.cordQ.twist n).HomQ (Y.cordQ.twist n) (agg c f) :=
  hom_sum_apply fun _ _ ↦ (twisted _ _).smul _

private lemma shift_family (c : ι → ℚ) (f : ι → (Y ⟶ X))
    (hf : ∀ i, Glides m l (f i))
    (hd : l.Dark) (hd' : m.Dark) (n) :
    (hom_agg c f n).push (hd.slantSeq n).cls =
      (hom_agg c (fun i ↦ pm (f i) (f i)) n).pull (hd'.slantSeq n).cls := by
  refine (Cord.Hom.push_sum_apply (fun i ↦ (twisted n (f i)).smul (c i)) Finset.univ _).trans ?_
  refine Eq.trans ?_ (Cord.Hom.pull_sum_apply
    (fun i ↦ (twisted n (pm (f i) (f i))).smul (c i)) Finset.univ _).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact ((twisted n (f i)).push_smul _ _).trans ((congrArg ((c i) • ·) (shift _ (hf i) hd hd' n)).trans
    ((twisted n (pm (f i) (f i))).pull_smul _ _).symm)

variable {n : ℤ} {V : Cord meshQ} {g : Y.B here ℚ →ₗ[ℚ] V.space}

def Yield (hd : m.Dark) (hg : (Y.cordQ.twist n).HomQ V g)
    (z : (Y ×ᶜ Y).B here ℚ) (ξ : (Cord.unit meshQ).Ext V) : Prop :=
  ∃ hz : (Cord.unit meshQ).HomQ ((Y ×ᶜ Y).cordQ.twist n)
      (LinearMap.toSpanSingleton ℚ _ z),
    ξ = hg.push (hz.pull (hd.slantSeq n).cls)

lemma Yield.unique {hd : m.Dark} {hg : (Y.cordQ.twist n).HomQ V g}
    {z ξ η} (h : Yield hd hg z ξ) (h' : Yield hd hg z η) :
    ξ = η := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := h'
  rfl

lemma Casts.yield {d a b} {ξ : (Cord.unit meshQ).Ext V}
    (h : l.Casts n d a b ξ)
    (hd' : m.Dark) (hg : (Y.cordQ.twist n).HomQ V g)
    (c : ι → ℚ) (f : ι → (Y ⟶ X)) (hf : ∀ i, Glides m l (f i))
    {r : ℚ} (he : ∀ x, (∑ i, c i • g ((f i).B here ℚ x)) = r • d x) :
    Yield hd' hg
      (∑ i, c i • m.spark ((f i).B here ℚ a) ((f i).B here ℚ b)) (r • ξ) := by
  obtain ⟨hd,ha,hu,rfl⟩ := h
  rw [← hu.push_smul, (hu.smul r).push_congr (hg.comp (hom_agg c f n)) (fun _ ↦ ?_),
    ← hg.push_push (hom_agg c f n), Cord.Hom.push_pull (hom_agg c f n) ha,
    shift_family c f hf hd hd' n, ha.pull_pull (hom_agg _ _ _)]
  · have hq :
        LinearMap.toSpanSingleton ℚ ((Y ×ᶜ Y).cordQ.twist n).space
          (∑ i, c i • m.spark ((f i).B here ℚ a) ((f i).B here ℚ b)) =
        agg c (fun i ↦ pm (f i) (f i)) ∘ₗ LinearMap.toSpanSingleton ℚ _ (l.spark a b) := by
      ext
      erw [LinearMap.toSpanSingleton_apply_one, LinearMap.comp_apply,
        LinearMap.toSpanSingleton_apply_one, agg, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (spark_pull (hf i) a b).symm
    rw [Yield,hq]
    exact ⟨_,rfl⟩
  · change r • d = g ∘ₗ agg c f
    ext
    simp [agg, he]

lemma spark_sum_l {I : Type*} (s : Finset I) (a : I → X.B here ℚ) (b) :
    l.spark (∑ i ∈ s, a i) b = ∑ i ∈ s, l.spark (a i) b :=
  map_sum (l.sparkLeft b) _ _

lemma spark_sum_r {I : Type*} (s : Finset I) (a) (b : I → X.B here ℚ) :
    l.spark a (∑ i ∈ s, b i) = ∑ i ∈ s, l.spark a (b i) := by
  simp only [spark, map_sum, Finset.smul_sum]

open Edge

lemma glides_family
    {D L t : ℕ} [NeZero D] [NeZero L]
    {A : Scene (X.pt here)} {B : Scene (Y.pt here)} {a : Book D t A} {b : Book L t B}
    {dx : Family X a} {dy : Family Y b}
    {f : Y ⟶ X} (hf : ∀ j, dy.turn j ≫ f = f ≫ dx.turn j) :
    Glides dy.lantern dx.lantern f := by
  refine ⟨rfl, ?_⟩
  rw [slant_eq_sum, slant_eq_sum, Dia.Hom.sum_post, Dia.Hom.post_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Dia.Hom.zsmul_post, Dia.Hom.post_zsmul, ← Dia.ofHom_comp, ← Dia.ofHom_comp]
  have e : dy.lantern.fork p ≫ pm f f = f ≫ dx.lantern.fork p := by
    simp [Lantern.fork, Family.spot_lantern, comp_fork, hf]
  rw [e]
  rfl

end Lantern

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
