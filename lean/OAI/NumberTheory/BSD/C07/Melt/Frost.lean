module

public import OAI.NumberTheory.BSD.C07.Melt.Garden
import OAI.NumberTheory.BSD.C07.Pair.BandStable

/-!
# Patch propagation

Closure and imaging of distributive-specializing lattices. Base case:
the box slots.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open HeckeWeil.AR Set

variable {L M : Type*} [RankLat L] [RankLat M]
    {s : Set L} {f : L → M} {x : L}

lemma Gen.of_image (bot : f ⊥ = ⊥) (top : f ⊤ = ⊤)
    (i : ∀ x y, Gen s x → Gen s y → f (x ⊓ y) = f x ⊓ f y)
    (u : ∀ x y, Gen s x → Gen s y → f (x ⊔ y) = f x ⊔ f y)
    {z : M} (hz : Gen (f '' s) z) :
    ∃ x, Gen s x ∧ f x = z := by
  induction hz with
  | bot => exact ⟨_,.bot,bot⟩
  | top => exact ⟨_,.top,top⟩
  | base h =>
    obtain ⟨_,hx,rfl⟩ := h
    exact ⟨_,.base hx,rfl⟩
  | inf _ _ ih jh =>
    obtain ⟨_,hx,rfl⟩ := ih
    obtain ⟨_,hy,rfl⟩ := jh
    exact ⟨_,.inf hx hy,i _ _ hx hy⟩
  | sup _ _ ih jh =>
    obtain ⟨_,hx,rfl⟩ := ih
    obtain ⟨_,hy,rfl⟩ := jh
    exact ⟨_,.sup hx hy,u _ _ hx hy⟩

lemma FlatSpec.transfer {r : ℝ} (h : FlatSpec f s) (k : Scales f r) :
    FlatSpec _root_.id (f '' s) := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro _ _ _ hx0 hy0 hz0
  have e : ∀ {a}, Gen (f '' s) a → ∃ x, Gen s x ∧ f x = a :=
    Gen.of_image k.bot k.top (fun _ _ => h.map_inf) (fun _ _ => h.map_sup)
  obtain ⟨_,hx,rfl⟩ := e hx0
  obtain ⟨_,hy,rfl⟩ := e hy0
  obtain ⟨_,hz,rfl⟩ := e hz0
  rw [← h.map_sup hy hz, ← h.map_inf hx (.sup hy hz), h.distrib hx hy hz,
    h.map_sup (.inf hx hy) (.inf hx hz), h.map_inf hx hy, h.map_inf hx hz]

lemma Gen.closure_hull (hx : Gen (closure (hull s : Set L)) x) :
    x ∈ closure (hull s : Set L) := by
  induction hx with
  | bot => exact subset_closure (mem_hull.mpr Gen.bot)
  | top => exact subset_closure (mem_hull.mpr Gen.top)
  | base h => exact h
  | inf _ _ ih jh =>
    exact map_mem_closure₂ continuous_inf ih jh (fun _ a _ b => Gen.inf a b)
  | sup _ _ ih jh =>
    exact map_mem_closure₂ continuous_sup ih jh (fun _ a _ b => Gen.sup a b)

lemma FlatSpec.finish (h : FlatSpec f s) (hf : Continuous f) :
    FlatSpec f (closure (hull s : Set L)) := by
  let t : Set L := hull s
  constructor
  · intro x y z hx hy hz
    exact Set.EqOn.closure (s := t ×ˢ (t ×ˢ t))
      (f := fun p => p.1 ⊓ (p.2.1 ⊔ p.2.2))
      (g := fun p => p.1 ⊓ p.2.1 ⊔ p.1 ⊓ p.2.2)
      (fun _ hmem => h.distrib hmem.1 hmem.2.1 hmem.2.2)
      (by fun_prop) (by fun_prop) (x := (x,y,z))
      (by rw [closure_prod_eq, closure_prod_eq]
          exact ⟨hx.closure_hull,hy.closure_hull,hz.closure_hull⟩)
  · intro x y hx hy
    exact eqOn_closure₂
      (f := fun x y => f (x ⊓ y)) (g := fun x y => f x ⊓ f y)
      (fun _ a _ b => h.map_inf a b)
      (by fun_prop) (by fun_prop)
      x hx.closure_hull y hy.closure_hull
  · intro x y hx hy
    exact eqOn_closure₂
      (f := fun x y => f (x ⊔ y)) (g := fun x y => f x ⊔ f y)
      (fun _ a _ b => h.map_sup a b)
      (by fun_prop) (by fun_prop)
      x hx.closure_hull y hy.closure_hull

lemma FlatSpec.preserves {c : Cell L} (h : FlatSpec f s)
    (y : Gen s c.yes) (n : Gen s c.no) (hx : Gen s x) : c.Preserves x := by
  unfold Cell.Preserves
  rw [← h.distrib hx y n, c.sup_eq_top, inf_top_eq]

variable {B : Box} {slot : Box → L} {slot' : Box → M} {r : ℝ}

private lemma Scales.freq (k : Scales f r) (box : BoxLaw B slot) (box' : BoxLaw B slot')
    (spec : ∀ b ≤ B, f (slot b) = slot' b) (t : ℝ) :
    f (freqCell B slot t).yes = (freqCell B slot' t).yes ∧
    f (freqCell B slot t).no = (freqCell B slot' t).no := by
  rcases freq_trichotomy B t with h | h | ⟨l,r',h,rfl⟩
  · simp [freqCell_of_le h, k.bot, k.top]
  · simp [freqCell_of_ge h, k.bot, k.top]
  · simp only [box.freqCell_yes h, box.freqCell_no h, box'.freqCell_yes h, box'.freqCell_no h]
    exact ⟨spec _ h.left_le, spec _ h.right_le⟩

lemma slot_flat (k : Scales f r) (box : BoxLaw B slot) (box' : BoxLaw B slot')
    (spec : ∀ b ≤ B, f (slot b) = slot' b) :
    FlatSpec f (slot '' Iic B) := by
  let t := range (fun x => (freqCell B slot x).yes) ∪
    range (fun x => (freqCell B slot x).no)
  have hbase : FlatSpec f (range (ageCut B slot)) := by
    refine .chain k.mono ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (le_total x y).imp (fun h => box.ageCut_mono h) (fun h => box.ageCut_mono h)
  have hfreq t := k.freq box box' spec t
  have hp (u : ℝ) : ∀ x ∈ range (ageCut B slot) ∪ t, (freqCell B slot u).Preserves x := by
    rintro _ (⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩)
    · exact (box.bandStable_ageCut _).preserves box u
    · exact (box.freqCell_comm ..).1
    · exact (box.freqCell_comm ..).2
  have h : FlatSpec f (range (ageCut B slot) ∪ t) := by
    apply hbase.cells k
    rintro _ (⟨u,rfl⟩ | ⟨u,rfl⟩)
    · exact ⟨_,_,rfl,(hfreq u).1,(hfreq u).2,hp u⟩
    · exact ⟨(freqCell B slot u)ᶜ, (freqCell B slot' u)ᶜ,
        rfl,(hfreq u).2,(hfreq u).1,fun _ hx => (hp u _ hx).compl⟩
  apply h.of_le
  intro x hx
  apply Gen.mpr_of_contains hx
  rintro _ ⟨b,hb,rfl⟩
  rw [box.slot_decomp hb]
  exact .inf (.inf (.base (.inl ⟨_,rfl⟩)) (.base (.inr (.inl ⟨_,rfl⟩))))
    (.base (.inr (.inr ⟨_,rfl⟩)))

end OAI.NumberTheory.BSD.C07.Trial
