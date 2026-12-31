module

public import OAI.AlgebraicGeometry.Langlands.Betti.Glue

/-!
# Descent of forms along locally split covering families

Compatible families can be specified using plots of the members, checking
equality whenever their images agree as germs.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti
open Form Filter Topology

variable {X : Type} [TopologicalSpace X] [PlotSpace X]

lemma IsoAt.localSection {Y : Type} [TopologicalSpace Y] [PlotSpace Y] {f : X → Y}
    {x : X} (h : IsoAt f x) :
    ∃ g : Y → X, HoloAt g (f x) ∧ f ∘ g =ᶠ[𝓝 (f x)] id := by
  obtain ⟨e,hx,he⟩ := h
  rw [he.self_of_nhds]
  have hy := e.map_source hx
  have hg := e.holoAt_symm hy
  refine ⟨_,hg, ?_⟩
  have he' : f =ᶠ[𝓝 (e.symm (e x))] e := by rw [e.left_inv hx]; exact he
  filter_upwards [hg.continuousAt.eventually he', e.open_target.mem_nhds hy]
    with y h hy using h.trans (e.right_inv hy)

variable {ι : Type*} {U : ι → Type} [∀ i, TopologicalSpace (U i)] [∀ i, PlotSpace (U i)]
  (f : ∀ i, U i → X)

structure SplitCover : Prop where
  holo (i) : Holo (f i)
  split (x : X) : ∃ (i : ι) (g : X → U i), HoloAt g x ∧ f i ∘ g =ᶠ[𝓝 x] id

namespace SplitCover

def Matching (a : ∀ i, Form (U i)) : Prop :=
  ∀ ⦃i j n⦄ ⦃p : V n → U i⦄ ⦃q : V n → U j⦄ ⦃z⦄, Plot p z → Plot q z →
    f i ∘ p =ᶠ[𝓝 z] f j ∘ q → (a i).ev p z = (a j).ev q z

variable {f} (h : SplitCover f)

lemma of_localIso (hf : ∀ i, LocalIso (f i)) (hc : ∀ x, ∃ i, x ∈ Set.range (f i)) :
    SplitCover f where
  holo i := (hf i).holo
  split x := by
    obtain ⟨i,y,rfl⟩ := hc x
    exact ⟨i,(hf i).isoAt.localSection⟩

include h in
lemma lift {n} {p : V n → X} {z} (hp : Plot p z) :
    ∃ i q, Plot q z ∧ f i ∘ q =ᶠ[𝓝 z] p := by
  obtain ⟨i,g,hg,e⟩ := h.split (p z)
  exact ⟨i,_,hg.plot hp,hp.continuousAt.eventually e⟩

lemma ext {a b : Form X} (e : ∀ i, pull (h.holo i) a = pull (h.holo i) b) :
    a = b := by
  refine Form.ext ?_
  intro n p z hp
  obtain ⟨i,q,hq,g⟩ := h.lift hp
  rw [a.ev_congr hp g.symm, b.ev_congr hp g.symm,
    ← ev_pull (h.holo i) _ hq, ← ev_pull (h.holo i) _ hq, e]


lemma band_iff {P : ℕ → ℕ → Prop} {a : Form X} :
    a ∈ band X P ↔ ∀ i, pull (h.holo i) a ∈ band (U i) P := by
  refine ⟨fun ha _ => pull_mem_band _ ha, fun he => mem_band.mpr ?_⟩
  intro n p z hp
  obtain ⟨i,q,hq,g⟩ := h.lift hp
  rw [a.ev_congr hp g.symm, ← ev_pull (h.holo i) _ hq]
  exact mem_band.mp (he i) hq

lemma pull_matching (a : Form X) : Matching f (fun i => pull (h.holo i) a) := by
  intro i j n p q z hp hq e
  rw [ev_pull _ _ hp, ev_pull _ _ hq]
  exact a.ev_congr ((h.holo i).plot hp) e

lemma glue {a} (ha : Matching f a) :
    ∃ b, ∀ i, pull (h.holo i) b = a i := by
  choose i g hg he using h.split
  choose s hs ho hm using fun x => mem_nhds_iff.mp
    (show _ ∈ 𝓝 x from (hg x).eventually.and (eventually_eventually_nhds.mpr (he x)))
  let r (x) := Raw.pull (g x) (a (i x)).raw
  have reg (x y) (hy : y ∈ s x) : (r x).Regular y :=
    (Form.regular ..).pull (hs x hy).1
  have compat (x y z) (hx : z ∈ s x) (hy : z ∈ s y) : Raw.Agree (r x) (r y) z := by
    rintro n p w rfl hp
    have ex : f (i x) ∘ g x =ᶠ[𝓝 (p w)] id := (hs x hx).2
    have ey : f (i y) ∘ g y =ᶠ[𝓝 (p w)] id := (hs y hy).2
    exact ha ((hs x hx).1.plot hp) ((hs y hy).1.plot hp)
      (hp.continuousAt.eventually (ex.trans ey.symm))

  obtain ⟨b,hb⟩ := Raw.glue r ho (fun x => ⟨x,hm x⟩) reg compat
  refine ⟨b,fun j => Form.ext ?_⟩
  intro n p z hp
  rw [ev_pull _ _ hp]
  have hq := (h.holo j).plot hp
  let x := (f j ∘ p) z
  exact (hb x x (hm x) rfl hq).trans
    (ha ((hg x).plot hq) hp (hq.continuousAt.eventually (he x)))

lemma glue_unique {a} (ha : Matching f a) :
    ∃! b, ∀ i, pull (h.holo i) b = a i := by
  obtain ⟨b,hb⟩ := h.glue ha
  exact ⟨b,hb,fun _ he => h.ext (fun i => (he i).trans (hb i).symm)⟩

end SplitCover

structure SplitPieces : Prop extends SplitCover f where
  unique {i j} (x : U i) (y : U j) : f i x = f j y → i = j
  inj (i) : Function.Injective (f i)

variable {f}

lemma SplitPieces.matching (h : SplitPieces f) (a : ∀ i, Form (U i)) :
    SplitCover.Matching f a := by
  intro i j n p q z hp hq e
  obtain rfl := h.unique _ _ e.self_of_nhds
  exact (a i).ev_congr hp (e.mono fun _ h' => h.inj i h')

lemma SplitPieces.exists_pull (h : SplitPieces f) (a : ∀ i, Form (U i)) :
    ∃ b, ∀ i, pull (h.holo i) b = a i :=
  h.glue (h.matching a)

end OAI.AlgebraicGeometry.Langlands.Betti
