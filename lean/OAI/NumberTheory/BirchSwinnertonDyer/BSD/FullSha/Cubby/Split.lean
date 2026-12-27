module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cubby.Tiles

/-!
# Link splitting

The cubby separation index (`total`) is universal for a family
of generators `z σ` from the tape, factoring through the respective
branches, summing to zero.

`sum_bill`: the sum over any subset of branches vanishes after
paying the bill vs. the complement. Applied to singletons, this
shows the entire index is killed by the post-depth budget.

Thus it splits as direct sum of reductions (`Stage.file`).
On each reduction all orbit sums vanish (the corresponding bill
is coprime to the charge there), giving a further splitting into
the orbits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open P2 P2.H SharedCat
open Classical

variable {k : Knob} {s : Stage k} {K₀ K L : Level}
variable {h : K₀ ≤ K} {h' : K ≤ L}
variable {A : Arith}


namespace Cubby

variable (c : Cubby s h) (T : Tape A) {Y : A.C}

open Subobject

def z (σ : Branch h) : T.obj c.w ⟶ c.total T :=
  c.fork T σ ≫ (c.part T).ι σ ≫ c.vent T

lemma z_kernel (σ) :
    kernelSubobject (c.fork T σ) ≤ kernelSubobject (c.z T σ) := by
  rw [z, kernel_comp]
  exact kernel_le_pull ..

lemma z_ext {f g : c.total T ⟶ Y} (he : ∀ σ, c.z T σ ≫ f = c.z T σ ≫ g) :
    f = g := by
  rw [← cancel_epi (c.vent T)]
  refine (c.part T).ι_ext fun σ => ?_
  rw [← cancel_epi (c.fork T σ)]
  simpa [z] using he σ

section Universal
variable [T.Base]

private lemma z_sum_aux (f : c.sep T ⟶ Y) :
    ∑ σ, c.fork T σ ≫ (c.part T).ι σ ≫ f = c.π T ≫ c.diag T ≫ f := by
  simp_rw [← π_proj, ← diag_π, Category.assoc, ← Preadditive.comp_sum]
  simp_rw [← Category.assoc, ← Preadditive.sum_comp]
  rw [(c.part T).total (by simp), Category.id_comp]

lemma z_sum : ∑ σ, c.z T σ = 0 := by
  simp [z,z_sum_aux,diag_vent]

/-- Universal property. -/
lemma send (f : Branch h → (T.obj c.w ⟶ Y))
    (hk : ∀ σ, kernelSubobject (c.fork T σ) ≤ kernelSubobject (f σ))
    (hs : ∑ σ, f σ = 0) :
    ∃ g, ∀ σ, c.z T σ ≫ g = f σ := by
  have hn σ : kernel.ι (c.fork T σ) ≫ f σ = 0 := by
    rw [← image_le_kernel_iff, imageSubobject_mono]
    exact hk σ
  let F := (c.part T).desc fun σ => Abelian.epiDesc _ _ (hn σ)
  have hp σ : c.fork T σ ≫ (c.part T).ι σ ≫ F = f σ := by simp [F]
  have hz : c.diag T ≫ F = 0 := by
    rw [← cancel_epi (c.π T), comp_zero, ← z_sum_aux]
    simpa only [hp]
  let g : c.total T ⟶ Y := cokernel.desc _ F hz
  have hF : c.vent T ≫ g = F := cokernel.π_desc ..
  exact ⟨g, fun σ => by simp [z, hF, hp]⟩

/-- Detect the σ-generator by mapping to a two-branch quotient. -/
lemma z_detect (σ τ : Branch h) (hne : σ ≠ τ) :
    kernelSubobject (c.z T σ) ≤
      kernelSubobject (c.fork T σ) ⊔ kernelSubobject (c.fork T τ) := by
  let q := kernelSubobject (c.fork T σ) ⊔ kernelSubobject (c.fork T τ)
  let f (i : Branch h) := (if i = σ then q.proj else 0) - (if i = τ then q.proj else 0)
  have hk i : kernelSubobject (c.fork T i) ≤ kernelSubobject (f i) := by
    rw [← pull_bot (f i)]
    by_cases hs : i = σ
    · rw [hs, show f σ = q.proj by simp [f,hne], pull_proj_bot]
      exact le_sup_left
    by_cases ht : i = τ
    · rw [ht, show f τ = -q.proj by simp [f,hne.symm], pull_neg, pull_proj_bot]
      exact le_sup_right
    simp [f,hs,ht]
  obtain ⟨g,hg⟩ := c.send T f hk (by simp [f,Finset.sum_sub_distrib])
  change _ ≤ q
  rw [← pull_proj_bot q, ← show c.z T σ ≫ g = q.proj by simp [hg,f,hne], pull_comp]
  exact kernel_le_pull ..

private lemma sum_bin (a : Finset (Branch h)) :
    c.bin T a ≤ kernelSubobject (∑ σ ∈ a, c.z T σ) := by
  rw [le_kernel_iff, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun σ hs => ?_
  rw [← le_kernel_iff]
  apply le_trans _ (c.z_kernel T σ)
  rw [← bin_singleton]
  exact c.bin_anti T (Finset.singleton_subset_iff.mpr hs)

end Universal

private lemma span_z :
    (Finset.univ.sup fun σ => imageSubobject (c.z T σ)) = ⊤ := by
  let s' := Finset.univ.sup fun σ => imageSubobject (c.z T σ)
  have he : s'.proj = 0 := by
    refine c.z_ext T (fun σ => ?_)
    rw [comp_zero, ← image_le_kernel_iff, ← pull_bot, pull_proj_bot]
    exact Finset.le_sup (f := fun σ => imageSubobject (c.z T σ)) (Finset.mem_univ σ)
  change s' = ⊤
  rw [← pull_proj_bot s', he, pull_zero]

variable [Shifts A]

/-- Split data, before checking pair speed. -/
structure Slots (h' : K ≤ L) where
  obj : Link h h' → A.C
  part : Parts obj (c.total T)
  kill (l : Link h h') : (l.depth s A).Kills (obj l)
  off (l : Link h h') (σ) : σ ∉ l.cell → c.z T σ ≫ part.π l = 0

variable [H.Good A] [T.Good] [T.Detection]

lemma sum_bill (a : Finset (Branch h)) :
    (s.bill A a aᶜ).down (T.obj c.w) ≤ kernelSubobject (∑ σ ∈ a, c.z T σ) := by
  refine (c.partition T a).trans (sup_le (c.sum_bin T a) ?_)
  have he : ∑ σ ∈ a, c.z T σ = -(∑ σ ∈ aᶜ, c.z T σ) :=
    eq_neg_of_add_eq_zero_left ((a.sum_add_sum_compl _).trans (c.z_sum T))
  rw [he, ← pull_bot,pull_neg,pull_bot]
  exact c.sum_bin T _

private lemma killed (h' : K ≤ L) :
    (s.postDepth A K L).Kills (c.total T) := by
  rw [Depth.kills_iff_down, ← Depth.onSub_top, ← c.span_z T]
  refine Finset.sup_induction (p := fun S => (s.postDepth A K L).onSub S = ⊥)
    (Depth.onSub_bot _) (fun _ ha _ hb => by rw [Depth.onSub_sup,ha,hb,sup_idem]) (fun σ _ => ?_)
  rw [Depth.onSub_image,image_eq_bot_iff, ← image_le_kernel_iff]
  apply (Depth.down_mono (s.bill_le A σ h' ({σ}ᶜ)) _).trans
  simpa only [Finset.sum_singleton] using c.sum_bill T {σ}

variable (u : posts K L)

private abbrev shard := s.tray A u (c.total T)

private abbrev zU (σ : Branch h) : T.obj c.w ⟶ c.shard T u :=
  c.z T σ ≫ s.read A u _

omit [H.Good A] [T.Good] [T.Detection] in
private lemma zU_ext {f g : c.shard T u ⟶ Y}
    (he : ∀ σ, c.zU T u σ ≫ f = c.zU T u σ ≫ g) : f = g := by
  rw [← cancel_epi (s.read A u (c.total T))]
  refine c.z_ext T (fun σ => ?_)
  simpa only [zU,Category.assoc] using he σ

omit [H.Good A] [T.Good] [T.Detection] in
private lemma to_shard (f : Y ⟶ c.shard T u) :
    (s.charge A u).tr Y ≫ f = 0 := by
  have hz : (s.charge A u).tr (c.shard T u) = 0 := (s.charge A u).kills_red _
  rw [Depth.naturality, hz, comp_zero]

private lemma orbit_vanish (o : LinkSet h h' u.val) :
    ∑ σ ∈ o.val, c.zU T u σ = 0 := by
  unfold zU
  rw [← Preadditive.sum_comp, ← kernel_eq_top_iff, ← top_le_iff,
    ← (s.bill_coprime A u o).down_sup]
  refine sup_le (image_le_kernel_iff.mpr (c.to_shard T u _)) ((c.sum_bill T o.val).trans ?_)
  rw [kernel_comp]
  exact kernel_le_pull ..

private lemma projector (o : LinkSet h h' u.val) :
    ∃ P : c.shard T u ⟶ c.shard T u,
      ∀ σ, c.zU T u σ ≫ P = if σ ∈ o.val then c.zU T u σ else 0 := by
  let f σ := if σ ∈ o.val then c.zU T u σ else 0
  have hk σ : kernelSubobject (c.fork T σ) ≤ kernelSubobject (f σ) := by
    dsimp only [f]
    split
    · rw [kernel_comp]
      exact (c.z_kernel T σ).trans (kernel_le_pull ..)
    · rw [← pull_bot (0 : _ ⟶ _), pull_zero]
      exact le_top
  have hz : ∑ σ, f σ = 0 := by simpa [f,← Finset.sum_filter] using c.orbit_vanish T u o
  obtain ⟨g,hg⟩ := c.send T f hk hz
  exact ⟨(s.charge A u).desc g (c.to_shard T u _), fun σ => by simpa [zU] using hg σ⟩

private lemma split_shard (h' : K ≤ L) :
    ∃ (X : LinkSet h h' u.val → A.C) (q : Parts X (c.shard T u)),
      (∀ o, (s.charge A u).Kills (X o)) ∧
      (∀ o σ, σ ∉ o.val → c.zU T u σ ≫ q.π o = 0) := by
  choose P hp using fun o : LinkSet h h' u.val => c.projector T u o
  have eqn {o σ} (hs : σ ∈ o.val) : c.zU T u σ ≫ P o = c.zU T u σ := by
    rw [hp, _root_.ite_eq_left hs]
  have idem o : P o ≫ P o = P o := by
    refine c.zU_ext T u fun σ => ?_
    rw [← Category.assoc, hp]
    split
    · exact eqn ‹_›
    · rw [zero_comp]
  have orth {o p} (hne : o ≠ p) : P o ≫ P p = 0 := by
    refine c.zU_ext T u fun σ => ?_
    rw [comp_zero, ← Category.assoc, hp]
    split
    · rw [hp, _root_.ite_eq_right]
      exact fun ht => hne ((LinkSet.ofBranch_eq_iff.mpr ‹σ ∈ o.val›).symm.trans
        (LinkSet.ofBranch_eq_iff.mpr ht))
    · rw [zero_comp]
  have total : ∑ o, P o = 𝟙 _ := by
    refine c.zU_ext T u fun σ => ?_
    rw [Preadditive.comp_sum]
    simp_rw [hp, ← LinkSet.ofBranch_eq_iff]
    simp
  let q : Parts (fun o => image (P o)) (c.shard T u) := {
    ι o := image.ι (P o)
    π o := factorThruImage (P o)
    ι_π o := by
      rw [← cancel_epi (factorThruImage (P o)), ← cancel_mono (image.ι (P o))]
      simp [idem]
    ι_π_ne {o p} hn := by
      rw [← cancel_epi (factorThruImage (P o)), ← cancel_mono (image.ι (P p))]
      simp [orth hn]
    sum_id := ⟨Finset.univ, by simp only [image.fac,total]⟩
  }
  have hk : (s.charge A u).Kills (c.shard T u) := (s.charge A u).kills_red _
  refine ⟨_, q, fun _ => hk.of_mono (image.ι _), fun o σ hs => ?_⟩
  rw [← cancel_mono (image.ι (P o))]
  rw [Category.assoc, show q.π o = factorThruImage (P o) from rfl, image.fac, hp, _root_.ite_eq_right hs, zero_comp]

lemma split_total (h' : K ≤ L) : Nonempty (Slots c T h') := by
  choose X q kill off using fun u => c.split_shard T u h'
  let part := (s.file A _ (c.killed T h')).nest q
  refine ⟨⟨_,part,fun l => kill l.1 l.2, fun l σ hs => ?_⟩⟩
  dsimp only [part]
  rw [Parts.nest_π, Stage.file_π, ← Category.assoc]
  exact off l.1 l.2 σ hs

end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
