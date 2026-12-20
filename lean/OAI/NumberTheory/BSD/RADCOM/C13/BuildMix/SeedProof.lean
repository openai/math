module
public import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Seed
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-!
# Seeding Mix with realizations of aligned vectors

Choose a quartet in the spectrum on each axis, then on all lanes
take the corresponding quartet reindexed (with a fresh tag).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {T : Tower} {W : Coh} {a : ℕ}

section
variable [W.Strict]

private def tagged (F : Pen T W.C) (t : ℝ) : Pen T W.C :=
  F.relabel (fun u => (F.obj u).enter t)

private lemma tagged_iso (F : Pen T W.C) (t : ℝ) (D) :
    F.IsoOn (tagged F t) (fun u => (F.obj u).enter t) D :=
  Pen.isoOn_relabel F (fun _ _ => Ob.src_enter ..) fun _ _ => Ob.iso_enter ..

private lemma tagged_ren (F : Pen T W.C) (t : ℝ) (s) (f) :
    (tagged F t).ren s f = tagged (F.ren s f) t := rfl

private lemma tagged_obj (F : Pen T W.C) (t : ℝ) (u) :
    (tagged F t).obj u = (F.obj u).tag t :=
  Ob.tgt_enter ..

private lemma tagged_shows [T.Laws] [W.C.Linear KB] {S : C12.Spectrum T W a} [S.Laws]
    {F v} (h : S.Shows F v) (t : ℝ) :
    S.Shows (tagged F t) v := by
  have i := tagged_iso F t F.dom
  have fam := h.family
  apply h.iso (tagged_iso F t _) _ rfl
  refine ⟨i.symm.ex_congr fam.ex rfl rfl, i.symm.linear fam.linear (by rfl), ?_, fam.dom⟩
  intro u hu
  rw [tagged_obj]
  exact (fam.bun hu).of_iso (Ob.enter_on ..) (Ob.iso_enter ..)
end

/-- Rename twice or once, with matching on support. -/
private lemma rename_eq [T.Laws] {s : Finset ℕ} (F : Pen T W.C)
    (t : Finset ℕ) {f g k : ℕ → ℕ}
    (hf : ∀ i ∈ s, color (f i) = color i)
    (hg : ∀ i ∈ s, color (g (f i)) = color (f i))
    (he : Set.EqOn (g ∘ f) k s) :
    ((F.ren t g).ren s f).EqOn (F.ren s k) (Pen.all s) where
  obj {u} hu := by
    have hu' : u.On s := HMat.Width.on hu
    rw [Pen.ren_obj, Pen.ren_obj, Pen.ren_obj, HMat.ren_ren, hu'.ren_congr he]
  map {u v x} hu hv hx := by
    have hu' : u.On s := HMat.Width.on hu
    have hv' : v.On s := HMat.Width.on hv
    rw [Pen.ren_map, Pen.ren_map, Pen.ren_map,
      HMat.ren_ren, hu'.ren_congr he, HMat.ren_ren, hv'.ren_congr he,
      T.ren_ren_on hx (hv'.sub hu') hf hg, T.ren_congr hx (hv'.sub hu') he]

private lemma mem_single_lane {l : Lane a} {i : ℕ} (h : i ∈ μsupp {l}) :
    ∃ j, μ l j = i := by
  simpa [mem_μsupp] using h

private def reindex (l : Lane a) : ℕ → ℕ :=
  Function.extend (μ l) (μ (l.1, 0)) id

private lemma reindex_μ (l : Lane a) (j) :
    reindex l (μ l j) = μ (l.1, 0) j :=
  (μ_injective l).extend_apply _ _ _

private def raw (F : Fin a → Pen T W.C) (l : Lane a) :=
  (F l.1).ren (μsupp {l}) (reindex l)

private lemma raw_shows [W.C.Linear KB] {S : C12.Spectrum T W a} [S.Laws]
    {F : Fin a → Pen T W.C} (hF : ∀ i, S.Shows (F i) (row a))
    (hs : ∀ i, (F i).supp = μsupp {(i,0)}) (l : Lane a) :
    S.Shows (raw F l) (row a) := by
  have hmem : ∀ i ∈ μsupp {l}, reindex l i ∈ (F l.1).supp := by
    intro i hi
    obtain ⟨j,rfl⟩ := mem_single_lane hi
    rw [hs, reindex_μ]
    simp
  apply ((hF l.1).ren (fun _ => color_μsupp) hmem).congr
  intro i hi
  obtain ⟨j,rfl⟩ := mem_single_lane hi
  rw [Function.comp_apply, reindex_μ, row_μ, row_μ]

private lemma raw_copies [T.Laws] (F : Fin a → Pen T W.C) :
    LaneCopies (raw F) := by
  intro l m e f hf
  suffices ((raw F m).ren (μsupp {l}) f).EqOn (raw F l) (Pen.all (μsupp {l})) from
    ⟨_, this.symm.isoOn⟩
  unfold raw
  rw [e]
  apply rename_eq
  · intro i hi
    obtain ⟨j,rfl⟩ := mem_single_lane hi
    rw [hf, color_μ, color_μ]
  · intro i hi
    obtain ⟨j,rfl⟩ := mem_single_lane hi
    rw [hf, reindex_μ, color_μ, color_μ]
  intro i hi
  obtain ⟨j,rfl⟩ := mem_single_lane hi
  rw [Function.comp_apply, hf, reindex_μ, reindex_μ, e]

private lemma tagged_copies [W.Strict] {A : Lane a → Pen T W.C}
    (h : LaneCopies A) (t : Lane a → ℝ) :
    LaneCopies fun l => tagged (A l) (t l) := by
  intro l m e f hf
  obtain ⟨g, hg⟩ := h e hf
  rw [tagged_ren]
  exact ⟨_, (tagged_iso ..).symm.trans (hg.trans (tagged_iso ..))⟩

public theorem seedService : SeedService where
  exists_seed {T W a} _ _ _ S _ := by
    choose F hF hs using fun i : Fin a =>
      S.exists_shows (s := μsupp {(i,0)}) (fun _ => color_μsupp) (row a)
    let t : Lane a → ℝ := fun l => μ l 0
    let A := fun l => tagged (raw F l) (t l)
    have h (l) : S.Shows (A l) (row a) := tagged_shows (raw_shows hF hs l) _
    have fam l := (h l).family
    refine ⟨A, {
      supp := fun _ => rfl
      dom := fun l => (fam l).dom
      ex := fun l => (fam l).ex
      linear := fun l => (fam l).linear
      bundle := fun l => (fam l).bun
      colors := ?_
    }, tagged_copies (raw_copies F) t, h⟩
    intro l u _
    dsimp only [A]
    rw [tagged_obj]
    exact Ob.Colors.tag _ ⟨μ l 0, by simp, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Mix
