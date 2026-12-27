module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Optic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Kernel

/-!
# Extraction from integral archimedean projectors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Germ
open P3 P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {P : Ctrl b.u Pole} {a : Ctrl b.u ℝ} {s m l : Cut (Ctrl b.u ℝ)}
variable {d : Baton w}

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {p : Boot C b B w}

section
variable {I : Type} {D : α → AxBlock ℝ I} {X Y : Seen R b D}
variable {u : Rig (saw R b D) X} {v : Rig (saw R b D) Y}

lemma faded_lift_iff {f} :
    (faded u).Lift (faded v) f ↔ ∃ g, u.Lift v g ∧ (scrub R b D).map g = f := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_, u.lift_ap v z, (Rig.ap_after _ _).symm⟩
  · rintro ⟨_,h,rfl⟩; exact h.after _

lemma of_scrub_lift (hu : u.Represented) (hv : v.Represented)
    {f : X ⟶ Y} (h : (faded u).Lift (faded v) ((scrub R b D).map f)) :
    u.Lift v f := by
  obtain ⟨g,hg,e⟩ := faded_lift_iff.mp h
  exact hg.congr (scrub_injective hu.sense hv.sense e)

end

lemma of_end {x : OTb b Unit} (sm : s ≤ m) (ml : m ≤ l)
    (mono : Mono (read R B w x l))
    (r : Pin R B w x l ⟶ Wire R B w x) (ret : read R B w x l ≫ r = 𝟙 _)
    (keep : r ≫ read R B w x s = snip R B w x (sm.trans ml))
    (tail : ∀ i, i ≫ snip R B w x ml = 𝟙 _ → snip R B w x ml ≫ i ≫ r = r)
    (comm : (r ≫ read R B w x l) ≫ d.onPin R B x l =
      d.onPin R B x l ≫ (r ≫ read R B w x l))
    (lift : (p.rig x l).Lift (p.rig x l) (r ≫ read R B w x l)) :
    Nonempty (Cert p d x s m l) := by
  have lse := p.lse_snip x ml
  have := lse.split
  obtain ⟨i,hi,e⟩ := lse.exists_sec
  refine of_retract sm ml (i ≫ r) ?_ ?_ ?_ (by rw [Category.assoc]; exact hi.comp lift)
  · rw [← read_snip R B w x ml, Category.assoc, tail i e, ret]
  · rw [Category.assoc, keep, ← snip_snip R B w x ml sm, reassoc_of% e]
  · rw [← cancel_epi (snip R B w x ml)]
    rw [← Category.assoc, tail i e, d.pin_assoc R B, tail i e,
      ← cancel_mono (read R B w x l), Category.assoc, Category.assoc,
      ← d.wire R B, ← Category.assoc, comm]

private lemma img_criterion {D : Type*} [Category* D] [Abelian D]
    {X Y Z T : D} {i : X ⟶ Z} {e : Y ⟶ Z}
    (h : imageSubobject i = imageSubobject e)
    {f g : Z ⟶ T} (eq : i ≫ f = i ≫ g) :
    e ≫ f = e ≫ g := by
  have H : (imageSubobject e).arrow ≫ f = (imageSubobject e).arrow ≫ g := by
    rw [← h, ← cancel_epi (factorThruImageSubobject i)]
    simpa
  rw [← imageSubobject_arrow_comp e, Category.assoc, Category.assoc, H]

omit [R.World] in
lemma ent_image_fix {X Y Z : Ent R α} {i : X ⟶ Z} {e : Y ⟶ Z}
    (h : ∀ k, imageSubobject (i k) = imageSubobject (e k))
    {f : Z ⟶ Z} (eq : i ≫ f = i) :
    e ≫ f = e := by
  refine Eq.trans ?_ (Category.comp_id _)
  have e' : i ≫ f = i ≫ 𝟙 _ := by simpa
  exact funext fun k => img_criterion (h k) (congrFun e' k)

lemma of_ent_image {I : Type} {D : α → AxBlock ℝ I} {X Y : Seen R b D} {Z : Ent R α}
    (hy : ∀ k, (reps _).essImage (Y k))
    {i : X ⟶ Y} (hi : IsSplitMono i)
    {e : (scrub R b D).obj Y ≅ Z}
    {f : Y ⟶ Y} {g : Z ⟶ Z}
    (eq : (scrub R b D).map f ≫ e.hom = e.hom ≫ g)
    (idem : g ≫ g = g)
    (range : ∀ k, imageSubobject (g k) =
      imageSubobject (((scrub R b D).map i ≫ e.hom) k)) :
    ∃ r, i ≫ r = 𝟙 _ ∧ r ≫ i = f := by
  let v := retraction i
  let F := scrub R b D
  have ed : (F.map i ≫ e.hom) ≫ g = _ := ent_image_fix range idem
  have iv : F.map i ≫ F.map v = 𝟙 _ := by rw [← F.map_comp, IsSplitMono.id, F.map_id]
  have ed' : g ≫ e.inv ≫ F.map v ≫ F.map i ≫ e.hom = g :=
    ent_image_fix (fun k => (range k).symm) (by
      rw [Category.assoc, e.hom_inv_id_assoc, reassoc_of% iv])
  refine ⟨f ≫ v,?_,?_⟩
  · have h : v ≫ i ≫ f = v ≫ i := by
      apply scrub_injective hy hy
      simp only [Functor.map_comp]
      rw [← cancel_mono e.hom, Category.assoc, Category.assoc, eq, ← Category.assoc (F.map i),
        ed, Category.assoc]

    have hf : i ≫ f = i := by
      rw [← Category.id_comp (i ≫ f), ← IsSplitMono.id i, Category.assoc, h,
        IsSplitMono.id_assoc]
    rw [← Category.assoc, hf, IsSplitMono.id]
  · apply scrub_injective hy hy
    have eq' : F.map f = e.hom ≫ g ≫ e.inv := by rw [← Category.assoc, ← eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Functor.map_comp, Functor.map_comp, ← cancel_mono e.hom,
      eq, eq', Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, ed']

section
variable {u v : Ctrl b.u ℝ}

lemma Boot.negative
    (hw : Fixed w) (p : Boot C b B w) (h : Aligned P u v l)
    (f : filmRaw R B w u v ⟶ filmRaw R B w u v)
    (supp : ∀ i, (f i).over (R.live (B i).s)) (good : R.plot.Good b (fun i => (f i).matrix)) :
    ∃ j, (p.rig (poleTw P) l).Lift (p.rig (poleTw P) l) j ∧
      (scrub R b B).map j ≫ (viewer R B w h).hom =
        (viewer R B w h).hom ≫ play f := by
  have e := p.lIso_viewer hw h
  obtain ⟨j,hj,eq⟩ := faded_lift_iff.mp (e.hom.comp ((lift_play hw hw supp good).comp e.inv))
  exact ⟨j,hj,by simp [eq]⟩

lemma Boot.projector
    (hw : Fixed w) (p : Boot C b B w) (h : Aligned P u v l)
    (mono : IsSplitMono (read R B w (poleTw P) l))
    (f : filmRaw R B w u v ⟶ filmRaw R B w u v)
    (supp : ∀ i, (f i).over (R.live (B i).s)) (good : R.plot.Good b (fun i => (f i).matrix))
    (idem : f ≫ f = f)
    (range : ∀ i q n, imageSubobject ((R.eye q n).map (f i)) =
      R.plate ((B i).k ()) (w i) (P i) (u i) (v i) q n) :
    ∃ r, read R B w (poleTw P) l ≫ r = 𝟙 _ ∧

      (p.rig (poleTw P) l).Lift (p.rig (poleTw P) l) (r ≫ read R B w (poleTw P) l) ∧
      (scrub R b B).map (r ≫ read R B w (poleTw P) l) ≫ (viewer R B w h).hom =
        (viewer R B w h).hom ≫ play f := by
  obtain ⟨j,hj,eq⟩ := p.negative hw h f supp good
  obtain ⟨r,ret,rfl⟩ := of_ent_image (pin_repr R B _ _ _) mono eq
    (((project R).map_comp f f).symm.trans (congrArg _ idem))
    (fun k => (range ..).trans (image_showWire R B w h k).symm)
  exact ⟨r,ret,hj,eq⟩

end

@[reassoc]
lemma play_comp {u v u' v' u'' v'' : Ctrl b.u ℝ}
    (f : filmRaw R B w u v ⟶ filmRaw R B w u' v')
    (g : filmRaw R B w u' v' ⟶ filmRaw R B w u'' v'') :
    play f ≫ play g = play (f ≫ g) :=
  ((project R).map_comp ..).symm

section
variable {u v₁ v₂ v : Ctrl b.u ℝ}

theorem develop (hw : Fixed w)
    (h : Aligned P u v l) (hs : Aligned P u v₁ s) (hm : Aligned P u v₂ m)
    (sm : s ≤ m) (ml : m ≤ l)
    (mono : IsSplitMono (read R B w (poleTw P) l))
    (f : filmRaw R B w u v ⟶ filmRaw R B w u v)
    (supp : ∀ i, (f i).over (R.live (B i).s)) (good : R.plot.Good b (fun i => (f i).matrix))
    (idem : f ≫ f = f)

    (range : ∀ i q n, imageSubobject ((R.eye q n).map (f i)) =
      R.plate ((B i).k ()) (w i) (P i) (u i) (v i) q n)
    (keep : f ≫ trimFilm R B w u v u v₁ = trimFilm R B w u v u v₁)
    (tail : trimFilm R B w u v u v₂ ≫ trimFilm R B w u v₂ u v ≫ f = f)
    (comm : f ≫ scoreFilm R B w u v d.δ = scoreFilm R B w u v d.δ ≫ f) :
    Nonempty (Cert p d (poleTw P) s m l) := by
  obtain ⟨r,ret,lift,eq⟩ := p.projector hw h mono f supp good idem range
  refine of_end sm ml inferInstance r ret ?_ ?_ ?_ lift
  · rw [← read_snip R B w (poleTw P) (sm.trans ml), ← Category.assoc]
    apply scrub_injective (pin_repr R B _ _ _) (pin_repr R B _ _ _)
    rw [Functor.map_comp, ← cancel_mono (viewer R B w hs).hom,
      Category.assoc, ← viewer_trim R B w h hs, reassoc_of% eq,
      play_comp, keep]
  · intro i hi
    rw [← cancel_mono (read R B w (poleTw P) l), Category.assoc, Category.assoc]
    apply scrub_injective (pin_repr R B _ _ _) (pin_repr R B _ _ _)
    have H : (viewer R B w h).hom ≫ play f =
        (scrub R b B).map (snip R B w (poleTw P) ml) ≫ (viewer R B w hm).hom ≫
          play (trimFilm R B w u v₂ u v ≫ f) := by
      rw [← viewer_trim_assoc R B w h hm, play_comp,tail]

    rw [Functor.map_comp, Functor.map_comp, ← cancel_mono (viewer R B w h).hom,
      Category.assoc, Category.assoc, eq, H,
      ← Functor.map_comp_assoc _ i, hi, CategoryTheory.Functor.map_id, Category.id_comp]
  · apply scrub_injective (pin_repr R B _ _ _) (pin_repr R B _ _ _)
    rw [Functor.map_comp, (scrub R b B).map_comp (d.onPin R B _ _),
      ← cancel_mono (viewer R B w h).hom, Category.assoc,
      ← viewer_score R B w h, reassoc_of% eq, Category.assoc,
      eq, ← viewer_score_assoc, play_comp, play_comp, comm]

end

/-! ## Using a low-primary projector -/

open Seed Odd

section
variable {X : Primary} {β K : ℝ}

lemma pack_keep (k : Pack R X β K) (r : Request β K)
    {t} (ht : t ≤ r.mass) :
    k.map r ≫ R.cropL r.x _ r.lo r.hi r.lo t =
      R.cropL r.x _ r.lo r.hi r.lo t := by
  rw [← R.cropL_comp (s' := r.lo) (t' := r.mass) (fun _ h => ⟨h.1.1,h.2.2.trans_le ht⟩)]
  exact (reassoc_of% k.pre r) _

end

open Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

lemma no_backdrop : (0 : Backdrop).pole = 0 := by
  change Pole.uniform 0 = _
  simp

lemma no_backdrop_mass : (0 : Backdrop).mass = 0 := by simp [Backdrop.mass,no_backdrop]

abbrev heftArch (h : Ctrl b.u ℝ) : Ctrl b.u Pole :=
  heftPole b.u (.infinite ()) h

lemma atDepth (h : Ctrl b.u ℝ) (i) :
    (0 : Backdrop).atDepth (-h i) = heftArch h i := by
  simp [Backdrop.atDepth,heftArch,heftPole_apply,no_backdrop]

/-- Light family admissible as seed requests. -/
structure Spool (b : Budget α) (B : α → AxBlock ℝ Unit)
    (β K : ℝ) (c : α → ℝ) (h v : Ctrl b.u ℝ) : Prop where
  light : b.Light
  spare : ∀ i, (B i).s.Nontrivial
  lin : Lin b.u c
  lo : ∀ i, β * exp (c i) ≤ h i
  hi : ∀ i, h i ≤ K * exp (c i)
  detect : ∀ i, β * exp (c i) ≤ v i

namespace Spool

variable {β K : ℝ} {c : α → ℝ} {h v : Ctrl b.u ℝ}
variable (r : Spool b B β K c h v)

def req (i : α) : Request β K where
  x := (B i).k ()
  y := ((r.spare i).exists_ne ((B i).k ())).choose
  ne := Ne.symm ((r.spare i).exists_ne _).choose_spec.2
  bg := 0
  a := exp (c i)
  pos := exp_pos _
  lo := -h i
  hi := v i
  dmin := by simpa [no_backdrop_mass] using r.lo i
  dmax := by simpa [no_backdrop_mass] using r.hi i
  detect := by simpa [no_backdrop_mass] using r.detect i

lemma live (R : Realization) (i) : (r.req i).live R ≤ R.live (B i).s :=
  R.live.mono (Set.pair_subset ((B i).mem ()) ((r.spare i).exists_ne _).choose_spec.1)

lemma budget : ((Budget.basic Request.key).comp r.req).Le b :=
  Request.budget r.req r.light r.lin.exp.moderate
    (by simpa only [exp_neg] using! r.lin.neg.exp.moderate)
    (Moderate.const b.u (0 : Backdrop).size) (-h).expLin.moderate v.expLin.moderate

lemma V (X : Primary) (i q n) :
    (r.req i).V R X q n =
      R.plate ((B i).k ()) (.ins (.plus X) () (c i)) (heftArch h i) (-h i) (v i) q n := by
  dsimp only [Request.V,Realization.sheet,req]
  rw [log_exp,atDepth]
end Spool

end BSD.P4.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
