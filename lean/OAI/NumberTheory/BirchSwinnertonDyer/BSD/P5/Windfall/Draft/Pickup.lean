module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Movie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Peel
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Lamp

/-!
# Extraction to a recovery

Post splits at the starting length by concentration and negative
inertia. (Factor through the critical length, where we may use an
ordinary Betti isomorphism.)

A displayed arrow factors through the wire if its raw film lands
at the sensors: the condition on arrows into a split subobject
can be checked as an equation. Thus an exact raw reproducer
produces a recovery with its multiplier. Longer landing extensions
are necessarily its readouts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat
open Germ P3 P3.Odd

namespace Draft

variable {α : Type} {b : Budget α}
variable {C : Context} {P : Primary} {B : α → AxBlock ℝ Unit} {c : α → ℝ}
  (u : Draft C P b B () c)
  (l : Lens b)
  (s t : Cut (Ctrl b.loose.u ℝ))

variable {d : OTb b.loose Unit}

open QSlot Limits
open scoped Cut

private lemma lampCharge : Lamp b.loose u.X u.charge := by
  have le : u.valid.margin ≤ fun _ => u.charge := by
    intro j; cases j
    have he : u.valid.margin () = _ := WrdCtrl.tab_ins C.model.cost u.hc (.plus P) () ()
    rw [he, ite_eq_left rfl]
    exact u.hc.mult.monotone' (cost_le_gauge ..)
  exact ⟨C.model.isPMat u.valid,(C.model.frame u.valid).weaken le le⟩

variable {u l s t}

lemma Ready.split (r : u.Ready d s) (hw : Poly b.loose.u (u.ratio d)) :
    IsSplitMono (u.post d s) := by
  let t : Cut (Ctrl b.loose.u ℝ) :=
    ⟨d.width () + u.charge, add_nonneg r.nonneg u.charge_nonneg⟩
  have ht : t ≤ s := r.length
  have ratio : Poly b.loose.u (fun i => t.val i / Real.exp (c i)) := by
    refine (hw.add (Poly.const _ (gauge C P))).congr (fun i => ?_)
    dsimp only [Draft.ratio, t]
    rw [Ctrl.add_apply, add_div]
    simp [charge]
  have : IsSplitMono (u.post d t) := by
    have a := (lampCharge u).wire_mono (p := iarch () t) r.conc
      (by simp [t,iarch_eq])
    exact inferInstanceAs (IsSplitMono
      ((Γmap (π u.X [iarch () t])).app d ≫ ((Γiso (u.exitIso t ratio)).app d).hom))
  exact IsSplitMono.mk' ⟨u.tear d ht ≫ retraction (u.post d t), by
    rw [u.post_tear_assoc, IsSplitMono.id]⟩

private theorem fixSub {D : Type*} [Category* D] [Abelian D] {a b c : D}
    {u : a ⟶ c} {v : b ⟶ c}
    (h : imageSubobject u ≤ imageSubobject v) {p : c ⟶ c} (e : v ≫ p = v) :
    u ≫ p = u := by
  have z (x : D) (f : x ⟶ c) :
      imageSubobject f ≤ kernelSubobject (p - 𝟙 _) ↔ f ≫ p = f := by
    rw [Subobject.image_le_kernel_iff, Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
  exact (z ..).mp (h.trans ((z ..).mpr e))

private theorem fixRig {D : Type*} [Category* D] {R : Realization}
    {F : D ⥤ Ent R α} {a b c} (x : Rig F a) (y : Rig F b) (z : Rig F c)
    (inj : Function.Injective (x.ap z)) {f g}
    (h : ∀ k, imageSubobject (x.ap z f k) ≤ imageSubobject (y.ap z g k))
    {p} (e : g ≫ p = g) :
    f ≫ p = f := by
  apply inj
  rw [Rig.ap_comp _ z]
  have he : y.ap z g ≫ z.ap z p = y.ap z g := by rw [← Rig.ap_comp, e]
  exact funext fun k => fixSub (h k) (congrFun he k)

open Trial

abbrev sights (_u : Draft C P b B () c) (l : Lens b) (s) (i : α) :=
  (C.R.kit P).V ((B i).k ()) (l.sets i) (Real.exp (c i)) (l.left i) (l.right s i)

lemma frame_image (k : Sonde C.R b.loose B) :
    imageSubobject
      ((faded (u.wireRig l.d)).ap (u.sheetRig l s) (u.post l.d s) k) =
    u.sights l s k.i (k.p, k.n) := by
  rw [frame_post]
  refine (image_showWire C.R B u.word (l.aligned s) k).trans ?_
  simp only [sights, Realization.sheet, l.sit]
  rw [Real.log_exp]

def Lands (raw : u.shots l s ⟶ u.shots l t) : Prop :=
  ∀ i, (C.R.kit P).Sends (raw i) ⊤ (u.sights l t i)

lemma Lands.fix {raw : u.shots l s ⟶ u.shots l t} (h : Lands raw)
    {f} (hf : u.Shows l f raw)
    {p} (e : u.post l.d t ≫ p = u.post l.d t) :
    f ≫ p = f := by
  refine fixRig (u.sheetRig l s) (faded (u.wireRig l.d)) (u.sheetRig l t)
    ((u.sheet_repr l s).ap_injective (u.sheet_repr l t)) (fun k => ?_) e
  rw [hf.frame, frame_image]
  let k : Sonde C.R b.loose B := k
  have m := h k.i (k.p,k.n)
  rw [Pi.top_apply, Subobject.push_top] at m
  exact m

def Keeps (n : Toll b.loose) (raw : u.shots l s ⟶ u.shots l s) : Prop :=
  ∀ i, (C.R.kit P).Sends (u.scalarFilm l s n i - raw i) (u.sights l s i) ⊥

private theorem pair_eq {D E : Type*} [Category* D] [Category* E] {F : D ⥤ E}
    {a b c d} {x : Rig F a} {y : Rig F b} {z : Rig F c} {w : Rig F d}
    (inj : Function.Injective (x.ap z))
    {f g f' g' p q r s}
    (hp : x.ap y f = p) (hq : y.ap z g = q)
    (hr : x.ap w f' = r) (hs : w.ap z g' = s)
    (h : p ≫ q = r ≫ s) :
    f ≫ g = f' ≫ g' :=
  inj (by rw [Rig.ap_comp _ y, Rig.ap_comp _ w, hp,hq,hr,hs,h])

private theorem silenced {D E : Type*} [Category* D] [Category* E]
    [Preadditive D] [Abelian E] (F : D ⥤ E) [F.Additive]
    {a b : D} {c : E} {f g : a ⟶ b} {V}
    (j : c ⟶ F.obj a) (i : imageSubobject j = V)
    (h : Subobject.push (F.map (g - f)) V ≤ ⊥) :
    j ≫ F.map f = j ≫ F.map g := by
  rw [le_bot_iff, ← i, ← Subobject.image_comp, Subobject.image_eq_bot_iff,
    F.map_sub, Preadditive.comp_sub, sub_eq_zero] at h
  exact h.symm

lemma Keeps.play {n} {raw : u.shots l s ⟶ u.shots l s} (h : Keeps n raw) :
    let j := (faded (u.wireRig l.d)).ap (u.sheetRig l s) (u.post l.d s)
    j ≫ play raw = j ≫ play (u.scalarFilm l s n) := by
  intro j
  funext k
  let k : Sonde C.R b.loose B := k
  exact without_expected_type silenced ((C.R.kit P).see (k.p,k.n)) (a := u.shots l s k.i)
    (j k) (frame_image (u := u) (l := l) (s := s) k) (h k.i (k.p,k.n))

lemma Keeps.read {n} {raw : u.shots l s ⟶ u.shots l s} (h : Keeps n raw)
    {f} (hf : u.Shows l f raw) (r : Concentrated u.X l.d) :
    u.post l.d s ≫ f = u.post l.d s ≫ n.center.onObj.app _ := by
  have a : (faded (u.wireRig l.d)).Represented := u.wireRig_repr l.d r
  exact pair_eq (a.ap_injective (u.sheet_repr l s)) rfl hf.frame
    rfl (u.shows_scalar l n).frame h.play

def Preserves (n : Toll b.loose) (raw : u.shots l s ⟶ u.shots l s) : Prop :=
  ∀ t ≤ s, t.val ≤ l.d.width () →
    raw ≫ u.cutFilm l s t = u.scalarFilm l s n ≫ u.cutFilm l s t

lemma Preserves.tear {n} {raw : u.shots l s ⟶ u.shots l s} (h : Preserves n raw)
    {f} (hf : u.Shows l f raw) (e : t ≤ s) (hw : t.val ≤ l.d.width ()) :
    f ≫ u.tear l.d e = n.center.onObj.app _ ≫ u.tear l.d e := by
  refine pair_eq ((u.sheet_repr l s).ap_injective (u.sheet_repr l t))
    hf.frame (u.frame_tear l e)
    (u.shows_scalar l n).frame (u.frame_tear l e) ?_
  exact ((project C.R).map_comp raw _).symm.trans
    ((congrArg _ (h t e hw)).trans ((project C.R).map_comp _ _))

private theorem through_eq {D E : Type*} [Category* D] [Category* E] {F : D ⥤ E}
    {a b c} {x : Rig F a} {y : Rig F b} {z : Rig F c}
    (inj : Function.Injective (x.ap z)) {f g h p q r}
    (hp : x.ap y f = p) (hq : y.ap z g = q) (hr : x.ap z h = r)
    (e : p ≫ q = r) :
    f ≫ g = h :=
  inj (by rw [Rig.ap_comp _ y,hp,hq,hr,e])

lemma Shows.longer {raw : u.shots l s ⟶ u.shots l s}
    {later : u.shots l s ⟶ u.shots l t} (e : s ≤ t)
    {f g} (hf : u.Shows l f raw) (hg : u.Shows l g later)
    (short : later ≫ u.cutFilm l t s = raw) (lands : Lands later)
    [IsSplitMono (u.post l.d s)] :
    (f ≫ retraction (u.post l.d s)) ≫ u.post l.d t = g := by
  have eq : g ≫ u.tear l.d e = f :=
    through_eq ((u.sheet_repr l s).ap_injective (u.sheet_repr l s))
      hg.frame (u.frame_tear l e) hf.frame
      (((project C.R).map_comp later _).symm.trans (congrArg _ short))
  rw [← eq, Category.assoc, Category.assoc]
  exact lands.fix hg (by rw [u.post_tear_assoc, IsSplitMono.id_assoc])

structure Track (n : Toll b.loose) (raw : u.shots l s ⟶ u.shots l s) : Prop where
  lands : Lands raw
  keeps : Keeps n raw
  preserves : Preserves n raw

/-- Getting a recovery, telling what all longer extensions show. -/
lemma Ready.pickup (r : u.Ready l.d s) (hw : Poly b.loose.u (u.ratio l.d))
    {n} {raw : u.shots l s ⟶ u.shots l s} (h : Track n raw)
    (showing : ∃ f, u.Shows l f raw) :
    ∃ a : u.Recovery l.d s, a.n = n ∧
      (∀ t, s ≤ t → ∀ later : u.shots l s ⟶ u.shots l t,
        later ≫ u.cutFilm l t s = raw → Lands later → (∃ g, u.Shows l g later) →
        u.Shows l (a.get ≫ u.post l.d t) later) := by
  obtain ⟨f,hf⟩ := showing
  have := r.split hw
  have eq : f ≫ retraction (u.post l.d s) ≫ u.post l.d s = f :=
    h.lands.fix hf (IsSplitMono.id_assoc ..)
  refine ⟨⟨n,f ≫ retraction (u.post l.d s),?_,?_⟩,rfl,?_⟩
  · rw [← Category.assoc, h.keeps.read hf r.conc, Category.assoc, CatCenter.naturality_assoc,
      IsSplitMono.id, Category.comp_id]
  · intro t e hw
    rw [← u.post_tear l.d e, Category.assoc, reassoc_of% eq]
    exact h.preserves.tear hf e hw
  · rintro t e later short lands ⟨g,hg⟩
    exact (Shows.longer e hf hg short lands).symm ▸ hg

lemma reel_track {n : Toll b.loose} {raw : u.shots l s ⟶ u.shots l s} (m : α → ℕ)
    (amount : ∀ i, n.val i = (m i : ℤ)) (β : ℝ)
    (reel : ∀ i, (C.R.kit P).Reel ((B i).k ()) (l.sets i) (Real.exp (c i))
      (l.left i) (l.right s i) β (m i) (raw i)) :
    Track (n : Toll b.loose) raw := by
  have e (i) : u.scalarFilm l s n i = m i • 𝟙 _ := by
    rw [scalarFilm, amount, natCast_zsmul]
  refine ⟨fun i => (reel i).send, fun i => ?_, fun t _ hw => ?_⟩
  · rw [e]; exact (reel i).kill
  funext i
  have h : l.right t i ≤ (l.sets i).mass := by
    simpa only [l.width, le_sub_iff_add_le'] using! hw i
  change raw i ≫ _ = u.scalarFilm l s n i ≫ _
  rw [e, Preadditive.nsmul_comp, Category.id_comp]
  exact (reel i).pre' h

end Draft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
