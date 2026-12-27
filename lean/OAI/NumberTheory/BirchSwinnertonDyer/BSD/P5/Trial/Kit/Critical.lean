module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Deal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Streaming an exact output to all durations

An exact reproducer longer than the critical endpoint implies that
a section reading through that endpoint has only one possible
continuation. Thus we can work with unrelated projector choices
at different sizes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial

open _root_.CategoryTheory CategoryTheory Real BSD.Bound BSD.SharedCat
open scoped ENNReal

namespace Kit
variable {C : Type*} [Category* C] [Preadditive C] {K : Kit C}

open CategoryTheory.Preadditive Limits

lemma Laws.supp_sub (law : K.Laws) {x y : K.Axis} {X Y : C} {f g : X ⟶ Y}
    (hf : K.Supp x y f) (hg : K.Supp x y g) : K.Supp x y (f - g) := by
  rw [sub_eq_add_neg]; exact law.supp_add hf (law.supp_neg hg)

def Separates (K : Kit C) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), K.Sends f ⊤ ⊥ → f = 0

/-- Always an exact integral projector. -/
def Always (K : Kit C) (β : ℝ) : Prop :=
  ∀ {x y}, K.Pair x y →
    ∀ {b a p z}, 0 < a → p ≤ K.mass b → K.mass b + β*a ≤ z →
      ∃ g, K.Reel x b a p z β 1 g ∧ K.Supp x y g

variable {β : ℝ}

lemma Always.mono (h : K.Always β) {β'} (le : β ≤ β') : K.Always β' := by
  intro _ _ pair _ _ _ _ ha w l
  obtain ⟨g,r,s⟩ := h pair ha w ((add_le_add le_rfl (mul_le_mul_of_nonneg_right le ha.le)).trans l)
  exact ⟨g,r.mono ha le,s⟩

lemma Reach.always [Price C] (h : K.Reach β id) (law : K.Laws) (hβ : 0 ≤ β) : K.Always β := by
  intro x y pair b a p z ha w l
  let q := min p (K.mass b - β*a)
  have hq : q ≤ p := min_le_left ..
  have lo : β * a ≤ K.mass b - q := by
    linarith [show q ≤ K.mass b - β*a from min_le_right ..]
  let s : K.Scene := ⟨x,y,b,a,q,z,pair,ha⟩
  let u : Unit → ℝ := fun _ => 0
  have ctl : K.Control u (fun _ => s) := by constructor <;> exact ExpLin.const ..
  let d := (K.mass b - q) / a
  obtain ⟨f,hf,-⟩ := h.family ctl (Poly.const _ d)
    (fun _ => ⟨lo,(div_mul_cancel₀ _ ha.ne').ge,l⟩)
  have late : p ≤ K.mass b + β*a := w.trans (le_add_of_nonneg_right (mul_nonneg hβ ha.le))
  exact ⟨_, (hf ()).1.trim law ha hq w (late.trans l) late,
    law.supp_comp (law.supp_crop pair ..) (law.supp_comp (hf ()).2 (law.supp_crop pair ..))⟩

variable {x : K.Axis} {b : K.Bg} {a p z t : ℝ} {n : ℕ} {g : K.L x p z ⟶ K.L x p z} {X : C}

lemma Reel.factor (r : K.Reel x b a p z β n g) (pt : p ≤ t)
    (l : K.mass b + β*a ≤ t) (tz : t ≤ z) :
    K.crop x p z p t ≫ K.crop x p t p z ≫ g = g := by
  simpa only [add_comp, Category.assoc, r.early' l, comp_zero, add_zero, Category.id_comp] using
    congrArg (· ≫ g) ((K.band x).cut pt tz)

/-- At one sensor where an arrow lands, a long projector extends from its shorter output. -/
lemma Reel.recover (r : K.Reel x b a p z β 1 g) (pt : p ≤ t)
    (l : K.mass b + β*a ≤ t) (tz : t ≤ z) {f : X ⟶ K.L x p z} (i : K.Sensor)
    (land : Subobject.push ((K.see i).map f) ⊤ ≤ K.V x b a p z i) :
    (K.see i).map (f ≫ K.crop x p z p t ≫ K.crop x p t p z ≫ g) = (K.see i).map f := by
  have s := (Subobject.push_mono _ land).trans (r.kill_one i)
  rw [← Subobject.push_comp, Subobject.push_top, ← Functor.map_comp, comp_sub, Category.comp_id,
    Pi.bot_apply, le_bot_iff, Subobject.image_eq_bot_iff, Functor.map_sub, sub_eq_zero] at s
  rw [r.factor pt l tz]
  exact s.symm

lemma Reel.fix (r : K.Reel x b a p z β n g) (sep : K.Separates) (pt : p ≤ t)
    (l : K.mass b + β*a ≤ t) (tz : t ≤ z) {f : X ⟶ K.L x p z}
    (land : K.Sends f ⊤ (K.V x b a p z)) :
    (f ≫ K.crop x p z p t) ≫ K.crop x p t p z ≫ g = n • f := by
  have s := sep _ (land.comp r.kill)
  rw [comp_sub, comp_nsmul, Category.comp_id, sub_eq_zero] at s
  rw [Category.assoc, r.factor pt l tz, ← s]

lemma Reel.retract (r : K.Reel x b a p z β 1 g) (law : K.Laws) (sep : K.Separates)
    (ha : 0 < a) (w : p ≤ K.mass b) (pt : p ≤ t) (l : K.mass b + β*a ≤ t) (tz : t ≤ z)
    {f : X ⟶ K.L x p t} (land : K.Sends f ⊤ (K.V x b a p t)) :
    (f ≫ K.crop x p t p z ≫ g) ≫ K.crop x p z p t = f := by
  have k : K.Sends (𝟙 _ - K.crop x p t p z ≫ g ≫ K.crop x p z p t) (K.V x b a p t) ⊥ := by
    have post := r.kill_one.comp (.bot (f := K.crop x p z p t) (T := ⊥))
    intro i
    rw [← law.shorten x ha w tz pt, ← Subobject.push_comp, ← Functor.map_comp,
      comp_sub, Category.comp_id, ← Category.assoc _ g, ← Category.assoc,
      r.factor pt l tz]
    simpa only [sub_comp, Category.id_comp] using post i
  have s := sep _ (land.comp k)
  rw [comp_sub, Category.comp_id, sub_eq_zero] at s
  simpa only [Category.assoc] using s.symm

lemma crop_self (K : Kit C) (x : K.Axis) (p t : ℝ) : K.crop x p t p t = 𝟙 _ := (K.band x).crop_id ..

/-- A stream into a band. -/
structure Stream (K : Kit C) (x y : K.Axis) (b : K.Bg) (a p : ℝ) {X : C}
    (F : ∀ t, X ⟶ K.L x p t) : Prop where
  short {t z : ℝ} (pt : p ≤ t) (tz : t ≤ z) : F z ≫ K.crop x p z p t = F t
  supp {t : ℝ} (pt : p ≤ t) : K.Supp x y (F t)
  lands {t : ℝ} (pt : p ≤ t) : K.Sends (F t) ⊤ (K.V x b a p t)

variable {y : K.Axis} {F : ∀ t, X ⟶ K.L x p t}

lemma Stream.via (s : K.Stream x y b a p F) (sep : K.Separates)
    (r : K.Reel x b a p z β n g) (pt : p ≤ t) (l : K.mass b + β*a ≤ t) (tz : t ≤ z) :
    n • F z = F t ≫ K.crop x p t p z ≫ g := by
  rw [← s.short pt tz]
  exact (r.fix sep pt l tz (s.lands (pt.trans tz))).symm

lemma Laws.to_short (law : K.Laws) (ha : 0 < a) (w : p ≤ K.mass b)
    (pt : p ≤ t) (tz : t ≤ z) :
    K.Sends (K.crop x p z p t) (K.V x b a p z) (K.V x b a p t) :=
  fun _ => (law.shorten x ha w tz pt _).le

/-- Produce stream from one arrow (endpoint sufficiently long). -/
lemma spread (law : K.Laws) (sep : K.Separates) (always : K.Always β)
    (pair : K.Pair x y) (ha : 0 < a) (w : p ≤ K.mass b)
    (pt : p ≤ t) (l : K.mass b + β*a ≤ t)
    {f : X ⟶ K.L x p t}
    (supp : K.Supp x y f) (land : K.Sends f ⊤ (K.V x b a p t)) :
    ∃ F, K.Stream x y b a p F ∧ F t = f := by
  have ex (z) : ∃ h : X ⟶ K.L x p z, K.Supp x y h ∧
      (p ≤ z → K.Sends h ⊤ (K.V x b a p z)) ∧
      (z ≤ t → h = f ≫ K.crop x p t p z) ∧
      (t ≤ z → h ≫ K.crop x p z p t = f) := by
    rcases le_or_gt z t with le | gt
    · refine ⟨_, law.supp_comp supp (law.supp_crop pair ..),
        fun pz => land.comp (law.to_short ha w pz le), fun _ => rfl, fun ge => ?_⟩
      obtain rfl := le.antisymm ge
      rw [K.crop_self, Category.comp_id, Category.comp_id]
    · obtain ⟨g,r,s⟩ := always pair ha w (l.trans gt.le)
      exact ⟨_, law.supp_comp supp (law.supp_comp (law.supp_crop pair ..) s),
        fun _ => .comp .top (.comp .top r.send), fun le => False.elim (gt.not_ge le),
        fun _ => r.retract law sep ha w pt l gt.le land⟩
  choose F s j small big using ex
  refine ⟨F, ⟨?_, fun _ => s _, j _⟩, by rw [small t le_rfl, K.crop_self, Category.comp_id]⟩
  intro u z pu uz
  rcases le_total z t with zt|tz
  · rw [small z zt, Category.assoc, K.shorten_shorten _ uz, small u (uz.trans zt)]
  rcases le_total u t with ut|tu
  · rw [small u ut, ← big z tz, Category.assoc, K.shorten_shorten _ ut]
  obtain ⟨g,r,-⟩ := always pair ha w (l.trans tu)
  have hu := r.fix sep pt l tu (j u pu)
  have hz := r.fix sep pt l tu ((j z (pu.trans uz)).comp (law.to_short ha w pu uz))
  rw [big u tu, one_smul] at hu
  rw [Category.assoc (F z) _ (K.crop _ _ _ _ _), K.shorten_shorten _ tu, big z tz, one_smul] at hz
  exact hz.symm.trans hu

lemma crop_early {q : ℝ} (tq : t ≤ q) :
    K.crop x q z p z ≫ K.crop x p z p t = 0 :=
  (K.band x).crop_comp_zero (Set.eq_empty_of_forall_notMem fun _ h =>
    not_lt.mpr (tq.trans h.1.1.1) h.2.2)

/-- If a stream reproduces at or beyond the critical endpoint, it reproduces
thereafter. -/
lemma Stream.reel {t : ℝ} {F : ∀ z, K.L x p t ⟶ K.L x p z}
    (s : K.Stream x y b a p F)
    (law : K.Laws) (sep : K.Separates) (always : K.Always β)
    (pair : K.Pair x y) (ha : 0 < a) (w : p ≤ K.mass b)
    (mt : K.mass b ≤ t) (crit : K.mass b + β*a ≤ t)
    (h : K.Reel x b a p t β n (F t)) (tz : t ≤ z) :
    K.Reel x b a p z β n (K.crop x p z p t ≫ F z) := by
  have pt := w.trans mt
  obtain ⟨g,r,-⟩ := always pair ha w (crit.trans tz)
  have via := s.via sep r pt crit tz
  rw [one_smul] at via
  refine ⟨?_, .comp .top (s.lands (pt.trans tz)), ?_, ?_⟩
  · rw [Category.assoc, ← K.shorten_shorten _ mt, ← Category.assoc (F z), s.short pt tz,
      h.pre, comp_nsmul]
  · let t₁ := K.crop x p t p z
    have k := (law.to_short ha w pt tz).comp (h.kill.comp (.bot (f := t₁ ≫ g) (T := ⊥)))
    rw [sub_comp, nsmul_comp, Category.id_comp, comp_sub, comp_nsmul,
      r.factor pt crit tz, ← via] at k
    have v := (r.kill_one.nsmul n).add k
    rwa [smul_sub, sub_add_sub_cancel] at v
  · rw [via, ← Category.assoc, K.tail_shorten, Category.assoc, ← Category.assoc _ (F t),
      h.early, zero_comp, comp_zero]

abbrev Scene.prefixEnd (s : K.Scene) := K.mass s.b - s.a
abbrev Scene.start (s : K.Scene) := K.L s.x s.p s.prefixEnd

/-- Exact feeder. -/
def Scene.Extension (s : K.Scene) (f : s.start ⟶ s.band) : Prop :=
  K.Supp s.x s.y f ∧ f ≫ K.crop s.x s.p s.z s.p s.prefixEnd = 𝟙 _ ∧ K.Sends f ⊤ s.view

variable [Price C]

def Feeds (K : Kit C) : Prop :=
  ∃ R : Radius .lin, ∀ v, 1 ≤ v → ∀ s : K.Scene, s.Fits v → s.Window 1 v →
    ∃ f, s.Extension f ∧ R.For v f

lemma Feeds.pulses (h : K.Feeds) : K.Pulses .fast := by
  obtain ⟨R,hR⟩ := h
  refine ⟨R,fun v hv {x y} pair {_} _ {b a p z} fit ha lo hi long => ?_⟩
  let s : K.Scene := ⟨x,y,b,a,p,z,pair,ha⟩
  have w : s.Window 1 v := ⟨show 1*a ≤ _ from (by linarith : 1*a ≤ 2*a).trans lo,hi,
    by rw [one_mul]; exact long⟩
  obtain ⟨f,hf,p⟩ := hR _ hv s fit w
  exact ⟨f,hf.1,p,hf.2.1,hf.2.2.error.mono (exp_pos _).le⟩

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
