module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Tariff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit.Critical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Error

/-!
# Varying the width with exact prefixes

It is enough to do width equal to buffer length. Trim for narrower;
peel once, prompted by an exact pulse, for wider.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
open _root_.CategoryTheory CategoryTheory Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {C : Type*} [Category* C] [Preadditive C] [Price C]

namespace Kit
variable {K : Kit C}

namespace Scene
variable (s : K.Scene)
abbrev buffer (β : ℝ) := K.mass s.b - β * s.a
abbrev critical (β : ℝ) := K.mass s.b + β * s.a
def extra := s.width/s.a
def cost (d : Dial) := d.reward + s.extra

structure Eligible (β v : ℝ) : Prop where
  wide : s.p ≤ K.mass s.b
  long : s.critical β ≤ s.z
  fit : s.Fits v
  room : |s.buffer β| ≤ exp v

def Center (β v : ℝ) : Prop := s.Window β β ∧ s.Fits v
end Scene

def Centered (K : Kit C) (β : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 1 ≤ c ∧ ∃ T : Tariff,
      ∀ d : Dial, ∃ n : ℕ, 0 < n ∧ log n ≤ c * d.v * d.r ^ δ ∧
        ∀ s : K.Scene, s.Center β d.v →
          ∃ f, s.Repro β n f ∧ T.For d d.reward f

def AllWidths (K : Kit C) (β : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 1 ≤ c ∧ ∃ T : Tariff,
      ∀ d : Dial, ∃ n : ℕ, 0 < n ∧ log n ≤ c * d.v * d.r ^ δ ∧
        ∀ s : K.Scene, s.Eligible β d.v →
          ∃ f, s.Repro β n f ∧ T.For d (s.cost d) f

variable {s : K.Scene} {β : ℝ} {d : Dial}

namespace Scene
omit [Price C]
lemma Eligible.enough (h : s.Eligible β d.v) : d.reward ≤ s.cost d :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h.wide) s.pos.le)

lemma buffer_le (one : 1 ≤ β) (s : K.Scene) : s.buffer β ≤ s.prefixEnd :=
  sub_le_sub le_rfl (le_mul_of_one_le_left s.pos.le one)

lemma prefix_le (s : K.Scene) : s.prefixEnd ≤ K.mass s.b := sub_le_self _ s.pos.le

lemma critical_ge (one : 1 ≤ β) (s : K.Scene) : K.mass s.b ≤ s.critical β :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans one) s.pos.le)

lemma Eligible.window (h : s.Eligible β d.v) (one : 1 ≤ β) (le : s.p ≤ s.buffer β) :
    s.Window 1 (s.cost d) := by
  refine (show s.Window β (s.cost d) from ⟨?_,?_,h.long⟩).mono one le_rfl
  · unfold width; unfold Scene.buffer at le; linarith
  · rw [← div_le_iff₀ s.pos]
    exact le_add_of_nonneg_left (zero_le_one.trans d.enough)

abbrev mid (s : K.Scene) (β : ℝ) := {s with p := s.buffer β}

lemma Eligible.mid {v} (h : s.Eligible β v) : (s.mid β).Center β v :=
  ⟨⟨(sub_sub_cancel _ _).ge, (sub_sub_cancel _ _).le, h.long⟩, {h.fit with left := h.room}⟩

lemma Extension.pre {f} (e : s.Extension f) (one : 1 ≤ β) :
    (K.crop s.x s.p s.z s.p s.prefixEnd ≫ f) ≫ K.crop s.x s.p s.z s.p (s.buffer β) =
      K.crop s.x s.p s.z s.p (s.buffer β) := by
  rw [Category.assoc,← K.shorten_shorten _ (s.buffer_le one),
    ← Category.assoc f, e.2.1,Category.id_comp]
end Scene

open Tariff

lemma Centered.all (h : K.Centered β) (law : K.Laws) (one : 1 ≤ β)
    (crop : K.CheapCrop) (feeds : K.Feeds) :
    K.AllWidths β := by
  intro δ pos
  obtain ⟨c,hc,T,t⟩ := h (min δ (1/2)) (lt_min pos (by norm_num))
  obtain ⟨R,cp⟩ := crop
  obtain ⟨S,feed⟩ := feeds
  obtain ⟨A,ha⟩ := R.tariff (C := C)
  obtain ⟨E,he⟩ := S.tariff (C := C)
  let chain := A.merge (T.merge A)
  let pulse := A.merge E
  let total := (pulse.merge (scalar (c*2))).merge ((A.merge pulse).merge chain)
  refine ⟨c,hc,chain.merge total,fun d => ?_⟩
  obtain ⟨n,hn,hlog,win⟩ := t d
  have vp := d.pos
  have nn : 0 ≤ c := by linarith
  refine ⟨n,hn,hlog.trans ?_,fun s e => ?_⟩
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le d.one (min_le_left ..))
      (by positivity)
  obtain ⟨g,hg,pg⟩ := win _ e.mid
  have ge := d.earns.trans e.enough
  have base := d.size.trans ge
  have pay {p z q u} (hp : |p| ≤ exp d.v) (hz : |z| ≤ exp d.v)
      (hq : |q| ≤ exp d.v) (hu : |u| ≤ exp d.v) :
      A.For d (s.cost d) (K.crop s.x p z q u) :=
    (ha le_rfl (cp d.size _ hp hz hq hu)).mono ge
  let wrap := K.crop s.x s.p s.z (s.buffer β) s.z ≫ g ≫ K.crop s.x (s.buffer β) s.z s.p s.z
  have supp : K.Supp s.x s.y wrap := law.supp_comp (law.supp_crop s.pair ..)
    (law.supp_comp hg.2 (law.supp_crop s.pair ..))
  have pc : chain.For d (s.cost d) wrap :=
    (pay e.fit.left e.fit.right e.room e.fit.right).comp ((pg.mono e.enough).comp
      (pay e.room e.fit.right e.fit.left e.fit.right))
  have late := e.wide.trans (s.critical_ge one)
  rcases le_total (s.buffer β) s.p with thin | wide
  · exact ⟨_, ⟨hg.1.trim law s.pos thin e.wide (late.trans e.long) late,supp⟩, pc.left⟩
  have endz := s.prefix_le.trans ((s.critical_ge one).trans e.long)
  obtain ⟨j,hj,pj⟩ := feed _ base s (e.fit.mono ge) (e.window one wide)
  let f := K.crop s.x s.p s.z s.p s.prefixEnd ≫ j
  have sf := law.supp_comp (law.supp_crop s.pair s.p s.z s.p s.prefixEnd) hj.1
  have pf : pulse.For d (s.cost d) f :=
    (pay e.fit.left e.fit.right e.fit.left
      (both_bound e.fit.left e.fit.right (wide.trans (s.buffer_le one)) endz)).comp (he ge pj)
  have id := law.supp_crop s.pair s.p s.z s.p s.z
  have pid := pay e.fit.left e.fit.right e.fit.left e.fit.right
  rw [crop_self] at id pid
  refine ⟨n • f + (𝟙 _ - f) ≫ wrap,⟨?_, law.supp_add (law.supp_nsmul sf n)
    (law.supp_comp (law.supp_sub id sf) supp)⟩,?_⟩
  · refine peel law s.pos wide ((s.buffer_le one).trans s.prefix_le)
      ((s.buffer_le one).trans endz) (.comp .top hj.2.2) (hj.pre one) ?_ hg.1
    rw [← Category.assoc,crop_early (s.prefix_le.trans (s.critical_ge one)), Limits.zero_comp]
  · have lw : log n ≤ c*2*s.cost d := calc
      _ ≤ _ := hlog
      _ ≤ c*2*d.reward := by
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_left (d.weight (min_le_right ..)) nn
      _ ≤ _ := mul_le_mul_of_nonneg_left e.enough (by positivity)
    rw [show n • f = f ≫ (n • 𝟙 _) by rw [Preadditive.comp_nsmul,Category.comp_id]]
    exact ((pf.comp (scalar_for _ d base hn lw)).add ((pid.sub pf).comp pc)).right

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial
