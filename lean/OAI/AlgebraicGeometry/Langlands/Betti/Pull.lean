module

public import OAI.AlgebraicGeometry.Langlands.Betti.Split

/-!
Pullback along holomorphic maps.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology
variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] [TopologicalSpace Z] [PlotSpace Z]
  {f : X → Y} {g : Y → Z}

namespace Raw

/-- Raw pullback. -/
def pull {X Y : Type} (f : X → Y) (a : Raw Y) : Raw X :=
  fun n p => a n (f ∘ p)

lemma Regular.pull {a : Raw Y} {x} (ha : a.Regular (f x)) (hf : HoloAt f x) :
    Regular (pull f a) x where
  cd := by
    rintro _ _ _ rfl hp
    exact ha.cd rfl (hf.plot hp)
  rule := by
    rintro _ _ _ _ h z rfl hp hh hq
    exact ha.rule rfl (hf.plot hp) hh (hq.fun_comp f)

lemma Agree.pull {a b : Raw Y} {x} (h : Agree a b (f x)) (hf : HoloAt f x) :
    Agree (pull f a) (pull f b) x := by
  rintro _ _ _ rfl hp
  exact h rfl (hf.plot hp)

end Raw

namespace Form

variable {n : ℕ} {p : V n → X} {z : V n}

private def pull' (hf : Holo f) (a : Form Y) : Form X :=
  (Raw.pull f a.raw).form fun _ => (a.regular _).pull hf.holoAt

private lemma ev_pull' (hf : Holo f) (a : Form Y) (hp : Plot p z) :
    (pull' hf a).ev p z = a.ev (f ∘ p) z :=
  (Raw.pull f a.raw).form_ev _ hp

/-- Pullback of forms. -/
@[no_expose] def pull (hf : Holo f) : Form Y →ₐ[ℂ] Form X where
  toFun := pull' hf
  map_zero' := ext fun _ _ _ hp => ev_pull' hf _ hp
  map_one' := ext fun _ _ _ hp => ev_pull' hf _ hp
  commutes' _ := ext fun _ _ _ hp => ev_pull' hf _ hp
  map_add' _ _ := ext fun _ _ _ hp => by simp only [ev_pull' _ _ hp, ev_add]
  map_mul' _ _ := ext fun _ _ _ hp => by simp only [ev_pull' _ _ hp, ev_mul]

lemma ev_pull (hf : Holo f) (a : Form Y) (hp : Plot p z) :
    (pull hf a).ev p z = a.ev (f ∘ p) z :=
  ev_pull' hf a hp

lemma pull_id (a : Form X) : pull holo_id a = a :=
  ext fun _ _ _ hp => ev_pull _ a hp

lemma pull_comp (hg : Holo g) (hf : Holo f) (a : Form Z) :
    pull (hg.comp hf) a = pull hf (pull hg a) :=
  ext fun _ _ _ hp => by
    rw [ev_pull _ _ hp, ev_pull _ _ hp, ev_pull _ _ (hf.plot hp)]
    rfl

lemma pull_congr {f' : X → Y} (hf : Holo f) (hf' : Holo f') (e : f = f')
    (a : Form Y) :
    pull hf a = pull hf' a := by subst f'; rfl

lemma pull_comp' {k : X → Z} (hg : Holo g) (hf : Holo f) (hk : Holo k)
    (e : g ∘ f = k) (a : Form Z) :
    pull hf (pull hg a) = pull hk a := by
  subst k
  exact (pull_comp _ _ _).symm

lemma pull_cc (hf : Holo f) (a : Form Y) :
    pull hf (cc a) = cc (pull hf a) :=
  ext fun _ _ _ hp => by simp only [ev_pull _ _ hp, ev_cc]

lemma pull_paint (hf : Holo f) (c : ℕ → ℕ → ℂ) (a : Form Y) :
    pull hf (paint c a) = paint c (pull hf a) :=
  ext fun _ _ _ hp => by simp only [ev_pull _ _ hp, ev_paint]

lemma pull_d (hf : Holo f) (a : Form Y) :
    pull hf (d a) = d (pull hf a) :=
  ext fun _ _ _ hp => by
    rw [ev_pull _ _ hp, ev_d _ (hf.plot hp), ev_d _ hp]
    exact (Blade.δ_congr _ (hp.eventually.mono fun _ => ev_pull hf a)).symm

lemma pull_dp (hf : Holo f) (a : Form Y) :
    pull hf (dp a) = dp (pull hf a) := by
  simp only [dp_apply, map_sub, pull_paint, pull_d]

lemma pull_dq (hf : Holo f) (a : Form Y) :
    pull hf (dq a) = dq (pull hf a) := by
  simp only [dq_apply, map_sub, pull_dp, pull_d]

lemma pull_mem_band {P : ℕ → ℕ → Prop} (hf : Holo f) {a : Form Y}
    (ha : a ∈ band Y P) :
    pull hf a ∈ band X P := by
  intro _ _ _ hp
  rw [ev_pull _ _ hp]
  exact ha (hf.plot hp)

lemma pull_mem_grade (hf : Holo f) {a : Form Y} {k} (ha : a ∈ grade Y k) :
    pull hf a ∈ grade X k :=
  pull_mem_band hf ha

lemma pull_mem_fil (hf : Holo f) {a : Form Y} {k} (ha : a ∈ fil Y k) :
    pull hf a ∈ fil X k :=
  pull_mem_band hf ha

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
