module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ferryboat.Slipway

import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Sharp

/-! Geometry and cheap diagonal at small tape width. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Ripple
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L}
  {σ : Shirt Y G} {b : Bobbin σ Unit} {p q : Nat.Primes}
  (z : b.Pod p q) (I : Box L) (v : ℝ)

variable {H : Axes B.R} {w : ℝ}

structure Fit (I : Box L) (w : ℝ) : Prop where
  lo : I.band.lower = w
  hi : I.band.upper ≤ (1+mist)*w
  age : I.band.upper * I.age ≤ mist*w

variable [ETape.StructureAPI] (h : Ferryboat H w)

abbrev rig : Rapids (z.hull I v) (H w).E w :=
  ⟨z.spar I v, h.sign⟩

variable [B.Regular] {I}

lemma sound (f : Fit I w) : (z.rig I v h).Sound (z.keel I v) (lag H w) where
  wide := h.wide
  fresh := by rw [z.hull_rank]; exact div_pos I.mass_pos z.law.g_pos
  rich := (h.rank.symm ▸ h.pos)
  lo := f.lo
  hi := f.hi
  age := z.spar_age I v f.age
  single := z.keel_width I v
  broad := rfl
  vertical _ _ := rfl
  horizontal _ _ := rfl
  solo := h.one
  sharp := by
    apply Loom.Peel.sharp (z.d.closed (b.base+v) b.grid.index (Tax.tight I)).peel
    exact (Y.armed b.grid.index 1 (b.base+v) (Tax.tight I) ()).sharp (h.tuned ())

variable [GroupingKit B.R]

include h

lemma locale {r} (p : r ∈ σ.split) (big : 5 ≤ r.val) {T} (n : 0 ≤ T) :
    (z.rig I v h).Local (z.keel I v) (lag H w) (sounding B r T) where
  aGood := z.keel_good I v _ p big
  bGood := h.good _ big
  band := fun x => z.spar_band I v _ p (neg_nonpos.mpr n) x

lemma route (f : Fit I w) {r} (p : r ∈ σ.split) (big : 5 ≤ r.val) : Route H w (z.keel I v) r where
  wide := h.wide
  rank := h.rank
  good _ n := ⟨_,(z.sound v h f).ferry (z.locale v h p big n)⟩

omit h
section

def drift (w : ℝ) := pocket*w
def jump (w : ℝ) := θ*w - drift w
def lead : ℝ := 0.0009999

omit [Venue B] [ETape.StructureAPI] [B.Regular] [GroupingKit B.R] in
lemma drift_fee {w} (p : 0 < w) :
    (mist+(1+mist)*lead+pocket)*w < jump w := by
  rw [jump,drift,←sub_mul]
  exact mul_lt_mul_of_pos_right (by norm_num [mist,τ,lead,pocket,θ]) p

variable [Nonempty G] [ETape.DepthAPI] [PNT.DiscBound] [SectorTwist]
variable {c : ℝ} (fit : b.center = fun _ => c) (k : (H w).Translation σ.ray c)
include h fit k

lemma shot (f : Fit I w) :
    ∃ e ∈ Set.Ioc (jump w) (θ*w),
      Comp.Bill ((z.d.clean I I.age).tensor (H w).E)
        (h.sign.cut (z.d.shed I.age b.grid.index (Tax.tight I)) e)
        (σ.mass I * w * σ.quote I 1 w (drift w) w b.mesh) ∧
      ∀ v ≤ I.age,
      Comp.Bill ((z.hull I v).tensor ((H w).twist σ.ray c)) ((z.rig I v h).cone e)
        (σ.mass I * w * σ.quote I 1 w (drift w) w b.mesh) := by
  have span : I.band.upper ≤ 3*I.band.lower := by
    rw [f.lo]
    exact f.hi.trans (mul_le_mul_of_nonneg_right (by linarith [mist_t,t_small]) h.pos.le)
  have px : 0 < drift w := mul_pos (by norm_num [pocket]) h.pos
  have xu : drift w ≤ w := mul_le_of_le_one_left h.pos.le (by norm_num [pocket])
  have eq : jump w + drift w = θ*w := sub_add_cancel ..
  have cut := z.good.quote z.d (Tax.tight I) h.sign (fit.symm ▸ h.seam k)
    ((h.rank).symm ▸ h.pos) h.roll rfl

    span (fun a => Motif.woven_plain _ _
      (match_of (Y.armed _ a _ _) h.tuned))
    (by simp [f.lo]) (fun _ => le_refl w) px xu h.pos
    (u:=jump w) (fun t l => h.origin t
      (l.trans (eq.trans_le (mul_le_of_le_one_left h.pos.le θ_one))))
  rw [eq] at cut
  obtain ⟨e,a,q,m⟩ := cut
  rw [h.rank,Fintype.card_unique,Nat.cast_one] at q
  refine ⟨_,a,q,fun v l => ?_⟩
  specialize m v l
  rw [Bobbin.iridescent,h.rank,Fintype.card_unique,Nat.cast_one] at m
  erw [tMap_aid,Mor.aid_push] at m
  exact m

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
