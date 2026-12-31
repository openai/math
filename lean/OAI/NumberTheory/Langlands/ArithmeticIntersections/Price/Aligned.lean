module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Zero
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cellar.Triangle

/-!
# The aligned pair

Compare crude upper and triangle lower on every subinterval; the
excess adds over subdivisions, forcing equality with overlap.
Includes the variant for subfields.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {F : GField} {C : Cellar F} {v : FinPlace F}
  {R : Setup C v} {S : Subgroup F.G} (g : R.Gate S)
  {p q : Lane v} {x y a b H : ℝ} {f : Profile F.G}

lemma Lane.band_le {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    (S : Subgroup Gal(K/ℚ)) (p : Lane v)
    {s t : ℝ} (h₁ : x ≤ s) (h₂ : t ≤ y) (a) : p.band S s t a ≤ p.band S x y a := by
  intro z
  rw [band_apply,band_apply]
  split
  · rename_i h
    rw [ite_eq_left (And.intro (Set.Ioc_subset_Ioc h₁ h₂ h.1) h.2)]
  · split
    · exact le_sup_right
    · exact le_rfl

namespace Setup.Gate
include g

lemma through (hxy : x < y) (hl : y-x ≤ logPrime v.p) (hd : p.Apart S q)
    (ha : 0 ≤ a) (hb : a ≤ b)
    (hf : f.Step) (hu : R.big (f + p.band S x y a)) (hv : R.big (f + q.band S x y b))
    (h : 0 ≤ H) (ht : H ≤ (b-a)*p.touch S q x) :
    C.S H (f + p.band S x y a) ≤ C.S H (f + q.band S x y b) :=
  C.le_of_m h (g.depth hxy hl hd ha hb f hf hu hv H h ht)

lemma crude_lower (hxy : x < y) (hl : y-x ≤ logPrime v.p) (hd : p.Apart S q)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : f.Step) (hw : R.ok (f + p.band S x y a + q.band S x y b))
    (ht : (a+b)*p.touch S q x ≤ H) (e : C.E) :
    C.r * (Lane.share S * a * b) * ((y-x)*p.touch S q x) ≤
      C.excess e H f (p.band S x y a) (q.band S x y b) := by
  rcases hb.eq_or_lt with rfl|hb'
  · simp
  have hu {u} (huk : u ≤ a) : R.big (f + p.band S x y u) :=
    R.enlarge (R.down
      ((add_le_add (le_refl f) (p.band_mono S x y huk)).trans (le_add_of_nonneg_right bot_le)) hw)
  have hv {u} (huk : b ≤ u) (huk' : u ≤ b+a) : R.big (f + q.band S x y u) :=
    R.thicken hxy ha hb' (hb.trans huk) ((add_comm b a) ▸ huk') hw
  have ladder : C.Ladder f (p.band S x y) (q.band S x y) b a
      (p.touch S q x) ((y-x)*Lane.share S) := by
    refine ⟨hb,ha,p.touch_nonneg ..,?_,?_,?_⟩
    · intro u hu₁ hu₂
      exact ⟨p.band_mono S x y hu₂,
        (p.mass_band S hxy.le hu₁).trans (mul_comm ..), R.big_fit (hu hu₂)⟩

    · intro t ht₁ ht₂
      exact ⟨q.band_mono S x y ht₁,
        (q.mass_band S hxy.le (hb.trans ht₁)).trans (mul_comm ..), R.big_fit (hv ht₁ ht₂)⟩
    · intro u t K hu₁ hu₂ ht₁ ht₂ hut
      exact g.through hxy hl hd hu₁ hut hf (hu hu₂) (hv ht₁ ht₂)
  refine le_trans ?_ (ladder.lower e (by rwa [add_comm b a]))
  exact le_of_eq (by ring)

lemma paid (hxy : x < y) (hl : y-x ≤ logPrime v.p) (hd : p.Apart S q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    R.Paid (p.band S x y a) (q.band S x y b) ((a+b)*p.touch S q y) := by
  have hn := add_nonneg ha hb
  have hk := mul_nonneg hn (p.touch_nonneg S q y)
  refine ⟨hk,?_⟩
  intro f hf hw H ht e
  have h := hk.trans ht
  have hc := mul_nonneg C.hr
    (mul_nonneg (mul_nonneg (Lane.share_pos S).le ha) hb)
  have short {s t} (hs : x ≤ s) (ht : t ≤ y) : t-s ≤ logPrime v.p :=
    (sub_le_sub ht hs).trans hl
  have ok {s t} (hs : x ≤ s) (ht : t ≤ y) :
      R.ok (f + p.band S s t a + q.band S s t b) :=
    R.down (add_le_add (add_le_add le_rfl (p.band_le S hs ht a)) (q.band_le S hs ht b)) hw
  let E := fun e s t => C.excess e H f (p.band S s t a) (q.band S s t b)
  have add (e s t u) (hs : x ≤ s) (hst : s < t) (htu : t < u) (hu : u ≤ y) :
      E e s u = E e s t + E e t u := by
    have away (p q : Lane v) := p.band_away S q hst.le htu.le (short hs hu)
    have w := ok hs hu
    unfold E
    rw [p.band_split S hst.le htu.le, q.band_split S hst.le htu.le] at w ⊢

    exact R.parallel e (p.step_band ..) (q.step_band ..) (p.step_band ..) (q.step_band ..)
      (((away p p _ _).add_right (away p q _ _)).add_left
        ((away q p _ _).add_right (away q q _ _))) hf w h
  rw [p.overlap_band S q hxy.le hl ha hb, ← mul_assoc]
  refine C.squeeze_excess e h ?_ ?_
  · intro e
    refine p.tighten_lower S q hxy hc (E e) (add e) ?_
    intro s t hs hst hty
    exact g.crude_lower hst (short hs hty) hd ha hb hf (ok hs hty)
      ((mul_le_mul_of_nonneg_left (p.touch_mono S q (hst.le.trans hty)) hn).trans ht) e
  · refine p.tighten_upper S q hxy hc (E C.sector) (add C.sector) ?_
    intro s t hs hst hty
    exact g.upper hst (short hs hty) hd ha hb hf (ok hs hty) h

end Setup.Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Setup

open Set

variable {F : GField} {C : Cellar F} {v : FinPlace F} (R : Setup C v)

/-- Aperture formula on step profiles. -/
lemma paid_step {D : ℝ} {a b : Profile F.G} (ha : a.Step) (hb : b.Step) :
    Disjoint a b → DepthBound v a b D → R.Paid a b D := by
  classical
  refine GridClosed.induction (v := v)
    (P := fun a b => Disjoint a b → DepthBound v a b D → R.Paid a b D)
    (OrbitClosed.gridClosed ⟨?_,?_⟩) ha hb
  · intro r s t x y a b hx hxy hy ha hb hsa htb hd hD
    have sub := Ioc_subset_Ioc hx hy
    have hl : y-x ≤ logPrime v.p := by linarith
    have hy₁ := right_mem_Ioc.mpr hxy
    have hy₂ := sub hy₁
    let z := fun p : Lane v => p.point y
    have hz : Function.Injective z := fun p q e => (p.point_inj q hl hy₁ hy₁ e).2
    have A (p) (hp : p ∈ s) : slab s x y a (z p) = a p := by
      rw [slab_apply s a sub p hy₂, ite_eq_left ⟨hp,hy₁⟩,max_eq_left (ha p hp).le]
    have B (q) (hq : q ∈ t) : slab t x y b (z q) = b q := by
      rw [slab_apply t b sub q hy₂, ite_eq_left ⟨hq,hy₁⟩,max_eq_left (hb q hq).le]

    have hn (p) (hp : p ∈ s) (q) (hq : q ∈ t) : p ≠ q := by
      rintro rfl
      have e := congrArg (fun u : Profile F.G => u (z p)) hd.eq_bot
      rw [Profile.inf_apply,A p hp,B p hq] at e
      exact (lt_min (ha p hp) (hb p hq)).ne' e
    let d := fun p q => (a p + b q)*p.touch ⊥ q y
    refine (paid_slab s t x y a b d (fun p hp q hq =>
      R.gate_bot.paid hxy hl ((p.apart_bot q).mpr (hn p hp q hq)) (ha p hp).le
        (hb q hq).le)).mono ?_
    refine le_trans ?_ (hD (z r) (s.image z) (t.image z) ?_ ?_)
    · rw [Finset.sum_image hz.injOn]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.sum_image hz.injOn]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [A p hp,B q hq]
      simp [d,Lane.touch_bot,z]
    · intro w hw
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨(r.orbit_point_iff p hy₂ hy₂).mpr ⟨rfl,hsa p hp⟩, (A p hp).trans_ne (ha p hp).ne'⟩
    · intro w hw
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨(r.orbit_point_iff q hy₂ hy₂).mpr ⟨rfl,htb q hq⟩, (B q hq).trans_ne (hb q hq).ne'⟩

  · intro a b c d ha hb hc hd h k ho he hD
    have l (a b : Profile F.G) : a ≤ a+b := le_add_of_nonneg_right bot_le
    have r (a b : Profile F.G) : b ≤ a+b := le_add_of_nonneg_left bot_le
    exact (h (he.mono (l a c) (l b d)) (hD.mono (l a c) (l b d) le_rfl)).parallel
      (k (he.mono (r a c) (r b d)) (hD.mono (r a c) (r b d) le_rfl)) ha hb hc hd ho

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Setup
