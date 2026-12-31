module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Shadow
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.StepInduction

/-!
# Slot families
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {G : Engine o T} {R : Roller G}
  {S : ∀ n, (G.ar n).Stationary} {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}

abbrev two : Nat.Primes := ⟨2,Nat.prime_two⟩

def far (o : OrdFrame) : Filter o.Width := comap Width.w atTop

instance : (far o).NeBot :=
  NeBot.mono inferInstance (show larger o two ≤ far o from inf_le_left)

lemma far_w : Tendsto Width.w (far o) atTop := tendsto_comap

lemma far_ge (t : ℝ) : ∀ᶠ U in far o, t ≤ U.w :=
  far_w.eventually (eventually_ge_atTop t)

lemma far_active (p : Nat.Primes) (f : Profile F.G) : ∀ᶠ U in far o, Active p f U.w :=
  far_w.eventually (eventually_active p f)

namespace Roller

namespace Route

variable {l : o.Axes} {x : ∀ U, G.Slab F m U}
  {y : ∀ U, G.Slab F l U} (hx : R.Route f x)
include hx

lemma le_of_far {z : ∀ U, G.Slab F m U} (hz : R.Route g z)
    (h : ∀ᶠ U in far o, x U ≤ z U) : x W ≤ z W := by
  obtain ⟨U,hu,hx'⟩ := ((far_ge W.w).and h).exists
  rw [← hx.zoom hu, ← hz.zoom hu]
  exact Mor.push_mono _ hx'

variable (L : R.Works S Set.univ) (hf : f.Step)
include L hf

lemma active_rank (ha : Active p f W.w) : rk (x W) = m.r F * f.mass :=
  (hx.shadow p W).rank L trivial hf ha

lemma active_sp (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (ha : Active p f W.w) {a b} (hab : a ≤ b) :
    G.sp n v.1 (x W) a b = R.image h v m W f a b :=
  (hx.shadow p W).sp h v L trivial hf ha hab

lemma mono {z : ∀ U, G.Slab F m U} (hz : R.Route g z) (hg : g.Step) (hle : f ≤ g) :
    x W ≤ z W := by
  obtain ⟨_,h,⟨v⟩⟩ := sector_exists T F two
  apply hx.le_of_far hz
  filter_upwards [far_active two f] with U hu
  refine G.detect v.1 (hx.finite U) (hz.finite U) (fun a b hab => ?_)
  rw [hx.active_sp L hf h v hu hab]
  exact ((L trivial h v).cross hf hg hab (sees_of_le _ _ hle _)).trans
    (hz.covered _ trivial h v hab)

lemma unique {z : ∀ U, G.Slab F m U} (hz : R.Route f z) : x = z :=
  funext fun _ => le_antisymm (hx.mono L hf hz hf le_rfl) (hz.mono L hf hx hf le_rfl)

lemma row_le (hy : R.Route f y) {A : Mat F m l} (hb : Bound A (U.w - W.w)) :
    (G.gen.map (row U W A)).push (x U) ≤ y W := by
  obtain ⟨_,h,⟨v⟩⟩ := sector_exists T F two
  obtain ⟨V,hv,av⟩ := ((far_ge (o := o) U.w).and (far_active two f)).exists
  have comp : rad F m V U 0 ≫ₐ row U W A = row V W A := by
    rw [rad_zero]
    exact arrow_comp W U V (matrix A) _ (hb.fits (by linarith))
  rw [← hx.zoom hv, ← Mor.seq_push, ← AF.map_seq, comp]
  refine G.detect_send v.1 _ (hx.finite V) (hy.finite W) (fun a b hab => ?_)
  rw [hx.active_sp L hf h v av hab]
  exact ((L trivial h v).row (hb.mono (by linarith)) hf hf hab
    (Eventually.of_forall fun _ _ _ _ _ _ hz => Ideal.mul_mem_left _ _ hz)).trans
      (hy.covered _ trivial h v hab)

lemma radial {i : Ix} (hi : 0 ≤ i) (hw : W.w + i.degree ≤ U.w) :
    (G.gen.map (rad F m U W i)).push (x U) = x W := by
  obtain ⟨p,hp⟩ := Finset.exists_notMem i.support
  obtain ⟨B,hb,ab⟩ := ((far_ge (o := o) W.w).and (far_active p f)).exists
  obtain ⟨V,hv,hv'⟩ := ((far_ge (o := o) U.w).and (far_ge (B.w + i.degree))).exists
  rw [← hx.zoom hv, ← hx.zoom hb]
  have e : (G.gen.map (rad F m V B i)).push (x V) = x B :=
    ((hx.shadow p V).rad L trivial hf hi (Finsupp.notMem_support_iff.mp hp) hv').unique L
      trivial hf ab (hx.shadow p B)
  rw [← e, ← Mor.seq_push, ← AF.map_seq, rad_comp _ _ _ _ _ le_rfl hi hw,
    ← Mor.seq_push, ← AF.map_seq, rad_comp _ _ _ _ _ hi le_rfl (by simpa using hb),
    zero_add, add_zero]

variable {z : ∀ U, G.Slab F m U} (hz : R.Route g z) (hg : g.Step)
include hz hg

private lemma sp_joint (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
    (ha : Active p (f ⊔ g) W.w) {a b} (hab : a ≤ b) :
    G.sp n v.1 (x W ⊔ z W) a b ≤ R.image h v m W (f ⊔ g) a b := by
  have hfg := hf.sup hg
  have K := L trivial h v
  apply AR.strict_cover_sup (S n) v.1
    (G.finite_iff.mp (hx.finite W)) (G.finite_iff.mp (hz.finite W))
    (K.strict hfg (K.active hfg ha)) _ _ hab
  · exact fun _ _ h => K.clock hfg h
  intro a b h'
  change G.sp n v.1 (x W) a b ⊔ G.sp n v.1 (z W) a b ≤ _
  rw [hx.active_sp L hf h v (ha.mono le_sup_left le_rfl) h',
    hz.active_sp L hg h v (ha.mono le_sup_right le_rfl) h']
  exact sup_le
    (K.cross hf hfg h' (sees_of_le _ _ le_sup_left _))
    (K.cross hg hfg h' (sees_of_le _ _ le_sup_right _))

private lemma far_rank (hs : Separates o) :
    ∀ᶠ W in far o, rk (x W ⊔ z W) = m.r F * (f ⊔ g).mass := by
  obtain ⟨p,hp⟩ := hs hf hg
  obtain ⟨n,h,⟨v⟩⟩ := sector_exists T F p
  have K := L trivial h v
  filter_upwards [far_active p (f ⊔ g)] with W ha
  have hf' := ha.mono le_sup_left le_rfl
  have hg' := ha.mono le_sup_right le_rfl
  have fit : R.Fits h v m W (f ⊔ g) := K.active (hf.sup hg) ha
  apply le_antisymm
  · have h1 := rk_mono (hx.sp_joint L hf hz hg h v ha zero_le_one)
    rw [G.rk_sp _ _ zero_le_one, fit zero_le_one] at h1
    simpa using h1
  have hh : G.sp n v.1 (x W) 0 1 ⊔ G.sp n v.1 (z W) 0 1 ≤
      G.sp n v.1 (x W ⊔ z W) 0 1 :=
    sup_le (G.sp_mono _ le_sup_left _ _) (G.sp_mono _ le_sup_right _ _)
  rw [hx.active_sp L hf h v hf' zero_le_one, hz.active_sp L hg h v hg' zero_le_one] at hh
  have h1 := rk_mono hh
  rw [G.rk_sp _ _ zero_le_one, sub_zero, one_mul] at h1
  refine le_trans (ge_of_eq ?_) h1
  rw [eq_sub_iff_add_eq.mpr (rk_sup_add_rk_inf _ _)]
  rw [K.active hf hf' zero_le_one, K.active hg hg' zero_le_one, K.meet hf hg zero_le_one fit,
    sub_zero, one_mul, one_mul, hp, sub_eq_iff_eq_add, ← mul_add,
    ← Profile.mass_sup_add_mass_inf, ← mul_assoc m.ρ]
  exact mul_add ..

lemma sup (hs : Separates o) : R.Route (f ⊔ g) (fun W => x W ⊔ z W) := by
  refine route_of_tail ?_ ?_ L (hf.sup hg)
  · intro U W hw
    rw [Engine.zoom, Mor.push_sup, hx.zoom hw, hz.zoom hw]
  intro p t
  obtain ⟨W,hw,ha,e⟩ := ((far_ge t).and ((far_active p (f ⊔ g)).and
    (hx.far_rank L hf hz hg hs))).exists
  refine ⟨W,hw,G.finite_sup (hx.finite W) (hz.finite W),e.le,?_⟩
  intro n h v a b hab
  refine ge_of_eq (eq_of_le_of_rk_ge (hx.sp_joint L hf hz hg h v ha hab) ?_)
  rw [G.rk_sp _ _ hab, e, (L trivial h v).active (hf.sup hg) ha hab]

end Route

variable (L : R.Works S Set.univ)
include L

lemma route_zero : R.Route (F := F) (m := m) 0 (fun _ => ⊥) := by
  refine route_of_tail (fun _ _ _ => Mor.push_bot _) ?_ L .zero
  intro p t
  obtain ⟨W,hw,ha⟩ := ((far_ge (o := o) t).and (far_active (F := F) p 0)).exists
  refine ⟨W,hw,G.finite_iff.mpr ?_,?_,?_⟩
  · rw [G.d_bot]; simp
  · rw [rk_bot,Profile.mass_zero,mul_zero]
  intro n h v a b hab
  refine le_trans (ge_of_eq (eq_of_le_of_rk_ge bot_le ?_)) bot_le
  rw [(L trivial h v).active .zero ha hab, Profile.mass_zero, mul_zero, mul_zero, rk_bot]

variable {C : GField → ℝ} (narrow : ∀ c : Case o, c.Narrow → R.Shot Set.univ C c)
include narrow

lemma route_bin (b : Bin F) : ∃ x, R.Route (m := m) b.profile x := by
  have get (W : o.Width) : ∃ x : G.Slab F m W,
      b.active two < W.w → ∀ p, R.Shadow p b.profile x := by
    by_cases h : b.active two < W.w
    · obtain ⟨x,r,bud,cov⟩ := narrow ⟨F,b,m,W⟩ (by simpa [Case.Narrow,two,Bin.active] using h)
      exact ⟨x,fun _ p => ⟨bud.trans_lt (EReal.coe_lt_top _),r.le,
        fun h v _ _ hab => cov (Set.mem_univ p) h v hab⟩⟩
    exact ⟨⊥,fun e => (h e).elim⟩
  choose z hz using get
  let V (W : o.Width) := o.width (max W.w (b.active two+1))
  have hv W : (V W).w = max W.w (b.active two+1) :=
    width_w (W.nonneg.trans (le_max_left ..))
  have hi W : W.w ≤ (V W).w := by rw [hv]; exact le_max_left ..
  have ha W : b.active two < (V W).w := by
    rw [hv]; exact (lt_add_one _).trans_le (le_max_right ..)
  let x (W : o.Width) := G.zoom (z (V W)) W
  refine ⟨x, route_of_tail ?_ ?_ L b.step⟩
  · intro U W hw
    change G.zoom (G.zoom (z (V U)) U) W = G.zoom (z (V W)) W
    have h : G.zoom (z (V U)) (V W) = z (V W) := by
      have hh : (V W).w ≤ (V U).w := by rw [hv,hv]; gcongr
      have hs := (hz _ (ha U) two).zoom L trivial b.step hh
      exact hs.unique L trivial b.step
        ⟨b.cover two,(b.cover_charge two).le.trans (ha W).le⟩ (hz _ (ha W) two)
    rw [G.zoom_zoom _ hw, ← h, G.zoom_zoom _ (hi W)]
  intro p t
  obtain ⟨W,hw⟩ := (far_ge (o := o) t).exists
  exact ⟨W,hw,(hz _ (ha W) p).zoom L trivial b.step (hi W)⟩

end Roller

lemma bin_induction (hf : f.Step) (P : Profile F.G → Prop)
    (zero : P 0)
    (bin : ∀ b : Bin F, b.profile ≤ f → P b.profile)
    (join : ∀ g k : Profile F.G, g.Step → k.Step → g ≤ f → k ≤ f →
        (∀ z, g z = 0 ∨ k z = 0) → P g → P k → P (g ⊔ k)) :
    P f := by
  refine hf.induction P (by norm_num : (0:ℝ) < 0.54) zero ?_ join
  intro x y xy width g h
  rcases (f.nonneg_apply (Multiplicative.ofAdd y,g)).eq_or_lt with hz|hp
  · rw [← hz, show Profile.colored x y {g} 0 = 0 by
      ext z; simp [Profile.colored,Profile.coe_bar]]
    exact zero
  let b : Bin F := ⟨x,y,g,_,xy,width.le,hp⟩
  refine bin b (fun z => ?_)
  rw [Bin.apply]
  by_cases hz : z ∈ TimeGroup.rect b.x b.y {b.g}
  · rw [Set.indicator_of_mem hz]
    exact (h _ hz).ge
  rw [Set.indicator_of_notMem hz]
  exact f.nonneg_apply _

namespace Roller

lemma exists_route (L : R.Works S Set.univ) {C : GField → ℝ}
    (narrow : ∀ c : Case o, c.Narrow → R.Shot Set.univ C c)
    (hs : Separates o) (hf : f.Step) :
    ∃ x, R.Route (m := m) f x := by
  refine bin_induction hf (fun g => ∃ x, R.Route (m := m) g x)
    ⟨_,route_zero L⟩ (fun b _ => route_bin L narrow b) ?_
  rintro _ _ h k _ _ _ ⟨_,hx⟩ ⟨_,hz⟩
  exact ⟨_,hx.sup L h hz k hs⟩

end Roller
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
