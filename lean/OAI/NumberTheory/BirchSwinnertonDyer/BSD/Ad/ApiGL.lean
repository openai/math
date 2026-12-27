module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
# Linear changes: consequences and routing

Words in staggered self-grid maps are dense in |det|=1
(see `GridWord.approx`). Implement each such word in
expanding windows by permutations routing values; see
`Pad.route`.
-/

open _root_.Matrix Matrix CAT _root_.Filter Filter Topology EquivLike

namespace World.Pad

variable {S : World} {I : Span}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g : Matrix α α ℝ} {h : Matrix β β ℝ}

@[simp] lemma act_one (x : S.Pad I α) : x.act 1 = x := by
  simpa using act_perm (Equiv.refl α) x

@[simp] lemma act_inv_act (g : Matrix α α ℝ) (x : S.Pad I α) :
    (x.act g).act g⁻¹ = x := by
  by_cases hg : g.det = 0
  · rw [act_singular hg, act_singular (by simp [hg])]
  · rw [← act_mul (by simp [hg]) hg, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), act_one]

@[simp] lemma act_act_inv (g : Matrix α α ℝ) (x : S.Pad I α) :
    (x.act g⁻¹).act g = x := by
  by_cases hg : g.det = 0
  · rw [act_singular hg, act_singular (by simp [hg])]
  · rw [← act_mul hg (by simp [hg]), mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), act_one]

lemma act_eq_iff (g : Matrix α α ℝ) (x y : S.Pad I α) :
    x.act g = y ↔ x = y.act g⁻¹ := by constructor <;> rintro rfl <;> simp

@[simp] lemma dist_act (g : Matrix α α ℝ) (x y : S.Pad I α) :
    dist (x.act g) (y.act g) = dist x y :=
  (isometry_act g).dist_eq ..

lemma act_mix (g : Matrix α α ℝ) (t : ℝ) (x y : S.Pad I α) :
    (mix t x y).act g = mix t (x.act g) (y.act g) :=
  (isometry_act g).catMix ..

lemma tendsto_act {ι : Type*} {l : Filter ι} {f : ι → Matrix α α ℝ}
    {X : ι → S.Pad I α} {x : S.Pad I α}
    (hf : Tendsto f l (𝓝 g)) (hg : g.det ≠ 0) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => (X i).act (f i)) l (𝓝 (x.act g)) :=
  (continuousAt_act hg x).tendsto.comp (hf.prodMk_nhds hx)

lemma head_act_blockSum (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (z : S.Pad I (α ⊕ β)) :
    (z.act (blockSum g h)).head = z.head.act g :=
  (grade_act hg hh 0 z).1

lemma tail_act_blockSum (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (z : S.Pad I (α ⊕ β)) :
    (z.act (blockSum g h)).tail = z.tail.act h :=
  (grade_act hg hh 0 z).2

@[simp] lemma head_act_shear (f : Matrix β α ℝ) (z : S.Pad I (α ⊕ β)) :
    (z.act (shearMatrix f)).head = z.head := by
  rw [shearMatrix, (grade_act (by simp) (by simp) _ _).1, act_one]

@[simp] lemma tail_act_shear (f : Matrix β α ℝ) (z : S.Pad I (α ⊕ β)) :
    (z.act (shearMatrix f)).tail = z.tail := by
  rw [shearMatrix, (grade_act (by simp) (by simp) _ _).2, act_one]

end World.Pad

lemma EntryBound.both {α : Type} [Fintype α] [DecidableEq α] (g : Matrix α α ℝ) :
    ∃ B, EntryBound g B ∧ EntryBound g⁻¹ B := by
  obtain ⟨A,hA⟩ := EntryBound.exists_bound g
  obtain ⟨B,hB⟩ := EntryBound.exists_bound g⁻¹
  exact ⟨max A B,hA.mono (le_max_left ..),hB.mono (le_max_right ..)⟩

namespace World.Pad

variable {S : World} {I : Span} {α : Type} [Fintype α] [DecidableEq α]
  {g : Matrix α α ℝ} {x : S.Pad I α}

lemma Local.act (hx : x.Local) (g : Matrix α α ℝ) : (x.act g).Local := by
  obtain ⟨B,b,bi⟩ := EntryBound.both g
  obtain ⟨K,hc,hw⟩ := hx
  obtain ⟨K',e⟩ := act_rate α B K
  exact ⟨K',(e b bi).1 hc,(e b bi).2 hw⟩

end World.Pad

namespace World.Ambient

variable {S : World} {I : Span} {α : Type} [Finite α]
  {z : S.Ambient I α} {b c : ℕ → α → Band}
  {X Y : ∀ n, S.Sky (Labels (b n))}

lemma Conv.dist_zero (hx : z.Conv X) (hy : z.Conv Y) :
    Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 0) := by
  simpa using hx.dist_lim hy

lemma Conv.of_dist_zero (hx : z.Conv X)
    (hy : Tendsto (fun n => dist (X n) (Y n)) atTop (𝓝 0)) :
    z.Conv Y :=
  ⟨hx.wide,hx.tends.congr_dist (by simpa)⟩

lemma Conv.expand (hx : z.Conv X) (le : ∀ᶠ n in atTop, b n ≤ c n) :
    z.Conv (fun n => (X n).expand I (c n)) := by
  refine ⟨tendsto_atTop_mono' _ le hx.wide, hx.tends.congr' ?_⟩
  filter_upwards [le] with n hn
  exact (insertBand_expand hn I (X n)).symm

end World.Ambient

namespace World.Pad

variable {S : World} {I : Span} {α : Type} [Fintype α] [DecidableEq α]
  {g : Matrix α α ℝ} {x : S.Pad I α}

section

variable {b c : ℕ → α → Band} {X : ∀ n, S.Sky (Labels (b n))}

lemma conv_act (hx : x.val.Conv X)
    (p : ∀ n, FitsBands g (b n) (c n)) (hc : Tendsto c atTop atTop) :
    (x.act g).val.Conv (fun n => (X n).perm (toEquiv (p n).map)) := by
  apply ((x.act g).approx_view hc).toConv.of_dist_zero
  refine ((x.approx_view hx.wide).toConv.dist_zero hx).congr fun n => ?_
  rw [view_act (p n), Sky.dist_perm]

lemma Approx.act (hx : x.Approx X)
    (p : ∀ n, FitsBands g (b n) (c n)) (hc : Tendsto c atTop atTop) :
    (x.act g).Approx (fun n => (X n).perm (toEquiv (p n).map)) := by
  refine ⟨conv_act hx.toConv p hc, ?_⟩
  filter_upwards [hx.bounded] with n hn using Sky.caps_fit (p n) hn

lemma Rated.act (hx : x.Rated X)
    (p : ∀ n, FitsBands g (b n) (c n)) (hc : Tendsto c atTop atTop) :
    (x.act g).Rated (fun n => (X n).perm (toEquiv (p n).map)) := by
  obtain ⟨K,hK⟩ := hx.rate
  obtain ⟨B,b',bi⟩ := EntryBound.both g
  obtain ⟨K',e⟩ := Sky.fit_rate α B K
  refine ⟨hx.toApprox.act p hc,K',?_⟩
  filter_upwards [hx.bounded, hK] with n cap rate
  exact ⟨(e (p n) b' bi cap).1 rate.1,(e (p n) b' bi cap).2 rate.2⟩

end

private lemma inner_act {a b : α → Band} {h : FitsBands g a a}
    {p : Equiv.Perm (Labels b)} (hp : Routes.inner h p) :
    ((x.view a).expand I b).perm p =
      ((x.act g).view a).expand I b := by
  obtain ⟨_,_,_,u,v,e⟩ := hp
  rw [Sky.expand_eq I u v, Sky.expand_eq I u v, view_act h]
  unfold Sky.stack
  dance
  exact e

private lemma inner_le {a b : α → Band} {h : FitsBands g a a}
    {p : Equiv.Perm (Labels b)} (hp : Routes.inner h p) :
    a ≤ b := by
  obtain ⟨_,_,_,u,v,_⟩ := hp
  exact v.left.trans u.right

private lemma inner_conv {p : ∀ n, Equiv.Perm (Labels (window α n))}
    {a : ℕ → α → Band} (ha : Tendsto a atTop atTop)
    (hp : ∀ᶠ n in atTop, ∃ h : FitsBands g (a n) (a n), Routes.inner h (p n))
    {X : ∀ n, S.Sky (Labels (window α n))} (hx : x.val.Conv X) :
    (x.act g).val.Conv (fun n => (X n).perm (p n)) := by
  have le : ∀ᶠ n in atTop, a n ≤ window α n :=
    hp.mono (by rintro n ⟨h,hp⟩; exact inner_le hp)
  apply (((x.act g).approx_view ha).toConv.expand le).of_dist_zero
  refine (((x.approx_view ha).toConv.expand le).dist_zero hx).congr' ?_
  filter_upwards [hp] with n hn
  obtain ⟨_,hn⟩ := hn
  rw [← inner_act hn, Sky.dist_perm]

end World.Pad

lemma GridWord.dyMat {α : Type*} [Fintype α] [DecidableEq α]
    {g : Matrix α α ℝ} (hg : GridWord g) : DyMat g := by
  induction hg with
  | of h => exact h.staggerIso.dyMat
  | mul _ _ u v => exact u.mul v

namespace World.Pad

theorem route {α : Type} [Fintype α] [DecidableEq α]
    {g : Matrix α α ℝ} (hg : GridWord g) :
    ∃ p : ∀ n, Equiv.Perm (Labels (window α n)), Routes g p ∧
      ∀ {S : World} {I : Span} {x : S.Pad I α} {X : ∀ n, S.Sky (Labels (window α n))},
      x.val.Conv X → (x.act g).val.Conv (fun n => (X n).perm (p n)) := by
  induction hg with
  | of h =>
    obtain ⟨p,r,a,ha,hp⟩ := Routes.ofGrid h
    exact ⟨p,r,inner_conv ha hp⟩
  | mul h k ih ik =>
    obtain ⟨p,r,hp⟩ := ih
    obtain ⟨q,s,hq⟩ := ik
    refine ⟨_,r.mul s h.dyMat,?_⟩
    intro S I x X hx
    simpa only [act_mul h.det k.det, Sky.perm_trans] using hp (hq hx)

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
