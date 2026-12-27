module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.ApiPeel
public import OAI.NumberTheory.BirchSwinnertonDyer.PadMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.TailBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.FlagGrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Estimates for compatible linear changes on finite bands
-/

open Labels EquivLike _root_.Matrix Matrix _root_.Filter Filter Topology

namespace World.Sky

variable {S : World} {I : Span}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g : Matrix α α ℝ}

lemma caps_fit_impl : ∀ {b c} (p : FitsBands g b c)
    {x : S.Sky (Labels b)} {l u : ℝ}, x.Caps l u → (x.perm (toEquiv p.map)).Caps l u := by
  intro _ _ _ _ _ _ hx; exact hx.perm _

lemma fit_rate_impl : ∀ (α : Type) [Fintype α] [DecidableEq α] (B K : ℝ),
    ∃ K', ∀ {g : Matrix α α ℝ} {b c} (p : FitsBands g b c),
    EntryBound g B → EntryBound g⁻¹ B →
    ∀ {S : World} {I : Span} {t} {x : S.Sky (Labels b)}, x.BoundedBy I →
    (x.Cool I.lo K t → (x.perm (toEquiv p.map)).Cool I.lo K' t) ∧
    (x.Warm I.hi K t → (x.perm (toEquiv p.map)).Warm I.hi K' t) := by
  intro α _ _ B K
  obtain ⟨d, hd⟩ : ∃ d : ℤ, Fintype.card α * B ≤ (2:ℝ)^d := by
    obtain ⟨n,_,hn⟩ := exists_mem_Ico_zpow (show (0:ℝ) < max 1 (Fintype.card α * B)
      from lt_of_lt_of_le zero_lt_one (le_max_left ..)) (by norm_num : (1:ℝ)<2)
    exact ⟨_,(le_max_right ..).trans hn.le⟩
  refine ⟨max (buffered d (tinyK α (decay.viaPeel α K)))
    (buffered 0 (predictK α K (errorRate α (2 * Fintype.card α * B)))), ?_⟩
  intro g b c p hg hg' S I t x hx
  constructor
  · intro hc
    refine Cool.mono (cool_buffered (hx.perm _) ?_) (le_max_left ..) le_rfl
    intro j m hj
    rw [coolCost, show stride c j m = fun r => p.map (p.map.symm (stride c j m r))
      from funext fun _ => (p.map.apply_symm_apply _).symm, disp_perm,
      show t-j-d = t-↑(d+j) by push_cast; ring]
    apply disp_tiny hx hc (caps_beacon le_rfl I.le) (by push_cast; linarith)
    intro r
    apply (TinyMove.of_decode (tiny_stride c j m r)).run p.inv.pass hg'
    rw [zpow_add₀ (by norm_num)]
    gcongr
  · intro hc
    refine Warm.mono (warm_buffered (hx.perm _) ?_) (le_max_right ..) le_rfl
    intro j m hj
    rw [warmCost,perm_disp,sub_zero]
    exact read_predict hx hc ⟨I.le,le_rfl⟩ (sub_nonneg.mp hj) _
      (fun q => shannon_toggle_map p hg j q m)

/-! ## Continuity of block shear -/

private lemma wobble_shear_add {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [AddCommGroup Y]
    (x : S.Sky (X × Y)) (f g : X → Y) :
    x.wobble (shear fun u => f u + g u) ≤ x.wobble (shear f) + x.wobble (shear g) := by
  have e : shear (fun u => f u + g u) = (shear f).trans (shear g) := by
    ext <;> simp [sub_add_eq_sub_sub]
  rw [e]
  exact wobble_trans ..

section

variable {b : α ⊕ β → Band} {x : S.Sky (Labels b)} {K : ℝ} {n : ℤ}
  (hn : 0 ≤ (n:ℝ)) (hx : x.BoundedBy I)
include hn hx

omit [DecidableEq α] [DecidableEq β] in
private lemma small_shear_tiny (hc : x.Cool I.lo K 0)
    (f : Labels (b ∘ Sum.inl) → Labels (b ∘ Sum.inr))
    (hf : ∀ u, TinyMove (-n) (f u)) :
    ((toEquiv (bundle b)).symm ◂ₛ x).wobble (shear f) ≤
      decay (tinyK β (decay.viaPeel (α ⊕ β) K)) (0 - ↑(-n)) := by
  apply wobble_tiny (hz:=hx.perm (bundle b).symm) _ (by simpa only [Int.cast_neg, neg_nonpos]) f hf
  intro q hq i hi
  let e := toEquiv (bundle b)
  change (e.symm ◂ₛ x).wobble i ≤ _
  rw [wobble_rewire (j:=e.symm.trans (i.trans e)) e (perm_perm_symm _ _) (by simp)]
  apply wobble_low hx hc hq
  intro u
  obtain ⟨u,rfl⟩ := e.surjective u
  simp only [Equiv.trans_apply,e.symm_apply_apply]
  change extract _ _ (bundle b (i u)) = extract _ _ (bundle b u)
  rw [extract_bundle,extract_bundle,(hi u).1]
  exact congrArg (bundle _) (Prod.ext rfl (hi u).2)

omit [DecidableEq α] [DecidableEq β] in
private lemma small_shear_hot (hc : x.Warm I.hi K 0)
    (f : Labels (above (b ∘ Sum.inl) n) → Labels (b ∘ Sum.inr)) :
    ((toEquiv (bundle b)).symm ◂ₛ x).wobble (shear fun u => f (extract _ _ u)) ≤
      decay (decay.scale 2 (decay.viaPeel (α ⊕ β) K)) (n - 0) := by
  have hz : ((toEquiv (bundle b)).symm ◂ₛ x).BoundedBy I := hx.perm (bundle b).symm
  rw [← wobble_symm,← Trigger.of_left_gate]
  refine (relay_gate hz.upper _).trans ?_
  rw [perm_disp]
  have w := read_above hx hc le_rfl hn (fun v => f (((bundle (above b n)).symm v).1))
  exact (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2)).trans (decay.mul_le ..)

private def shearK (α β : Type) (K : ℝ) :=
  decay.plus (tinyK β (decay.viaPeel (α ⊕ β) K))
    (decay.scale 2 (decay.viaPeel (α ⊕ β) K))

private lemma small_shear (hc : x.Cool I.lo K 0) (hw : x.Warm I.hi K 0)
    {g : Matrix β α ℝ} {B : ℝ} (p : PassBands g (b ∘ Sum.inl) (b ∘ Sum.inr))
    (hg : EntryBound g B) (hs : Fintype.card α * B * (2:ℝ)^n ≤ 2^(-n)) :
    x.wobble (toEquiv (FitsBands.shear p).map) ≤ decay (shearK α β K) n := by
  obtain ⟨f,r,hf,hr⟩ := split_shear p hg hs
  have he := wobble_rewire (i:=(shear (Labels.run _ _ g)).symm)
    (j:=toEquiv (FitsBands.shear p).map)
    (toEquiv (bundle b)) (perm_perm_symm _ x)
    (fun u => (run_shear b g u).symm)
  rw [← he,wobble_symm,funext hr]
  have w := (wobble_shear_add ..).trans (add_le_add
    (small_shear_tiny hn hx hc f hf) (small_shear_hot hn hx hw r))
  rw [Int.cast_neg,zero_sub,neg_neg,sub_zero] at w
  exact w.trans (decay.add_le ..)

end

/-- Uniform small displacement on finite bands for small shear entries. -/
lemma eventually_small_shear (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : Matrix β α ℝ in 𝓝 0,
      ∀ {b} (p : PassBands g (b ∘ Sum.inl) (b ∘ Sum.inr))
        {x : S.Sky (Labels b)}, x.BoundedBy I →
        x.Cool I.lo K 0 → x.Warm I.hi K 0 →
        dist x (x.perm (toEquiv (FitsBands.shear p).map)) ≤ ε := by
  obtain ⟨n,hn,hd⟩ := ((eventually_ge_atTop (0:ℤ)).and
    (((decay_tendsto (shearK α β K)).comp tendsto_intCast_atTop_atTop).eventually
      (ge_mem_nhds hε))).exists
  have h : Continuous (fun B : ℝ => Fintype.card α * B * (2:ℝ)^n) := by fun_prop
  obtain ⟨B,hB,hs⟩ := ((eventually_mem_nhdsWithin).and
    ((h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)) |>.eventually
      (ge_mem_nhds (show _ < (2:ℝ)^(-n) by simp; positivity)))).exists
  have hg : ∀ᶠ g : Matrix β α ℝ in 𝓝 0, EntryBound g B := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : Continuous (fun g : Matrix β α ℝ => |g i j|) := by fun_prop
    apply (hc.tendsto 0).eventually (ge_mem_nhds _)
    simpa using (show 0 < B from hB)
  filter_upwards [hg] with g hg b p x hx hc hw
  exact (small_shear (by exact_mod_cast hn) hx hc hw p hg hs).trans hd

/-! ## Finite compatibility -/

lemma pair_fit {b c : α ⊕ β → Band} {h : Matrix β β ℝ}
    (p : FitsBands g (b ∘ Sum.inl) (c ∘ Sum.inl))
    (q : FitsBands h (b ∘ Sum.inr) (c ∘ Sum.inr))
    (x : S.Sky (Labels (b ∘ Sum.inl))) (y : S.Sky (Labels (b ∘ Sum.inr))) :
    (pairBand b x y).perm (toEquiv (p.block q).map) =
      pairBand c (x.perm (toEquiv p.map)) (y.perm (toEquiv q.map)) := by
  unfold pairBand
  dance
  exact fun _ _ => run_block b c g h _

lemma grade_block_fit {b c : α ⊕ β → Band} {h : Matrix β β ℝ}
    (p : FitsBands g (b ∘ Sum.inl) (c ∘ Sum.inl))
    (q : FitsBands h (b ∘ Sum.inr) (c ∘ Sum.inr))
    (x : S.Sky (Labels b)) :
    (x.perm (toEquiv (p.block q).map)).fstBand = x.fstBand.perm (toEquiv p.map) ∧
    (x.perm (toEquiv (p.block q).map)).sndBand = x.sndBand.perm (toEquiv q.map) := by
  unfold fstBand sndBand
  apply grade_congr
  dance
  intro u
  obtain ⟨z,rfl⟩ := (toEquiv (bundle b)).surjective u
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_eq]
  exact run_block b c g h z

lemma grade_shear_fit {b : α ⊕ β → Band} {f : Matrix β α ℝ}
    (p : FitsBands (shearMatrix f) b b)
    {x : S.Sky (Labels b)} (hx : x.Capped) :
    (x.perm (toEquiv p.map)).fstBand = x.fstBand ∧
    (x.perm (toEquiv p.map)).sndBand = x.sndBand := by
  obtain ⟨_,_,hx⟩ := hx
  have h := hx.grade_perm (e:=toEquiv p.map) (q:=.refl _) (k:=.refl _) (bundle_shear_respects b f)
  rw [perm_refl,perm_refl] at h
  exact h

lemma netLen_fit {b c} (p : FitsBands g b c) (x : S.Sky (Labels b)) :
    (x.perm (toEquiv p.map)).netLen I =
      x.netLen I - I.width * Real.log |g.det| := by
  rw [netLen, netLen, len_perm, p.baseLen, sub_add_eq_sub_sub]

lemma reindex_fit (e : α ≃ β) {b c}
    (p : FitsBands g (b ∘ e) (c ∘ e))
    (x : S.Sky (Labels (b ∘ e))) :
    (x.perm (toEquiv (relabel e b))).perm (toEquiv (p.reindex e).map) =
      (x.perm (toEquiv p.map)).perm (toEquiv (relabel e c)) := by
  dance
  exact run_reindex e e b c g

lemma perm_fit (e : α ≃ α) (b) (x : S.Sky (Labels (b ∘ e))) :
    x.perm (toEquiv (FitsBands.perm e b).map) = x.perm (toEquiv (relabel e b)) := by
  dance
  exact run_perm e b

lemma shift_fit (S : World) (c : α → Band) (k : ℤ) :
    ∃ b, ∃ p : FitsBands ((2:ℝ)^k • 1) b c, ∀ {t K h} {x : S.Sky (Labels b)},
      (x.Cool t K h → (x.perm (toEquiv p.map)).Cool t K (h+k)) ∧
      (x.Warm t K h → (x.perm (toEquiv p.map)).Warm t K (h+k)) := by
  obtain ⟨b,p,ht,hs⟩ := shift_scalar_labels c k
  refine ⟨b,p,?_⟩
  intro t K h x
  constructor <;> intro hx i m <;>
    obtain ⟨j,rfl⟩ : ∃ j, i = j+k := ⟨i-k, by simp⟩
  · rw [coolCost,funext (hs j m),disp_perm,Int.cast_add,add_sub_add_right_eq_sub]
    exact hx j m
  · rw [warmCost,perm_disp]
    change x.disp (fun a => toggle _ _ _ (p.map a)) _ ≤ _
    rw [funext (ht j m),Int.cast_add,add_sub_add_right_eq_sub]
    exact hx j m

end World.Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
