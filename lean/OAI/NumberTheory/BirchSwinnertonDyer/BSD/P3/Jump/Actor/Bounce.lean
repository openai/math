module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Time
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Rack


noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} {u : Pitch}

namespace Actor
open Phase
open AInf (θ)

/-- K lies strictly inside I. -/
def Inset (K I : NonemptyInterval ℝ) := I.fst < K.fst ∧ K.snd < I.snd

structure Seed (A : Actor p X) (k : Console (Cp p) (End X) u) : Prop extends A.Centered k where
  size : k.Sized
  near {I J} (hi : Inset I u.span) (hj : Inset J u.span)
      {j w x} (hw : J.length ≤ w) (hs : w < wave p j x)
      (hl : J.fst < I.fst + wave p j x) (hr : I.snd + wave p j x < J.snd) :
    ∃ U ∈ 𝓝 x, ∀ B, MeasurableSet B → B ⊆ U →
    ∀ a, Sends (k.shift J - A.twist j a) (A.space B ⊓ k.band I)
      (k.van (θ a) w ⊔ A.ash j)

variable {A : Actor p X} {k : Console (Cp p) (End X) u}
  {I J K : NonemptyInterval ℝ} {j : ℤ} {r : ℝ} {B : Set ℝ}

lemma Inset.le (h : Inset K I) : K ≤ I := ⟨h.1.le,h.2.le⟩

lemma Inset.length (h : Inset K I) : K.length < I.length := sub_lt_sub h.2 h.1

lemma Inset.split (h : Inset K I) : ∃ H, Inset K H ∧ Inset H I := by
  obtain ⟨a,ha,ha'⟩ := exists_between h.1
  obtain ⟨b,hb,hb'⟩ := exists_between h.2
  exact ⟨⟨(a,b),ha'.le.trans (K.fst_le_snd.trans hb.le)⟩,⟨ha',hb⟩,ha,hb'⟩


lemma Inset.trans_le (h : Inset I J) (hle : J ≤ K) : Inset I K :=
  ⟨lt_of_le_of_lt hle.1 h.1,h.2.trans_le hle.2⟩

lemma Inset.subset (h : Inset I J) (hle : K ≤ I) : Inset K J :=
  ⟨h.1.trans_le hle.1, lt_of_le_of_lt hle.2 h.2⟩

lemma Inset.flip (h : Inset I u.span) : Inset (u.flipI I) u.span := by
  rw [← u.flipI_span]
  exact ⟨sub_lt_sub_left h.2 _,sub_lt_sub_left h.1 _⟩

namespace Seed

lemma patch_le (seed : A.Seed k) {S}
    (h : ∀ x ∈ closure (B ∩ strip p),
      ∃ U ∈ 𝓝 x, ∀ B', MeasurableSet B' → B' ⊆ U → B' ⊆ B →
        A.space B' ⊓ k.band I ≤ S) :
    A.space B ⊓ k.band I ≤ S := by
  refine FM.le_iff.mpr fun {f} hf => ?_
  obtain ⟨hf,hb⟩ := FM.mem_inf.mp hf
  refine patch_on (p := p) A.range hf (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) ?_
  intro x hx
  obtain ⟨U,hU,h⟩ := h x hx
  exact ⟨U,hU,fun B' mb hs he => mem_of_le (h B' mb hs he)
    (FM.mem_inf.mpr ⟨act_mem_reach ..,(seed.time _).band hb⟩)⟩

/-- Strict shift. -/
structure Room (I J : NonemptyInterval ℝ) (r v : ℝ) : Prop where
  step : r ≤ v
  left : J.fst < I.fst + v
  right : I.snd + v < J.snd


lemma forward (seed : A.Seed k) (hi : Inset I u.span) (hj : Inset J u.span)
    (hw : J.length < r)
    (h : ∀ x ∈ closure (B ∩ strip p), Room I J r (wave p j x))
    {f} (hf : f ∈ A.space B) (hb : f ∈ k.band I) (a) :
    k.shift J ❯ f - A.twist j a ❯ f ∈ k.van (θ a) r ⊔ A.ash j := by
  rw [← sub_act]
  suffices Sends (k.shift J - A.twist j a)
      (A.space B ⊓ k.band I) (k.van (θ a) r ⊔ A.ash j) from this (FM.mem_inf.mpr ⟨hf,hb⟩)
  have lim : Tendsto (fun s => k.van (θ a) s ⊔ A.ash j) (𝓝[<] r) (𝓝 (k.van (θ a) r ⊔ A.ash j)) :=
    (seed.size.continuous_van _).continuousWithinAt.tendsto.sup_nhds tendsto_const_nhds
  refine sends_push.mpr (ge_of_tendsto lim ?_)
  filter_upwards [Ioo_mem_nhdsLT hw] with s hs
  refine sends_push.mp (sends_pull.mpr (seed.patch_le ?_))
  intro x hx
  obtain ⟨step,left,right⟩ := h x hx
  obtain ⟨U,hU,h⟩ := seed.near hi hj hs.1.le (hs.2.trans_le step) left right
  exact ⟨U,hU,fun B' mb hsub _ => sends_pull.mp (h B' mb hsub _)⟩

def target (A : Actor p X) (k : Console (Cp p) (End X) u) (j J r a) :=
  Subobject.pull (k.shift J - A.twist j a).coeHom
    (k.van (θ a) r ⊔ A.ash j) ⊓
  Subobject.pull (A.twist j a * k.shift J - 1).coeHom
    (k.flip.van (θ a) r ⊔ A.ash j)

lemma bounce (seed : A.Seed k) (flip : A.Seed k.flip) {H L : NonemptyInterval ℝ}
    (hi : Inset H u.span) (hj : J ≤ u.span) (hk : I ≤ H) (hl : Inset L J)
    (hw : J.length ≤ r) (h₂ : H.length < r)
    (h : ∀ x ∈ closure (B ∩ strip p), Room I L r (wave p j x))
    (h' : ∀ x ∈ closure (B ∩ strip p),
      Room (u.flipI L) (u.flipI H) r (wave p j x)) (a) :
    A.space B ⊓ k.band I ≤ target A k j J r a := by
  refine FM.le_iff.mpr fun {f} hf => ?_
  obtain ⟨hf,hb⟩ := FM.mem_inf.mp hf
  have inset := hl.trans_le hj
  have fw := seed.forward (hi.subset hk) inset (hl.length.trans_le hw) h hf hb
  let g := k.shift L ❯ f
  have gb : g ∈ k.band L := k.apply_shift inset.le f
  have hm : g - f ∈ k.van 1 r ⊔ A.ash j := by simpa using fw 1
  have e : k.shift J ❯ f - g ∈ A.ash j :=
    (seed.toCentered.ash j).shift_sub hj (mem_of_le (k.band_mono hl.le) gb)
      (mem_of_le (sup_le_sup_right (k.van_anti _ hw) _) (by
        rw [← neg_sub]
        exact Subobject.neg_mem _ hm))
  rw [target,FM.mem_inf,mem_pull,mem_pull]
  change (_ - _) ❯ f ∈ _ ∧ (_ - _) ❯ f ∈ _
  rw [sub_act,sub_act,one_act,mul_act]
  constructor
  · rw [← sub_add_sub_cancel (k.shift J ❯ f) g]
    exact Subobject.add_mem _ (mem_of_le le_sup_right e) (fw a)
  rw [← sub_add_sub_cancel _ (A.twist j a ❯ g), ← map_sub]
  refine Subobject.add_mem _ (mem_of_le le_sup_right (A.twist_ash j a e)) ?_

  have hw' : (u.flipI H).length < r := by rwa [u.length_flipI]
  have bw := flip.forward inset.flip hi.flip hw' h'
    ((seed.toCentered.space B).shift L hf)
    (show g ∈ k.flip.band _ by rw [k.flip_band];exact gb) a
  have e' : k.flip.shift (u.flipI H) ❯ g - f ∈ A.ash j :=
    (flip.toCentered.ash j).shift_sub hi.flip.le
      (by rw [k.flip_band];exact mem_of_le (k.band_mono hk) hb)
      (mem_of_le (sup_le_sup_right (k.flip.van_anti _ hw'.le) _)
        (by rw [k.flip_van_one (by simp)];exact hm))
  rw [← sub_add_sub_cancel _ (k.flip.shift (u.flipI H) ❯ g), ← neg_sub _ (A.twist j a ❯ g)]
  exact Subobject.add_mem _ (Subobject.neg_mem _ bw) (mem_of_le le_sup_right e')

lemma bounce_seed {x} (h : Flight I J r (wave p j x)) (hK : Inset K I) (u : Pitch) :
    ∃ H L, K ≤ H ∧ Inset H I ∧ Inset L J ∧ H.length < r ∧
    ∃ U ∈ 𝓝 x, ∀ y ∈ closure U, r ≤ wave p j y →
      Room K L r (wave p j y) ∧ Room (u.flipI L) (u.flipI H) r (wave p j y) := by
  obtain ⟨H,hK,hH⟩ := hK.split
  obtain ⟨M,hK,hM⟩ := hK.split
  let L := M + NonemptyInterval.pure (wave p j x)
  have hmi := hM.trans_le hH.le
  have hL : Inset L J :=
    Inset.trans_le ⟨add_lt_add_of_lt_of_le hmi.1 le_rfl,
      add_lt_add_of_lt_of_le hmi.2 le_rfl⟩ h.shift
  have hi : I.length ≤ J.length := by simpa using length_mono h.shift
  have hh := hH.length.trans_le (hi.trans h.width)
  refine ⟨H,L,hK.le.trans hM.le,hH,hL,hh,?_⟩
  have e₁ : (u.flipI H).fst < (u.flipI L).fst + wave p j x := by
    change _ - H.snd < u.aperture - (M.snd + _) + _
    linarith! [hM.2]
  have e₂ : (u.flipI L).snd + wave p j x < (u.flipI H).snd := by
    change u.aperture - (M.fst + _) + _ < _ - H.fst
    linarith! [hM.1]
  have pair (I J : NonemptyInterval ℝ)
      (a : J.fst < I.fst + wave p j x) (b : I.snd + wave p j x < J.snd) :
      ∀ᶠ y in 𝓝 x, r ≤ wave p j y → Room I J r (wave p j y) := by
    have w := (continuous_wave p j).tendsto x
    filter_upwards [(w.const_add _).eventually (lt_mem_nhds a),
      (w.const_add _).eventually (gt_mem_nhds b)] with y hy hy' hr
    exact ⟨hr,hy,hy'⟩
  obtain ⟨U,hU,hc,hs⟩ := exists_mem_nhds_isClosed_subset
    ((pair K L (add_lt_add_of_lt_of_le hK.1 le_rfl)
      (add_lt_add_of_lt_of_le hK.2 le_rfl)).and (pair _ _ e₁ e₂))
  exact ⟨U,hU,by rw [hc.closure_eq];exact fun y hy hr => ⟨(hs hy).1 hr,(hs hy).2 hr⟩⟩


lemma band_trim (sz : k.Sized) (hi : I ≤ u.span) {S T : Subobject X}
    (h : ∀ K, Inset K I → S ⊓ k.band K ≤ T) :
    S ⊓ k.band I ≤ T := by
  by_cases hz : I.length = 0
  · rw [k.band_zero hz, inf_bot_eq]; exact bot_le
  have hp : 0 < I.length := I.length_nonneg.lt_of_ne (Ne.symm hz)
  let trim (x : ℝ) : NonemptyInterval ℝ :=
    ⟨(I.fst+x,max (I.fst+x) (I.snd-x)),le_max_left ..⟩
  have ev : ∀ᶠ x in 𝓝[>] (0:ℝ), Inset (trim x) I ∧
      (trim x).length = I.length - 2*x := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hp)] with x ⟨hx,hx'⟩
    unfold NonemptyInterval.length at hx' ⊢
    have he : I.fst+x ≤ I.snd-x := by linarith
    simp only [trim,Inset,max_eq_right he]
    exact ⟨⟨by linarith,by linarith⟩,by ring⟩

  have ht : Tendsto (fun x => k.band (trim x)) (𝓝[>] (0:ℝ))
      (𝓝 (k.band I)) := by
    have g := ((show Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).const_mul 2).div_const u.aperture |>.mul_const (len X)
    rw [mul_zero,zero_div,zero_mul] at g
    refine tendsto_iff_dist_tendsto_zero.mpr (g.congr' ?_)
    filter_upwards [ev] with x hx
    rw [dist_comm,dist_eq_size_sub (k.band_mono hx.1.le),
      sz hi,sz (hx.1.le.trans hi),hx.2]
    ring!
  exact le_of_tendsto (tendsto_const_nhds.inf_nhds ht) (ev.mono fun _ hx => h _ hx.1)


lemma extend_flight
    (h : ∀ x ∈ B, Flight I J r (wave p j x)) {x} (hx : x ∈ closure B) :
    Flight I J r (wave p j x) := by
  have cw := continuous_wave p j
  have le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (he : ∀ y ∈ B, f y ≤ g y) := le_on_closure he hf.continuousOn hg.continuousOn hx
  exact ⟨le continuous_const continuous_const (fun y hy => (h y hy).width),
    le continuous_const cw (fun y hy => (h y hy).step),
    le continuous_const (cw.const_add I.fst) (fun y hy => (h y hy).shift.1),
    le (cw.const_add I.snd) continuous_const (fun y hy => (h y hy).shift.2)⟩


lemma sharp (seed : A.Seed k) (flip : A.Seed k.flip) : A.Sharp k where
  toCentered := seed.toCentered
  leap {_ _} hi hj {_ _ _} h a := by
    rw [sends_pull,sends_pull,← le_inf_iff]
    refine band_trim seed.size hi fun K hK => seed.patch_le fun x hx => ?_
    have fx := extend_flight h (closure_mono inter_subset_left hx)
    obtain ⟨H,L,hKH,hHI,hL,h₂,U,hU,h'⟩ := bounce_seed fx hK u
    refine ⟨U,hU,fun B' _ hu hb => ?_⟩
    have hh (y) (hy : y ∈ closure (B' ∩ strip p)) :=
      h' y (closure_mono (inter_subset_left.trans hu) hy)
        (extend_flight h (closure_mono (inter_subset_left.trans hb) hy)).step
    exact seed.bounce flip (hHI.trans_le hi) hj hKH hL fx.width h₂
      (fun y hy => (hh y hy).1) (fun y hy => (hh y hy).2) a

end Seed
end Actor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
