module

public import OAI.NumberTheory.BSD.C04.D.Finish.Independence
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
import OAI.NumberTheory.BSD.Central.Arith.Selector
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.C03.Place.Spec

/-!
# Local contact and crossing

Spec-profile inclusions across arrows are checked at sufficiently
large width, inside the tape there. For crossing, we apply this at
the sector block and with corresponding pitch label transported by
the stated action.

We then package `PacketLaw` for frames.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual Function
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C04.Finish

namespace Leaf

variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
  (L : Leaf S E ι)

section
variable (s : Sector) (t : ℝ) {B C : Box}
    (f : ∀ w, (S.sector s).RL t (L.X.slot B w) ⟶ₒ (S.sector s).RL t (L.X.slot C w))

private structure Across : Prop where
  eval (w : ℝ) :
    f w ∘ₒ rmap (S.sector s) t (L.X.eval B w) =
      rmap (S.sector s) t (L.X.eval C w)
  rad (p : goodPrimes E) {a b : ℝ} (h : a ≤ b) :
    f b ∘ₒ rmap (S.sector s) t (L.X.srad B p h) =
      rmap (S.sector s) t (L.X.srad C p h) ∘ₒ f a

variable [SlotAPI]

private lemma across_of_event (hs : s.p ∈ goodPrimes E) (hf : L.Across s t f)
    {U : L.X.SlotCuts B} {V : L.X.SlotCuts C}
    (hu : L.X.DFollows B U) (hv : L.X.DFollows C V)
    (he : ∀ᶠ w in atTop,
      (f w).dmap ((S.sector s).dspec t _ (V w)) ≤ (S.sector s).dspec t _ (U w))
    (a : ℝ) :
    (f a).dmap ((S.sector s).dspec t _ (V a)) ≤ (S.sector s).dspec t _ (U a) := by
  obtain ⟨w, hw, h⟩ := (he.and (eventually_ge_atTop a)).exists
  obtain ⟨p,hp⟩ := (env S E).exists_ne ⟨_,hs⟩
  rw [← hu p h, ← hv p h,
    ← rmap_dspec _ _ _ (L.rad_inj s hs B h hp t),
    ← rmap_dspec _ _ _ (L.rad_inj s hs C h hp t),
    ← Hom.comp_dmap, ← hf.rad, Hom.comp_dmap]
  exact Hom.dmap_mono _ hw

private lemma across_prof (hs : s.p ∈ goodPrimes E) (hf : L.Across s t f)
    {v : Col ι} (hv : v.Allowed) {P Q : Pt}
    (hp : ClearLabel E s.p P) (hq : ClearLabel E s.p Q)
    {β : ℝ} (hβ : 0 < β) {d d' : ℝ} (ht : 0 < t)
    (hi : ∀ᶠ w in atTop,
      TapeIncl (S.tapeOverlap _) s t
        (L.g w (.pt C.band v P β d)) (L.g w (.pt B.band v Q β d')))
    (a : ℝ) :
    (f a).dmap ((S.sector s).dspec t _ (L.prof C a v P β d)) ≤
      (S.sector s).dspec t _ (L.prof B a v Q β d') := by
  refine L.across_of_event s t f hs hf (L.prof_follows hv hq.alg hβ B d')
    (L.prof_follows hv hp.alg hβ C d) ?_ a
  filter_upwards [hi, L.spec_prof_eventually hv s hs hp hβ C t d,
    L.spec_prof_eventually hv s hs hq hβ B t d',
    eventually_ge_atTop (B.h * Real.log s.p.val)] with w hw hc hb he
  rw [← Hom.dcomap_dmap_of_injective (L.ev_inj s hs he t)
      ((S.sector s).dspec _ _ (L.prof B w v Q β d')),
    ← Hom.dmap_le_iff_le_dcomap, hb]
  refine le_inf (Hom.dmap_le_drange ..) ?_
  rw [← Hom.comp_dmap, hf.eval, hc]
  refine le_trans inf_le_right (inf_eq_left.mp (eq_of_len_eq inf_le_left ?_))
  rw [← S.tapeOverlap_eq_len, hw t ht le_rfl, AC.Place.len_dspec, max_eq_left ht.le]

end

variable [SlotAPI]

lemma contact_prof {v : Col ι} (hv : v.Allowed)
    (s : Sector) (hs : s.p ∈ goodPrimes E) (hun : Unram s.F s.p)
    {P Q : Pt} (hp : P ∈ Defined E s.F) (hq : Q ∈ Defined E s.F)
    (hc : 0 < contact E s.v.world P Q) {d d' : ℝ} (hd : 0 < d) (hd' : d < d')
    (B : Box) (a : ℝ) :
    let t := (d'-d) * contact E s.v.world P Q * B.band.lower
    (S.sector s).dspec t _ (L.prof B a v P 1 d) ≤
      (S.sector s).dspec t _ (L.prof B a v Q 1 d') := by
  intro t
  have ht : 0 < t := mul_pos (mul_pos (sub_pos.mpr hd') hc) B.band.lower_pos
  have hf : L.Across (B := B) (C := B) s t (fun _ => Obj.id _) :=
    ⟨fun _ => by simp, fun _ _ => by simp⟩
  rw [← Hom.id_dmap ((S.sector s).dspec _ _ (L.prof _ _ _ P ..))]
  refine L.across_prof s t _ hs hf hv
    ⟨s.F, inferInstance, inferInstance, hun, hp⟩
    ⟨s.F, inferInstance, inferInstance, hun, hq⟩
    zero_lt_one ht ?_ a
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (d' * Real.log s.p.val)]
    with w hw ht'
  exact (L.law hw).pt_contact s hs hun _ hv hp hq hc hd hd' ht'

section

variable (s : Sector) (hs : s.p ∈ goodPrimes E) {B C : Box} {t : ℝ}

private def block {U V : S.A.Bundle}
    (f : (S.place s.p).R t U ⟶ₒ (S.place s.p).R t V) :
    (S.sector s).RL t U ⟶ₒ (S.sector s).RL t V :=
  (S.sector s).wrapRHom t U t V ((S.place s.p).block (S.sector s) f)

omit [SlotAPI] in
private lemma block_comp {U V W : S.A.Bundle}
    (g : (S.place s.p).R t V ⟶ₒ (S.place s.p).R t W)
    (f : (S.place s.p).R t U ⟶ₒ (S.place s.p).R t V) :
    block s (g ∘ₒ f) = block s g ∘ₒ block s f := by
  unfold block
  rw [(S.branch s.v).block_comp, (S.sector s).wrapRHom_comp]

omit [SlotAPI] in
private lemma block_red {U V : S.A.Bundle} (f : U ⟶ᵦ V) :
    block s (f.red (S.place s.p) t) = rmap (S.sector s) t f := by
  unfold block AC.Bundle.Hom.red rmap
  rw [(S.branch s.v).block_red, (S.sector s).wrapRHom_red]

include hs

private lemma across_cross (hc : CrossSpec s.p t B C) :
    L.Across s t (fun w => block s (L.X.cross (S.place s.p) t B C w)) := by
  have hh := L.pre.hasCross ⟨_,hs⟩ hc
  exact ⟨fun w => by rw [← block_red, ← block_red, ← block_comp, hh.eval],
    fun q _ _ h => by rw [← block_red, ← block_red, ← block_comp, ← block_comp, hh.rad]⟩

omit hs [SlotAPI] in
private lemma tapeFrob_zero {P Q : Dyad} (h : TapeFrob E s 0 P Q) : P = Q := by
  have aux {p : Nat.Primes} (w : World) (hw : w.base = some p) :
      ∃ e : ℂ ≃+* Cp p, w = .fin e := by
    cases w with
    | inf => cases hw
    | fin e => cases hw; exact ⟨e, rfl⟩
  obtain ⟨e,he⟩ := aux _ s.v.base_world
  simpa using h e (fun x => by
    have hh := s.v.world_abs x
    rw [he] at hh
    exact hh)

private lemma cross_pkt {v : Col ι} (hv : v.Allowed)
    {j : ℤ} (ht : 0 < t) (hc : CrossAt s.p j t B C)
    {P Q : Dyad} (h : TapeFrob E s j P Q)
    (w d : ℝ) :
    (block s (L.X.cross (S.place s.p) t B C w)).dmap
        ((S.sector s).dspec t _ (L.packet C w v P d)) ≤
      (S.sector s).dspec t _ (L.packet B w v Q d) := by
  have hp := clearLabel_dyad hs P
  have hq := clearLabel_dyad hs Q
  by_cases hj : j = 0
  · subst j
    obtain rfl := tapeFrob_zero s h
    have e : C.band = B.band := by simpa using hc.band
    have hb : C ≤ B := ⟨e.le,hc.lt.le⟩
    rw [L.pre.cross_res ⟨_,hs⟩ hb, block_red]
    exact (S.sector s).dmap_dspec_le _ _ (L.pkt_res hv hp.alg hb w d)
  have hf := L.across_cross s hs ⟨j,hc⟩
  have hδ : 0 < B.h - C.h := sub_pos.mpr hc.lt
  refine le_of_tendsto_of_tendsto'
    (((Hom.continuous_dmap _).tendsto _).comp
      ((((S.sector s).continuous_dspec ..).tendsto _).comp
        ((L.single hv hp.alg C w).tendsto_prof_sub () d hδ.le)))
    ((((S.sector s).continuous_dspec ..).tendsto _).comp (L.tendsto_prof hv hq.alg B w d)) ?_
  intro n
  simp only [Function.comp_apply]
  have hn : (0 : ℝ) < n+1 := by positivity
  rcases le_or_gt ((n+1)*d - (B.h - C.h)) 0 with hu|hu
  · rw [L.prof_empty hv hp.alg hn _ _ hu, AC.Place.dspec_bot, Hom.dmap_bot]
    exact bot_le
  refine L.across_prof s t _ hs hf hv hp hq hn ht ?_ w
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((n+1)*d * Real.log s.p.val)]
    with z hz ha
  have e : B.band = C.band.shift (- (j : ℝ) * Real.log s.p.val) := by
    rw [hc.band, Band.shift_shift, neg_mul, logp, add_neg_cancel, Band.shift_zero]
  intro c hpos hle
  refine (L.law hz).pt_cross s hs j hj _ _ e hv _ _ h hn hu (sub_lt_self _ hδ)
    ha c hpos ((hle.trans hc.le).trans ?_)
  rw [sub_sub_cancel, logp, min_comm]
  exact le_of_eq (by ring)

omit hs [SlotAPI] in
lemma map_ofDual_iff {G : Stage} {X Y : G.Obj} (f : X ⟶ₒ Y)
    (x : X.DCut) (y : Y.DCut) :
    f.map (ofDual x) ≤ ofDual y ↔ f.dmap y ≤ x :=
  Hom.dmap_le_iff_le_dcomap.symm

omit hs [SlotAPI] in
private lemma sel_of_block {U V : S.A.Bundle}
    (f : (S.place s.p).R t U ⟶ₒ (S.place s.p).R t V)
    {x : U.DCut} {y : V.DCut}
    (h : (block s f).dmap ((S.sector s).dspec t _ y) ≤ (S.sector s).dspec t _ x) :
    ((S.sector s).sel _ ∘ₒ f).map ((S.place s.p).spec t _ (ofDual x)) ≤
      (S.place s.p).spec t _ (ofDual y) := by
  have hb := S.branch s.v
  rw [← map_ofDual_iff, AC.Place.ofDual_dspec, AC.Place.ofDual_dspec,
    ← AC.Place.wrapR_spec, ← AC.Place.wrapR_spec, block, AC.BarePlace.wrapRHom_map,
    OrderIso.le_iff_le] at h
  rw [← hb.into_down t V.obj, Hom.comp_map, Hom.comp_map,
    hb.down_map_map, S.down_spec]
  refine le_trans (Hom.map_mono _ h) ?_
  rw [← S.down_spec, hb.into_map_down_map]
  exact inf_le_left

end

omit [SlotAPI] in
lemma dyad_alg (E : Geo) (P : Dyad) : (P : Pt) ∈ ShaFiniteness.Algebraic E := by
  obtain ⟨n,hn⟩ := P.exists_mem_grid
  exact Defined.algebraic _ (grid_defined E _ hn)

variable {v : Col ι} (hv : v.Allowed)
include hv

lemma pkt_finset {G : Type} (P : G → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E)
    (hpi : Injective P) (B : Box) (w : ℝ) (s : Finset G) (d : G → ℝ) :
    len (s.sup fun i => L.packet B w v (P i) (d i)) =
    len (⊤ : (L.X.slot B w).DCut) * min 1 ((∑ i ∈ s, max (d i) 0) / L.span v) := by
  have h := L.pkt_law hv (fun i : s => P i) (fun i => hP i)
    (hpi.comp Subtype.val_injective) B w (fun i => d i)
  rw [iSup_subtype] at h
  rw [Finset.sup_eq_iSup, ← Finset.sum_attach]
  exact h

variable [SharpAPI]

private lemma localPanel (B : Box) (w : ℝ) :
    LocalPanel (S.goodEnv E) (L.X.slot B w) (L.span v)
      (fun g : Dyad => L.packet B w v g) where
  pos := L.span_pos v
  mono g := L.pkt_mono hv (dyad_alg _ g) B w
  good g d := (L.dgood_packet hv (dyad_alg _ g) B w d).good
  law s d := by
    rw [L.pkt_finset hv _ (dyad_alg _) Subtype.val_injective]
    simp [AC.Bundle.rank]
  spread p t ht s d h := by
    rw [← Finset.sum_attach] at h
    have hi := L.pkt_spread hv (fun i : s => i.val) (fun i => dyad_alg _ i)
      (Subtype.val_injective.comp Subtype.val_injective)
      B w (fun i => d i) h (.rat p) p.property (split_dyad p.property _) ht
    rw [iSup_subtype, S.sector_rat] at hi
    apply (((S.goodEnv E).place p).dwrapR t _).injective
    rw [map_finset_sup, OrderIso.map_top, Finset.sup_eq_iSup]
    exact hi

private lemma lawOne :
    PacketLawOne (S.goodEnv E) (S.relabel E) L.X (L.span v)
      (fun B w g => L.packet B w v g) where
  law := L.localPanel hv
  res h w g d := (map_ofDual_iff ..).mpr (L.pkt_res hv (dyad_alg _ g) h w d)
  rad B p u w h g d := (map_ofDual_iff ..).mpr (L.packet_follows hv (dyad_alg _ g) B d p h).le
  cross p i t ht B C hc w x g g' hf d := by
    obtain ⟨F,_,_,v,rfl,h⟩ := hf
    let s : Sector := { F := F, p := p, v := v }
    exact sel_of_block s _ (L.cross_pkt s p.property hv ht hc h w d)

omit hv in
lemma packetLaw {α : Type} {c : α → Col ι} (hc : ValidFrame L.A c) :
    PacketLaw (S.goodEnv E) (S.relabel E) α L.X (fun i => L.span (c i))
      (fun B w i g => L.packet B w (c i) g) where
  one i := L.lawOne (hc.allowed i)
  pair B w i j h g g' d d' := by
    let f : Bool → α := fun b => if b then i else j
    have hf : Injective f := by
      intro b b'
      cases b <;> cases b' <;> simp [f, h, h.symm]
    have e := L.len_rect (hc.comp hf)
      (p := fun b => ((if b then g else g' : Dyad) : Pt)) (fun b => dyad_alg _ _)
      B w (fun b => if b then d else d')
    apply le_of_eq
    have eq (x : Bool → (L.X.slot B w).DCut) :
        (⨅ b, x b) = x true ⊓ x false :=
      le_antisymm (le_inf (iInf_le ..) (iInf_le ..))
        (le_iInf fun | true => inf_le_left | false => inf_le_right)
    rw [eq] at e
    simpa [f, mul_assoc] using e.symm

end Leaf

section

variable {A : AC} {D U : A.Bundle} (f : D ⟶ᵦ U) (x : U.DCut)
    (hd : D.rank ≤ len x)
include hd

private lemma len_fit :
    len (⊤ : U.DCut) ≤ len x + len f.fiber.dker := by
  rw [← f.fiber.drank ⊤, top_inf_eq]
  refine add_le_add_left (le_trans (len_mono le_top) ?_) _
  simpa [AC.Bundle.rank] using hd

private lemma range_sep (h : Disjoint x f.fiber.dker) :
    ofDual x ⊓ f.fiber.range = ⊥ := by
  have e : x ⊔ f.fiber.dker = ⊤ := eq_of_len le_top (by
    rw [h.len_sup]; exact len_fit f x hd)
  simpa using congrArg ofDual e

private lemma range_sep_spec [A.Tensor] [A.TorsionComplete] (v : A.Place) (t : ℝ)
    (h : Disjoint (v.dspec t _ x) (v.dspec t _ f.fiber.dker)) :
    v.spec t _ (ofDual x) ⊓ (f.red v t).range = ⊥ := by
  have e : v.dspec t _ x ⊔ v.dspec t _ f.fiber.dker = ⊤ := eq_of_len le_top (by
    rw [h.len_sup, ← v.dspec_top, v.len_dspec, v.len_dspec, v.len_dspec, ← mul_add]
    exact mul_le_mul_of_nonneg_left (len_fit f x hd) (le_max_right ..))
  have k : v.spec t _ (ofDual x) ⊓ v.spec t _ f.fiber.range = ⊥ := by
    apply (v.wrapR t U).injective
    rw [OrderIso.map_inf, v.wrapR_spec, v.wrapR_spec, OrderIso.map_bot]
    simpa using congrArg ofDual e
  refine bot_unique ((inf_le_inf_left _ ?_).trans k.le)
  rw [← Hom.map_top, ← v.spec_top t D]
  exact v.map_spec_le t f (Hom.map_top _).le

end

namespace Leaf

variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
  (L : Leaf S E ι)

lemma complement [SlotAPI] {Y : RDiag S.A (goodPrimes E)} (hy : Y.Pre (env S E))
    (f : Y ⟶ᴰ L.X)
    {v : Col ι} (hv : v.Allowed)
    (g : Dyad) (j : ℤ) (r : ℚ) (hr : 0 ≤ r) (hs : (r : ℝ) ≤ L.span v)
    (hf : ∀ᶠ w in atTop, (f.tape w).fiber.dker ≤ L.g w (.wall (v.wall j) r))
    (hρ : Y.rho ≤ L.X.rho * ((L.span v - r) / L.span v))
    (B : Box) (w : ℝ) :
    let u := ofDual (L.packet B w v g (L.span v - r))
    u ⊓ (f.slot B w).fiber.range = ⊥ ∧
      ∀ p : goodPrimes E, ∀ {t}, 0 < t →
      (S.place p).spec t _ u ⊓ ((f.slot B w).red (S.place p) t).range = ⊥ := by
  have hrc : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hd := sub_nonneg.mpr hs
  have hi := L.mixed_indep hv (fun _ : Unit => g) (fun _ => dyad_alg _ g)
    (injective_of_subsingleton _) (fun _ : Unit => j) (injective_of_subsingleton _)
    (fun _ => r) (fun _ => hr) _ (fun _ => BDiag.DFollows.dker L.pre hy f B)
    (hf.mono fun a ha _ => le_trans
      (BDiag.dmap_dcomap_le_of_sq (f.natural_eval B a) (Hom.dmap_bot _).le) ha)
    _ (fun _ => hd) (by simp) w
  have hk : (Y.slot B w).rank ≤ len (L.packet B w v g (L.span v - r)) := by
    rw [L.len_pkt hv (dyad_alg _ g) B w hd (sub_le_self _ hrc),
      hy.slot_rank, show len (⊤ : (L.X.slot B w).DCut) = _ from L.total_slot B w,
      mul_right_comm L.X.rho]
    exact mul_le_mul_of_nonneg_right hρ B.m_pos.le
  have hne : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := by intro e; cases e
  refine ⟨range_sep _ _ hk (hi.gen.pairwiseDisjoint hne), fun p _ ht =>
    range_sep_spec _ _ hk _ _ ?_⟩
  rw [← S.sector_rat]
  have hp := (hi.spec (.rat p) p.property (split_dyad p.property (fun _ => g)) ht).pairwiseDisjoint hne
  exact hp

end Leaf

end OAI.NumberTheory.BSD.C04.Finish
