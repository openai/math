module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Time
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.BonusRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks.TracksAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.ProfileApprox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic

/-!
# Contact detects the phase match

A pair-event projector on a compact contact can only live on
phase pairs matching through the closed support of the edge.
Use the mismatched side rule from the bonus frame to detect
this first on rectangles, by further restricting to a guarded
unary window cut out on the second-coordinate event.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

open Topology

variable {E : Cut Seam}

namespace Layer

open QSlot (Live)

variable (L : Layer n Q c X x y)

/-- Projectors live on phase pairs matched through the closed support. -/
def Matched : Prop :=
  ∀ {E : Cut Seam} (hE : E.val.Compact) (w) {s}, MeasurableSet s →
    (∀ᵐ z, z ∈ s → ∀ v, Phase.label z v ∉ tsupport E.val) →
    TowerEnd.slot _ (L.live hE w) (L.proj s) = 0

variable {U V : Set (Phase p)} {qs : List (Cut (Twist I (RefinedPole p) Seam))}

/-- The left projector cannot see a slot killed on the complement. -/
private lemma left_zero (l : Live X (pins p x y) qs)
    (m : MeasurableSet U) {g : Cut (Duration p)}
    (hg : g.val.Supported Uᶜ)
    (k : QSlot.Killed (QSlot X qs) (durationPin x g)) :
    TowerEnd.slot _ l (L.proj (Prod.fst ⁻¹' U)) = 0 := by
  rw [proj, L.A.pair_fst L.ne m]
  have h := L.A.event_slot_one x m.compl hg _ (l.subset pinsL) k
  rw [Events.compl _ m,map_sub,map_one,sub_eq_self] at h
  exact h

private abbrev slice (p : Nat.Primes) (V : Set (Phase p)) (d : Cut (Duration p)) :
    Cut (Duration p) :=
  ⟨Duration.cut V d.val, _root_.map_nonneg _ d.2⟩

/-- The right projector descends if we impose a window only over V. -/
private lemma slice_factors (l : Live X (pins p x y) qs)
    (m : MeasurableSet V) (d : Cut (Duration p))
    (k : QSlot.Killed (QSlot X qs) (durationPin y d))
    (r : QSlot.Restr X qs (durationPin y (slice p V d) :: qs)) :
    ∃ g, QSlot.res _ _ _ r ≫ g = (TowerEnd.slot _ l (L.proj (Prod.snd ⁻¹' V))).coeHom := by
  rw [proj,L.A.pair_snd L.ne m]
  refine ⟨_,(QSlot.res_isQuotient r).fac_descNat _ ?_⟩
  intro t c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact L.A.event_kill y m d qs (l.subset pinsR) k t
  · rw [QSlot.killed _ hc t,zero_comp]

variable (B : IsFrame (0 : I → ℝ) 0 (phaseBonus p).Rule (RΓ X))
include B

private lemma rectangle (hE : E.val.Compact) (w)
    (hU : IsClosed U) (hV : IsClosed V)
    (hd : ∀ t ∈ tsupport E.val, ∀ q ∈ V, t • q ∉ U) :
    TowerEnd.slot _ (L.live hE w) (L.proj (U ×ˢ V)) = 0 := by
  have m := hV.measurableSet
  obtain ⟨b,k⟩ := L.killed_y hE w
  rw [← durationPin_window] at k
  let d := Duration.window p b
  let f := slice p V d
  have hs : f.val.Supported V := by
    rw [Duration.supported_iff m]
    change Duration.cut V (Duration.cut V d.val) = _
    rw [← Duration.cut_inter m m,Set.inter_self]
  obtain ⟨g,hg,sg,h⟩ := Tracks.mismatch f.property hV hs hE hU hd
  have kk := B.killed_pair L.S.sheaf
    (SideF.rule (f := f) (g := ⟨g,hg⟩) h L.ne hE)
  let qs := contactCuts (P := RefinedPole p) p x y E w
  let rs := durationPin y f :: qs
  have r : QSlot.Restr X qs rs := QSlot.killed_of_subset _ (fun _ hm => List.mem_cons_of_mem _ hm)
  have r' : QSlot.Restr X [seamCut x y E,durationPin y f] rs :=
    QSlot.killed_of_subset _ (by simp [rs,qs,contactCuts])
  let l := L.live hE w
  have z := L.left_zero (l.res r) hU.measurableSet (g := ⟨g,hg⟩) sg (kk.res r')
  obtain ⟨a,ha⟩ := L.slice_factors l m d k r
  change TowerEnd.slot _ l (L.proj (Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' V)) = 0
  rw [Set.inter_comm,Events.inter _ (m.preimage measurable_snd)
    (hU.measurableSet.preimage measurable_fst),map_mul]
  suffices (TowerEnd.slot _ l (L.proj (Prod.fst ⁻¹' U))).coeHom ≫
           (TowerEnd.slot _ l (L.proj (Prod.snd ⁻¹' V))).coeHom = 0 from this
  rw [← ha,← Category.assoc]
  have he := TowerEnd.res_slot (L.proj (Prod.fst ⁻¹' U)) _ _ l r
  rw [z] at he
  have hz := he.symm.trans (comp_zero ..)
  exact (congrArg (· ≫ a) hz).trans (zero_comp ..)

omit B

private lemma patch (hE : E.val.Compact) (z : Pair p)
    (hz : ∀ v, Phase.label z v ∉ tsupport E.val) :
    ∃ U ∈ 𝓝 z.1, ∃ V ∈ 𝓝 z.2, IsClosed U ∧ IsClosed V ∧
      ∀ t ∈ tsupport E.val, ∀ q ∈ V, t • q ∉ U := by
  let f : TimeAxis × Phase p → Pair p := fun a => (a.1 • a.2, a.2)
  have hc : IsCompact (tsupport E.val) := hE.hasCompactSupport
  have hm := ((hc.prod isCompact_univ).image (f := f) (by unfold f; fun_prop)).isClosed
  have hd : z ∉ f '' (tsupport E.val ×ˢ Set.univ) := by
    rintro ⟨⟨t,q⟩,⟨ht,_⟩,eq⟩
    obtain ⟨v,hv⟩ := (Phase.smul_eq_iff_label z t).mp (by rw [← eq])
    exact hz v (hv ▸ ht)
  obtain ⟨U,hU,V,hV,d⟩ := (mem_nhds_prod_iff (x := z.1) (y := z.2)).mp
    (hm.isOpen_compl.mem_nhds hd)
  obtain ⟨_,n,c,s⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨_,m,c',s'⟩ := exists_mem_nhds_isClosed_subset hV
  exact ⟨_,n,_,m,c,c',fun t ht q hq he => d (a := f (t,q)) ⟨s he,s' hq⟩
    ⟨_,⟨ht,Set.mem_univ q⟩,rfl⟩⟩

include B in
lemma matched : L.Matched := by
  intro E hE w s ms h
  rw [← one_mul (L.proj s)]
  apply L.zero_local _ (L.regular E w) _ ms
  apply L.local_nhds ms measurable_id
  filter_upwards [h] with z hz hs
  obtain ⟨U,hU,V,hV,cU,cV,hd⟩ := patch hE z (hz hs)
  refine ⟨U ×ˢ V, prod_mem_nhds hU hV, fun e _ he => ?_⟩
  change e.s ⊆ U ×ˢ V at he
  rw [one_mul,← L.proj_mul e.meas (cU.measurableSet.prod cV.measurableSet) (.of_forall he),
    map_mul,L.rectangle B hE w cU cV hd,mul_zero]

end Layer

/-! ### Geometry of the support condition

We will argue locally in representative coordinates. Avoidance of
a closed set of labels is stable in these coordinates. At a given
pair of phases we can split the seam to separate a clopen set of
labels, keeping a global upper bound on the thickness of the part
used for that clopen.
-/

abbrev coord (z : Pair p) : TimeAxis × TimeAxis := (z.1.rep,z.2.rep)

lemma measurable_coord : Measurable (coord (p := p)) := by unfold coord; fun_prop

variable {z : Pair p} {V : Set (WeilGroup p)}

def Avoid (E : Cut Seam) (z : Pair p) (V : Set (WeilGroup p)) : Prop :=
  ∀ v ∈ V, Phase.label z v ∉ tsupport E.val

private lemma label_iff (q : TimeAxis) (z : Pair p) (v) :
    Phase.label z v = q ↔ WeilGroup.deck v = z.1.rep⁻¹ * q * z.2.rep := by
  rw [Phase.label,mul_assoc,div_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]

lemma Avoid.stable (h : Avoid E z V) (hE : E.val.Compact) (hV : IsClosed V) :
    ∃ U ∈ 𝓝 (coord z), ∀ z' : Pair p, coord z' ∈ U → Avoid E z' V := by
  let K := tsupport E.val
  have : CompactSpace K := isCompact_iff_compactSpace.mp hE.hasCompactSupport
  let f : (TimeAxis × TimeAxis) × K → TimeAxis :=
    fun w => w.1.1⁻¹ * w.2.val * w.1.2
  let S := f ⁻¹' (WeilGroup.deck '' V)
  have hs : IsClosed S :=
    (WeilGroup.deck_isClosedEmbedding.isClosedMap _ hV).preimage (by unfold f; fun_prop)
  refine ⟨_, (isClosedMap_fst_of_compactSpace _ hs).isOpen_compl.mem_nhds ?_,?_⟩
  · rintro ⟨⟨_,q⟩,⟨v,hv,e⟩,rfl⟩
    exact h v hv ((label_iff q.val z v).mpr e ▸ q.property)
  · intro z' hz v hv hb
    exact hz ⟨(coord z', ⟨_,hb⟩), ⟨v,hv,(label_iff _ z' v).mp rfl⟩, rfl⟩

lemma support_mono {F : Cut Seam} (h : E ≤ F) :
    tsupport E.val ⊆ tsupport F.val := by
  apply closure_mono
  intro q he
  exact (((E.property q).lt_of_ne (Ne.symm he)).trans_le (h q)).ne'

lemma compact_mono {F : Cut Seam} (h : E ≤ F) (hF : F.val.Compact) :
    E.val.Compact := by
  obtain ⟨b,hb⟩ := hF
  exact ⟨b,fun q he => hb q ((((E.property q).lt_of_ne (Ne.symm he)).trans_le (h q)).ne')⟩

lemma split_le {F G : Cut Seam} (h : E = F + G) : F ≤ E ∧ G ≤ E := by
  rw [h]
  exact ⟨(show F.val ≤ F.val + G.val from le_add_of_nonneg_right G.property),
    (show G.val ≤ F.val + G.val from le_add_of_nonneg_left F.property)⟩

private lemma bump_part (hE : E.val.Compact) (p : Profile) (hn : 0 ≤ p)
    (hs : p.Smooth) :
    ∃ F : Cut Seam, ∀ q, F.val q = E.val q * p q := by
  let f (q : TimeAxis) := E.val q * p q
  obtain ⟨i,hi⟩ := E.val.level
  obtain ⟨j,hj⟩ := p.level
  obtain ⟨k,a,b⟩ := exists_ge_ge i j
  refine ⟨⟨Seam.ofCompact f ⟨k,?_⟩ (fun g => (E.val.smooth.contDiff g).mul (hs.contDiff g)) ?_,
    fun q => mul_nonneg (E.property q) (hn q)⟩,fun _ => rfl⟩
  · exact fun _ _ e => congrArg₂ _ (hi.mono a e) (hj.mono b e)
  · obtain ⟨b,hb⟩ := hE
    exact ⟨b,fun q h => hb q (left_ne_zero_of_mul h)⟩

lemma chop {K U : Set TimeAxis} (hE : E.val.Compact) (hK : IsCompact K)
    (hU : IsOpen U) (h : K ⊆ U) :
    ∃ F G : Cut Seam, E = F + G ∧ tsupport F.val ⊆ U ∧
      ∀ q ∈ K, q ∉ tsupport G.val := by
  obtain ⟨_,hc,h₁,h₂⟩ := exists_compact_between hK hU h
  obtain ⟨p,hn,hs,-,sup,one,le⟩ := Profile.exists_bump_one hc hU h₂
  obtain ⟨F,hF⟩ := bump_part hE p hn hs
  have hl : F.val ≤ E.val := by
    intro q
    rw [hF]
    exact mul_le_of_le_one_right (E.property q) (le q)
  refine ⟨F,⟨_,sub_nonneg.mpr hl⟩,Subtype.ext (add_sub_cancel ..).symm,?_,?_⟩
  · rw [funext hF]
    exact tsupport_mul_subset_right.trans sup
  · intro q hq
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [mem_interior_iff_mem_nhds.mp (h₁ hq)] with x hx
    change E.val x - F.val x = 0
    rw [hF,one _ hx,mul_one,sub_self]

private lemma label_closed (z : Pair p) (h : IsClosed V) :
    IsClosed (Phase.label z '' V) := by
  have : Phase.label z '' V = (fun q => z.1.rep⁻¹ * q * z.2.rep) ⁻¹' (WeilGroup.deck '' V) := by
    ext q
    simp only [Set.mem_image,Set.mem_preimage,label_iff]
  rw [this]
  exact (WeilGroup.deck_isClosedEmbedding.isClosedMap _ h).preimage (by fun_prop)

private lemma label_inj (z : Pair p) : Function.Injective (Phase.label z) :=
  fun _ _ e => WeilGroup.deck_injective
    (((label_iff _ _ _).mp e).trans ((label_iff _ _ _).mp rfl).symm)

lemma separate (hE : E.val.Compact) (hV : IsClopen V) {r : ℝ} (hr : 0 < r)
    (hv : ∀ v ∈ V, E.val (Phase.label z v) < r) :
    ∃ b, 0 < b ∧ b < r ∧ ∃ F G : Cut Seam, E = F + G ∧
      (∀ q, F.val q ≤ b) ∧ Avoid F z Vᶜ ∧ Avoid G z V := by
  let K := tsupport E.val ∩ Phase.label z '' V
  let C := Phase.label z '' Vᶜ
  have hk : IsCompact K := IsCompact.inter_right hE.hasCompactSupport (label_closed _ hV.isClosed)
  obtain ⟨b,hb,br,h⟩ : ∃ b, 0 < b ∧ b < r ∧ ∀ q ∈ K, E.val q < b := by
    rcases K.eq_empty_or_nonempty with hk'|hk'
    · exact ⟨_,half_pos hr,half_lt_self hr,by simp [hk']⟩
    obtain ⟨q,⟨-,v,hv',rfl⟩,max⟩ := hk.exists_isMaxOn hk' E.val.continuous.continuousOn
    obtain ⟨b,hb,br⟩ := exists_between (hv v hv')
    exact ⟨_,(E.property _).trans_lt hb,br,fun _ h => (max h).trans_lt hb⟩
  have op : IsOpen ({q | E.val q < b} ∩ Cᶜ) := (isOpen_lt E.val.continuous continuous_const).inter
    (label_closed _ hV.compl.isClosed).isOpen_compl
  obtain ⟨F,G,e,su,avoid⟩ := chop hE hk op (by
    intro q hq
    refine ⟨h q hq, ?_⟩
    obtain ⟨-,v,hv,rfl⟩ := hq
    rintro ⟨w,hw,e⟩
    exact hw (label_inj z e ▸ hv))
  refine ⟨_,hb,br,F,G,e,fun q => ?_,?_,?_⟩
  · by_cases t : F.val q = 0
    · rw [t]; exact hb.le
    · have lt : E.val q < b := (su (subset_tsupport _ t)).1
      exact ((split_le e).1 q).trans lt.le
  · exact fun _ hv ht => (su ht).2 ⟨_,hv,rfl⟩
  · exact fun _ hv ht => avoid _ ⟨support_mono (split_le e).2 ht, _,hv,rfl⟩ ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
