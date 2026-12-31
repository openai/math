module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.TubePre
public import OAI.Geometry.PlaneColoring.Wall.CarrierGlobal
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Installing walls at remaining blockers

After inserting collars, we still have both colors of a blocker at
each non-crown fourfold site on the ground. Resolve these contacts
using wall collapse (still before the corner stage). Vertical
separation applies here because of how the collars are labeled.
-/

open OAI.GeometricTopology.Continuum

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild

variable {H : Cover} {x : ℂ} {a b d : Color} {q : Palette}

def Sing (H : Cover) : Set ℂ :=
  {x | x ∈ H.ground ∧ ¬H.Crown x ∧ (H.M x).card = 4}

def bad (H : Cover) (x : ℂ) (a : Color) : Prop :=
  ∃ q, H.Blocker x q ∧ a ∈ q

lemma bad_iff (hs : x ∈ Sing H) (h : H.Blocker x q) : bad H x a ↔ a ∈ q := by
  constructor
  · rintro ⟨q',h',ha⟩
    have : q = q' := by_contra fun hn => hs.2.1 (Or.inl ⟨hs.2.2,q,q',hn,h,h'⟩)
    exact this ▸ ha
  · exact fun ha => ⟨q,h,ha⟩

lemma dust_sing (H : Cover) : Dust (Sing H) :=
  (fourfold_dust H).mono fun _ h => h.2.2.ge

lemma closed_sing (H : Cover) [H.Good] [H.HasParity] [H.Knots] :
    IsClosed (Sing H) := by
  apply isClosed_iff_frequently.mpr
  intro x h
  have hg : x ∈ H.ground :=
    isClosed_iff_frequently.mp (isClosed_ground H) x (h.mono fun _ hy => hy.1)
  have hm : x ∈ {x | 4 ≤ (H.M x).card} :=
    isClosed_iff_frequently.mp (H.isClosed_card_M 4) x (h.mono fun _ hy => hy.2.2.ge)
  refine ⟨hg,?_,(SignatureRules.card_le_four x).antisymm hm⟩
  intro hc
  obtain ⟨y,hy,hsmall⟩ := (h.and_eventually
    (eventually_nhdsWithin_iff.mp hc.punctured)).exists
  have := hsmall (show y ≠ x from fun e => hy.2.1 (e ▸ hc))
  rw [hy.2.2] at this
  omega

lemma sing_blocker [H.HasParity] (hs : x ∈ Sing H) :
    ∃ b d, b ≠ d ∧ H.Blocker x {b,d} := by
  obtain ⟨q,h⟩ := HasParity.four_exists H x hs.2.2
  obtain ⟨b,d,hne,rfl⟩ := Finset.card_eq_two.mp (HasParity.four_pair H x hs.2.2 q h)
  exact ⟨b,d,hne,h⟩

lemma sing_of_blocker [H.Good] [H.Knots] (hg : x ∈ H.ground) (hn : ¬H.Crown x)
    (h : H.Blocker x q) : x ∈ Sing H :=
  ⟨hg,hn,(SignatureRules.card_le_four x).antisymm (by
    have := h.card_ge
    have := h.two_more
    omega)⟩

lemma arc_not_bad [H.Shapes] (k : Knot H) (hs : x ∈ Sing H) (hx : x ∈ k.trace)
    (ha : a ∈ H.narrow k.x) : ¬bad H x a := by
  rintro ⟨q,h,haq⟩
  exact Finset.disjoint_left.mp (Shapes.arc_no_blocker k (body_of_trace hx hs.2.1) h) ha haq

lemma exterior_bad [H.Good] [H.Shapes] (hs : x ∈ Sing H) (ha : bad H x a) :
    H.Exterior x a := by
  obtain ⟨q,h,haq⟩ := ha
  refine ⟨hs.1,h.subset haq,?_⟩
  rintro S hS hx rfl
  obtain ⟨k,hk,hx⟩ := S.front_iff.mp (ground_front hs.1 hS hx)
  exact arc_not_bad k hs hx (S.center_side hk) ⟨q,h,haq⟩

variable {P : Post}

lemma survivor [H.HasParity] [H.Shapes] (G : H.Surgery P) (hs : x ∈ Sing H) :
    ∃ t, P.Occ t x ∧ ¬bad H x (P.color t) := by
  by_cases hov : ∃ S : Shape H, x ∈ S.K
  · obtain ⟨S,hx⟩ := hov
    have hS := kept_of_ground hs.1 hx
    obtain ⟨k,hk,hx⟩ := S.front_iff.mp (ground_front hs.1 hS hx)
    exact ⟨_, G.side_occ hS hk _ hx,
      arc_not_bad k hs hx (by rw [G.side_color hS hk]; simp)⟩
  obtain ⟨q,h⟩ := HasParity.four_exists H x hs.2.2
  have hns : ¬H.M x ⊆ q := by
    intro hsub
    have := Finset.card_le_card hsub
    rw [hs.2.2,HasParity.four_pair H x hs.2.2 q h] at this
    omega
  obtain ⟨a,ham,ha⟩ := Finset.not_subset.mp hns
  obtain ⟨t,ht,rfl⟩ := G.exists_occ (show H.Exterior x a from
    ⟨hs.1,ham,fun S _ hx => (hov ⟨S,hx⟩).elim⟩)
  exact ⟨t,ht,fun hb => ha ((bad_iff hs h).mp hb)⟩

namespace Params
variable (p : Params H) (G : H.Surgery P)

def lit (x : ℂ) (a : Color) : Prop :=
  ∃ t, p.Pre G x t ∧ P.color t = a

def litSide (x : ℂ) (a : Color) : Prop :=
  ∃ t, p.Side G x t ∧ P.color t = a

abbrev Fix : Type :=
  Wall.Resolution (Sing H) (bad H) (p.lit G) p.cores p.ε

variable [H.Shapes]

lemma closed_lit (a) : IsClosed {x | p.lit G x a} := by
  unfold lit
  refine P.isClosed_exists p.continuous_pre ?_ (fun _ _ h => p.pos_pre G h.1)
  exact (p.closed_pre G).inter
    (isClosed_eq (P.lc_color.continuous.comp continuous_snd) continuous_const)

lemma closed_litSide (a) : IsClosed {x | p.litSide G x a} := by
  unfold litSide
  refine P.isClosed_exists p.continuous_pre ?_ (fun _ _ h =>
    p.pos_pre G (.inr (.inl h.1)))
  exact (p.closed_side G).inter
    (isClosed_eq (P.lc_color.continuous.comp continuous_snd) continuous_const)

lemma lit_bad [H.Good] (hs : x ∈ Sing H) (ha : bad H x a) : p.lit G x a :=
  let ⟨t,ht,he⟩ := G.exists_occ (exterior_bad hs ha)
  ⟨t,.inr (.inr ht),he⟩

lemma not_litSide (hs : x ∈ Sing H) (ha : bad H x a) : ¬p.litSide G x a := by
  rintro ⟨t,⟨S,hS,i,hx,rfl⟩,rfl⟩
  have htr := p.proj_collar hS hx
  rw [p.ground_eq hs.1] at htr
  exact arc_not_bad i.val hs htr (by rw [G.side_color hS i.prop]; simp) ha

variable [H.Knots]

lemma local_lit (hs : x ∈ Sing H) (ha : bad H x a) :
    ∀ᶠ y in 𝓝 x, p.lit G y a → H.Exterior y a := by
  filter_upwards [p.closed_cores.isOpen_compl.eventually_mem (p.not_cores hs.1 hs.2.1),
    (p.closed_litSide G a).isOpen_compl.eventually_mem (p.not_litSide G hs ha)]
    with y hy hy'
  rintro ⟨t,h,rfl⟩
  rcases h with hf | hs | ho
  · exact (hy (p.cores_of_fill G hf)).elim
  · exact (hy' ⟨t,hs,rfl⟩).elim
  · exact G.exterior ho

variable [H.Good]

lemma local_sing (hs : x ∈ Sing H) (h : H.Blocker x {b,d}) :
    ∀ᶠ y in 𝓝 x,
      (y ∈ Sing H ↔ p.lit G y b ∧ p.lit G y d) ∧
      (y ∈ Sing H → H.Blocker y {b,d}) := by
  filter_upwards [
    p.local_lit G hs (a := b) ⟨_,h,by simp⟩,
    p.local_lit G hs (a := d) ⟨_,h,by simp⟩,
    (H.isClosed_live {b,d}).isOpen_compl.eventually_mem h.not_live,
    H.eventually_M_subset x, p.crowns.isOpen_compl.eventually_mem hs.2.1]
    with y hb hd hn hm hc
  have aux (hbm : b ∈ H.M y) (hdm : d ∈ H.M y) : H.Blocker y {b,d} :=
    by_contra fun hnb => hn ((H.live_pair_iff hbm hdm).mpr hnb)
  have blk (hy : y ∈ Sing H) : H.Blocker y {b,d} := by
    have e := Finset.eq_of_subset_of_card_le hm (by rw [hy.2.2,hs.2.2])
    apply aux <;> rw [e] <;> apply h.subset <;> simp
  refine ⟨⟨fun hy => ⟨p.lit_bad G hy ⟨_,blk hy,by simp⟩,
    p.lit_bad G hy ⟨_,blk hy,by simp⟩⟩,?_⟩,blk⟩
  rintro ⟨hl,hl'⟩
  exact sing_of_blocker (hb hl).ground hc (aux (hb hl).mem (hd hl').mem)

lemma chart [H.HasParity] (x) (hs : x ∈ Sing H) :
    ∃ C : Wall.Chart (Sing H) (bad H) (p.lit G) p.cores, C.hood ∈ 𝓝 x := by
  obtain ⟨b,d,_,h⟩ := sing_blocker hs
  obtain ⟨t,ht⟩ := h.letter
  obtain ⟨U,hU,V,hV,hsep⟩ := H.pair_separation ht.eq.le
  let hood := {y | y ∈ U ∧ y ∉ p.cores ∧
    (p.lit G y b → H.Exterior y b) ∧ (p.lit G y d → H.Exterior y d) ∧
    (y ∈ Sing H ↔ p.lit G y b ∧ p.lit G y d) ∧ (y ∈ Sing H → H.Blocker y {b,d})}
  have hh : hood ∈ 𝓝 x := by
    filter_upwards [hU,p.closed_cores.isOpen_compl.eventually_mem (p.not_cores hs.1 hs.2.1),
      p.local_lit G hs (a := b) ⟨_,h,by simp⟩,
      p.local_lit G hs (a := d) ⟨_,h,by simp⟩, p.local_sing G hs h]
      with y hy hy' hb hd hbd
    exact ⟨hy,hy',hb,hd,hbd⟩
  refine ⟨⟨hood,b,d,ray (t+3/2),norm_ray _,fun _ h => h.2.1,
    fun _ h => h.2.2.2.2.1,?_,?_⟩,hh⟩
  · intro y hy hys a
    rw [bad_iff hys (hy.2.2.2.2.2 hys),Finset.mem_insert,Finset.mem_singleton]
  · intro y z hy hz hyb hzd
    exact hsep y ⟨hy.1,H.mem_M.mp (hy.2.2.1 hyb).mem⟩ z
      ⟨hz.1,H.mem_M.mp (hz.2.2.2.1 hzd).mem⟩ _ (mem_of_mem_nhds hV)

lemma exists_fix [H.HasParity] : Nonempty (p.Fix G) :=
  Wall.exists_resolution (p.closed_lit G) (closed_sing H) (dust_sing H) (p.chart G) p.pos

end Params
end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
