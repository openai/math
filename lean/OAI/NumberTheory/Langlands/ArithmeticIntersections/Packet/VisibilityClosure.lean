module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Visibility
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.LensVisibility
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripRight
import OAI.NumberTheory.Langlands.Profile.Sweep
import OAI.NumberTheory.Langlands.Profile.Maximal
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Visibility

Sweep the mixed variation inequality along the residual tranche.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup Function Filter Set
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]

private lemma bands (z : TimeGroup G) :
    ∃ b : ZIdx → Strip G, Tendsto b thinU.f (thin z) ∧ ∀ i, (b i).mass = zMass i := by
  obtain ⟨U,hU⟩ := (𝓝 z).exists_antitone_basis
  choose c _ hc using fun n => Cell.exists_mem (hU.mem n)
  refine ⟨fun i => ⟨c i.1, zMass i / (c i.1).area, div_pos (zMass_pos i) (c _).area_pos⟩,
    ?_, fun i => ?_⟩
  · intro S h
    obtain ⟨V,v,h⟩ := eventually_thin.mp (show ∀ᶠ s in thin z, s ∈ S from h)
    refine eventually_thinU.mpr ?_
    filter_upwards [(hU.eventually_subset v).filter_mono UFrame.omega_le_atTop] with i hi
    obtain ⟨δ,d,H⟩ := h _ ((hc i).trans hi)
    have ht : Tendsto (fun j => zMass (i,j) / (c i).area) atTop (𝓝 0) := by
      simpa [zMass,zCount] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (c i).area

    filter_upwards [(ht.eventually (gt_mem_nhds d)).filter_mono UFrame.omega_le_atTop]
      with j hj
    exact H _ _ hj
  · rw [Strip.mass_eq]
    exact mul_div_cancel₀ _ (c _).area_pos.ne'

private lemma trim (b : Strip G) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ t : Strip G, closure t.cell.set ⊆ b.cell.set ∧
      t.age < b.age ∧ t.mass = r * b.mass := by
  obtain ⟨c,m,h⟩ := b.cell.exists_trim (mul_lt_of_lt_one_left b.cell.area_pos hr')
  have p := mul_pos hr b.mass_pos
  refine ⟨⟨c,r * b.mass / c.area,div_pos p c.area_pos⟩,h,
    (div_lt_iff₀ c.area_pos).mpr ?_,?_⟩
  · rw [Strip.mass_eq, ← mul_assoc,mul_comm b.age]
    exact mul_lt_mul_of_pos_right m b.pos
  · rw [Strip.mass_eq]
    exact mul_div_cancel₀ _ c.area_pos.ne'

omit [T2Space G] [SecondCountableTopology G] in
private lemma in_cell {s : Strip G} {x} (h : x ∈ support s.profile) :
    x ∈ s.cell.set := by
  by_contra g
  exact h (by rw [Strip.profile_apply, indicator_of_notMem g])

omit [SecondCountableTopology G] in
private lemma localStrip {b t : Strip G} (h : closure t.cell.set ⊆ b.cell.set)
    (a : t.age < b.age) (u : TimeGroup G) :
    ∃ s : Strip G,
      (∃ d > 0, ∀ᶠ v in 𝓝 u, d ≤ s.profile v) ∧
      ∀ v ∈ support s.profile, Test b.profile s (t.right v) := by
  let K := closure t.cell.set
  let p := fun x : TimeGroup G × TimeGroup G × TimeGroup G => x.1 * x.2.1 * x.2.2⁻¹

  have hp : K ×ˢ {(u,u)} ⊆ p ⁻¹' b.cell.set := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have : y = (u,u) := hy
    subst y
    simpa [p] using h hx
  have ho := b.cell.isOpen.preimage (show Continuous p by unfold p; fun_prop)
  obtain ⟨_,V,_,v,hk,hv,H⟩ := generalized_tube_lemma t.cell.isCompact
    isCompact_singleton ho hp
  obtain ⟨V₁,v₁,V₂,v₂,i⟩ := mem_nhds_prod_iff.mp (v.mem_nhds (hv rfl))
  obtain ⟨c,cu,hc⟩ := Cell.exists_mem (inter_mem v₁ v₂)
  obtain ⟨m,hm⟩ := b.cell.nonempty
  obtain ⟨x,_,low⟩ := b.cell.isCompact.exists_isMinOn
    ⟨m,subset_closure hm⟩ continuous_scale.continuousOn
  obtain ⟨d,dpos,dlt⟩ := exists_between (mul_pos (sub_pos.mpr a) (scale_pos x))
  refine ⟨⟨c,d,dpos⟩,⟨d,dpos,?_⟩,fun v' hv' y hy z hz => ?_⟩
  · filter_upwards [c.isOpen.mem_nhds cu] with v hv
    rw [Strip.profile_apply,indicator_of_mem hv]
  · have g : z * y⁻¹ ∈ b.cell.set := by
      rw [Strip.cell_right,Cell.closure_right] at hz
      have hy' := i (a := (v',y)) ⟨(hc (subset_closure (in_cell hv'))).1,(hc hy).2⟩
      simpa [p] using H (a := (z * v'⁻¹,v',y)) ⟨hk hz,hy'⟩

    refine ⟨b.age,?_,?_⟩
    · rw [Strip.age_right,← lt_sub_iff_add_lt',div_lt_iff₀ (scale_pos _)]
      exact dlt.trans_le (mul_le_mul_of_nonneg_left (low (subset_closure g))
        (sub_nonneg.mpr a.le))
    · filter_upwards [b.cell.isOpen.mem_nhds g] with w hw
      rw [Strip.profile_apply,indicator_of_mem hw]

open Profile

omit [T2Space G] [SecondCountableTopology G] in
private lemma tranche {Y : Profile G} {g : Profile G → ℝ} (hg : Potential g)
    (hy : 0 < g Y) :
    ∃ α > 0, ∃ H ≤ Y, H.mass < Y.mass ∧
      ∀ T : Profile G, α * (T ⊓ (Y-H)).mass ≤ g (H+T) - g H := by
  have small : ∀ᶠ α in 𝓝[>] (0:ℝ), α * Y.mass < g Y :=
    (continuousWithinAt_id.mul_const _).eventually (gt_mem_nhds (by simpa using hy))
  obtain ⟨α,ha,hy⟩ := ((eventually_mem_nhdsWithin (a := 0)).and small).exists
  change 0 < α at ha
  have closed {f : ℕ → Profile G} {x : Profile G} (u : ∀ n, f n ≤ x)
      (t : Tendsto f atTop (𝓝 x)) (p : ∀ n, g (f n) ≤ α * (f n).mass) :
      g x ≤ α * x.mass := by
    have b := continuous_mass.continuousAt.tendsto.comp t
    have := ge_of_tendsto ((b.const_mul α).add (tendsto_const_nhds (x := x.mass) |>.sub b))
      (b := g x) (.of_forall fun n => by
        simp only [comp_apply]
        linarith only [hg.lip (u n),p n])
    simpa using this
  obtain ⟨H,h,p,m⟩ := mass_maximal (P := fun x => g x ≤ α * x.mass) (B := Y)
    (by simp [hg.zero]) (fun _ p u _ t => closed u t p)
  refine ⟨α,ha,H,h,?_,fun T => ?_⟩
  · apply lt_of_le_of_ne (mass_le_mass h)
    intro e
    have := hg.lip h
    rw [e] at this p
    linarith
  · let C := T ⊓ (Y-H)
    rcases (mass_nonneg C).eq_or_lt with e|e
    · rw [← e,mul_zero]
      exact sub_nonneg.mpr (hg.mono le_self_add)
    have k : H+C ≤ Y := (add_le_add_right inf_le_right H).trans_eq (add_tsub_cancel_of_le h)
    have q : α * (H+C).mass < g (H+C) := by
      by_contra! bad
      have := m _ le_self_add k bad
      rw [mass_add] at this
      linarith
    rw [mass_add] at q
    have r : g (H+C) ≤ g (H+T) := hg.mono (add_le_add_right inf_le_left H)
    change α * C.mass ≤ _
    linarith

omit [T2Space G] [SecondCountableTopology G] in
private lemma le_strip {s t : Strip G} (le : s.profile ≤ t.profile) :
    s.cell.set ⊆ t.cell.set ∧ s.age ≤ t.age := by
  have q x (h : x ∈ s.cell.set) : x ∈ t.cell.set ∧ s.age ≤ t.age := by
    have w := le x
    rw [Strip.profile_apply, Strip.profile_apply, indicator_of_mem h] at w
    by_cases k : x ∈ t.cell.set
    · rw [indicator_of_mem k] at w; exact ⟨k,w⟩
    · rw [indicator_of_notMem k] at w; exact (s.pos.not_ge w).elim
  obtain ⟨x,h⟩ := s.cell.nonempty
  exact ⟨fun _ k => (q _ k).1, (q x h).2⟩

private lemma edgeZero {z : TimeGroup G} {X : Profile G} {w g : Profile G → ℝ}
    (hw : Potential w) (hg : Potential g)
    (hX : ∀ Y, Y ≤ X → Y.mass < X.mass → w Y < w X)
    {b wide : ZIdx → Strip G} (tb : Tendsto wide thinU.f (thin z))
    (mb : Tendsto (fun i => (b i).mass / zMass i) thinU.f (𝓝 1))
    (sub : ∀ᶠ i in thinU.f, (b i).profile ≤ (wide i).profile)
    (E : ∀ H : Profile G, H ≤ X.zoom z →
      ∃ (c : ZIdx → ℝ) (p : ZIdx → Profile G → ℝ),
        Tendsto (fun i => c i / zMass i) thinU.f (𝓝 0) ∧
        (∀ Y : Profile G, H.zoom z⁻¹ ≤ Y → Y ≤ X →
          Tendsto (fun i => p i Y / zMass i) thinU.f (𝓝 0)) ∧
        (∀ᶠ i in thinU.f, ∀ Y C : Profile G, H.zoom z⁻¹ ≤ Y → Y + C ≤ X →
          ∀ s t : Strip G, Test (b i).profile s t → C ≤ s.profile → t.mass ≤ zMass i →
          (w (Y+C) - w Y) * (g (H+t.profile) - g H) ≤
            (p i (Y+C) - p i Y) + (c i + (zMass i - t.mass)) * C.mass)) :
    g (X.zoom z) = 0 := by
    by_contra bad
    let Y := X.zoom z
    have hy : 0 < g Y := lt_of_le_of_ne (hg.zero ▸ hg.mono bot_le) (Ne.symm bad)
    obtain ⟨α,ha,H,h,hh,gain⟩ := tranche hg hy
    let L := H.zoom z⁻¹
    have zl : L.zoom z = H := by simp [L]
    have lx : L ≤ X := (zoom_le_zoom_iff (z := z) ..).mp (by rwa [zl])
    have hlt : L.mass < X.mass := by
      have : (L.zoom z).mass < Y.mass := by rwa [zl]
      simpa only [Y,mass_zoom,div_lt_div_iff_of_pos_right (scale_pos z)] using this
    have wpos := sub_pos.mpr (hX L lx hlt)
    let ε := (w X - w L)/2
    have ep : 0 < ε := half_pos wpos
    obtain ⟨c,p,ct,pt,localGain⟩ := E H h
    let D := X.mass - L.mass
    suffices claim : ∀ r ∈ Ioo (0:ℝ) 1, α * ε * r ≤ (1-r)*D by
      have hlim : α * ε * 1 ≤ (1-1)*D :=
        le_of_tendsto_of_tendsto (f := fun x => α * ε * x)
          (g := fun x => (1-x)*D) (b := 𝓝[<] 1)
          (continuousWithinAt_const.mul continuousWithinAt_id)
          ((continuousWithinAt_const.sub continuousWithinAt_id).mul_const D)
          (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) claim)
      rw [mul_one,sub_self,zero_mul] at hlim
      exact (mul_pos ha ep).not_ge hlim

    intro r hr
    have lim := ((pt X lx le_rfl).sub (pt L le_rfl lx)).add
      ((ct.add_const (1-r)).mul_const D)
    simp only [sub_zero,zero_add] at lim
    apply ge_of_tendsto lim
    obtain ⟨δ,d,V,v,sw⟩ := sweep lx z ha ep
    have thinV := Cell.eventually_closure_subset v
    have age := (tendsto_age_thin z).mono_right nhdsWithin_le_nhds
    filter_upwards [localGain,tb.eventually (age.eventually (gt_mem_nhds d)),
      tb.eventually ((tendsto_cell_thin z).eventually thinV),
      mb.eventually (lt_mem_nhds hr.2), sub]
      with i edge ageWide cellWide large le
    obtain ⟨celli, agei⟩ := le_strip le
    have large' : r * zMass i < (b i).mass := (lt_div_iff₀ (zMass_pos i)).mp large
    obtain ⟨t,cell,age,mass⟩ := trim (b i)
      (div_pos (mul_pos hr.1 (zMass_pos i)) (b i).mass_pos)
      ((div_lt_one (b i).mass_pos).mpr large')
    rw [div_mul_cancel₀ _ (b i).mass_pos.ne'] at mass
    let M := zMass i
    have mp := zMass_pos i
    let e := c i + (M - t.mass)
    let q A := p i A + e * Profile.mass A + α * t.mass * (Profile.mass A - w A)
    have loc : support t.profile ⊆ V := fun _ k =>
      cellWide (subset_closure (celli (cell (subset_closure (in_cell k)))))
    have small (u) : t.profile u ≤ δ := by
      rw [Strip.profile_apply,indicator]
      split
      · exact (age.trans (agei.trans_lt ageWide)).le
      · exact d.le
    suffices sq : α * ((X-L).mass - ε) * t.profile.mass ≤ q X - q L by
      rw [mass_sub_of_le lx, Strip.mass_profile] at sq
      dsimp only [q,e,M] at sq
      rw [mass] at sq
      dsimp only [ε,D] at sq ⊢
      field_simp
      linear_combination 2 * sq
    apply sw _ loc small q
    intro u
    obtain ⟨s,there,test⟩ := localStrip cell age u
    refine ⟨s.profile,there,?_⟩

    intro A C k lo hi v hv
    rw [← Strip.profile_right,zoom_sub,zl]
    let T := (t.right v).profile
    let F := (T ⊓ (Y-H)).mass
    change α * F * C.mass ≤ _
    have f : F ≤ t.mass := by
      calc
        _ ≤ T.mass := mass_le_mass inf_le_left
        _ = _ := by rw [show T.mass = (t.right v).mass from rfl,Strip.mass_right]
    have tm : (t.right v).mass ≤ zMass i := by
      rw [Strip.mass_right,mass]
      exact mul_le_of_le_one_left mp.le hr.2.le
    have dw : 0 ≤ w (A+C) - w A := sub_nonneg.mpr (hw.mono le_self_add)
    have up : 0 ≤ C.mass - (w (A+C) - w A) := by
      have := hw.lip (show A ≤ A+C from le_self_add)
      rw [mass_add] at this
      linarith only [this]
    have eg : (w (A+C)-w A)*(α * F) ≤ (p i (A+C)-p i A) + e * C.mass := by
      apply (mul_le_mul_of_nonneg_left (gain T) dw).trans
      specialize edge A C lo hi s _ (test v hv) k tm
      rw [Strip.mass_right] at edge
      exact edge
    dsimp only [q]
    rw [mass_add]
    linear_combination eg + α * (C.mass - (w (A+C)-w A)) * f

public theorem visibility : Visibility where
  zero {G} _ _ _ _ _ _ _ _ {z X w g} hw hg hX E := by
    obtain ⟨b,tb,mb⟩ := bands z
    exact edgeZero (b := b) hw hg hX tb (tendsto_const_nhds.congr (fun i =>
      by simp [mb, (zMass_pos i).ne'])) (.of_forall fun _ => le_rfl)
      (fun H h => E H h b tb mb)

/- Inside the symmetric band profile of a Lens we find a strip of
the same asymptotic mass: reverse the pair and right-translate
such that the tiny cell contains 1. The outer band still tells
us target cells and ages are tiny. -/
omit [T2Space G] [SecondCountableTopology G] in
private lemma lens_strip (L : Lens G) (i) :
    ∃ b : Strip G, b.mass = (L.big i).mass ∧ b.profile ≤ L.f i := by
  have s := (test_dual ..).mpr (L.test i)
  rw [L.symm i] at s
  obtain ⟨u,hu⟩ := (L.tiny i).cell.nonempty
  refine ⟨_, Strip.mass_right _ u⁻¹, fun x => ?_⟩
  rw [Strip.profile_apply]
  by_cases hx : x ∈ ((L.big i).right u⁻¹).cell.set
  · rw [indicator_of_mem hx, Strip.age_right]
    have h := s.right u⁻¹
    have e : (1 : TimeGroup G) ∈ ((L.tiny i).right u⁻¹).cell.set := by
      change 1 * _ ∈ (L.tiny i).cell.set
      simpa
    specialize h _ (subset_closure e) _ (subset_closure hx)
    rw [inv_one, mul_one, Strip.age_right, Strip.age_right] at h
    obtain ⟨_,hlt,hn⟩ := h
    exact le_trans (le_add_of_nonneg_right
      (div_nonneg (L.tiny i).pos.le (scale_pos x).le)) (hlt.le.trans hn.self_of_nhds)
  · rw [indicator_of_notMem hx]
    exact (L.f i).nonneg x

public theorem lensVisibility : LensVisibility where
  zero {G} _ _ _ _ _ _ _ _ {L X w g} hw hg hX E := by
    choose b hm hb using lens_strip L
    obtain ⟨wide,tb,sub⟩ := L.band.outer
    rw [← X.zoom_one]
    refine edgeZero (b := b) hw hg hX tb (by simpa only [hm] using L.big_lim)
      (sub.mono fun i h => (hb i).trans h.1) ?_
    intro H le
    rw [Profile.zoom_one] at le
    obtain ⟨p,hp,e⟩ := E H le
    rw [inv_one,Profile.zoom_one]
    refine ⟨fun _ => 0,p,by simp,hp,?_⟩
    filter_upwards [e] with i hi Y C l u s t test
    rw [zero_add]
    refine hi Y C l u s t (fun x hx y hy => ?_)
    obtain ⟨c,lt,h⟩ := test x hx y hy
    exact ⟨c,lt,h.mono fun _ hz => hz.trans (hb i _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
