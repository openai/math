module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.StripTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Yoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent

/-!
# Encode by discrete sheets for pulse transmission

Unit scenarios, clocks as **frequencies**. In this file we encode full
Fourier data as a DSL sheet by a disjoint smooth thickening on a large
frequency box. Modes are recovered there; on regular inputs this suffices
for exact decoding.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Strip

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Yoke
open scoped ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Zoom]
variable {m : Menu}

def rad (h : Spool m) : K := ∑ j, h j * h j
def button (h : Spool m) : KC := (2 - 64 * rad h).smoothTransition
def patch (h : Spool m) : K := (2 - 32 * rad h).smoothTransition

private theorem lifts_rad : Lifts (rad (m := m)) :=
  LiftsOn.sum (fun j _ => (LiftsOn.id.apply j).mul (.apply .id _))

theorem lifts_button : Lifts (button (m := m)) :=
  ((LiftsOn.const _).sub ((LiftsOn.const _).mul lifts_rad)).smoothTransition.ofK

theorem lifts_patch : Lifts (patch (m := m)) :=
  ((LiftsOn.const _).sub ((LiftsOn.const _).mul lifts_rad)).smoothTransition

theorem button_zero : button (m := m) 0 = 1 := by
  have h : rad (m := m) 0 = 0 := by simp [rad]
  rw [button, h, mul_zero, sub_zero, K.smoothTransition.one_of_one_le (by norm_num), KC.ofK_one]

theorem patch_one {h : Spool m} (ne : button h ≠ 0) : patch h = 1 := by
  apply K.smoothTransition.one_of_one_le
  by_contra! ht
  exact ne (by rw [button, K.smoothTransition.zero_of_nonpos (by linarith only [ht]), KC.ofK_zero])

def Near (v k : Spool m) : Prop := ∀ j, |v j - k j| ≤ 5/8

theorem exists_Near (v : Spool m) :
    ∃ k, CartInt k ∧ ∀ w ∈ disc 0 v, Near w k := by
  choose k hk h using fun j => IntK.exists_nearest (v j)
  refine ⟨k, cartInt_pi.mpr (fun j => cartInt_k.mpr (hk j)), fun w hw j => ?_⟩
  have b := ((mem_disc.mp hw).apply j).abs_lt
    (ExactPrice.real (show (1/8 : ℝ) ≠ 0 by norm_num)).low
  rw [map_div₀, map_one, map_ofNat] at b
  norm_num at b
  exact le_trans (abs_sub_le _ (v j) _) (by linarith only [b,h j])

theorem nearest (v : Spool m) : ∃ k, CartInt k ∧ Near v k := by
  obtain ⟨k,hk,h⟩ := exists_Near v
  exact ⟨k,hk,h v (by simp)⟩

theorem patch_off {v k l : Spool m} (hn : Near v k)
    (hk : CartInt k) (hl : CartInt l) (ne : l ≠ k) : patch (v - l) = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  by_contra! ht
  apply ne
  funext j
  have e : (v j - l j) * (v j - l j) ≤ rad (v-l) :=
    Finset.single_le_sum (f := fun i => (v i-l i)*(v i-l i))
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  obtain ⟨p,q⟩ := abs_le.mp (hn j)
  have c := cartInt_k.mp (cartInt_pi.mp hk j)
  have d := cartInt_k.mp (cartInt_pi.mp hl j)
  obtain ⟨a,b⟩ : -(1/4) ≤ v j - l j ∧ v j - l j ≤ 1/4 := by
    constructor
    · linarith only [ht,e,mul_self_nonneg (v j - l j + 1/4)]
    · linarith only [ht,e,mul_self_nonneg (v j - l j - 1/4)]
  rcases lt_trichotomy (l j) (k j) with h|h|h
  · linarith only [b,p,d.add_one_le c h]
  · exact h
  · linarith only [a,q,c.add_one_le d h]

theorem hol_button [ArcTheory] [ElemTheory] (v : Spool m) : HolAt button v := by
  let c := fun h : Spool m => 2 - 64 * rad h
  have hc : HolAt c v :=
    (HolAt.const _).sub ((HolAt.const _).mul (.sum (fun j _ =>
      (HolAt.id.apply j).mul (HolAt.id.apply j))))
  have ht : HolAt K.smoothTransition (c v) := ⟨0, hol_smoothTransition _⟩
  exact (ht.comp hc).linear (Algebra.linearMap K KC)

/-! ## Two normal transforms -/

abbrev index (m : Menu) (_ : Unit) := Fin (G.dim m)
abbrev Picture (m) := DSL.Sheet Unit (index m) (Fin 3)

abbrev bound (m) (w : ℝ) : Spool m := fun _ => mon (-w-1)
abbrev box (m) (w : ℝ) := gridBoxZ (-bound m w) (bound m w)
def coeff (w : ℝ) (v k : Spool m) : KC := by
  classical
  exact if k ∈ (box m w).set then button (v-k) else 0

def picture (w : ℝ) (y : Film m) : Picture m :=
  fun _ (θ,a,x) => ∫ᶻ k, button (θ () - k) * tone y a k x ∂box m w

def read (w : ℝ) (p : Picture m) : Film m :=
  fun (a,t,x) => ∫ᶻ k, waveZ k t * p () (fun _ => k, a,x) ∂box m w

variable (w : ℝ) [IntegrationTheory]

theorem normal_read [HullTheory] :
    Hull.IsNormal (fun p (_ : Unit) => read (m := m) w p) :=
  HullTheory.normal_kernel (X := (DSL.Site (index m) (Fin 3)))
    (Y := (Site (Fin (G.dim m)))) (box m w) (fun _ => ())
    (k := fun _ z k => waveZ k z.2.1) (u := fun _ z k => (fun _ => k,z.1,z.2.2))
    (fun _ => (LiftsOn.pairZ (.snd .id) (.fst (.snd (.fst .id)))).wave)
    (fun _ => (LiftsOn.pi (fun _ => LiftsOn.id.snd)).pair
      (LiftsOn.id.fst.fst.pair (.snd (.snd (.fst .id)))))

theorem normal_tone [HullTheory] :
    Hull.IsNormal (fun (y : Unit → Film m) (_ : Unit) (z : Site (Fin (G.dim m))) =>
      tone (y ()) z.1 z.2.1 z.2.2) := by
  simp only [tone,Clock.mode,fourierCoeffZ_apply]
  exact HullTheory.normal_kernel (X := (Site (Fin (G.dim m))))
    (Y := (Site (Fin (G.dim m)))) unitZ (fun _ => ())
    (k := fun _ z v => waveZ (-z.2.1) v) (u := fun _ z v => (z.1,v,z.2.2))
    (fun _ => (LiftsOn.pairZ (.neg (.fst (.snd (.fst .id)))) (.snd .id)).wave)
    (fun _ => LiftsOn.id.fst.fst.pair (LiftsOn.id.snd.pair (.snd (.snd (.fst .id)))))

theorem normal_picture [HullTheory] :
    Hull.IsNormal (fun (y : Unit → Film m) => picture w (y ())) :=
  normal_tone.then (HullTheory.normal_kernel (X := (Site (Fin (G.dim m))))
    (Y := (DSL.Site (index m) (Fin 3))) (box m w) id
    (k := fun _ z k => button (z.1 () - k)) (u := fun _ z k => (z.2.1,k,z.2.2))
    (fun _ => ((LiftsOn.id.fst.fst.apply ()).sub (.snd .id)).post lifts_button)
    (fun _ => LiftsOn.id.fst.snd.fst.pair
      (LiftsOn.id.snd.pair (.snd (.snd (.fst .id))))))

theorem view {k : Spool m} (hk : CartInt k) (y : Film m) (b θ a x)
    (hn : Near (θ ()) k) :
    picture w y b (θ,a,x) = coeff w (θ ()) k * tone y a k x := by
  classical
  have off {l} (hl : l ∈ (box m w).set) (ne : l ≠ k) : button (θ () - l) = 0 := by
    by_contra e
    exact zero_ne_one ((patch_off hn hk (mem_gridBoxZ_set.mp hl).1 ne).symm.trans (patch_one e))
  simp only [picture,coeff]
  split
  · rename_i h
    exact gridBoxZ_eq_single h (fun l hl ne => mul_eq_zero_of_left (off hl ne) _)
  · rename_i h
    rw [zero_mul]
    exact (integralZ_congr' (g := fun _ => 0) (fun _ hl => mul_eq_zero_of_left
      (off hl (by rintro rfl; contradiction)) _)).trans (integralZ_zero _)

theorem at_grid (y : Film m) (b k a x) (hk : k ∈ (box m w).set) :
    picture w y b (fun _ => k,a,x) = tone y a k x := by
  rw [view w (mem_gridBoxZ_set.mp hk).1 _ _ _ _ _ (fun j => by simp; norm_num), coeff, ite_eq_left hk]
  rw [sub_self, button_zero, one_mul]

omit [IntegrationTheory] in
theorem inside {k : Spool m} (hk : CartInt k) (h : Price (-w) k) :
    k ∈ (box m w).set := by
  refine mem_gridBoxZ_set_pi.mpr fun j =>
    mem_gridBoxZ_set_k.mpr ⟨cartInt_k.mp (cartInt_pi.mp hk j), abs_le.mp ?_⟩
  have b := (((h j).high (by linarith)).abs_lt (ExactPrice.mon (-w-1)).low).le
  rwa [abs_of_pos (mon_pos _)] at b

theorem read_picture [FourierTheory] {y : Film m} (h : Film.Regular w y) :
    read w (picture w y) = y := by
  funext ⟨a,v,x⟩
  have l := (bare h).point a x
  have e := congrFun (synthZ_fourierCoeffZ l (h.loop a x)
    ⟨_,fun _ hk ne => h.freq hk ne⟩) v
  rw [synthZ_apply] at e
  have e' := (gridZ_eq_gridBoxZ
      (a := -bound m w) (b := bound m w)
      ((LiftsOn.pairZ .id (.const v)).wave.mul ((lifts_fourierCoeffZ l).restrict gridZ.set))
      (fun _ hk ne => inside w hk (h.freq hk (right_ne_zero_of_mul ne)))).symm.trans e
  exact (integralZ_congr' (fun k hk => congrArg (waveZ k v * ·)
    (at_grid w y () k a x hk))).trans e'

theorem picture_mul (c : DSL.Ground Unit (Fin 3)) (y : Film m) :
    picture w (fun (a,v,x) => c () (a,x) * y (a,v,x)) =
      DSL.Ground.inert c * picture w y := by
  funext b ⟨θ,a,x⟩
  obtain ⟨k,hk,hn⟩ := nearest (θ ())
  show _ = c () (a,x) * picture w y b (θ,a,x)
  rw [view w hk _ _ _ _ _ hn,view w hk _ _ _ _ _ hn,mul_left_comm (c () (a,x))]
  exact congrArg _ (fourierCoeffZ_smul _ (fun t => y (a,t,x)) k)

variable [ClockTheory]

omit [IntegrationTheory] in
theorem hol_tone {y : Film m} (h : Film.Regular w y) (k) (p : Air × K4) :
    HolAt (fun x => tone y x.1 k x.2) p := by
  let f : Spool m × Air × K4 → KC := fun z => y (z.2.1,z.1,z.2.2)
  have hf : Lifts f :=
    (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post h.width.lifts
  refine ⟨w, Clock.hol_mode hf ?_ k⟩
  intro t
  refine (h.width.hol (p.1,t,p.2)).comp
    (Hol.id.fst.pair ((Hol.const _).pair Hol.id.snd)) ?_
  intro z hz
  simp only [mem_disc,high_prod_iff,Prod.fst_sub,Prod.snd_sub, sub_self]
  exact ⟨(mem_disc.mp hz).fst,.zero,(mem_disc.mp hz).snd⟩

variable [ArcTheory]

theorem hol_picture [ElemTheory] {y : Film m} (h : Film.Regular w y) (b z) :
    HolAt (picture w y b) z := by
  obtain ⟨k,hk,hn⟩ := exists_Near (z.1 ())
  have hc : HolAt (fun v => coeff w v k) (z.1 ()) := by
    by_cases h : k ∈ (box m w).set
    · simp only [coeff,ite_eq_left h]
      exact (hol_button _).comp (HolAt.id.sub (.const _))
    · simp only [coeff,ite_eq_right h]
      exact .const _
  refine ((hc.comp (x := z) (f := fun p => p.1 ()) (HolAt.id.fst.apply ())).mul
    ((hol_tone w h k _).comp HolAt.id.snd)).congr ?_
  filter_upwards [disc_mem_nhdsZ 0] with p hp
  exact (view w hk y b p.1 p.2.1 p.2.2 (hn _ (mem_disc.mpr ((mem_disc.mp hp).fst.apply ())))).symm

theorem picture_dx [RawTheory] {y : Film m} (h : Film.Regular w y) (i) :
    picture w (Site.dx i y) = DSL.Sheet.dx i (picture w y) := by
  funext b ⟨θ,a,x⟩
  obtain ⟨k,hk,hn⟩ := nearest (θ ())
  rw [view w hk _ _ _ _ _ hn]
  show _ = difZ (fun x => picture w y b (θ,a,x)) x (Pi.single i 1)
  simp only [view w hk _ _ _ _ _ hn]
  have g : HolAt (tone y a k) x :=
    (hol_tone w h k _).comp ((HolAt.const a).pair HolAt.id)
  rw [(HolAt.const _).difZ_mul g]
  rw [difZ_const,zero_mul,zero_add]
  exact congrArg _ (congrFun (Clock.mode_dx (RawTheory.freeze h.width a) i k) x)

variable (V : Space (Site (Fin (G.dim m))))

def frames (p : Picture m) : Prop :=
  ∃ y, V y ∧ picture w y = p

theorem crew [HullTheory] [ElemTheory] [FourierTheory] [RawTheory]
    (stable : V.Stable) (reg : ∀ ⦃y⦄, V y → Film.Regular w y)
    (dx : ∀ ⦃y⦄, V y → ∀ i, V (Site.dx i y)) {P : DSL.Ground Unit (Fin 3) → Prop}
    (mul : ∀ ⦃c y⦄, P c → V y → V (fun (a,v,x) => c () (a,x) * y (a,v,x))) :
    DSL.Crew P (frames w V) where
  toStable := by
    have i : Hull.IsNormal (fun p : Picture m => p) :=
      HullTheory.normal_pull id (fun _ => .id)
    refine ((HullTheory.stable_good.comap stable (normal_read w)).comap_eq
      (((normal_read w).then (normal_picture w)).mono fun _ h => h.1)
      (i.mono fun _ h => h.1)).congr ?_
    intro p
    constructor
    · exact fun h => ⟨_,h.1.2,h.2⟩
    · rintro ⟨y,hy,rfl⟩
      have e := read_picture w (reg hy)
      refine ⟨⟨(normal_picture w).good (f := fun _ => y) (fun _ => (reg hy).width.lifts),?_⟩,
        congrArg (picture w) e⟩
      show V (read _ _)
      rwa [e]
  mul hc hp := let ⟨y,hy,h⟩ := hp; h ▸ ⟨_,mul hc hy,picture_mul ..⟩
  dx hp i := let ⟨y,hy,h⟩ := hp; h ▸ ⟨_,dx hy i,picture_dx w (reg hy) i⟩
  hol hp := let ⟨_,hy,h⟩ := hp; h ▸ hol_picture w (reg hy)

omit [ArcTheory] in
theorem back [FourierTheory]
    (reg : ∀ ⦃y⦄, V y → Film.Regular w y)
    {p : DSL.Palette Unit (Fin 3)} {q η c} (hp : p.Vision q η c)
    {f : DSL.Move} (hf : f.Legal p.band) {y} (hy : V y)
    (h : frames w V (p.apply f (picture w y))) :
    V (sendAll p f y) := by
  obtain ⟨z,hz,he⟩ := h
  suffices z = sendAll p f y from this ▸ hz
  refine (bare (reg hz)).ext (send_bare hp hf (bare (reg hy))) ?_
  intro a k hk
  rw [send_mode hp hf (bare (reg hy))]
  by_cases hi : k ∈ (box m w).set
  · have e : tone y a k = fun x => picture w y () (fun _ => k,a,x) :=
      funext fun x => (at_grid w y () k a x hi).symm
    funext x
    rw [e, ← at_grid w z () k a x hi, he]
    rfl
  have zero (u) (hu : V u) : tone u a k = 0 := funext fun _ =>
    by_contra fun ne => hi (inside w hk ((reg hu).freq hk ne))
  rw [zero y hy,zero z hz,send_zero hp hf]

omit [ArcTheory] [ClockTheory]

variable (u : Site (Fin (G.dim m)) → K)

def speed (z : DSL.Site (index m) (Fin 3)) : K :=
  ∫ᶻ k, patch (z.1 () - k) * u (z.2.1,k,z.2.2) ∂box m w

theorem lifts_speed [GenericAPI.FubiniTheory] (h : LiftsOn u {z | CartInt z.2.1}) :
    Lifts (speed w u) :=
  LiftsOn.integralZ_finite
    ((((LiftsOn.id.fst.fst.apply ()).sub (.snd .id)).post lifts_patch).mul
      (h.comp (LiftsOn.id.fst.snd.fst.pair (LiftsOn.id.snd.pair (.snd (.snd (.fst .id))))) fun _ hz =>
        (mem_gridBoxZ_set.mp hz.2).1))

theorem speed_eq (a θ x) {k : Spool m} (hn : Near (θ ()) k) (ne : coeff w (θ ()) k ≠ 0) :
    speed w u (θ,a,x) = u (a,k,x) := by
  unfold coeff at ne
  split at ne
  · rename_i hk
    simp only [speed]
    rw [gridBoxZ_eq_single hk, patch_one ne, one_mul]
    intro l hl h
    exact mul_eq_zero_of_left (patch_off hn
      (mem_gridBoxZ_set.mp hk).1 (mem_gridBoxZ_set.mp hl).1 h) _
  · contradiction

end

section

open ZoomCalc Yoke DSL Pulse Aurora.Weather

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

public theorem provider
    [IntegrationTheory] [HullTheory] [ClockTheory] [ArcTheory] [ElemTheory] [FourierTheory]
    [RawTheory] [GenericAPI.FubiniTheory] [ChartTheory] [PulseTheory] : StripTheory where
  moves := by
    intro _ _ _ _ _ m V w p q η cost P W y u r s stable reg dx qual basis inst le mul
      hy pace lift test probes f legal
    have i := crew w V stable reg dx mul
    refine back w V reg qual.vision legal hy
      (transmit qual basis inst le i ⟨y,hy,rfl⟩
        (rotate_carrier i.toStable) (signal_carrier _) ?_ pace.gap legal.mem_edges)
    intro n
    refine ⟨fun _ => speed w u, fun _ => lifts_speed w u lift,
      fun _ _ _ => by rw [Action.shift_carrier], ?_, ?_⟩
    · rintro ζ t hζ support ht _ ⟨z,hz,rfl⟩
      obtain ⟨b,hb,e⟩ := probes (n+1) ζ t hζ support ht hz
      refine ⟨b,hb,?_⟩
      funext _ ⟨θ,a,x⟩
      obtain ⟨k,hk,near⟩ := nearest (θ ())
      show picture w b () (θ,a,x) =
        probe p (n+1) ζ t a x (speed w u (θ,a,x)) * picture w z () (θ,a,x)
      rw [view w hk _ _ _ _ _ near, view w hk _ _ _ _ _ near]
      by_cases h : coeff w (θ ()) k = 0
      · simp only [h,zero_mul,mul_zero]
      rw [speed_eq w u _ _ _ near h]
      unfold tone
      rw [e k hk, mul_left_comm]
    · intro _ a l
      refine .inr ⟨pace.cheap a l, ?_⟩
      intro x ne θ
      obtain ⟨k,hk,near⟩ := nearest (θ ())
      simp only [Action.act_carrier]
      simp only [site, view w hk _ _ _ _ _ near]
      by_cases h : coeff w (θ ()) k = 0
      · right; simp [h]
      rw [speed_eq w u _ _ _ near h]
      simp only [mul_left_comm _ (coeff w (θ ()) k)]
      rcases test k hk a a l x (n+1) ne with h|h
      · exact .inl ⟨h.1,(Hol.const _).mul h.2⟩
      · exact .inr fun _ hδ => mul_eq_zero_of_right _ (h _ hδ)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Strip.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Strip
