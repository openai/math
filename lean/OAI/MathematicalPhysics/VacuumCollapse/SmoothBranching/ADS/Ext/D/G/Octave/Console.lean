module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.CutLawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIWash

/-!
# Raw algebra

Verification of raw algebra criteria used by the tensor argument on
effective kernels. Compare ADS dann, F.C12.

After checking `Breeze` and `Mild` form algebras and yield a `Coat`, we
prove `Fits.mild_panel`: closure under knot and mask operations in one
color (only operating on the mask when no knots of that color are
active). See also `Multiplies`; this won't cost any width.

Then come the one-color calculations, where we ask for support on the
color patch. The same algebra arguments go through; and by a result
of the raw calculus, our markers belong as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave.Console

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

open Hull

variable [Zoom] [E.Size] {α β ρ : Type} {ι : α → Type} [LinearOrder α]

variable [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
variable {c : Console m β ρ} {u : Stop m ι} {l : Sleeve β ι ρ}
  {yards : β → Yard m ρ}
variable {f : Sheet β ι ρ}

/-! ## Ambient algebra -/

theorem normal_focus [HullTheory] (u : Stop m ι) (b : β) (θ) :
    IsNormal (fun (f : Sheet β ι ρ) (_ : Unit) => u.focus f b θ) :=
  normal_pull (fun _ => b) (fun _ =>
    (u.liftsOn_set (.const θ) LiftsOn.id.fst).pair LiftsOn.id.snd)

namespace Fits

variable [Flute]

variable (h : c.Fits u l yards)
include h

omit [Finite α] [∀ a, Finite (ι a)] in
theorem breeze_iff : l.breeze f ↔ Breeze u yards f := by rw [h.breeze]

theorem breeze_coeffs [Lawn] [HullTheory] : Coeffs l.breeze where
  toStable := by
    have : Stable (fun f : Sheet β ι ρ => Good f ∧ ∀ b θ, (yards b).Grows (u.focus f b θ)) :=
      stable_good.forall_of_and fun b =>
        stable_good.forall_of_and fun θ =>
          stable_good.comap (h.proper b).law.stable (normal_focus u b θ)
    rw [h.breeze]
    exact this.congr fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  one := h.breeze_iff.mpr ⟨fun _ => .const _, fun b _ =>
    ((h.proper b).law.stationary (fun _ => 1) (.const _)).mpr fun _ _ => .const _⟩
  mul := by
    intro f g fB gB
    rw [h.breeze_iff] at *
    exact ⟨fun b => (fB.good b).mul (gB.good b),
      fun b θ => (h.proper b).law.mul (fB.grows b θ) (gB.grows b θ)⟩

omit [Finite α] [∀ a, Finite (ι a)] in
theorem route_le (b) : (yards b).route ≤ c.cost := by
  obtain ⟨p, hp, _, hf, -⟩ := (h.proper b).setting
  unfold Yard.route Console.cost Console.f
  rw [← h.skin b, hf]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by norm_num) (db_pos m).le) hp.f_pos.le

variable [Lawn]

omit [Finite α] [∀ a, Finite (ι a)] in
theorem coat (hf : l.breeze f) : c.Coat u 0 f := by
  replace hf := h.breeze_iff.mp hf
  have r (b θ) := (h.proper b).law.range (hf.grows b θ)
  constructor
  · exact fun b z => (hf.grows b z.1).periodic _
  · intro k hk n
    by_cases ne : k = 0
    · rw [ne, ← rest_zero]
      exact ⟨whistle_rest _, .inl rfl⟩
    obtain ⟨b, nb⟩ := Function.ne_iff.mp n
    obtain ⟨⟨θ, σ, x⟩, nx⟩ := Function.ne_iff.mp nb
    refine ⟨((hf.grows b θ).has _ hk σ x nx).extras none, .inr ?_⟩
    have s := (r b θ k hk ne σ x nx).1
    rw [h.skin b] at s
    exact s
  · intro k hk b z nz
    have s := (r b z.1 k hk.int hk.ne_zero _ _ nz).2
    rw [h.skin b] at s
    exact s
  · intro k hk x hx b θ σ
    have s := (h.proper b).law.width (hf.grows b θ) k
    unfold Yard.b at s
    rw [h.skin b] at s
    exact (s hk σ x hx).mono (disc_anti (h.route_le b))

theorem calm [HullTheory] : c.Calm u l := ⟨h.breeze_coeffs, h.coat⟩

end Fits

omit [E.Size] [LinearOrder α] in
theorem stable_wide [HullTheory] (c : Console m β ρ) (l : Sleeve β ι ρ) :
    Stable (fun f : Sheet β ι ρ => Good f ∧
      ∀ b z, z.2.2 ∈ c.skin.shutter → Hol (f b) (disc l.fee z)) :=
  stable_good.forall_of_and fun b => stable_good.forall_of_and fun _ =>
  stable_good.forall_of_and fun _ => stable_good.forall_of_and fun _ =>
  stable_good.forall_of_and fun a => stable_good.forall_of_and fun _ =>
  stable_arc b a

theorem Calm.coeffs_mild [HullTheory] (h : c.Calm u l) : Coeffs (c.Mild l) where
  toStable := (h.coeffs.toStable.and ((stable_wide c l).and (stable_uniform l.bulk))).congr
    fun _ => ⟨fun ⟨a, ⟨_, w⟩, s⟩ => ⟨a, w, s⟩, fun h' =>
      ⟨h'.breeze, ⟨h.coeffs.good h'.breeze, h'.wide⟩, h'.uniform⟩⟩
  one := ⟨h.coeffs.one, fun _ _ _ => .const _, fun _ => ⟨.const _, fun _ => .const _⟩⟩
  mul f g := ⟨h.coeffs.mul f.breeze g.breeze,
    fun b z hz => (f.wide _ _ hz).mul (g.wide b z hz), fun b =>
    ⟨(f.uniform b).lifts.mul (g.uniform b).lifts, fun z =>
      ((f.uniform b).hol z).mul ((g.uniform b).hol z)⟩⟩

omit [Request] [Design] [Forecast] [E.Size] [LinearOrder α]
    [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem wide_star {r} (w : Stop.Wide r f) : Stop.Wide r (star f) :=
  fun b => ⟨(w b).lifts.conj, fun z _ ha hx =>
    ((w b).hol z ha hx).linear (starLinearEquiv K (A := KC)).toLinearMap⟩

omit [Request] [Design] [Forecast] [E.Size] [LinearOrder α] in
theorem wide_dx [ArcTheory] [HullTheory] {r} (w : Stop.Wide r f) (i) :
    Stop.Wide r (f.dx i) := by
  intro b
  refine ⟨(Sheet.normalOn_dx (stable_uniform r) (fun _ => id) i).good w b, fun z => ?_⟩
  rw [Sheet.dx_joint]
  exact ((w b).hol z).hol_difZ_const (WideZ.disc _ _) _

omit [Finite α] [∀ a, Finite (ι a)] in
theorem arc_set (u : Stop m ι) {θ ξ} (h : Arc θ) (k : Arc ξ) :
    Arc (fun t => u.set (θ t) (ξ t)) := by
  intro a
  by_cases e : a = u.note
  · subst a
    simp only [Stop.set, Function.update_self]
    exact fun j => k.apply _
  · simp only [u.set_other _ _ e]
    exact h.apply _

theorem high_set (u : Stop m ι) {r θ θ' ξ ξ'}
    (h : High r (θ - θ')) (k : High r (ξ - ξ')) :
    High r (u.set θ ξ - u.set θ' ξ') := by
  apply high_pi_iff.mpr
  intro a
  rw [Pi.sub_apply]
  by_cases e : a = u.note
  · subst a
    simp only [Stop.set, Function.update_self]
    exact high_pi_iff.mpr fun j => k.apply _
  · simp only [u.set_other _ _ e]
    exact h.apply _

omit [Finite ρ] in
theorem wide_focus (u : Stop m ι) {r} (w : Stop.Wide r f) (b θ) :
    UniformZ r (u.focus f b θ) := by
  constructor
  · exact (w b).lifts.comp ((u.liftsOn_set (.const _) LiftsOn.id.fst).pair LiftsOn.id.snd)
      (Set.mapsTo_univ _ _)
  intro z a ha hx
  refine (w b).hol (u.set θ z.1, z.2) ((arc_set u (.const _) ha.fst).pair ha.snd) ?_
  intro t ht
  have h : High r (a t - z) := hx ht
  exact (high_set u (sub_self θ ▸ High.zero) h.fst).pair h.snd

namespace Fits

variable [Flute] [Lawn] (h : c.Fits u l yards)
include h

omit [Finite α] [∀ a, Finite (ι a)] in
theorem mild_star (s : c.Mild l f) : c.Mild l (star f) where
  uniform := wide_star s.uniform
  wide b z hz _ ha hx :=
    (s.wide b z hz ha hx).linear (starLinearEquiv K (A := KC)).toLinearMap
  breeze := by
    have g := h.breeze_iff.mp s.breeze
    exact h.breeze_iff.mpr ⟨fun b => (g.good b).conj, fun b θ =>
      (h.proper b).law.star (g.grows b θ)⟩

theorem mild_dx [ArcTheory] [HullTheory] (s : c.Mild l f) (i) :
    c.Mild l (f.dx i) where
  uniform := wide_dx s.uniform i
  wide b z hz := by
    rw [Sheet.dx_joint]
    exact (s.wide b z hz).hol_difZ_const (WideZ.disc _ _) _
  breeze := by
    refine h.breeze_iff.mpr ⟨fun b => (wide_dx s.uniform i b).lifts, fun b θ => ?_⟩
    convert (h.proper b).law.dif ((h.breeze_iff.mp s.breeze).grows b θ) _
      (wide_focus u s.uniform b θ) (Pi.single i 1) using 1
    funext z
    apply difZ_congr_line
    exact Filter.Eventually.of_forall fun _ => by
      cases z with | mk a b => cases b; simp [Stop.focus]

end Fits

/-! ## Multiplication -/

section

variable [FourierTheory]

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem turn_arc (hf : Good f) (lp : u.Loop f) (b) (z : K → Site ι ρ) :
    (∀ ξ, Arc (fun t => u.turn ξ f b (z t))) ↔
    ∀ k, CartInt k → Arc (fun t =>
      waveZ k (u.dialAt (z t).1) * u.coeff f k b (z t)) := by
  simp only [Stop.turn_apply]
  refine (arc_iff_fourierCoeffZ (f := fun t ξ =>
    u.line f b (z t) (u.dialAt (z t).1 + ξ)) ?_ ?_).trans ?_
  · intro t _
    exact (u.lifts_line hf _ _).comp ((LiftsOn.const _).add .id) (Set.mapsTo_univ _ _)
  · intro t _ ξ k ik
    dsimp
    rw [← add_assoc]
    exact lp b (z t) _ _ ik
  refine forall_congr' fun k => forall_congr' fun ik => ?_
  have ht (t) := fourierCoeffZ_translate (u.lifts_line hf b (z t))
    (lp _ _) (u.dialAt (z t).1) ik
  simp_rw [add_comm (u.dialAt _) _, ht]
  rfl

/-- A spectral multiplier. If a color is actually using hard keys,
this multiplier cannot distinguish modes differing by just a mask
note of that color. (This helps protect the slot condition.) -/
structure Multiplies (u : Stop m ι) (g f : Sheet β ι ρ) : Prop where
  modes (k) : CartInt k → ∃ c : KC, u.coeff g k = c • u.coeff f k
  mask (h j) : CartInt j → (score j).hard h ≠ 0 →
    ∃ c : KC, ∀ k, CartInt k → Yard.trim h k = Yard.trim h j →
      u.coeff g k = c • u.coeff f k

namespace Multiplies
variable {g : Sheet β ι ρ}

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem arc (m : Multiplies u g f)
    (hf : Good f) (lf : u.Loop f) (hg : Good g) (lg : u.Loop g)
    {b} {z : K → Site ι ρ} (a : ∀ ξ, Arc (fun t => u.turn ξ f b (z t))) :
    Arc (fun t => g b (z t)) := by
  suffices b : ∀ ξ, Arc (fun t => u.turn ξ g b (z t)) by simpa using b 0
  rw [turn_arc hf lf] at a
  rw [turn_arc hg lg]
  intro k ik
  obtain ⟨c, eq⟩ := m.modes k ik
  rw [eq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c _]
  exact (Arc.const c).mul (a k ik)

omit [Finite α] [∀ a, Finite (ι a)] [FourierTheory] [Finite ρ] in
theorem focus (h : Multiplies u g f) (b θ) :
    Yard.From (u.focus g b θ) (u.focus f b θ) := by
  have aux (k) (c : KC) (a : u.coeff g k = c • u.coeff f k) :
      Clock.mode (u.focus g b θ) k = c • Clock.mode (u.focus f b θ) k :=
    funext fun z => congrFun (congrFun a b) (θ, z)
  exact ⟨fun k ik => (h.modes k ik).imp (aux k), fun i j ij n =>
    (h.mask i j ij n).imp fun _ e k ik a => aux _ _ (e _ ik a)⟩

theorem mild [Flute] [Lawn] (p : Multiplies u g f) (h : c.Fits u l yards)
    (s : c.Mild l f) (wg : Stop.Wide l.bulk g) (lg : u.Loop g) :
    c.Mild l g := by
  have hf := h.breeze_iff.mp s.breeze
  have hg : Good g := fun b => (wg b).lifts
  refine ⟨h.breeze_iff.mpr ⟨hg, fun b θ => (h.proper b).law.from_modes (hf.grows b θ)
    (wide_focus u wg b θ).lifts (fun z => lg b (θ, z)) (p.focus b θ)⟩, ?_, wg⟩
  intro b z zm a ha hx
  apply p.arc hf.good (h.coat s.breeze).loop hg lg
  intro ξ
  refine s.wide b (z.1 + u.point ξ, z.2) zm ((ha.fst.add (.const _)).pair ha.snd) ?_
  intro t ht
  simp only [disc, Set.mem_ofPred_eq, Prod.mk_sub_mk, add_sub_add_right_eq_sub]
  exact hx ht

end Multiplies

omit [FourierTheory] in
private theorem same_trim {x : Hue m} {k j : Tone m}
    (e : Yard.trim x k = Yard.trim x j) (i) (n : i ≠ pin x .mask) :
    k i = j i := by
  change i ≠ Yard.clock x .mask at n
  simpa only [Yard.trim, Function.update_of_ne n] using congrFun e i

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem turn_multiplies (hf : Good f) (lf : u.Loop f) (h ξ) :
    Multiplies u (u.turn (strip (pegs {h}) ξ) f) f where
  modes _ ik := ⟨_, u.coeff_turn hf lf _ ik⟩
  mask x j _ _ := by
    refine ⟨waveZ (strip (pegs {h}) j) ξ, fun k ik e => ?_⟩
    have : strip (pegs {h}) k = strip (pegs {h}) j := by
      rw [strip_eq]
      rintro _ ⟨v, _, p, i, rfl⟩
      exact same_trim e _ (by simp [pin])
    rw [u.coeff_turn hf lf _ ik, waveZ_strip, this]

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem mask_multiplies (hf : Good f) (cf : c.Coat u 0 f)
    {h} (n : u.Blank h f) (g : Sheet β ι ρ) (μ : K → KC)
    (eq : ∀ k, CartInt k → u.coeff g k = μ (k (pin h .mask)) • u.coeff f k) :
    Multiplies u g f where
  modes _ ik := ⟨_, eq _ ik⟩
  mask x j _ active := by
    refine ⟨μ (j (pin h .mask)), fun k ik e => ?_⟩
    rw [eq _ ik]
    by_cases nh : h = x
    swap
    · rw [same_trim e (pin h .mask) (by simp [pin, nh])]
    subst x
    by_cases z : u.coeff f k = 0
    · simp [z]
    have a : (score k).hard h = (score j).hard h :=
      Prod.ext
        (funext fun p => funext fun i => same_trim e (pin h (.knot p i)) (by simp [pin]))
        (funext fun p => funext fun i => same_trim e (pin h (.tick p i)) (by simp [pin]))
    rw [← a] at active
    exfalso
    apply active
    rcases (cf.modes k ik z).2 with rfl|hk
    · rw [score_rest]
      rfl
    apply (hk.range.hard h).2.mute
    have nn : h ∉ (score k).pegs := (Stop.blank_iff hf cf.loop).mp n k ik z
    simpa [peg_mem, Hard.play] using nn

variable [Flute] [Lawn]

theorem Fits.mild_panel [ArcTheory] [ChirpPair.CloudTheory]
    [IntegrationTheory] [HullTheory]
    (h : c.Fits u l yards) (x) : u.Panel c.band x (c.Mild l) where
  knot s ξ :=
    have hf := (h.breeze_iff.mp s.breeze).good
    have lf := (h.coat s.breeze).loop
    (turn_multiplies hf lf x ξ).mild h s (u.wide_turn s.uniform _) (lf.turn _)
  mask := by
    intro T t f s n
    have w := t.wide s.uniform
    have hf := (h.breeze_iff.mp s.breeze).good
    have cf := h.coat s.breeze
    obtain ⟨μ, p⟩ := t.multiplier
    exact (mask_multiplies hf cf n (T f) μ
      (p f hf cf.loop (fun b z => ⟨_, (s.uniform b).hol z⟩) (fun b => (w b).lifts))).mild
      h s w (t.loop cf.loop)

end

variable {x : Hue m}

/-! ## One color -/

namespace VRaw

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem make (s : c.Mild l f)
    (free : Sheet.Free l.pre f)
    (uses : u.Uses {x} f)
    (support : ∀ b z, f b z ≠ 0 → z.2.2 ∈ c.patch x) :
    c.VRaw u l x f where
  mild := s
  free := free
  uses := uses
  support := support
  uniform b := by
    refine ⟨(s.uniform b).lifts, fun z => ?_⟩
    by_cases h : ∀ t ∈ disc l.fee z, f b t = 0
    · exact (Hol.const 0).congr (fun t ht => (h t ht).symm)
    push Not at h
    obtain ⟨t, ht, v⟩ := h
    rw [← disc_eq ht]
    exact s.wide b _ (support _ _ v).2.1

end VRaw

namespace Fits
variable [Flute] [Lawn] (h : c.Fits u l yards)
include h

theorem stable [IntegrationTheory] [HullTheory] (x : Hue m) :
    Stable (c.VRaw u l x) := by
  have support : Stable (fun f : Sheet β ι ρ => Good f ∧
      ∀ b z, z.2.2 ∉ c.patch x → f b z = 0) :=
    stable_good.forall_of_and fun _ => stable_good.forall_of_and fun _ =>
    stable_good.forall_of_and fun _ => stable_zeroAt _ _
  refine ((u.stable_skip h.calm.coeffs_mild.toStable (rows {x})ᶜ).and
    ((Sheet.stable_free l.pre).and support)).congr fun f => ?_
  constructor
  · rintro ⟨⟨s, v⟩, ⟨-, p⟩, _, r⟩
    exact VRaw.make s p v fun b z n => by_contra fun e => n (r b z e)
  · intro s
    have g := h.calm.coeffs_mild.good s.mild
    exact ⟨⟨s.mild, s.uses⟩, ⟨g, s.free⟩, g, fun _ _ n =>
      by_contra fun e => n (s.support _ _ e)⟩

theorem mul [HullTheory] {g : Sheet β ι ρ} (s : c.Mild l f)
    (p : Sheet.Free l.pre f) (v : u.Uses {x} f)
    (t : c.VRaw u l x g) : c.VRaw u l x (f * g) :=
  .make (h.calm.coeffs_mild.mul s t.mild)
    (fun b i a θ j z => congrArg₂ (·*·) (p b i a θ j z) (t.free b i a θ j z))
    (v.mul t.uses) fun b z n => t.support b z (right_ne_zero_of_mul n)

omit [Finite α] [∀ a, Finite (ι a)] in
theorem raw_star (s : c.VRaw u l x f) : c.VRaw u l x (star f) :=
  .make (h.mild_star s.mild)
    (fun b i a θ j z => congrArg star (s.free b i a θ j z))
    (s.uses.map₂ s.uses (fun z _ => star z))
    fun b z n => s.support b z (star_ne_zero.mp n)

omit [Finite α] [∀ a, Finite (ι a)] [Lawn] in
theorem patch (b : β) (x) : (yards b).patch x = c.patch x := by
  unfold Yard.patch
  rw [h.skin b]

theorem raw_dx [ArcTheory] [HullTheory] (s : c.VRaw u l x f) (i) :
    c.VRaw u l x (f.dx i) := by
  refine .make (h.mild_dx s.mild i) ?_ (s.uses.dx i) ?_
  · intro b a ha θ t z
    simp only [Sheet.dx, s.free b a ha θ t]
  · intro b z
    contrapose!
    intro n
    have e : (fun a => f b (z.1, z.2.1, a)) =ᶠ[nhdsZ z.2.2] fun _ => 0 := by
      filter_upwards [disc_mem_nhdsZ (yards b).route] with a ma
      by_contra p
      have q : a ∈ (yards b).patch x := (h.patch b x).symm ▸ (s.support b _ p)
      rw [← h.patch b] at n
      exact n ((h.proper b).day.open_patch q (by rw [disc_eq ma]; simp [disc]))
    rw [Sheet.dx, difZ_congr e, difZ_const]

variable [ArcTheory] [HullTheory] [IntegrationTheory]
  [ChirpPair.CloudTheory] [FourierTheory]

theorem panel (x) : u.Panel c.band x (c.VRaw u l x) := by
  have fr {f} (s : c.VRaw u l x f) ξ : Sheet.Free l.pre (u.turn ξ f) := by
    intro b i hi θ j z
    simpa [Stop.turn, Function.update_add] using
      s.free b i hi (θ + u.point ξ) (j + u.point ξ i) z
  have sp {f} (s : c.VRaw u l x f) ξ b z
      (n : u.turn ξ f b z ≠ 0) : z.2.2 ∈ c.patch x :=
    s.support b (z.1 + u.point ξ, z.2) n
  constructor
  · intro f s ξ
    exact .make ((h.mild_panel x).knot s.mild _) (fr s _) (s.uses.turn _)
      fun b z n => sp s _ b z n
  · intro T t f s blank
    refine .make ((h.mild_panel x).mask t s.mild blank) ?_ (s.uses.knob t) ?_
    · intro b i hi θ j z
      exact t.congr fun _ => fr s _ b i hi θ j z
    · intro b z
      contrapose!
      intro n
      have tz := (t.normal l.fee).map_zero (h.stable x).zero.uniform
      exact (t.congr (z' := z) (b' := b) (g := 0)
        (fun _ => by_contra fun e => n (sp s _ b z e))).trans
        (congrFun (congrFun tz b) z)

omit [ArcTheory] [HullTheory] [IntegrationTheory] [ChirpPair.CloudTheory]
    [Finite α] [∀ a, Finite (ι a)] in
theorem pure {k} (p : Pure k) (a : (score k).anchor = x)
    (s : c.Mild l f) (fr : Sheet.Free l.pre f) (sec : Sector u k f) :
    c.VRaw u l x f := by
  subst x
  have cf := h.coat s.breeze
  have gf := (h.breeze_iff.mp s.breeze).good
  refine .make s fr (cf.uses gf sec p p.whistle_zero) ?_
  intro b z n
  obtain ⟨r, ir, v⟩ := witness gf cf.loop n
  have ne : u.coeff f r ≠ 0 := fun e => v (by rw [e];rfl)
  have hr := cf.active sec p.plays r ir ne
  rw [← (sec.like ir ne).anchor]
  have m := cf.face _ hr _ _ v
  exact ⟨hr.legal.enjoys _ hr.anchor, m.1, m.2.2 _ hr.anchor⟩

end Fits

/-! ## Markers -/

section Shoots
variable {P : Post m K} {e : Leaf m} {I : β → Ink ρ} {i j : Fin 4}

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem focus_shoots (b θ) :
    u.focus (shoots u yards P e I i j) b θ =
      fun z => (yards b).seed P e (I b) z i j := by
  funext z
  simp only [Stop.focus, shoots, Stop.dialAt_set]

omit [Finite ρ] in
private theorem seed_eq (y : Yard m ρ) (a : Ink ρ) {θ θ' : Tone m}
    (h : ∀ i, θ (pin e.hue i) = θ' (pin e.hue i)) (σ x) :
    y.seed P e a (θ, σ, x) = y.seed P e a (θ', σ, x) := by
  have k (n) : e.tone n ⬝ᵥ θ = e.tone n ⬝ᵥ θ' := by
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨j, rfl⟩ := (dial m).surjective i
    simp only [Leaf.tone, Yard.embed, Equiv.symm_apply_apply]
    rcases j with ⟨⟨v, j⟩⟩ | j
    · by_cases eq : v = e.hue
      · subst v; exact congrArg (_ * ·) (h j)
      · simp [eq]
    · simp
  have h' : θ (Yard.clock e.hue .mask) = θ' (Yard.clock e.hue .mask) := h _
  simp only [Yard.seed, Yard.pixel, Yard.flag, h', k]

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
theorem uses_shoots : u.Uses {e.hue} (shoots u yards P e I i j) := by
  intro ξ
  funext b z
  rw [Stop.turn, u.add_point]
  unfold shoots
  simp only [Stop.dialAt_set]
  refine congrArg (fun m => m i j) (seed_eq _ _ ?_ _ _)
  intro p
  rw [Pi.add_apply, strip_of_notMem, add_zero]
  exact not_not.mpr ((pin_mem_rows _).mpr (Set.mem_singleton _))

end Shoots

namespace Fits
variable [Flute] (h : c.Fits u l yards)
include h

omit [Finite α] [∀ a, Finite (ι a)] in
theorem make (wide : Stop.Wide l.fee f)
    (grows : ∀ b θ, (yards b).Grows (u.focus f b θ))
    (free : Sheet.Free l.pre f) (uses : u.Uses {x} f)
    (support : ∀ b z, f b z ≠ 0 → z.2.2 ∈ (yards b).patch x) :
    c.VRaw u l x f where
  mild := ⟨h.breeze_iff.mpr ⟨fun b => (wide b).lifts, grows⟩, fun b z _ => (wide b).hol z,
    fun b => ⟨(wide b).lifts, fun z => ((wide b).hol z).mono (disc_anti h.bulk)⟩⟩
  uniform := wide
  free := free
  uses := uses
  support b z n := h.patch b x ▸ support b z n

omit [Finite α] [∀ a, Finite (ι a)] in
theorem marker [Sprig] {P e I} (a : ∀ b, (yards b).Launches P e (I b)) (i j) :
    c.VRaw u l e.hue (shoots u yards P e I i j) := by
  have w (b) := (h.proper b).planted (a b)
  apply h.make _ _ _ uses_shoots
  · intro b z n
    apply (w b).support (u.dialAt z.1) z.2.1
    intro t
    exact n (by rcases z with ⟨_, _, _⟩; simp [shoots, t])
  · intro b
    have v := (w b).uniform
    refine ⟨(v.lifts.entry i j).comp
      ((u.liftsOn_dialAt LiftsOn.id.fst).pair LiftsOn.id.snd) (Set.mapsTo_univ _ _), ?_⟩
    intro z t ht hx
    have htθ : Arc (fun s => u.dialAt (t s).1) :=
      fun _ => (ht.fst.apply u.note).apply _
    rw [h.skin b] at v
    refine (v.hol (u.dialAt z.1, z.2) (htθ.pair ht.snd) ?_).entry i j
    intro s hs
    have d : High c.skin.cost (t s - z) := disc_anti h.cost (hx hs)
    have dθ : High c.skin.cost (u.dialAt (t s).1 - u.dialAt z.1) :=
      high_pi_iff.mpr fun _ => (d.fst.apply u.note).apply _
    exact dθ.pair d.snd
  · intro b θ
    rw [focus_shoots]
    exact (w b).grows i j
  · intro b k hk θ t z
    have n : u.note ≠ k := fun e => h.pre (e ▸ hk)
    simp [shoots, Stop.dialAt, Function.update_of_ne n]

end Fits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave.Console
