module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy.Fusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Filtered shelves

The fusion crate for short, active products governs a class of field
germs around the belt. In addition to membership in the crate, we
track (for the hard labels) coarse localization near the pitch. This
allows us to ignore all labels other than active ones: the contributing
products must collide, with the nonzero charges in nearby chambers.

We also set up the return between this shelf and hard solver slots.
Together this gives the closure package `GroceryTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]

open Set Filter

variable [Request] [Design] [Forecast]

namespace Ledger

variable (d : Ledger)

/-! ## Support -/

def span : ℝ := (d.s.bandR + Soft.collar d.s) / 2

def zone : Set K4 := {X | Price (-d.span) (X 2)}

lemma band_span : d.s.bandR < d.span := left_lt_add_div_two.mpr (margins d.s).band_collar

lemma span_collar : d.span < Soft.collar d.s := add_div_two_lt_right.mpr (margins d.s).band_collar

lemma span_pos : 0 < d.span := (margins d.s).band.trans d.band_span

lemma core : Soft.core d.s ⊆ d.zone :=
  fun X h => Price.mono (show Price _ (X 2) from h) (neg_le_neg d.band_span.le)

lemma inside {X : K4} (h : Price 0 (X 2)) : X ∈ d.zone :=
  h.mono (neg_nonpos.mpr d.span_pos.le)

lemma around {X} (h : X ∈ d.zone) : ∀ᶠ Y in nhdsZ X, Y ∈ d.zone :=
  (eventually_high_nhdsZ (-d.span)).mono fun _ hY =>
    plus_price h (hY.price.apply 2)

def Range (l : Label) (x : K) : Prop :=
  l = 0 ∨ Price (-d.s.bandN) (l.pitch - x)

def Local (l : Label) (f : Scalar) : Prop :=
  ∀ X, f X ≠ 0 → d.Range l (Road.r d.s X)

variable {f : Scalar} {l : Label} {x y : K}

lemma nneg : -d.s.bandN ≤ 0 := neg_nonpos.mpr (margins d.s).n.le

lemma soft : d.Local 0 f := fun _ _ => .inl rfl

lemma range_move (h : d.Range l x) (hp : Price (-d.s.bandN) (x - y)) :
    d.Range l y := Or.imp_right (fun p => Price.sub_trans p hp) h

lemma near_range (h : Near l x) : d.Range l x :=
  Or.imp_right (fun p => Price.mono p d.nneg) h

lemma upgrade (c : l ≠ 0 → d.cellar.chamber l.pitch)
    (h : d.Range l y) (hy : d.cellar.chamber y) :
    Near l y := by
  by_cases z : l = 0
  · exact .inl z
  · exact .inr (d.env.gap (c z) hy (Or.resolve_left h z))

lemma snap {k} (cl : l ≠ 0 → d.cellar.chamber l.pitch)
    (ck : k ≠ 0 → d.cellar.chamber k.pitch)
    (hl : d.Range l x) (hk : d.Range k x) :
    ∃ y, Price (-d.s.bandN) (y - x) ∧ Near l y ∧ Near k y := by
  by_cases zl : l ≠ 0
  · have hp := Or.resolve_left hl zl
    exact ⟨_, hp, .inr (by rw [sub_self]; exact Price.zero),
      d.upgrade ck (d.range_move hk hp.sub_symm) (cl zl)⟩
  have h : ∀ y, Near l y := fun _ => .inl (not_not.mp zl)
  rcases hk with zk | hp
  · exact ⟨x, by rw [sub_self]; exact Price.zero, h _, .inl zk⟩
  · exact ⟨_, hp, h _, .inr (by rw [sub_self]; exact Price.zero)⟩

lemma join {m n} (h : m + n ≤ d.e) (am : d.Active m) (an : d.Active n)
    (hm : d.Range (d.lab m) x) (hn : d.Range (d.lab n) x) :
    d.Active (m + n) ∧ d.Range (d.lab (m + n)) x ∧ Meet (d.lab m) (d.lab n) := by
  obtain ⟨y, hp, hmy, hny⟩ := d.snap (d.chamber (le_self_add.trans h) am)
    (d.chamber (le_add_self.trans h) an) hm hn
  obtain ⟨a, hy⟩ := d.collision h am an hmy hny
  exact ⟨a, d.range_move (d.near_range hy) hp, y, hmy, hny, d.lab_add m n ▸ hy⟩

lemma local_linear (l) : Linear (d.Local l) where
  zero _ hn := (hn rfl).elim
  add {f g} hf hg X hn := by
    by_cases h : f X = 0
    · rw [Pi.add_apply, h, zero_add] at hn
      exact hg X hn
    · exact hf X h
  scale _ {_} hf X hn := hf X (fun h => hn (by rw [Pi.smul_apply, h, smul_zero]))

variable [PlaneTheory] [ArcTheory] [IntegrationTheory]

lemma local_D (i) (h : d.Local l f) : d.Local l (Cal.D i f) := by
  intro X hn
  by_contra n
  apply hn
  have hc := ArcTheory.contAtZ (d.env.road.uniform_r.holAt X)
  apply Dz_zero
  exact (hc.tendsto.eventually (eventually_high_nhdsZ (-d.s.bandN))).mono fun Y hp =>
    not_ne_iff.mp fun hY => n (d.range_move (h Y hY) hp.price)

lemma local_support (h : d.Local l f) (c : d.cellar.chamber l.pitch) (z : l ≠ 0) :
    Function.support f ⊆ Soft.core d.s := by
  intro X hn
  have p := (Or.resolve_left (h X hn) z).sub_symm
    |>.mono (neg_le_neg (margins d.s).n_pitch)
  exact d.env.road.of_price_r ((plus_price (d.env.reach c) p).mono
    (neg_le_neg (margins d.s).pitch_band))

lemma local_off (h : d.Local l f) (c : d.cellar.chamber l.pitch) (z : l ≠ 0) :
    Off f := by
  intro X hp
  by_contra hn
  exact d.env.far c (plus_price (d.env.road.price_r (hp.mono d.nneg))
    (Or.resolve_left (h X hn) z))

end Ledger

/-! ## The shelf -/

structure Stock (d : Ledger) where
  P : ℕ → Label → Plaque → Class
  crate : Crate d.s d.w d.cellar P

namespace Stock

variable {d : Ledger} (p : Stock d)

def box (m : Ink d.b.Wave) : Class := p.P (d.degree m) (d.lab m) (d.tag m)

/-- Compact version before taking germs. -/
def packet (m : Ink d.b.Wave) (f : Scalar) : Prop :=
  d.Local (d.lab m) f ∧
  (d.Active m → p.box m f) ∧
  (¬d.Active m → f = 0)

def Shelf (m : Ink d.b.Wave) (f : Scalar) : Prop :=
  m ≤ d.e → ∃ g, p.packet m g ∧ EqOn g f d.zone

variable {m n : Ink d.b.Wave} {f g : Scalar}

lemma layer (h : m ≤ d.e) (a : d.Active m) :
    Layer d.s d.w (d.lab m) (d.tag m) (p.box m) :=
  p.crate.layer (d.tag_ok h a).addr (d.tag_ok h a).degree

lemma linear (h : m ≤ d.e) : Linear (p.packet m) where
  zero := ⟨(d.local_linear _).zero, fun a => (p.layer h a).zero, fun _ => rfl⟩
  add hf hg :=
    ⟨(d.local_linear _).add hf.1 hg.1,
      fun a => (p.layer h a).add (hf.2.1 a) (hg.2.1 a),
      fun na => by rw [hf.2.2 na, hg.2.2 na, add_zero]⟩
  scale c {_} hf :=
    ⟨(d.local_linear _).scale c hf.1, fun a => (p.layer h a).scale c (hf.2.1 a),
      fun na => by rw [hf.2.2 na, smul_zero]⟩

lemma packed (a : d.Active m) (hf : p.box m f) (hf' : d.Local (d.lab m) f) :
    p.packet m f :=
  ⟨hf', fun _ => hf, fun na => (na a).elim⟩

omit [Request] [Design] [Forecast] in
lemma both {X} (hn : (f * g) X ≠ 0) : f X ≠ 0 ∧ g X ≠ 0 :=
  ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩

lemma packet_mul (h : m + n ≤ d.e) (hf : p.packet m f) (hg : p.packet n g) :
    p.packet (m + n) (f * g) := by
  by_cases h0 : f * g = 0
  · exact h0 ▸ (p.linear h).zero
  obtain ⟨X, hn⟩ : ∃ X, (f * g) X ≠ 0 :=
    not_forall.mp (fun e => h0 (funext e))
  have am : d.Active m := by
    by_contra na
    exact h0 (by rw [hf.2.2 na, zero_mul])
  have an : d.Active n := by
    by_contra na
    exact h0 (by rw [hg.2.2 na, mul_zero])
  have join Y (hy : (f * g) Y ≠ 0) := d.join h am an (hf.1 Y (both hy).1) (hg.1 Y (both hy).2)
  obtain ⟨a, _, meet⟩ := join X hn
  refine p.packed a ?_ (fun Y hy => (join Y hy).2.1)
  have tm := d.tag_ok (le_self_add.trans h) am
  have tn := d.tag_ok (le_add_self.trans h) an
  have t := d.tag_ok h a
  rw [box, d.degree_add, d.lab_add]
  apply p.crate.mul tm.addr tn.addr _ tm.degree tn.degree _ _ meet (hf.2.1 am) (hg.2.1 an)
  · rw [← d.lab_add]
    exact t.addr
  · rw [← d.degree_add]
    exact t.degree
  · rw [← tm.word, ← tn.word, ← t.word, d.mark_add]

lemma zero (m) : p.Shelf m 0 :=
  fun h => ⟨0, (p.linear h).zero, fun _ _ => rfl⟩

lemma add (hf : p.Shelf m f) (hg : p.Shelf m g) : p.Shelf m (f + g) :=
  fun h =>
    let ⟨_, af, bf⟩ := hf h
    let ⟨_, ag, bg⟩ := hg h
    ⟨_, (p.linear h).add af ag, fun _ h => congrArg₂ (· + ·) (bf h) (bg h)⟩

lemma smul (c : KC) (hf : p.Shelf m f) : p.Shelf m (c • f) :=
  fun h =>
    let ⟨_, af, bf⟩ := hf h
    ⟨_, (p.linear h).scale c af, fun _ h => congrArg (c • ·) (bf h)⟩

lemma mul (hf : p.Shelf m f) (hg : p.Shelf n g) :
    p.Shelf (m + n) (f * g) :=
  fun h =>
    let ⟨_, af, bf⟩ := hf (le_self_add.trans h)
    let ⟨_, ag, bg⟩ := hg (le_add_self.trans h)
    ⟨_, p.packet_mul h af ag, fun _ h => congrArg₂ (· * ·) (bf h) (bg h)⟩

section
variable [PlaneTheory] [ArcTheory] [IntegrationTheory]

lemma D (i) (hf : p.Shelf m f) : p.Shelf m (Cal.D i f) := by
  intro h
  obtain ⟨g, hg, e⟩ := hf h
  refine ⟨Cal.D i g, ⟨d.local_D i hg.1, fun a => (p.layer h a).deriv i (hg.2.1 a),
    fun na => ?_⟩, fun X hX => difZ_congr ((d.around hX).mono fun _ h => e h) _⟩
  rw [hg.2.2 na]
  exact funext (fun _ => Dz_zero (EventuallyEq.rfl))

lemma mid (hf : p.Shelf m f) (h : m ≤ d.e) : Mid d.w f := by
  obtain ⟨g, hg, e⟩ := hf h
  have hm : Mid d.w g := by
    by_cases a : d.Active m
    · by_cases z : d.lab m = 0
      · exact (p.layer h a).mid z (hg.2.1 a)
      · exact (d.local_off hg.1 (d.chamber h a z) z).mid d.pos.le
    · rw [hg.2.2 a]; exact Mid.zero
  exact fun x hx t => (hm x hx t).congr
    (fun v hv => e (d.inside (X := section4 v.1 v.2)
      (plus_price hx ((High.price hv.1).mono d.pos.le))))

end

/-! ## Return via clipping -/

lemma trail (h : m ≤ d.e) (b : m.word = 0)
    (hf : Trail d.s d.w 0 f) : p.packet m f := by
  obtain ⟨a, z⟩ := d.balanced b
  refine p.packed a ((p.layer h a).safe ?_) (z ▸ d.soft)
  rw [Safety, ite_eq_left z]
  apply hf.mono
  rcases (d.tag m).trail_eq d.w with h | h <;> rw [h]
  exact d.pos.le

lemma returned (b : m.word = 0) (hf : p.box m f) : p.Shelf m f := by
  obtain ⟨a, z⟩ := d.balanced b
  exact fun _ => ⟨_, p.packed a hf (z ▸ d.soft), fun _ _ => rfl⟩

variable [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

/-- For supported inputs recover actual crate membership. -/
lemma clip (h : m ≤ d.e) (a : d.Active m)
    (hf : p.Shelf m f) (hs : Function.support f ⊆ Soft.core d.s) : p.box m f := by
  obtain ⟨g, hg, e⟩ := hf h
  obtain ⟨χ, hχ, sc, r⟩ := d.env.road.pad (le_refl 0) (margins d.s).band.le
    d.band_span d.span_collar
  have eq : χ * g = f := by
    funext X
    rw [Pi.mul_apply]
    by_cases hn : f X = 0
    · by_cases hc : χ X = 0
      · rw [hc, zero_mul, hn]
      · rw [e (sc X hc), hn, mul_zero]
    · rw [e (d.core (hs hn)), r _ (hs hn), one_mul]
  have pad := p.trail (Multiset.zero_le d.e) rfl hχ
  have hat := p.packet_mul ((zero_add m).trans_le h) pad hg
  rw [zero_add, eq] at hat
  exact hat.2.1 a

lemma drum {o} (ho : Soft.Sign o) (b : m.word = 0) :
    Soft.Drum d.s o 0 d.w (p.Shelf m) := by
  obtain ⟨a, z⟩ := d.balanced b
  refine {
    zero := p.zero m
    add := fun _ _ hf hg _ => p.add hf hg
    x := fun hs hf _ h =>
      p.returned b ((p.layer h a).radial (p.clip h a hf hs.support)) h
    angle := fun _ hu hp hs hf _ h =>
      p.returned b ((p.layer h a).angular hu (fun t k hk => by
        rw [mul_comm k]; exact hp t k hk) (p.clip h a hf hs.support)) h
    D2 := fun _ hf _ => p.D 2 hf
    D3 := fun _ hf _ => p.D 3 hf
    roll := fun hs hf _ h =>
      p.returned b ((p.layer h a).roll z ho (p.clip h a hf hs.support)) h
    limit := ?_
  }
  intro f hs ha h
  have zl : d.lab m = Soft.lab d.s 0 := by
    have he : d.s.sound 0 = 0 := by simp [Stage.sound, Clk.tone]
    rw [z, Soft.lab, he]
    exact (map_zero d.labHom).symm
  have jar : Jar d.s (d.lab m) f :=
    ⟨zl ▸ hs.toProfile, _, (margins d.s).band_collar, fun _ hn => hs.support hn⟩
  refine p.returned b ((p.layer h a).closed jar (fun q => ?_)) h
  obtain ⟨g, hg, sh, r⟩ := ha q
  exact ⟨g, p.clip h a sh hg.support, r.sub_symm⟩

/-! ## Bringing in narrow data -/

omit [ElemTheory] in
lemma outside {r b x t}
    (hs : Belt r f) (hb : -r ≤ b) (hx : ¬ Price (-r) x) :
    Hol (lane d.s f) (rect b d.w x t) := by
  refine (Hol.const 0).congr (fun v hv => Eq.symm ?_)
  by_contra hn
  exact hx (plus_price (d.env.road.lane_supp hs hn)
    (((High.price hv.1).mono hb).sub_symm))

omit [ElemTheory] in
lemma narrow (b : m.word = 0)
    (st : Still f) (uf : UniformZ d.w f) (supp : ∀ X, f X ≠ 0 → Price 0 (X 2)) :
    p.Shelf m f := by
  have hs : Belt 0 f := fun _ hn => (supp _ hn).mono (neg_zero.le)
  refine fun h => ⟨_, p.trail h b ?_, fun _ _ => rfl⟩
  apply Trail.make d.env.road st uf.lifts ⟨_, (margins _).collar, hs⟩
  · intro x t
    by_cases hx : Price (-0) x
    · have hr : Price (d.w - d.w) x := by rwa [sub_self, ← neg_zero]
      exact d.env.road.xi.hol_stretch hr ((Sleeve.of_uniform st uf).hol _ _)
    · exact outside hs (neg_zero.trans_le d.pos.le) hx
  · exact fun _ hx _ => outside hs neg_zero.le (by rwa [neg_zero])

/-- Radially very slow stationary data can be brought in by a cutoff.
The chamber move costs even less than the available width on the
support of that cutoff. -/
lemma sleeve (hf : Sleeve (-(Soft.collar d.s)) d.w f) :
    p.Shelf 0 f := by
  have road := d.env.road
  obtain ⟨q, hq, hq'⟩ := exists_between d.span_collar
  obtain ⟨χ, hχ, _, one⟩ := road.pad (le_refl 0) d.span_pos.le hq hq'
  have hs : Sealed d.s (f * χ) := hχ.sealed.mul _
  have n := neg_nonpos.mpr (margins d.s).collar.le
  have lane_f {x t} (hx : Price (-(Soft.collar d.s)) x) :
      Hol (lane d.s f) (rect (-(Soft.collar d.s)) d.w x t) :=
    road.xi.hol_stretch (hx.mono (sub_le_self _ d.pos.le)) (hf.hol _ _)
  refine fun h => ⟨_, p.trail h rfl (Trail.make road (hf.still.mul hχ.flo.still)
    (hf.lifts.mul hχ.reg.lifts) hs ?_ ?_), fun X hx => by rw [Pi.mul_apply, one _ hx, mul_one]⟩
  · intro x t
    by_cases hx : Price (-(Soft.collar d.s)) x
    · exact ((lane_f hx).mono (rect_mono (n.trans d.pos.le) le_rfl)).mul (hχ.hol _ _)
    · exact outside hs.belt (n.trans d.pos.le) hx
  · intro x hfar t
    by_cases hx : Price (-(Soft.collar d.s)) x
    · exact ((lane_f hx).mono (rect_mono n le_rfl)).mul (hχ.far hfar _)
    · exact outside hs.belt n hx

lemma const (c : KC) : p.Shelf 0 (fun _ => c) := p.sleeve (Sleeve.const c)

end Stock

namespace Ledger

abbrev alphaFee (d : Ledger) := d.s.fy ((1 - d.s.β) / 2)

lemma alpha (d : Ledger) : ExactPrice d.alphaFee d.s.α :=
  ExactPrice.mon _

lemma alpha_width (d : Ledger) : d.s.bandN ≤ d.alphaFee + -(Soft.collar d.s) := by
  eprice [d.s.weight_pos]

omit [Request] [Design] [Forecast] in
lemma dilation (a x t : K) :
    dil a (section4 x t) = section4 (a * x) t := by
  funext i
  fin_cases i <;> simp [dil, dilWeight, section4]

/-- Penrose dilation makes stationary awake fields very slow radially. -/
lemma awake (d : Ledger) {z} {f : MF}
    (hz : z ≤ d.s.bandN) (hf : Soft.Awake d.w z f) (i j) :
    Sleeve (-(Soft.collar d.s)) d.w (fun X => penF d.s.α f X i j) := by
  refine ⟨(hf.still.penF _).entry i j, ((hf.reg.penF _).entry i j).lifts, ?_⟩
  intro x t
  have move : MapsTo (fun v => (d.s.α * v.1, v.2))
      (rect (-(Soft.collar d.s)) d.w x t) (rect z d.w (d.s.α * x) t) := by
    intro v hv
    refine ⟨?_, hv.2⟩
    change High z (d.s.α * v.1 - d.s.α * x)
    rw [← mul_sub]
    exact (d.alpha.price.mul_high hv.1).mono (hz.trans d.alpha_width)
  have sl : Sleeve z d.w f := ⟨hf.still, hf.reg.lifts, hf.shell⟩
  have h := ((sl.entry i j).hol _ _).comp (((Hol.const _).mul Hol.id.fst).pair Hol.id.snd)
    move
  refine ((Hol.const (dilWeight d.s.α i * dilWeight d.s.α j / d.s.α ^ 2)).smul
    h).congr (fun v _ => ?_)
  simp only [onSlice, penF, Matrix.of_apply, dilation]

/-- Pilot improved to the chosen angular width. -/
abbrev PilotHere (d : Ledger) (G : Rest) := Pilot d.s.toPlane d.w d.alphaFee G

lemma coat [ProfileTheory] (d : Ledger) {G} (hg : d.PilotHere G) :
    (d.s.keys G).G.CoatLaw (-(Soft.collar d.s)) d.w := by
  have h := d.plane.fieldTape.coat_pen hg d.alpha
  exact (h.mono (sub_le_iff_le_add'.mpr
    (d.env.le_n.trans d.alpha_width)) le_rfl).field

end Ledger

/-! ## Hard inversion

The safety sector (at the oscillator center) obeys a price
regularity rule by the Mode theory. This passes first to oscillator
regularity in the layer and then, by inheritance, to preservation by
the hard solver. In a pinned slot, it is crucial that the actual
mode is in the indicated sector.
-/

section
variable {s : Stage} {c : Cellar} {w : ℝ} {l : Label} {a : Plaque}
  {t : Keyboard} {P : Class}

lemma Layer.stable (L : Layer s w l a P) (low : Low 0 l.q) :
    Mode.Stable w s.bandR l P where
  zero := L.zero
  add _ _ := L.add
  smul c {_} _ := L.scale c
  radial _ := L.radial
  angular {_} hu hp {_} _ := L.angular hu hp
  deriv i {_} _ := L.deriv i
  closed hu appr := L.closed (jar_wide hu low) (fun b =>
    let ⟨_, _, hv, hp⟩ := appr b
    ⟨_, hv, hp⟩)

lemma osc_safe (z : l ≠ 0) (no : ¬a.IsMix)
    (price : Mode.OscPrice s.toPlane s.bandR l (slot s w l a)) :
    Mode.OscPrice s.toPlane s.bandR l (Safety s w l a) := by
  rw [safety_slot z no]
  obtain ⟨loss, h⟩ := price
  refine ⟨loss, fun _ hs _ _ wu wf sf d p => ?_⟩
  obtain ⟨v, wv, sv, pv⟩ := h hs wu wf sf.2 d p
  exact ⟨v, wv, ⟨wv.toProfile, sv⟩, pv⟩

lemma Layer.vacant {g}
    (L : Layer s w l a P) (env : Env s w c)
    (low : Low 0 l.q) (z : l ≠ 0)
    (vac : Mode.Vacant s t w l g) :
    Mode.Preserves t.G s.bandR l 0 P := by
  refine vac.inheritance (L.stable low) (L.osc z ?_) (fun _ _ => L.zero)
  by_cases mix : a.IsMix
  · rw [safety_mix z mix]
    exact vac.osc_vacant
  · exact osc_safe z mix (vac.osc_sector _ _ (env.cost a) le_rfl)

lemma Layer.retained [PlaneTheory] {i : Voice}
    (L : Layer s w l a P) (env : Env s w c)
    (low : Low 0 l.q) (z : l ≠ 0)
    (no : ¬a.IsMix)
    (level : Price 0 (i.level - a.center))
    (tuned : s.Tuned (l.note i))
    (pin : Mode.Retained s t w l (l.note i)) :
    Mode.Preserves t.G s.bandR l (t.pin (l.note i)) P := by
  have lev := level.mono (neg_nonpos.mpr (env.cost a))
  have key := env.key_tuned tuned level
  refine pin.inheritance (L.stable low) (L.osc z (osc_safe z no ?_)) ?_
  · have eq : slot s w l a = s.Sector l i.level i.key (a.levelCost s.bandN w) w :=
      funext (fun _ => propext ⟨sector_mono le_rfl lev.sub_symm key.sub_symm,
        sector_mono le_rfl lev key⟩)
    rw [eq]
    exact pin.osc_sector (env.cost a) le_rfl
  · intro j k
    apply L.safe
    rw [safety_slot z no]
    exact ⟨(pin.pass.slot.entry j k).toProfile,
      sector_mono (env.cost a) lev key (pin.pin_sector j k)⟩

end

/-! ## Nominal and actual -/

namespace Ledger

variable {d : Ledger} {l : Label} {r : K} {m : Ink d.b.Wave}

/-- Retiming data, with the two labels at which we use the crate.
Small retiming reaches exactly the sort of shift the crate permits. -/
structure Ride (d : Ledger) (m : Ink d.b.Wave) (l : Label) (r : K) : Prop where
  le : m ≤ d.e
  active : d.Active m
  aud : d.s.Audible l
  shift : Shift d.s (d.lab m) l
  delta : l - d.lab m = d.s.frame.lab (r, 0)

lemma ride (le : m ≤ d.e)
    (sector : d.b.Sector d.s m) (price : Price (d.s.fy 0.1) r)
    (label : l = d.s.frame.lab (d.b.charge m.word + (r, 0)))
    (aud : d.s.Audible l) : Ride d m l r := by
  have delta : l - d.lab m = d.s.frame.lab (r, 0) := by
    rw [label, Frame.lab_add, lab, add_sub_cancel_left]
  refine ⟨le, d.sector le sector, aud, ?_, delta⟩
  rw [Frame.lab_delta] at delta
  have q : l.q = (d.lab m).q := sub_eq_zero.mp (congrArg Label.q delta)
  have dr := d.valid.frame.drift
  refine ⟨q ▸ aud.low.ne_zero, q, ?_, ?_⟩
  · rw [show _ - _ = _ from congrArg Label.b delta]
    exact (d.alpha.price.mul (dr.ct_price.mul price)).mono (by eprice [d.s.weight_pos])
  · rw [show _ - _ = _ from congrArg Label.ell delta]
    exact (dr.τ_price.mul price).mono (by eprice [d.s.weight_pos])

omit [Request] [Design] [Forecast] in
lemma retime_entry (t : Frame) {l k : Label} (delta : k - l = t.lab (r, 0))
    (f : MF) (i j) :
    retime l k (fun X => f X i j) = fun X => t.modulate r f X i j := by
  rw [Frame.lab_delta] at delta
  funext X
  change KC.phase _ * f X i j = KC.phase (r * t.t X) * f X i j
  rw [show k.b - l.b = t.α * (t.ct * r) from congrArg Label.b delta,
    show k.ell - l.ell = t.τ * r from congrArg Label.ell delta, Frame.t]
  congr 2
  ring

namespace Ride
variable (R : Ride d m l r)
include R

lemma back : d.lab m - l = d.s.frame.lab (-r, 0) := by
  have e : -((r, 0) : Freq) = (-r, 0) := Prod.ext rfl neg_zero
  rw [← neg_sub, R.delta, ← Frame.lab_neg, e]

lemma pitch : Price 0 ((d.lab m).pitch - l.pitch) :=
  (R.shift.symm.pitch R.aud.low).mono (margins d.s).shift.le

lemma tag : d.Address m (d.tag m) := d.tag_ok R.le R.active

lemma addr : Addr d.s d.cellar l (d.tag m) := d.env.addr_shift R.tag.addr R.shift

variable [PlaneTheory] [ArcTheory] [IntegrationTheory]

lemma hard_local {f : MF} (hard : d.s.hard l f) (i j) :
    d.Local (d.lab m) (fun X => d.s.frame.modulate (-r) f X i j) := by
  intro X hn
  refine .inr ((R.pitch.mono d.nneg).sub_trans ?_)
  -- Localized around the actual pitch by the hard band
  let U := d.s.site (-l.pitch) X
  have nz : d.s.centered l.pitch f U ≠ 0 := by
    rw [Plane.centered, Plane.site_site, add_neg_cancel, Plane.site_zero]
    intro h
    change d.s.frame.modulate _ _ _ _ _ ≠ 0 at hn
    exact hn (by rw [Frame.modulate, h, smul_zero]; rfl)
  have p := ((hard.within U nz).div R.aud.low).sqrt
  rw [mul_div_cancel_left₀ _ R.aud.low.ne_zero, K.sqrt_sq_eq_abs, price_abs_iff, sub_zero] at p
  have road := d.env.road
  have h := road.price_r (p.mono (show -d.s.bandN ≤ _ by linarith only [d.nneg]))
  change Price _ ((X 2 + -l.pitch * d.s.ξ (X 3)) * (d.s.ξ (X 3))⁻¹) at h
  rw [add_mul, mul_inv_cancel_right₀ (road.sign _).ne', ← sub_eq_add_neg] at h
  exact h.sub_symm

end Ride
end Ledger

namespace Stock
open Ledger

variable {d : Ledger} (p : Stock d)
variable {l : Label} {r : K} {m : Ink d.b.Wave} {Y f : MF} {c : KC}
variable [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

abbrev hold (m : Ink d.b.Wave) (l : Label) : Class :=
  p.P (d.degree m) l (d.tag m)

lemma hard_iff (R : d.Ride m l r) (hf : d.s.hard l f) :
    comps (p.Shelf m) (d.s.frame.modulate (-r) f) ↔
    Mode.Each (p.hold m l) f := by
  constructor
  · intro h i j
    have supp := d.local_support (R.hard_local hf i j)
      (d.chamber R.le R.active R.shift.nonzero) R.shift.nonzero
    have box := p.clip R.le R.active (h i j) supp
    have H := p.crate.shift R.tag.addr R.tag.degree R.shift box
    rwa [retime_entry _ R.delta, Frame.modulate_modulate, add_neg_cancel,
      Frame.zero_modulate] at H
  · intro h i j _
    have H := p.crate.shift R.addr R.tag.degree R.shift.symm (h i j)
    rw [retime_entry _ R.back] at H
    exact ⟨_, p.packed R.active H (R.hard_local hf i j), fun _ _ => rfl⟩

omit [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma hold_layer (R : d.Ride m l r) :
    Layer d.s d.w l (d.tag m) (p.hold m l) :=
  p.crate.layer R.addr R.tag.degree

variable [ProfileTheory]

lemma hard_aux {t : Keyboard} {loss} (R : d.Ride m l r)
    (source : d.s.hard l f) (sym : SymF f)
    (shelf : comps (p.Shelf m) (d.s.frame.modulate (-r) f))
    (ha : Y = 0 → c = 0)
    (pass : t.G.Pass l Y (d.s.hard l) loss)
    (pres : Mode.Preserves t.G d.s.bandR l Y (p.hold m l)) :
    comps (p.Shelf m) (d.s.frame.modulate (-r) (t.G.answer Y f c).1) := by
  have wide := d.valid.fieldStage.wide R.aud source
  exact (p.hard_iff R (pass.maps source sym ha)).mpr
    (pres wide sym ha ((p.hard_iff R source).mp shelf))

lemma hard {t : Keyboard} (laws : HardLaws d.s t) (inv : Mode.Inversions d.s t d.w)
    (sector : d.b.Sector d.s m)
    (price : Price (d.s.fy 0.1) r)
    (label : l = d.s.frame.lab (d.b.charge m.word + (r, 0)))
    (either :
      (Y = 0 ∧ c = 0 ∧ d.s.Audible l ∧ d.s.Gap l (d.s.fy 0.1)) ∨
      ∃ j : Voice, j.Valid l ∧ d.s.Tuned (l.note j) ∧
        Y = t.pin (l.note j) ∧
        ∃ i : d.b.Wave, |l.q| = (d.b.lab d.s i).q ∧
          Price 0 (l.pitch - d.b.pitch d.s i) ∧ j.level = (d.b.voice i).level)
    (source : d.s.hard l f) (sym : SymF f)
    (shelf : comps (p.Shelf m) (d.s.frame.modulate (-r) f)) :
    comps (p.Shelf m) (d.s.frame.modulate (-r) (t.G.answer Y f c).1) := by
  by_cases h : m ≤ d.e
  · rcases either with ⟨rfl, rfl, aud, gap⟩ | ⟨j, v, tuned, rfl, i, q, pitch, lev⟩
    · have R := ride h sector price label aud
      have lo : 0 ≤ d.s.fy 0.1 := by eprice [d.s.weight_pos]
      exact p.hard_aux R source sym shelf (fun _ => rfl)
        (laws.vacant aud lo le_rfl gap)
        ((p.hold_layer R).vacant d.env aud.low R.shift.symm.nonzero
          (inv.vacant aud lo le_rfl gap))
    · have aud : d.s.Audible l :=
        ⟨tuned.audible.top, tuned.audible.low, tuned.audible.pitch⟩
      have R := ride h sector price label aud
      rw [R.shift.charge] at q
      obtain ⟨no, near⟩ := d.primary_level h R.active q (R.pitch.sub_trans pitch) _ R.tag
      exact p.hard_aux R source sym shelf (fun eq => (laws.pin_ne tuned eq).elim)
        (laws.pinned v tuned)
        ((p.hold_layer R).retained d.env aud.low R.shift.symm.nonzero no
          (lev ▸ near) tuned (inv.retained v tuned))
  · exact fun _ _ le => (h le).elim

end Stock

/-! ## Assembly -/

section
variable [MilkTheory] [HardTheory] [PlaneTheory] [ModeTheory] [ProfileTheory]
  [ArcTheory] [IntegrationTheory] [ElemTheory]

theorem Ledger.shelves (d : Ledger) {G} (hg : d.s.Timber G)
    (width : UniformZ d.w G.g) :
    ∃ Shelf, ShelfLife d.s d.b G d.w d.e Shelf := by
  obtain ⟨P, cr⟩ := MilkTheory.modules d.env
  let p : Stock d := ⟨P, cr⟩
  have pilot : d.PilotHere G := { hg with uniform := width }
  have coat := d.coat pilot
  have inv := (ModeTheory.ensemble d.valid).thin d.hi d.plane pilot
  exact ⟨p.Shelf, {
    clear := d.clear
    mid := fun hf h x u hx => p.mid hf h x hx u
    const := p.const
    zero := p.zero
    add := p.add
    smul := p.smul
    mul := p.mul
    D := p.D
    gc := fun i j => p.sleeve (coat.gc.entry i j)
    gi := fun i j => p.sleeve (coat.inv.entry i j)
    mu := p.sleeve coat.mu
    mui := p.sleeve coat.mu_inv
    awake := fun hz hf i j => p.sleeve (d.awake hz hf i j)
    narrow := p.narrow
    drum := p.drum
    hard := p.hard (HardTheory.actual d.valid hg) inv
  }⟩

end

omit [Zoom] [Request] [Design] [Forecast] in
theorem makeGroceryTheory [BookTheory] [MilkTheory] [HardTheory]
    [PlaneTheory] [ModeTheory] [ProfileTheory]
    [ArcTheory] [IntegrationTheory] [ElemTheory] : GroceryTheory where
  market hs _ hb wf _ ex _ hg _ pos hi plane width :=
    Ledger.shelves ⟨_, hs, _, hb, wf, hb.laws hs, _, ex, _, pos, hi, plane⟩ hg width

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.Dairy.makeGroceryTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy
