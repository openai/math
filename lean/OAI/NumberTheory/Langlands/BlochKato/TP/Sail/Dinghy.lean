module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.YPack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Front
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine.ShineVertical
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Cofinal
import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PackGlue
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Ticket

/-!
# A dinghy to deliver the selector's cap

Paper 9 TP, Sail engine for AV.
Apply the Y cap interpolation machinery at a single budget after paying fees,
to give one approximate right cap for an eventual critical packing problem.

Uses a middle Shape in which two seam shapes split (even if not on all of W);
one of two caps starts from a low pulse whose *ear fits this middle*.
After gluing, the two shapes combine at an absolute loss by homogeneous geometry.

Also combine with triangular packing to bound critical output gauge at the usual cost:
see `Moor.force`, input match at all strict joints against any pulse fitting right shape
in the weak sense of one cap through an absolute-loss profile.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Sail

open ED Cap Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {T X Y Z : Shape B ℝ} {d v : U} {b : ℝ}

/-- Two geometric hypotheses at one (sufficiently wide) budget. -/
structure Crossed (T X Y Z : Shape B ℝ) (d : U) : Prop where
  mid : T.Regular
  left : X.Regular
  right : Y.Regular
  both : Z.Regular
  /-- Splitting within T: only the X summand explicitly required to stay in T. -/
  split (I : Band) (hunit : I ≤ Band.unit) (hi : I.Pos) {x : R}
      (hx : x ∈ T.cone I d 1) :
    ∃ y ∈ X.cone I d 1, y ∈ T.cone I d 1 ∧ x - y ∈ Y.cone I d 1
  /-- Vanishing to both depths implies vanishing on the combined shape. -/
  merge (I : Band) (hunit : I ≤ Band.unit) (hi : I.Pos) (s : ℝ) (hs : s ∈ Set.Ioc 0 1) :
    X.cone I d s ⊓ Y.cone I d s ≤ Z.cone I d s

namespace Crossed

variable (h : Crossed T X Y Z d)
include h

/-- Merge also works for the absolute-loss profiles we get from caps.

Testing at positive depth t on a sub-band, we can use that sub-band itself with
homogeneous score (lo-b)/lo: the absolute profile rises at least as fast. -/
lemma join_route (hb : 0 ≤ b) :
    X.route d 0 b ⊓ Y.route d 0 b ≤ Z.route d 0 b := by
  rintro x ⟨hx, hy⟩
  refine mem_route.mpr ⟨x.val_mem, fun I hu p t hp ht => ?_⟩
  simp only [add_zero, smul_eq_mul, mul_one] at hp ht
  by_cases ht' : 0 < t
  · have hlo : t ≤ I.lo - b := by
      rcases (le_sup_iff.mp (ht I.lo I.lo_mem)) with h|h
      · exact h
      · exact (ht'.not_ge h).elim
    have hi : 0 < I.lo := by linarith
    let δ := b / I.lo
    have hδ : 0 ≤ δ := div_nonneg hb hi.le
    have hd : δ * I.lo = b := div_mul_cancel₀ _ hi.ne'
    have hs : 0 < 1 - δ := sub_pos.mpr ((div_lt_one hi).mpr (by linarith))
    have hz := h.merge I hu hi (1 - δ) ⟨hs, by linarith⟩
      ⟨h.left.slice_route_cone hx hδ hd.ge, h.right.slice_route_cone hy hδ hd.ge⟩
    refine h.both.family_le_level hp (fun r hr => ?_) hz
    simp only [smul_eq_mul]
    exact le_trans ((show t ≤ I.lo * (1 - δ) by linarith).trans
      (mul_le_mul_of_nonneg_right hr.1 hs.le)) (le_posPart _)
  · rw [h.both.nonpos (not_lt.mp ht')]
    apply h.left.le_wire I p 0
    exact (mem_route.mp hx).2 I hu p 0 (by simpa) (fun _ _ => posPart_nonneg _)

end Crossed

variable [Algebra K0 R] [B.Scalar] [Quartic] [Package]
variable {M : ℕ} [NeZero M] {r : ℝ} {x y : Pulse B (J M)}

/-- One cap fitting a given shape, with an absolute loss b. -/
def Rafted (Z : Shape B ℝ) (d : U) (b : ℝ) (x : Pulse B (J M)) : Prop :=
  ∃ ℓ, Color.of B.quiet ℓ = x ∧ ∃ q, Caps q (J.tor M _ ℓ) ∧ In (Z.route d 0 b) q

lemma Rafted.lookup (h : Z.Regular) (hb : 0 ≤ b) (hx : x ∈ Z.pulse (J M) d (1 - b)) :
    Rafted Z d b x := by
  obtain ⟨ℓ, rfl⟩ := Color.of_surjective _ x
  exact ⟨ℓ, rfl, _, J.caps_reference _, h.reference_route hb hx⟩

omit [B.Scalar] in
lemma Rafted.of_gauge (h : Z.Regular) (hr : 0 < r) (hx : B.Gauge d r x) :
    Rafted Z d ((r / M)^2) x := by
  obtain ⟨_, _, ℓ, rfl, q, hq, hqr⟩ := hx
  have := NeZero.pos M
  exact ⟨ℓ, rfl, q, hq, hqr.mono (h.low_le_route (by positivity))⟩

omit [B.Scalar] [NeZero M] in
lemma Rafted.mono (h : Z.Regular) {b' : ℝ} (hv : v ≤ d) (hb : b ≤ b') :
    Rafted Z v b x → Rafted Z d b' x := by
  rintro ⟨ℓ, rfl, q, hq, hx⟩
  exact ⟨ℓ, rfl, q, hq, hx.mono (h.route_mono hv le_rfl hb)⟩

omit [NeZero M] in
lemma Rafted.add (h : Z.Regular) (hb : 0 ≤ b) :
    Rafted Z d b x → Rafted Z d b y → Rafted Z d (10 * b) (x + y) := by
  rintro ⟨ℓ, rfl, q, hq, hx⟩ ⟨k, rfl, p, hp, hy⟩
  refine ⟨ℓ + k, map_add .., ?_⟩
  rw [map_add]
  exact ⟨_, hq.plus hp, (h.cost_route_zero d).plus hb hx hy⟩

/-- Supply one cap for x, fitting the combined shape Z at loss `(10*r/M)^2`.
Here x fits shape X, matches a low y at shape Y, and fits the paid middle shape. -/
lemma Crossed.raft (h : Crossed T X Y Z d)
    (hr : 0 < r) (hvd : v ≤ d) (hp : B.ear v ≤ T.sensor d 1)
    (hy : B.Gauge v r y)
    (hx : x ∈ X.pulse (J M) d 1)
    (hm : x ∈ T.pulse (J M) d 1)
    (hd : x - y ∈ Y.pulse (J M) d 1) :
    Rafted Z d ((10 * r / M)^2) x := by
  rw [mul_div_assoc, mul_pow, show (10 : ℝ)^2 = 100 by norm_num]
  let b := (r / M)^2
  have hb : 0 < b := by have := NeZero.pos M; positivity
  have hb' : 0 ≤ 100 * b := by positivity
  rcases le_total 1 b with hu|hu
  · refine Rafted.lookup h.both hb' ?_
    rw [h.both.pulse_nonpos (by linarith)]
    exact h.left.pulse_le_budget _ _ _ hx
  let Q : Pack B Unit Unit :=
    ⟨X, d, fun _ => T, fun _ => d, fun _ _ => Y, fun _ _ => {d}⟩
  have reg : Q.Regular :=
    ⟨h.left, fun _ => h.mid, fun _ _ => h.right,
     fun _ _ => directedOn_singleton d, fun _ _ => ⟨d, rfl, le_rfl⟩⟩
  have solve : Q.Interpolates b := by
    intro I hu hi f hf
    obtain ⟨g, hg, hgm, hfg⟩ := h.split I hu hi (hf ())
    exact ⟨g, hg, fun _ => hgm, fun _ _ => ⟨d, rfl,
      h.right.cone_mono le_rfl le_rfl (sub_le_self _ hb.le) hfg⟩⟩
  have ht : Q.Target x := ⟨hx, fun _ => hm⟩
  have hc := reg.capped hr ht (fun _ => ⟨v, hvd, hp, y, hy,
    fun _ => ⟨d, rfl, h.right.pulse_mono le_rfl (sub_le_self _ hb.le) hd⟩⟩)
  obtain ⟨ℓ, hl, q, hq, ok⟩ := reg.common hb hu solve ht hc
  refine ⟨ℓ, hl, q, hq, fun i j => ?_⟩
  obtain ⟨a, ha, hd⟩ := (ok i j).right () ()
  rw [show a = d from ha] at hd
  exact h.join_route hb' ⟨h.left.route_mono le_rfl le_rfl hb' (ok i j).left, hd⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Sail
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Sail

open ED Y Pad Shape
open Cap hiding Cost

/-! ## Critical cargo from a single cap -/

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {B : Budget R (Cost P)}

def rear (L : Lot P) (S : Shape B ℝ) : Shape B ℝ :=
  (unary B (poi L.x L.p)).triangle S

/-- Critical rectangle data at one active seam.
Allowed widths D, usually placement at arbitrary fees away from pin. -/
structure Moor (A : Chart P) (w : Widths) (E : Point) [Module E.R R]
    (L : Lot P) (D : Set (Cost P)) (S : Shape B ℝ) : Prop where
  ex : Excellent A w B E
  proper : L.Proper A w
  base : L.d ∈ D
  dir : DirectedOn (· ≤ ·) D
  sound : S.Sound E
  square {I : Band} (hi : I.Pos) : L.Square D (B.aura E I) (auraRead B E I S)

namespace Moor

variable {A : Chart P} {w : Widths} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [RadAPI] [IsReduced R]
variable {L : Lot P} {D : Set (Cost P)} {S : Shape B ℝ}
variable (h : Moor A w E L D S)
include h

lemma rearSound : (rear L S).Sound E :=
  (unary_sound h.ex.radial (poi_nonneg.mpr h.proper.pa.fst)).triangle h.ex.radial h.sound

omit [B.toSpectrum.Resonates E] [RadAPI] [IsReduced R] in
lemma screen {G : Type} [AddCommGroup G] [Module E.R G]
    {W c read} (k : Screen A w B E (G := G) W c read) :
    read (rear L S) = L.core W (read S) := by
  rw [rear, k.tri (unary_sound k.ex.radial (poi_nonneg.mpr h.proper.pa.fst)) h.sound,
    k.unary _ h.proper.pa.fst]
  rfl

lemma right {I : Band} (hi : I.Pos) (d : Cost P) (s : ℝ) :
    S.cone I d s ≤ (rear L S).cone I d s := by
  rw [← h.sound.aura_add, ← h.rearSound.aura_add]
  refine (Submodule.toAddSubgroup_le ..).mpr ?_
  have k := screen_aura h.ex hi
  change _ ≤ auraRead B E I (rear L S) d s
  rw [h.screen k]
  exact (nick_valid k.mono _ h.proper.pa.fst).inr (k.valid h.sound) d s

variable {M : ℕ} [NeZero M] {x y : Pulse B (J M)}

/-- From matching every strict joint read to matching right triangle at a strict score,
all in one (sufficiently large) widening. -/
lemma read (hx : ∀ s t : Triangle.I, (s : ℝ) + t < 1 →
      x ∈ L.slot D (B.slot E (J M)) (slotRead B E (J M) S) s t)
    {r : ℝ} (hr : r < 1) :
    ∃ d ∈ D, x ∈ (rear L S).pulse (J M) d r := by
  have k := screen_slot h.ex (J M)
  have hn := nick_valid k.mono L.x h.proper.pa.fst
  have hs := k.valid h.sound
  have hD : D.Nonempty := ⟨_, h.base⟩
  have hw := hx 0 0 (show (0 : ℝ) + 0 < 1 by norm_num)
  rw [Lot.slot, show ((0 : Triangle.I) : ℝ) = 0 from rfl, hn.far_zero, hs.far_zero, sup_idem] at hw
  have xm : x ∈ (slotRead B E (J M) (rear L S)).far D r := by
    rw [h.screen k]
    apply hn.tri_far hD h.dir hs hr
    rw [Mark.mem_tri, hn.far_zero, hs.far_zero]
    exact ⟨hw, hw, fun s t hs ht hst =>
      hx ⟨_, hs, by linarith⟩ ⟨_, ht, by linarith⟩ hst⟩
  obtain ⟨d, hd, hm⟩ := widen.exists_of_mem hD h.dir ((k.valid h.rearSound).mono _) xm
  exact ⟨d, hd, h.rearSound.mem_slot.mp hm⟩

variable [Algebra K0 R] [B.Scalar] [SMulCommClass K0 E.R R]
variable [Quartic] [Package] {H r : ℝ}

/-- Cargo critical estimate from one right cap. -/
theorem force (pk : Pack.Statement)
    (hH : 1 < H) (hr : 0 < r)
    {d : Cost P} (hd : d ∈ D)
    (hy : Rafted (rear L S) d ((10 * r / M)^2) y)
    (left : x ∈ L.left (B.slot E (J M)) L.d 1)
    (hx : ∀ s t : Triangle.I, (s : ℝ) + t < 1 →
      x - y ∈ L.slot D (B.slot E (J M)) (slotRead B E (J M) S) s t) :
    E.Force (32 * A.vol w L.d / H) (fun g => B.Gauge L.d (1000 * H * r) (g • x)) := by
  have hb : 0 < (10 * r / M)^2 := by have := NeZero.pos M; positivity
  obtain ⟨e, he, hf⟩ := h.read hx (sub_lt_self _ hb)
  obtain ⟨u, hu, hd, he⟩ := h.dir d hd e he
  obtain ⟨v, hv, hu, ge⟩ := h.dir u hu _ h.base
  have rr := h.rearSound.toRegular
  have cap := Rafted.add rr hb.le
    (Rafted.lookup rr hb.le (rr.pulse_mono (he.trans hu) le_rfl hf))
    (Rafted.mono rr (hd.trans hu) le_rfl hy)
  rw [sub_add_cancel] at cap
  obtain ⟨ℓ, hl, q, hq, fits⟩ := cap
  let Q : Bazaar B Unit Unit :=
    ⟨L.front B, fun _ _ => rear L S, L.d, fun _ => v, fun _ => D⟩
  have valid : Q.Valid A w E :=
    { ex := h.ex
      left := front_sound h.ex h.proper
      test := fun _ _ => h.rearSound
      bound := fun _ => ge
      reaches := fun _ => hv
      dir := fun _ => h.dir
      positive := by
        intro I hi
        have k := screen_aura h.ex hi
        simp only [Q, screen_front k h.proper, h.screen k]
        exact (h.square hi).table_single h.proper k.toDock }
  rw [show 1000 * H * r = 100 * H * (10 * r) by ring]
  rw [← screen_front (screen_slot h.ex (J M)) h.proper] at left
  refine valid.force pk hH (by positivity) left (.inr ⟨ℓ, hl, fun _ =>
    ⟨q, hq, ?_, fun _ => ⟨v, hv, fits⟩⟩⟩)
  change In ((flat B ℝ).sensor _ _).toAddSubgroup q
  rw [flat_sensor]
  exact fits.mono (rr.route_le_ear ..)

end Moor
end OAI.NumberTheory.Langlands.BlochKato.TP.Sail

/-!
## Triangular critical geometry sailing away from a pin

TP Paper 9, AV. For the critical estimate we let widening vary
on both axes independently and arbitrarily away from one pin.
Using critical lift (`Vertical`), obtain the complement over this
whole family by working along cofinal single-auxiliary widenings.

This decouples input widening from the auxiliary increments fixed as part
of the output lot's shape.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Sail

open Light Y Pad

section

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- Widening away from a pin on both axes; includes all sub-budgets. -/
def rivers (x y : ℕ) (q : P) (d : Cost P) : Set (Cost P) :=
  {e | ∃ a b, Apart q a ∧ Apart q b ∧ e ≤ d + poi x a + poi y b}

namespace rivers

variable {x y : ℕ} {q a b : P} {d e f : Cost P}

lemma self (hq : 0 ≤ q) : d ∈ rivers x y q d :=
  ⟨0, 0, .zero hq, .zero hq, by simp⟩

lemma lower (hf : f ∈ rivers x y q d) (he : e ≤ f) : e ∈ rivers x y q d := by
  obtain ⟨a, b, ha, hb, h⟩ := hf
  exact ⟨a, b, ha, hb, he.trans h⟩

variable [IsOrderedAddMonoid P]

lemma trans (he : e ∈ rivers x y q d) (hf : f ∈ rivers x y q e) : f ∈ rivers x y q d := by
  obtain ⟨a, b, ha, hb, he⟩ := he
  obtain ⟨u, v, hu, hv, hf⟩ := hf
  refine ⟨_, _, ha.add hu, hb.add hv, ?_⟩
  rw [map_add, map_add, ← add_assoc d, ← add_assoc, add_right_comm _ (poi x u)]
  exact hf.trans (add_le_add_left (add_le_add_left he _) _)

lemma aimed (e : Cost P) (h : e ∈ rivers x y q d) :
    ∃ c, Apart q c ∧ e ≤ d + poi x c + poi y c := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  exact ⟨_, ha.add hb, he.trans (add_le_add
    (add_le_add le_rfl (poi_le_poi.mpr (le_add_of_nonneg_right hb.snd)))
    (poi_le_poi.mpr (le_add_of_nonneg_left ha.snd)))⟩

lemma directed : DirectedOn (· ≤ ·) (rivers x y q d) := by
  intro e he f hf
  obtain ⟨a, ha, he⟩ := aimed _ he
  obtain ⟨b, hb, hf⟩ := aimed _ hf
  have mono : Monotone (fun c => d + poi x c + poi y c) :=
    fun _ _ h => add_le_add (add_le_add le_rfl (poi_le_poi.mpr h)) (poi_le_poi.mpr h)
  exact ⟨_, ⟨_, _, ha.add hb, ha.add hb, le_rfl⟩,
    he.trans (mono (le_add_of_nonneg_right hb.snd)), hf.trans (mono (le_add_of_nonneg_left ha.snd))⟩

variable [PosSMulMono ℝ P] {A : Chart P}

/-- Choose just one auxiliary room to get beyond e. -/
lemma reach (ha : Room A q a) (he : e ∈ rivers x y q d) :
    ∃ b, Room A q b ∧ ∃ h : ℝ, ∀ k ≥ h,
      d + k • (poi x b + poi y b) ∈ rivers x y q d ∧ e ≤ d + k • (poi x b + poi y b) := by
  obtain ⟨c, hc, he⟩ := aimed _ he
  let h := A.width (c + a)
  have hh : 0 < h := by
    unfold h
    rw [map_add, ha.width]
    exact add_pos_of_nonneg_of_pos (width_nonneg _ hc.snd) one_pos
  let b := h⁻¹ • (c + a)
  have hb : Room A q b := ⟨(hc.add ha.apart).smul (inv_nonneg.mpr hh.le),
    by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hh.ne'⟩
  refine ⟨b, hb, h, fun k hk => ?_⟩
  have ho := hb.apart.smul (hh.le.trans hk)
  have le : c ≤ k • b := by
    refine le_trans ?_ (smul_le_smul_of_nonneg_right hk hb.apart.snd)
    rw [smul_inv_smul₀ hh.ne']
    exact le_add_of_nonneg_right ha.apart.snd
  rw [smul_add, ← map_smul, ← map_smul, ← add_assoc]
  exact ⟨⟨_, _, ho, ho, le_rfl⟩, he.trans
    (add_le_add (add_le_add le_rfl (poi_le_poi.mpr le)) (poi_le_poi.mpr le))⟩

open Triangle
variable {L : Lot P} {w : Widths}

lemma box (ha : Apart q L.a) (hb : Apart q L.b) (hl : L.Proper A w) (s t : I) :
    rivers L.x L.y q (L.box s t) = rivers L.x L.y q L.d := by
  ext e
  constructor
  · exact trans (lower (self ha.fst) (hl.bound s t))
  · refine trans ⟨_, _, ha.smul (sub_nonneg.mpr (hi s)), hb.smul (sub_nonneg.mpr (hi t)), ?_⟩
    rw [L.box_add_x, L.box_add_y, L.box_one]

variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {S : Mark (Cost P) (Submodule E.R G)}

lemma square (hl : L.Proper A w) (ha : Apart q L.a) (hb : Apart q L.b)
    (hroom : ∃ c, Room A q c)
    (hv : Mark.Valid W S)
    (lift : ∀ c, Room A q c → Vertical A w L.x L.y L.p c (A.width L.b)
      (fun d => (W d).toAddSubgroup) (fun d t => (S d t).toAddSubgroup)) :
    L.Square (rivers L.x L.y q L.d) W S := by
  obtain ⟨c, hc⟩ := hroom
  refine Lot.square_of_cofinal hv (self ha.fst) directed ?_
  intro s t e he
  rw [← box ha hb hl s t] at he ⊢
  obtain ⟨b, hr, h, beyond⟩ := reach hc he
  obtain ⟨k, hk, span, disj⟩ := lift b hr s t (lo s) (hi s) (lo t) (hi t)
    _ (hl.wide_x s t) (hl.wide_y s t) h
  refine ⟨_, (beyond k hk).1, (beyond k hk).2, ?_⟩
  rw [← Submodule.sup_toAddSubgroup] at span disj
  refine ⟨(Submodule.toAddSubgroup_le ..).mp (?_), ?_⟩
  · rwa [Submodule.sup_toAddSubgroup]
  · rw [disjoint_iff]
    exact Submodule.toAddSubgroup_injective disj

end rivers
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {χ : Rates K} {A : Chart (Pole K)} {w : Widths}
variable {E : Point} {v : Place ℚ} {L : Lot (Pole K)}
variable {F : Profile K}

/-- Lot tuning. -/
structure Tack (A : Chart (Pole K)) (w : Widths) (L : Lot (Pole K))
    (v : Place ℚ) (F : Profile K) : Prop where
  proper : L.Proper A w
  a : Apart (nib K v) L.a
  b : Apart (nib K v) L.b
  x : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ L.p = coin K v ℓ
  y : A.width L.b = F.moment

namespace Tack

variable (t : Tack A w L v F) (mk : MarkAPI χ)
include t mk

lemma square {G : Type} [AddCommGroup G] [Module E.R G]
    {W : Cost (Pole K) → Submodule E.R G}
    {S : Profile K → Mark (Cost (Pole K)) (Submodule E.R G)}
    {p : Film K E G (Cost (Pole K))}
    (h : Shine χ A w L.x L.y W S p) {r : ℝ} (hf : χ.Rated F r) :
    L.Square (rivers L.x L.y (nib K v) L.d) W (S F) := by
  obtain ⟨ℓ, hl, eq⟩ := t.x
  refine rivers.square t.proper t.a t.b (fresh_room h.width _ (nib_nonneg ..))
    (h.valid hf.gentle) (fun c hc => ?_)
  rw [eq, t.y]
  exact h.vertical mk hc t.proper.ne hl hf

theorem moor {R : Type} [CommRing R] [Module E.R R] {B : Budget R (Cost (Pole K))}
    (ex : Excellent A w B E)
    (S : Profile K → Shape B ℝ)
    (pos : ∀ I : Band, I.Pos → ∃ p, Shine χ A w L.x L.y (B.aura E I)
      (fun F => auraRead B E I (S F)) p)
    (hf : Gentle F) (snd : (S F).Sound E) :
    Moor A w E L (rivers L.x L.y (nib K v) L.d) (S F) where
  ex := ex
  proper := t.proper
  base := rivers.self (nib_nonneg ..)
  dir := rivers.directed
  sound := snd
  square {I} hi := by
    obtain ⟨_, hr⟩ := hf.exists_rated χ
    obtain ⟨_, h⟩ := pos I hi
    exact t.square mk h hr

end Tack
end OAI.NumberTheory.Langlands.BlochKato.TP.Sail
