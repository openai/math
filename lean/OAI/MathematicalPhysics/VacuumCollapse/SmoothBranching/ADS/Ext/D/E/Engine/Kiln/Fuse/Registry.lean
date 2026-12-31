module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Proof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen

/-!
# The registry

For F.D9: building selection-rule gates and setting up `Alarm`.
See also the Fuse overview.

* `Chime.alarm`: mint and hearing laws pass through the pressure readout;
  pricing the target on that hearing forces silence.
* `test_gate`: certify input stamps on the strength of hearing throughout
  a fiber (possibly a different rule at each seat).
* `signature_gate`: primary beam certificate, calibrating the charge
  of a single key.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Place Aurora
open scoped Classical
open ZoomCalc Finset

variable [Request] [Design] [Forecast] [Zoom] [Size] {m : Menu} {b : Book}

open scoped ArrayFast

variable [Socket] {ι : Type} {o : Office b} {e : Age}
  {u : Packet b.page} {v : ι → Packet b.page} {s : Finset ι}
  {f : Packet b.page} {l : Label b.page} {d : SeatPoint}

/-! ## Collecting a pressure observation -/

/-- Raw fee laws (before reading pressure). -/
public structure Chime (o : Office b) (e : Age)
    (u : Packet b.page) (v : ι → Packet b.page) (s : Finset ι) (f : Packet b.page) : Prop where
  cabin : Cabin o e f
  mint : HasMint e.j u 0 → ∀ z : ι → Code b.page K, (∀ i ∈ s, HasMint e.j (v i) (z i)) →
    HasMint e.j f (∑ i ∈ s, z i)
  hearing {d L} : b.Lit d.2.2 → Hearing u v s d L → ∀ ⦃l⦄, CartInt l → ∀ t : K,
    f.seats (north d t) l = KC.phase (L l.1 * t) • f.seats d l

lemma Chime.axis (c : Chime o e u v s f) {L}
    (h : Hearing u v s d L) (int : CartInt l) (t : K) :
    f.seats (north d t) l = KC.phase (L l.1 * t) • f.seats d l := by
  by_cases lit : b.Lit d.2.2
  · exact c.hearing lit h int t
  have z {x : SeatPoint} (eq : d.2.2 = x.2.2) : f.seats x l = 0 := by
    by_contra ne
    obtain ⟨_, f⟩ := seated ne
    exact lit (eq.symm ▸ (c.cabin.vault f).1)
  rw [z (x := north d t) rfl, z rfl, smul_zero]

lemma Chime.pay (c : Chime o e u v s f) (h : Latch o e) :
    Chime o e u v s (pay o f) := by
  refine ⟨h.pay_law.closed c.cabin, ?_, ?_⟩
  · intro hu z dirs d l i ne
    refine c.mint hu z dirs i (d := d) fun z => ne ?_
    rw [h.out_pay c.cabin _ i, z, (linear_fig ..).map_zero]
  · intro d L lit hear l i t
    rw [h.out_pay c.cabin _ i, h.out_pay c.cabin _ i, c.hearing lit hear i,
      (linear_fig ..).map_smul]
    rfl

section
variable (h : Latch o e) (cab : Cabin o e f) (i : CartInt l)
include h cab i

lemma seat_off :
    (off o f).seats d l =
    (if channel l.1 ∈ Kin.ret then f.seats d l else 0) - pitch o 0 f.seats d l := by
  rw [off, linear_seats.map_sub, Pi.sub_apply, Pi.sub_apply,
    h.out_keep cab _ _ i, h.out_tone cab IntK.zero _ i]

lemma off_silence (z : ∀ x, f.seats x l = 0) :
    (off o f).seats d l = 0 := by
  rw [seat_off h cab i]
  simp only [pitch, z, fourierCoeffZ_zero, ite_self, sub_zero]

lemma off_shift {r : K}
    (ax : ∀ t : K, f.seats (north d t) l = KC.phase (r*t) • f.seats d l)
    (t : K) :
    (off o f).seats (north d t) l = KC.phase (r*t) • (off o f).seats d l := by
  have eq (s) :
      f.seats (north (north d t) s) l = KC.phase (r*t) • f.seats (north d s) l := by
    rw [show north (north d t) s = north d (t+s) by simp [north, Pi.single_add, add_assoc],
      ax, ax, mul_add, KC.phase_add, mul_smul]
  rw [seat_off h cab i, seat_off h cab i]
  simp only [pitch, eq, fourierCoeffZ_smul]
  split
  · rw [ax, smul_sub]
    rfl
  rw [sub_zero, smul_zero]

lemma off_paid
    (ax : ∀ t : K, f.seats (north d t) l = KC.phase (coin o d.2.2 l.1 * t) • f.seats d l) :
    (off o f).seats d l = 0 := by
  let k := coin o d.2.2 l.1 / b.mz
  have eq (x) : f.seats (north d (2*K.pi/b.mz*x)) l = waveZ k x • f.seats d l := by
    rw [ax, waveZ, pairZ_k, KC.wave]
    congr 2
    dsimp [k]; ring
  rw [seat_off h cab i, pitch]
  split
  · rw [funext eq, add_zero, fourierCoeffZ_modulate (fun _ : K => f.seats d l) k k,
      sub_self, fourierCoeffZ_zero_index, unitZ_const, sub_self]
  exact sub_zero _

end

public theorem Chime.alarm (c₀ : Chime o e u v s f)
    (scene : Scene o) (h : Latch o e) :
    Alarm o e u v s (off o (Kiln.pay o f)) := by
  have c := c₀.pay h
  have cab := h.off_law.closed c.cabin
  refine ⟨cab, ?_, ?_, fun hear _ i => off_shift h c.cabin i (c.axis hear i)⟩
  · rw [h.tt_off c.cabin, h.tt_pay c₀.cabin]
  intro d l i ne
  constructor
  · rcases (h.keep_eq cab _).mp (h.keep_ret_off c.cabin) d l i ne with base|⟨r, rfl'⟩
    · left
      change channel l.1 = .base at base
      unfold channel at base
      split_ifs at base
      assumption
    obtain ⟨k, p, eq, _⟩ := decode scene h cab i ne rfl'.symm
    exact .inr ⟨k, p, eq⟩
  · intro hu z dirs
    by_contra fault
    exact ne (off_silence h c.cabin i (fun _ => by_contra fun n =>
      fault (c.mint hu z dirs i n)))
  · intro L hear eq
    refine ne (off_paid h c.cabin i ?_)
    rw [← eq]
    exact c.axis hear i

/-! ## Positive speakers are in the vault -/

omit [Socket] in
public theorem Scene.vault (scene : Scene o) (ev : e.Valid b) {k : Stem o.a}
    (p : (e.showing o.toJar).Speaks d k) (pos : 0 < k.r.node.date.val) :
    Vault o d.2.2 := by
  obtain ⟨q, hq, _⟩ := scene.geometry.seating.center p.active.lit p.active.slot.window
  have fuzzy : Fuzzy (b.ann.level d.2.2) (o.a.depth (o.a.birth k.c k.r.node)) := by
    rw [← hq.screen, Atlas.screen, scene.geometry.aperture.level
      (scene.geometry.aperture.shutter hq.stalls.2)]
    refine (scene.geometry.layout.born k.r p.active.slot.works hq.stalls ?_).2
    rw [← (scene.geometry.seating.seated hq).intercept]
    exact p.hit.onRay.high (scene.py_pos ev)
  let N := Rung.steps b.page
  have sci n b d : K.real (OfScientific.ofScientific n b d) = OfScientific.ofScientific n b d := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]
    rfl
  have len : 0 < o.a.stretch * b.δ^2 :=
    mul_pos scene.venue.pos (pow_pos scene.tariff.δ_pos _)
  have later := scene.geometry.layout.later k.r.node p.active.slot.works
  have gap := (fuzzy.trans_right (w := K.real (N+2-0.67) * _) (by
    rw [Atlas.depth_eq]
    apply mul_le_mul_of_nonneg_right _ len.le
    rw [map_sub, map_add, map_natCast, map_ofNat, sci]
    exact sub_le_sub_left (le_trans (by
      have t : (1:K) ≤ k.r.node.date.val := by exact_mod_cast pos
      linarith only [t]) later) _)).lt_coeff len (b := N+2-0.60) (by linarith only)
  have g := (div_lt_iff₀ len).mpr gap
  rw [map_sub, map_add, map_natCast, map_ofNat, sci] at g
  refine ⟨p.active.lit, fun h => h ?_⟩
  have ten : 10 ≲ₖ (1:K) := by simpa only [map_ofNat] using (KBound.real 10)
  have one := ten.inv_rev (by norm_num)
  rw [inv_one] at one
  refine one.trans (.of_le (by norm_num) (le_trans ?_ (le_max_left ..)))
  rw [Atlas.cartDay, FieldData.day]
  unfold N at g
  linarith only [g]

/-! ## Registry stamps -/

/-- Support and covariance according to gate. -/
public structure Stamp (g : Gate m) (y : Packet m) : Prop where
  ok {d : SeatPoint} {l : Label m} : CartInt l → y.seats d l ≠ 0 → g.ok d l
  axis {d : SeatPoint} {l : Label m} :
    g.axis d → CartInt l → ∀ t, y.seats (north d t) l = g.weight t d l • y.seats d l

@[expose] public def Halo (b : Book) (X : K4) : Prop :=
  ∀ Y, Price (101*b.d) (Y-X) → Fuzzy |b.ann.level Y| (2*b.dial.Hdiam)

/-- Build gates using a (possibly seat-dependent) charge assignment
and an admissible set of codes. -/
def build (axis : K4 → Prop) (ok : SeatPoint → Code m K → Prop) (R : SeatPoint → Rule m) :
    Gate m where
  axis d := axis d.2.2
  ok d l := ok d l.1
  weight t d l := KC.phase (R d l.1 * t)
  quiet := ∅

omit [Socket] in
lemma tile {axis : K4 → Prop} {ok : SeatPoint → Code b.page K → Prop}
    {R : SeatPoint → Rule b.page}
    (zero : ∀ d, ok d 0)
    (add : ∀ {d c c'}, ok d c → ok d c' → ok d (c + c'))
    (halo : ∀ {x}, axis x → Fuzzy |b.ann.level x| (2*b.dial.Hdiam))
    (next : ∀ {x y}, Price (101*b.d) (y-x) → axis x → axis y)
    (stable : ∀ {x y}, Price (101*b.d) (y-x) → ∀ a θ,
      ok (a, θ, x) = ok (a, θ, y) ∧ R (a, θ, x) = R (a, θ, y)) :
    (build axis ok R).Tile (e.showing o.toJar) .bare where
  zero := zero
  add _ _ _ _ := add
  weight_zero _ t := by simp [build]
  weight_add _ _ _ _ _ _ _ t := by
    simp only [build, Prod.fst_add, map_add, add_mul, KC.phase_add]
  axis := Iff.rfl
  halo := fun h => halo h
  closed := Closed.bare
  plate := fun h => next h
  still _ := id
  band _ _ _ _ _ := ⟨iff_of_true (zero _) (zero _), fun _ _ _ => by simp [build]⟩
  fixed := ⟨_, fun _ _ h a θ _ => by
    obtain ⟨s, r⟩ := stable h a θ
    simp [Gate.Matches, build, s, r]⟩

omit [Size] [Socket] in
lemma near (pos : 0 < b.d) {x y : K4} (p : Price (101*b.d) (y-x)) (a : Air) (θ : K) :
    High (100*b.d) ((a, θ, y)-(a, θ, x)) := by
  change High _ (a-a, θ-θ, y-x)
  rw [sub_self, sub_self]
  exact .pair .zero (.pair .zero (p.high (by linarith only [pos])))

public theorem test_gate (pos : 0 < b.d) {X : K4}
    (halo : Halo b X) (hear : ∀ d : SeatPoint, d.2.2 = X → ∃ L, Hearing u v s d L) :
    ∃ g : Gate b.page,
      g.Tile (e.showing o.toJar) .bare ∧ g.quiet = ∅ ∧ g.axis (0, 0, X) ∧
      Stamp g u ∧ ∀ i ∈ s, Stamp g (v i) := by
  choose R h using (fun a θ => hear (a, θ, X) rfl)
  refine ⟨build (fun x => Price (101*b.d) (x-X)) (fun _ _ => True)
    (fun d => R d.1 d.2.1), ?_, rfl, ?_, ?_, ?_⟩
  · refine tile (fun _ => trivial) (fun _ _ => trivial) (fun h => halo _ h) ?_
      (fun _ _ _ => ⟨rfl, rfl⟩)
    intro x y p q
    rw [← sub_add_sub_cancel y x X]
    exact p.add q
  · change Price _ (X-X)
    rw [sub_self]; exact .zero
  · exact ⟨fun _ _ => trivial, fun p i => (h ..).1 (near pos p ..) i⟩
  · exact fun j hj => ⟨fun _ _ => trivial, fun p i => (h ..).2 j hj (near pos p ..) i⟩

/-! ## One primary -/

/-- Gate preserves visibility of the key and calibrates its charge. -/
public structure Signature (o : Office b) (e : Age) (k : Stem o.a) (g : Gate b.page) : Prop where
  forget {d : SeatPoint} {l : Label b.page} :
    g.ok d l → Code.mint (hot e.j) l.1 = Code.mint (hot e.j) k.code →
    (e.showing o.toJar).Speaks d k ∧ g.axis d
  ok {d : SeatPoint} : (e.showing o.toJar).Speaks d k → g.ok d k.word
  rate {d : SeatPoint} {l : Label b.page} :
    (e.showing o.toJar).Speaks d k → l.1 = k.code →
    ∀ t, g.weight t d l = KC.phase (coin o d.2.2 k.code * t)

omit [Socket] in
lemma span_ray [Wire] {k k' : Stem o.a} {j} {z : K}
    (v : k.r.Visible k.x) (v' : k'.r.Visible k'.x) (ne : k'.x ≠ 0) (fr : Fresh j k'.r)
    (eq : Code.mint (hot j) k'.code = z • Code.mint (hot j) k.code) :
    k'.r = k.r := by
  change _ = z • Code.mint _ (wire _ (k.r.put k.x)) at eq
  rw [← map_smul, ← map_smul, ← Ray.put_smul] at eq
  have vz : k.r.Visible (z • k.x) := fun i h => by rw [Pi.smul_apply, v i h, smul_zero]
  exact (Wire.law.mint_single (hot_line _) fr v' ne vz eq).1

omit [Socket] in
public lemma fresh_mint_ne [Wire] {k : Stem o.a} {j}
    (v : k.r.Visible k.x) (ne : k.x ≠ 0) (fr : Fresh j k.r) :
    Code.mint (hot j) k.code ≠ 0 :=
  fun h => Wire.law.mint_ne (hot_line j) fr v ne (congrArg Prod.fst h)

/-- Gate allowing the base and a particular key, certifying that key's
presence whenever called for by minting, and calibrating its charge.

Require mint proportional to the key mint; if nonzero, key speaks. For
rail stability, note that on an allowed fresh ray this forces exactly the
key's ray and cell (so the requirement survives to the other point on
the ride). Choose a rule paying all relevant base rays plus this particular
ray: affordable with one fresh ray. -/
public theorem signature_gate [Wire] (scene : Scene o) (ev : e.Valid b)
    (pos : 0 < b.d) (halo : ∀ X, b.Lit X → Halo b X)
    {k : Stem o.a} (vis : k.r.Visible k.x) (ne : k.x ≠ 0)
    (fr : Fresh e.j k.r) (nc : k.r.node.kind ≠ .cut)
    {cold} (base : Base o e u cold) :
    ∃ g : Gate b.page, g.Tile (e.showing o.toJar) .bare ∧ g.quiet = ∅ ∧
      g.Rail (e.showing o.toJar) (.mac (some e.j)) Set.univ ∧
      Stamp g u ∧ Signature o e k g := by
  let S := e.showing o.toJar
  let M := Code.mint (hot (m := b.page) e.j)
  let ok d c := (∃ z : K, M c = z • M k.code) ∧ (M c ≠ 0 → S.Speaks d k)
  let axis x := ∃ y, b.Lit y ∧ Price (101*b.d) (x-y)
  let R d := rate o e d {k.r}
  have focus {x} (lit : b.Lit x) : axis x := ⟨x, lit, by rw [sub_self]; exact .zero⟩
  have zero {d c} (h : M c = 0) : ok d c :=
    ⟨⟨0, by rw [zero_smul, h]⟩, fun ne => (ne h).elim⟩
  have quorum (d) : Quorum o e d {k.r} (R d) :=
    scene.quorum ev (by rw [card_singleton]; have := dims.big; omega) d
  have pay {d k'} (p : S.Speaks d k') (eq : k'.r = k.r) :
      R d k'.code = o.a.coin k'.c k'.r k'.x :=
    (quorum d).fresh scene ev (speaks_present p) (eq.symm ▸ fr) (eq.symm ▸ nc)
      (mem_singleton.mpr eq) p.visible
  let g := build axis ok R
  refine ⟨g, ?_, rfl, ?_, ?_, ?_⟩
  · refine tile (fun _ => zero (map_zero M)) ?_ ?_ ?_ ?_
    · rintro d c c' ⟨⟨z, hz⟩, sp⟩ ⟨⟨w, hw⟩, sp'⟩
      refine ⟨⟨z+w, by rw [map_add, hz, hw, add_smul]⟩, fun h => ?_⟩
      by_cases h' : M c = 0
      · exact sp' fun h'' => h (by rw [map_add, h', h'', add_zero])
      exact sp h'
    · rintro _ ⟨y, lit, p⟩; exact halo y lit _ p
    · rintro x y p ⟨z, l, q⟩
      exact ⟨z, l, by rw [← sub_add_sub_cancel y x z]; exact p.add q⟩
    · intro x y p a θ
      have q := near pos p a θ
      refine ⟨?_, (scene.rate_close ev q).symm⟩
      have eq : S.Speaks (a, θ, x) k = S.Speaks (a, θ, y) k := propext
        ⟨fun h => scene.speaks_close ev h q,
         fun h => scene.speaks_close ev h (by rw [← neg_sub]; exact q.neg)⟩
      unfold ok; rw [eq]
  · refine ⟨?_, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩⟩
    intro d d' k' ride _ _ _ _ bok
    change ok d' k'.code at bok
    have fr' : Fresh e.j k'.r := ride.release
    have child := bok.2 (fresh_mint_ne ride.child.visible ride.child.ne fr')
    obtain ⟨z, hz⟩ := bok.1
    have eq := span_ray vis ride.child.visible ride.child.ne fr' hz
    refine ⟨⟨bok.1, fun _ => ?_⟩, fun _ => ⟨focus child.active.lit, fun t => ?_⟩,
      fun x => False.elim x⟩
    · have h := scene.age_unique ev child.active ride.child.active
      refine ⟨?_, vis, ne, child.budget, ?_⟩
      · rw [h.1, h.2]; exact ride.speaks.active
      · rw [h.1, h.2, ← eq]; exact ride.speaks.hit
    · change KC.phase (R d k'.code * t) = KC.phase (R d' k'.code * t)
      rw [pay ride.speaks eq, pay ride.child eq]
  · refine ⟨fun i n => zero (base.has_mint i n), ?_⟩
    intro d _ _ i
    exact base.rate_ring scene ev (quorum d) (by rw [sub_self]; exact .zero) i
  · constructor
    · intro d l hok hm
      have sp := hok.2 (hm.trans_ne (fresh_mint_ne vis ne fr))
      exact ⟨sp, focus sp.active.lit⟩
    · exact fun h => ⟨⟨1, (one_smul K _).symm⟩, fun _ => h⟩
    · intro d l h eq t
      change KC.phase (R d l.1 * t) = _
      rw [eq, pay h rfl, scene.coin_eq ev h]

public structure Voucher (o : Office b) (e : Age) (k : Stem o.a) (f : Packet b.page) : Prop where
  tone : PureTone o f 0
  seats {d : SeatPoint} {l : Label b.page} :
    CartInt l → f.seats d l ≠ 0 →
      (e.showing o.toJar).Speaks d k ∧ l.1 ≠ 0 ∧
      (channel l.1 ∈ Kin.ret → l.1 = k.code)

variable {g : Gate b.page} {k : Stem o.a}

/-- Reading out after propagation of the stamp. -/
public theorem Signature.release [Wire] (sig : Signature o e k g)
    (scene : Scene o) (ev : e.Valid b) (tile : g.Tile (e.showing o.toJar) .bare)
    (fr : Fresh e.j k.r)
    (stamp : Stamp g f) (mint : HasMint e.j f (Code.mint (hot e.j) k.code))
    (adm : ∀ {d l}, CartInt l → f.seats d l ≠ 0 → (e.showing o.toJar).Admits d l) :
    Voucher o e k f := by
  have view {d l} (i : CartInt l) (ne : f.seats d l ≠ 0) :
      (e.showing o.toJar).Speaks d k ∧ l.1 ≠ 0 ∧
      (channel l.1 ∈ Kin.ret → l.1 = k.code) := by
    have m := mint i ne
    have p := (sig.forget (stamp.ok i ne) m).1
    have nz : l.1 ≠ 0 := by
      intro z
      rw [z, map_zero] at m
      exact fresh_mint_ne p.visible p.ne fr m.symm
    refine ⟨p, nz, fun ret => ?_⟩
    rw [channel, ite_eq_right nz] at ret
    split at ret; swap
    · rcases ret with h|⟨_, h⟩ <;> cases h
    rename_i single
    obtain ⟨c, j, y, ent⟩ := (adm i ne).entry nz
    obtain ⟨rfl, eq, p'⟩ := (scene.admission ev).grammar.single ent single
    let k' : Stem o.a := (c, l.1.point, l.1.phrase)
    change k'.code = _ at eq
    rw [← eq] at m
    obtain ⟨r, x, _⟩ := Wire.law.mint_single (hot_line _) fr p.visible p.ne p'.visible m.symm
    have kk : k = k' := stem_eq (scene.age_unique ev p.active p'.active).1 r x
    exact kk.symm ▸ eq.symm
  refine ⟨?_, view⟩
  intro l i ret d t
  have axis {d} (ne : f.seats d l ≠ 0) :=
    (sig.forget (stamp.ok i ne) (mint i ne)).2
  by_cases z : f.seats d l = 0
  · rw [z, smul_zero]
    by_contra ne
    have ax' := tile.axis.mp (axis ne)
    have ax : g.axis d := tile.axis.mpr ax'
    rw [stamp.axis ax i, z, smul_zero] at ne
    exact ne rfl
  obtain ⟨p, _, read⟩ := view i z
  rw [stamp.axis (axis z) i, sig.rate p (read ret), zero_mul, add_zero, read ret]

/-- Inputting a pure launch. -/
public theorem Signature.stamp (sig : Signature o e k g)
    (seats : ∀ {d l}, CartInt l → f.seats d l ≠ 0 → (e.showing o.toJar).Speaks d k ∧ l = k.word)
    (shift : ∀ {d l}, CartInt l → f.seats d l ≠ 0 → ∀ t,
      f.seats (north d t) l = KC.phase (coin o d.2.2 k.code * t) • f.seats d l) :
    Stamp g f := by
  constructor
  · intro d l i ne
    obtain ⟨p, rfl⟩ := seats i ne
    exact sig.ok p
  intro d l _ i t
  by_cases z : f.seats d l = 0
  · rw [z, smul_zero]
    by_contra ne
    have h := shift i ne (-t)
    rw [show north (north d t) (-t) = d by simp [north, Pi.single_neg], z] at h
    exact smul_ne_zero (KC.phase_ne_zero _) ne h.symm
  obtain ⟨p, rfl⟩ := seats i z
  rw [shift i z t, sig.rate p rfl]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse
