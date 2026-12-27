module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Inscription
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Script.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Raw

/-!
# Assembling the inscription

Put ordinary and coarse points on Blackboard menus.
Set up the plan with our encoder coefficients.
The arithmetic payments yield walks; the Beat events
give High match frequency. This yields a script when
the edge and Beat are given.

Finally, from the raw seed we can meet these requirements,
starting from a signed edge and scaling it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Script

open Obs Common P2 Filter

variable {X : Surface} {k : Knob} {s : Stage k} {K K' : Level} {p : Nat.Primes}

variable {D : Core X s K} {e : Row s}

/-! ## Menus -/

/-- Ordinary points on the menu (pad plus δ on each atom and branch). -/
def fineMenu (D : Core X s K) (enc : Encoder (Pad X s) e) : Set X.Pt :=
  Set.range (fun z : Pad X s => z.val) ∪
  Set.range (fun t : Branch D.le × enc.J => D.delta t.1 (enc.atom t.2))

instance (enc : Encoder (Pad X s) e) : Finite (fineMenu D enc) :=
  Set.finite_coe_iff.mpr ((Set.finite_range _).union (Set.finite_range _))

/-- Coarse menu (pad plus one point). -/
abbrev CoarseMenu (X : Surface) (s : Stage k) := Option (Pad X s)

variable {C : Charts D p (p : ℝ)⁻¹} (B : Beat C e) (enc : Encoder (Pad X s) e)

def padFine (D : Core X s K) (enc : Encoder (Pad X s) e) (z : Pad X s) :
    fineMenu D enc := ⟨z.val, .inl ⟨z, rfl⟩⟩

def coarse : CoarseMenu X s → X.Pt
  | none => D.bar e B.y
  | some z => z.val

/-- Blackboard data realized for these menus at K', with tests
outside S except that p is always included. -/
structure Film (K' : Level) (S : Finset Nat.Primes) where
  dial : Dial s
  trans : Pad X s →+ dial.Y
  tick : trans B.ticker = dial.tick 1
  bins : IPlace K' → dial.Bin
  game : Geo.BinGame s K' dial.Y
  bin (v) : game.bin v = (bins v).read
  test (v) : v ∈ game.test ↔ v.p ∈ tests K p S
  f : Geo.Packet .fine game (fineMenu D enc)
  c : Geo.Packet .coarse game (CoarseMenu X s)
  endpt_f (z) : f.Endpt (padFine D enc z) (trans z)
  endpt_c (z) : c.Endpt (some z) (trans z)
  walk (r : Geo.Request game) (i i' : fineMenu D enc) (x : AbsPlace) :
    x.res K' = .finite r.v →
    X.Close x (r.v.abs r.π) i.val i'.val → f.Walk r i i'
  skip (v) : v ∈ game.test → ∀ π : K', π ≠ 0 → v.abs π ≤ Real.exp (-s.P) →
    ∀ j j' (x : AbsPlace), x.res K' = .finite v →
      X.Close x (v.abs π) (coarse B j) (coarse B j') → c.Skips v j j'

variable {S : Finset Nat.Primes} {n cost E : ℕ}

lemma eventually_film (hp : p ∉ S) (ready : X.BlackboardReady S s)
    (M : Margins s X.g X.K.degree n cost E)
    (hx : ∀ i, X.ht (D.x i) ≤ tiny s E) (he : Small e) :
    ∀ᶠ K' in atTop, Nonempty (Film B enc K' S) := by
  refine (ready _ ⟨p, self_tests K p S⟩ (disjoint_tests _ hp) (Pad X s) (ntors _ _).subtype
    Subtype.val_injective ?_ B.ticker B.order
    _ _ Subtype.val (coarse B) (padFine D enc) some (fun _ => rfl) (fun _ => rfl)
    ?_ ?_).mono ?_
  · intro x
    exact ⟨by rintro ⟨z, rfl⟩; exact z.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  · rintro ⟨x, ⟨z, rfl⟩|⟨⟨σ, j⟩, rfl⟩⟩
    · exact (Pad.ht z).trans_le (by positivity)
    · exact D.delta_ht M hx _ (enc.small j)
  · rintro (_|z)
    · exact D.bar_ht M hx he B.ht
    · exact (Pad.ht z).trans_le (by positivity)
  · rintro K' ⟨d, t, b, g, f, c, ht, hbin, htest, _, _, ef, ec, walk, skip⟩
    exact ⟨⟨d, t, ht, b, g, hbin, htest, f, c, ef, ec, walk, skip⟩⟩

namespace Film

variable {B enc} (F : Film B enc K' S) (h : K ≤ K')

/-! ## Plan -/

def plan : Geo.Plan F.game (Cassette s (Pad X s)) where
  O := fineMenu D enc
  C := CoarseMenu X s
  J := enc.J
  count := enc.count
  fine := F.f
  coarse := F.c
  β := enc.β
  γ a := ⟨a.2.val, ZMod.val_lt _⟩

def tuple (σ : Branch D.le) : F.plan.Tuple :=
  (none, fun j => ⟨D.delta σ (enc.atom j), .inr ⟨(σ, j), rfl⟩⟩)

lemma tuple_eq {σ τ : Branch D.le} (he : D.delta σ = D.delta τ) :
    F.tuple σ = F.tuple τ :=
  Prod.ext rfl (funext fun j => Subtype.ext (congrFun he (enc.atom j)))

lemma test_pin {q} (u : Pins K' q) (hq : q ∈ tests K p S) :
    u.finite ∈ F.game.test :=
  (F.test _).mpr (by simpa)

lemma tuple_walk {q} (u : Pins K' q) (hq : q ∈ tests K p S) {σ τ : Branch D.le}
    {κ} (hk : 0 < κ) (hw : Together D u σ τ κ) :
    F.plan.Walk u.finite κ (F.tuple σ) (F.tuple τ) := by
  obtain ⟨π, hn, hπ, x, hx, hc⟩ := hw
  refine ⟨rfl, ⟨_, π, κ, F.test_pin u hq, hn, hk, hπ⟩, rfl, rfl,
    fun j => F.walk _ _ _ x ?_ (hc _)⟩
  exact (congrArg Subtype.val hx).trans u.finite_mk.symm

def target (u : Pins K' p) (t : Bool) :=
  aim (C.label (u.down h)) F.trans F.dial.tick t

/-- Horizontal and vertical success and a beat event yield a hit. -/
lemma hit (hp : s.P ≤ Real.log p) (x : Above p) (t : Bool)
    (hw : C.Win (Fiber.res K x))
    (hy : X.Close x (p : ℝ)⁻¹ B.y
      (multiple e • C.center x + (if t then B.ticker else 0).val))
    (g : Branch D.le) (hv : C.Win (g.target (Fiber.res K x))) :
    Hit h C.label e F.plan F.tuple (Fiber.res K' x) (F.target h (Fiber.res K' x) t) g := by
  obtain ⟨σ, rfl⟩ := D.res_surjective g
  rw [target, Hit, Fiber.down_res]
  let qU := C.label (Fiber.res K x)
  let qV := C.label ((D.res σ).target (Fiber.res K x))
  let z := qU e - if t then B.ticker else 0
  let a (j) := endpoint qU qV (Pad.act σ) (enc.atom j)
  let u := Fiber.res K' x
  have test := F.test_pin u (self_tests ..)
  have deep : u.finite.abs p.val ≤ Real.exp (-s.P) :=
    (abs_nat u).trans_le (radius_le hp)
  have hn : (p.val : K') ≠ 0 := by exact_mod_cast p.property.pos.ne'
  let req : Geo.Request F.game :=
    ⟨_, p.val, s.P, test, hn, s.P_pos, deep⟩
  have hreq : req.v.abs req.π = (p : ℝ)⁻¹ := abs_nat u
  refine ⟨fun t => -F.trans (Pad.act σ t),
    some z, fun j => padFine D enc (a j), F.trans z, fun j => F.trans (a j),
    ?_, ?_, F.endpt_c z, fun j => F.endpt_f (a j), ?_⟩
  · apply F.skip _ test _ hn deep _ _ x u.finite_mk.symm
    rw [abs_nat]
    exact C.bar hw e _ hy
  · refine ⟨rfl, req, rfl, rfl, fun j => ?_⟩
    apply F.walk req _ _ x u.finite_mk.symm
    rw [hreq]
    exact C.delta σ hv hw _
  · exact fun m => match_aim qU qV (Pad.act σ) enc B.ticker t m _ _ F.tick

include F in
/-- Assembly at K'. -/
lemma script (M : Margins s X.g X.K.degree n cost E)
    (hp : s.P ≤ Real.log p)
    (hy : X.Over K'.toIntermediateField B.y)
    (paid : Paid D p S h) :
    Nonempty (Script s p D.le h C.label e) := by
  obtain ⟨drum, hd⟩ := B.drum_exists M h hy
  obtain ⟨toll, hcredit, hwalk⟩ := paid
  refine ⟨⟨F.dial, F.game, F.bins, F.bin, fun u => F.test_pin u (self_tests ..),
    F.plan, F.tuple, toll, hcredit, ?_, drum, fun i => F.target h i.1 (drum.bit i),
    fun i => aim_add _ _ _ _, ?_⟩⟩
  · intro v σ hact
    obtain ⟨q, hq, u, rfl, hw⟩ := hwalk v σ hact
    refine ⟨_, u.finite_mk.symm, F.test_pin u hq, fun τ hl => ?_⟩
    rcases hw τ hl with he|⟨κ, hκ, ht⟩
    · exact .inl (F.tuple_eq he)
    · exact .inr ⟨_, hκ, F.tuple_walk u hq (hκ.pos hact) ht⟩
  · intro i
    obtain ⟨x, hx⟩ := Fiber.res_surjective K' i.1
    obtain ⟨hw, hb⟩ := hd x _ ((congrArg drum.side hx).trans (drum.side_val i))
    rw [← hx]
    exact C.high_rate M (Fiber.res K x) _ (F.hit h hp x _ hw hb)

end Film

include B in
lemma from_beat {ℓ} (R : Road D ℓ S) (hx : ∀ i, X.ht (D.x i) ≤ tiny s R.E)
    (hp : p ∉ S) (hlog : s.P ≤ Real.log p) (ready : X.BlackboardReady S s)
    (he : Small e) :
    ∃ (K' : Level) (h : K ≤ K'), Nonempty (Script s p D.le h C.label e) := by
  obtain ⟨enc⟩ := encoder he (Pad.card_bits X s) R.M.encoder
  have hf := eventually_film B enc hp ready R.M hx he
  obtain ⟨K', ⟨F⟩, h, hy, hpaid⟩ := (hf.and ((eventually_ge_atTop K).and
    ((X.eventually_over B.y).and (R.eventually_paid p)))).exists
  exact ⟨K', h, F.script h R.M hlog hy (hpaid h)⟩

end Script

/-! ## Inputs from the raw seed -/

open Script P2 Obs Common Filter
namespace Script.Setup

variable {X : Surface} {k : Knob} {s : Stage k} {p ℓ : Nat.Primes}
  {S : Finset Nat.Primes} {C E : ℕ} (r : Seed.Raw X S C E s p ℓ)

def data : Core X s r.L where
  le := r.KL
  x := r.x
  c := r.d.c
  cocycle := r.d.mul
  base _ h := r.c_trivial h
  x_over := r.x_over
  pad_over z := r.tors z.property
  ht_c σ :=
    let ⟨_, hne, h⟩ := r.d.tors σ
    X.ht_tors hne h

lemma lifts {q : Nat.Primes} (L : Level) {u v : Above q} (h : Fiber.res L u = Fiber.res L v) :
    ∃ σ : Gal L, σ.val • u = v :=
  let ⟨_, hg, he⟩ := u.exists_smul v h
  ⟨⟨_, hg⟩, he⟩

lemma rare {q : Nat.Primes} {i : Fin s.m} {a} {f : Above q → X.Pt}
    (h : (Above.μ q).real {u | ¬ Seed.Hit s (2 ^ i.val) (r.x i) u a (f u)}
      ≤ s.P ^ (-1000 : ℝ)) :
    (Above.μ q).real {u | ¬ ∃ z : Pad X s, X.Close u a (r.x i)
      ((2 ^ i.val : ℕ) • f u + z.val)} ≤ s.P ^ (-1000 : ℝ) :=
  le_trans (MeasureTheory.measureReal_mono (by
    rintro u hn ⟨z, hz, hc⟩
    exact hn ⟨⟨z, hz⟩, by simpa [← natCast_zsmul] using hc⟩)) h

variable (P : Seed.Params X S s p ℓ)

def horizontal (P : Seed.Params X S s p ℓ) : Charts (data r) p (p : ℝ)⁻¹ where
  good := P.good P.out_p
  odd := P.odd P.out_p
  nonneg := by positivity
  lt := radius_lt p
  center := r.d.cp
  equivariant := r.d.cp_eq
  rare i := rare r (r.often i).at_p
  lifts := lifts

def special (P : Seed.Params X S s p ℓ) : Charts (data r) ℓ (highRadius s ℓ) where
  good := P.good P.out_ℓ
  odd := P.odd P.out_ℓ
  nonneg := (highRadius_pos ..).le
  lt := highRadius_lt ..
  center := r.d.cℓ
  equivariant := r.d.cℓ_eq
  rare i := rare r (r.often i).at_ℓ
  lifts := lifts

def road (P : Seed.Params X S s p ℓ) (M : Margins s X.g X.K.degree S.card C E) :
    Road (data r) ℓ S where
  C := C
  E := E
  M := M
  charts := special r P
  out := P.out_ℓ
  odd := P.odd
  good := P.good
  base := P.inertia
  untwisted := r.c_unram
  two := r.ram_two
  bad := r.ram_S
  special := by exact_mod_cast r.ram_ℓ
  cost := r.cost

lemma beat (e : Row s) (hne : e ≠ 0) (he : ∀ i, |e i| ≤ 1) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ C ∧ Nonempty (Beat (horizontal r P) (c • e)) := by
  obtain ⟨τ, hτ⟩ := Pad.ticker X s
  have hn : τ.val ≠ 0 := by
    intro he
    have : τ = 0 := Subtype.ext he
    exact s.one_lt_r.ne (by rw [← hτ, this, addOrderOf_zero])
  obtain ⟨h0, hlt⟩ := multiple_spec he
  obtain ⟨c, h1, h2, y, hy, ha, hb⟩ := r.toggle _ (hne ∘ h0) hlt _ hn τ.property
  refine ⟨c, h1, h2, ⟨⟨τ, hτ, y, hy, ?_⟩⟩⟩
  simp_rw [map_nsmul, nsmul_eq_mul]
  rintro (_|_)
  · simp; exact ha
  · exact hb

include r P in
lemma inscribe (M : Margins s X.g X.K.degree S.card C E)
    (ready : X.BlackboardReady S s) :
    Nonempty (Inscription s p X.K) := by
  refine ⟨⟨r.L, r.KL, r.unram, Pad X s, ?_, (horizontal r P).label, ?_⟩⟩
  · rw [Pad.card]
    exact M.log_card
  · intro e hne he
    obtain ⟨c, h1, h2, ⟨B⟩⟩ := beat r P e hne he
    have hc := h2.trans M.switch
    exact ⟨c, h1, hc, from_beat B (road r P M) r.height P.out_p P.lo ready (small_smul he hc)⟩

end Script.Setup

theorem inscriptionImpl (X : Surface) :
    ∃ S₀, ∀ (S : Finset Nat.Primes), S₀ ⊆ S → ∀ C E,
      ∀ᶠ k in huge, ∀ᶠ s in k.life, ∀ p ℓ,
        Seed.Params X S s p ℓ →
        Seed.Raw X S C E s p ℓ → Nonempty (Inscription s p X.K) := by
  obtain ⟨S₀, h⟩ := X.blackboard
  refine ⟨S₀, fun S hS C E => ?_⟩
  filter_upwards [h, eventually_margins X.pos X.K.degree S.card C E] with k hb hm
  filter_upwards [hb, hm] with s hb' hm' p ℓ param raw
  exact Setup.inscribe raw param hm' (fun T ht hd => hb' T ht (hd.mono_left hS))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
