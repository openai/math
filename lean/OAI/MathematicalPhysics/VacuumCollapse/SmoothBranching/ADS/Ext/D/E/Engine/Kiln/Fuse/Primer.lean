module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Floor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin

/-!
# Detecting payments

For F.D9. Criteria for non-vanishing axial violations (pressure,
or Arrow fees) in terms of the available invariants: fresh-mint
symmetry, and local currency assignments at slots. Taking the
invariants as assumptions separates this incidence argument from
the evolution primitives.

`Flash` denotes visibility through these invariants. Base inputs
are a cropped older incumbent (or zero), with primary inputs along
fresh rays; we can also treat a compactly issued debt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place Aurora
open scoped Classical
open ZoomCalc Finset

variable [Request] [Design] [Forecast] [Zoom] [Size] {m : Menu} {b : Book}

open scoped ArrayFast

variable [Socket] {ι : Type}

/-- Axial charge prescription. -/
abbrev Rule (m : Menu) := Code m K →ₗ[K] K

/-- Spectrum. -/
def HasMint (j : ℕ) (f : Packet m) (z : Code m K) : Prop :=
  ∀ ⦃d l⦄, CartInt l → f.seats d l ≠ 0 → Code.mint (hot j) l.1 = z

/-- Slot-local gauge law on the specified germ. -/
def Rings (b : Book) (d : SeatPoint) (L : Rule b.page) (f : Packet b.page) : Prop :=
  ∀ ⦃d' : SeatPoint⦄, High (100*b.d) (d'-d) →
  ∀ ⦃l⦄, CartInt l → ∀ t : K,
    f.seats (north d' t) l = KC.phase (L l.1 * t) • f.seats d' l

variable (o : Office b) (e : Age)

section
variable (u : Packet b.page) (v : ι → Packet b.page) (s : Finset ι)

def Hearing (d : SeatPoint) (L : Rule b.page) : Prop :=
  Rings b d L u ∧ ∀ i ∈ s, Rings b d L (v i)

/-- Invariants at an axial violation. Use also with zero code for
an Arrow fee. -/
structure Flash (d : SeatPoint) (l : Code b.page K) : Prop where
  target : l = 0 ∨ ∃ k, (e.showing o.toJar).Speaks d k ∧ l = k.code
  mint : HasMint e.j u 0 → ∀ z : ι → Code b.page K, (∀ i ∈ s, HasMint e.j (v i) (z i)) →
    Code.mint (hot e.j) l = ∑ i ∈ s, z i
  fault (L) : Hearing u v s d L → L l ≠ coin o d.2.2 l

/-- Jet-test assumptions on a pressure packet (after violation
projection). -/
structure Alarm (y : Packet b.page) : Prop where
  cabin : Cabin o e y
  tt : tt o y = y
  sees {d l} : CartInt l → y.seats d l ≠ 0 → Flash o e u v s d l.1
  hearing {d L} : Hearing u v s d L → ∀ ⦃l⦄, CartInt l → ∀ t : K,
    y.seats (north d t) l = KC.phase (L l.1 * t) • y.seats d l

end

/-- Base point: kept host input aligned to ray charge, with sec issuance
only where a desk can open (in applications obtained by cropping).
`cold` can request that also the last prior date is excluded. -/
structure Base (u : Packet b.page) (cold : Prop) : Prop where
  tone : PureTone o u 0
  seats {d l} : CartInt l → u.seats d l ≠ 0 → l.1 = 0 ∨
    ∃ k, (e.showing o.toJar).Speaks d k ∧ l.1 = k.code ∧ Desk o e d k.c ∧
      ¬ Fresh e.j k.r ∧ (cold → k.r.node.date.val + 1 < e.j)

/-- A direction aligned to the given ray and optional spot.
`ζ` is the surcharge; zero for primary inputs. -/
structure Issued (g : Lot o.a) (ζ : K) (f : Packet b.page) : Prop where
  tone : PureTone o f ζ
  valid : g.Valid e.j
  uncut : g.r.node.kind ≠ .cut
  seats {d l} : CartInt l → f.seats d l ≠ 0 →
    ∃ k, (e.showing o.toJar).Speaks d k ∧ l.1 = k.code ∧ k.r = g.r ∧
      (g.spot = none ∨ g.spot = some (k.c, k.x))

def Funded (v : ι → Packet b.page) (s : Finset ι) (g : ι → Lot o.a) : Prop :=
  ∀ i ∈ s, Issued o e (g i) 0 (v i)

/-! ## Classification of primary charges -/

section

variable {a : Atlas b} (g : ι → Lot a) (s : Finset ι)

def Spotted : Prop :=
  ∀ i ∈ s, (g i).spot ≠ none

/-- A coherent tableau of spots on an ask. (A priori some parts
may be omitted.) -/
structure Accord (c : a.Cell) (h : Ask b.page) (z : Chit b.page K) : Prop where
  dated : h.node.Dated z
  head : z (h.node.date, .head) ≠ 0
  hit (i) : i ∈ s → (g i).r = h.hit (g i).r.part
  spot (i) : i ∈ s → (g i).spot = some (c, (g i).r.cap z)
  inj : Set.InjOn (fun i => (g i).r.part) s

end

/-! ## Testing local currency assignments -/

variable {o e}
variable {d : SeatPoint} {L : Rule b.page} {c : o.a.Cell}
  {u : Packet b.page} {cold : Prop} {k : Stem o.a} {r : Ray b.page}

section
omit [Socket]

omit [Size] in
lemma channel_zero : channel (0 : Code m K) = .base := ite_eq_left rfl

lemma coin_zero (o : Office b) (X : K4) : coin o X 0 = 0 := by
  rw [coin, channel_zero]

namespace Scene

variable (scene : Scene o) (ev : e.Valid b)
include scene ev

lemma channel_eq (p : (e.showing o.toJar).Speaks d k) :
    channel k.code = .ray k.r := by
  have r := (scene.admission ev).grammar.read p
  rw [channel, ite_eq_right r.ne, ite_eq_left r.single, r.point]

lemma retained (p : (e.showing o.toJar).Speaks d k) : channel k.code ∈ Kin.ret := by
  rw [scene.channel_eq ev p]
  exact .inr ⟨_, rfl⟩

lemma coin_eq (p : (e.showing o.toJar).Speaks d k) :
    coin o d.2.2 k.code = o.a.coin k.c k.r k.x := by
  rw [coin, scene.channel_eq ev p]
  exact (scene.coinage.speaks (scene.sound ev) p).1

lemma desk_unique (desk : Desk o e d c) {c' : o.a.Cell} (p : Present o e d c' r) :
    c' = c :=
  desk.nonempty.elim fun _ h => scene.unique ev p h

lemma present (desk : Desk o e d c) (p : (e.showing o.toJar).Speaks d k) :
    Present o e d c k.r :=
  (scene.desk_unique ev desk (speaks_present p)) ▸ speaks_present p

end Scene
end

private lemma rings {ζ : K} (tone : PureTone o u ζ)
    (ret : ∀ {d' l}, CartInt l → u.seats d' l ≠ 0 → channel l.1 ∈ Kin.ret)
    (agree : ∀ {d' l}, CartInt l → u.seats d' l ≠ 0 → High (100*b.d) (d-d') →
      L l.1 = coin o d'.2.2 l.1 + ζ*b.mz) :
    Rings b d L u := by
  intro d' close l int t
  by_cases h : channel l.1 ∈ Kin.ret
  · rw [tone int h]
    by_cases z : u.seats d' l = 0
    · rw [z, smul_zero, smul_zero]
    rw [agree int z (by rw [← neg_sub]; exact close.neg)]
  have zero (p) : u.seats p l = 0 := by
    by_contra ne; exact h (ret int ne)
  rw [zero, zero, smul_zero]

lemma Base.ring (hu : Base o e u cold) (scene : Scene o) (ev : e.Valid b)
    (pay : ∀ (k : Stem o.a), (e.showing o.toJar).Speaks d k → Desk o e d k.c →
      ¬ Fresh e.j k.r → (cold → k.r.node.date.val + 1 < e.j) → Pays o.a k.c L k.r k.x) :
    Rings b d L u := by
  refine rings hu.tone ?_ ?_
  · intro _ _ int ne
    rcases hu.seats int ne with z|⟨_, p, eq, _⟩
    · rw [z, channel_zero]; exact .inl rfl
    rw [eq]; exact scene.retained ev p
  · intro _ _ int ne close
    rw [zero_mul, add_zero]
    rcases hu.seats int ne with z|⟨k, p, eq, desk, old, vet⟩
    · rw [z, map_zero, coin_zero]
    rw [eq, scene.coin_eq ev p]
    exact pay k (scene.speaks_close ev p close) (scene.desk_close ev desk close) old vet

section
variable {g : Lot o.a} {ζ : K} {f : Packet b.page}
  (hf : Issued o e g ζ f) (scene : Scene o) (ev : e.Valid b)
include hf scene ev

lemma Issued.desk (p : (e.showing o.toJar).Speaks d k) (r : k.r = g.r) :
    Desk o e d k.c :=
  scene.fresh_desk ev (speaks_present p)
    (r.symm ▸ hf.valid.fresh) (r.symm ▸ hf.uncut)

lemma Issued.ret {l} (int : CartInt l) (ne : f.seats d l ≠ 0) :
    channel l.1 ∈ Kin.ret := by
  obtain ⟨k, p, eq, _⟩ := hf.seats int ne
  rw [eq]; exact scene.retained ev p

lemma Issued.ring
    (pay : ∀ (k : Stem o.a), (e.showing o.toJar).Speaks d k → k.r = g.r →
      g.spot = none ∨ g.spot = some (k.c, k.x) →
      L k.code = o.a.coin k.c k.r k.x + ζ*b.mz) :
    Rings b d L f := by
  refine rings hf.tone (hf.ret scene ev) ?_
  intro _ _ int ne close
  obtain ⟨k, p, eq, r, spot⟩ := hf.seats int ne
  rw [eq, scene.coin_eq ev p]
  exact pay k (scene.speaks_close ev p close) r spot

end

lemma Issued.ring_zero {g : Lot o.a} {f : Packet b.page} (hf : Issued o e g 0 f)
    (scene : Scene o) (ev : e.Valid b)
    (pay : ∀ (k : Stem o.a), (e.showing o.toJar).Speaks d k → k.r = g.r →
      g.spot = none ∨ g.spot = some (k.c, k.x) → Pays o.a k.c L k.r k.x) :
    Rings b d L f :=
  hf.ring scene ev fun k p r spot => by rw [zero_mul, add_zero]; exact pay k p r spot

/-! ## One fresh ray with a base (for an initial payment) -/

/-- Rule pays old rays and a few others on demand, over open desks. -/
def Quorum (o : Office b) (e : Age) (d : SeatPoint) (t : Finset (Ray b.page)) (L : Rule b.page) : Prop :=
  ∀ ⦃c⦄, Desk o e d c → ∀ ⦃r⦄, Present o e d c r → (Fresh e.j r → r ∈ t) →
    ∀ ⦃x⦄, r.Visible x → Pays o.a c L r x

/-- Selected rule. -/
def rate (o : Office b) (e : Age) (d : SeatPoint) (t : Finset (Ray b.page)) : Rule b.page :=
  Classical.epsilon (Quorum o e d t)

variable {t : Finset (Ray b.page)}

lemma Base.rate_ring (hu : Base o e u cold) (scene : Scene o) (ev : e.Valid b)
    (q : Quorum o e d t L) : Rings b d L u :=
  hu.ring scene ev fun _ p desk old _ =>
    q desk (speaks_present p) (fun f => (old f).elim) p.visible

lemma Issued.rate_ring {g : Lot o.a} {f : Packet b.page} (hf : Issued o e g 0 f)
    (scene : Scene o) (ev : e.Valid b)
    (q : Quorum o e d t L) (mem : g.r ∈ t) : Rings b d L f :=
  hf.ring_zero scene ev fun _ p r _ =>
    q (hf.desk scene ev p r) (speaks_present p) (fun _ => r.symm ▸ mem) p.visible

section
omit [Socket]

lemma Scene.quorum [Wire] (scene : Scene o) (ev : e.Valid b) (size : #t < dims.order) (d : SeatPoint) :
    Quorum o e d t (rate o e d t) := by
  apply Classical.epsilon_spec
  by_cases h : ∃ c, Desk o e d c; swap
  · exact ⟨0, fun _ desk => (h ⟨_, desk⟩).elim⟩
  obtain ⟨c, desk⟩ := h
  let s := {r | Present o e d c r ∧ (Fresh e.j r → r ∈ t)}
  have ch := desk.chamber.mono (t := s) (fun _ h => h.1)
  obtain ⟨L, assign⟩ := assign_small scene.banked (c := c) (fun _ p => p.1.works)
    ch (fun _ h => h.2) size
  refine ⟨L, fun _ _ _ p mem => ?_⟩
  obtain rfl := scene.desk_unique ev desk p
  exact fun _ v => assign _ ⟨p, mem⟩ _ v

private lemma Quorum.switch {d'} (q : Quorum o e d t L)
    (eq : ∀ c, rays o e d' c = rays o e d c) : Quorum o e d' t L := by
  intro c desk r p
  have d₀ : Desk o e d c := by
    constructor <;> rw [← eq]
    · exact desk.nonempty
    · exact desk.chamber
  exact q d₀ (show r ∈ rays o e d c by rw [← eq]; exact p)

private lemma rate_eq {d'} (eq : ∀ c, rays o e d' c = rays o e d c) :
    rate o e d' t = rate o e d t :=
  congrArg Classical.epsilon (funext fun _ => propext
    ⟨fun q => q.switch (fun _ => (eq _).symm), fun q => q.switch eq⟩)

lemma Scene.rate_close (scene : Scene o) (ev : e.Valid b)
    {d' : SeatPoint} (close : High (100*b.d) (d'-d)) :
    rate o e d' t = rate o e d t :=
  rate_eq (scene.rays_close ev close)

lemma rate_also {d'} (a : (e.showing o.toJar).Also d d') :
    rate o e d' t = rate o e d t := by
  refine rate_eq (fun c => Set.ext fun r => ?_)
  change Present o e d' c r ↔ Present o e d c r
  refine ⟨fun p => ?_, fun p => ⟨a.active.mp p.active, (a.hit p.active).mp p.hit⟩⟩
  have active := a.active.mpr p.active
  exact ⟨active, (a.hit active).mpr p.hit⟩

lemma Quorum.fresh (q : Quorum o e d t L) (scene : Scene o) (ev : e.Valid b)
    (p : Present o e d c r) (fr : Fresh e.j r) (uncut : r.node.kind ≠ .cut)
    (mem : r ∈ t) {x} (v : r.Visible x) : Pays o.a c L r x :=
  q (scene.fresh_desk ev p fr uncut) p (fun _ => mem) v

end

/-! ## A desk must open -/

variable {v : ι → Packet b.page} {s : Finset ι} {l : Code b.page K}

lemma Flash.desk [Wire] (flash : Flash o e u v s d l) (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold)
    (dirs : ∀ i ∈ s, ∃ g ζ, Issued o e g ζ (v i)) : ∃ c, Desk o e d c := by
  by_contra! no
  have rule (L : Rule b.page) : L l ≠ coin o d.2.2 l := by
    apply flash.fault
    refine ⟨base.ring scene ev (fun _ _ desk => (no _ desk).elim), fun i hi => ?_⟩
    obtain ⟨g, ζ, issue⟩ := dirs i hi
    exact issue.ring scene ev fun _ p r => (no _ (issue.desk scene ev p r)).elim
  rcases flash.target with z|⟨k, p, eq⟩
  · exact rule 0 (by rw [z, map_zero, coin_zero])
  have ch : Chamber e.j {k.r} := .inl ⟨k.r, k.r, by simp⟩
  obtain ⟨L, pay⟩ := assign_small scene.banked (c := k.c)
    (by rintro r (rfl : r = _); exact (speaks_present p).works) ch
    (fresh := {k.r}) (fun _ h _ => mem_singleton.mpr h)
    (by rw [card_singleton]; have := dims.big; omega)
  apply rule L
  rw [eq, scene.coin_eq ev p]
  exact pay k.r rfl k.x p.visible

lemma Flash.host_target (flash : Flash o e u v s d l) (scene : Scene o) (ev : e.Valid b)
    (host : channel l ∈ Kin.host e.j)
    (vet : cold → channel l ∈ Kin.veteran e.j) :
    l = 0 ∨ ∃ k, (e.showing o.toJar).Speaks d k ∧ l = k.code ∧
      ¬ Fresh e.j k.r ∧ (cold → k.r.node.date.val + 1 < e.j) := by
  rcases flash.target with z|⟨k, p, eq⟩
  · exact .inl z
  rw [eq, scene.channel_eq ev p] at host vet
  right
  refine ⟨k, p, eq, ?_, ?_⟩
  · rcases host with h|⟨_, r, old⟩
    · cases h
    cases r; exact not_le.mpr old
  · intro h
    rcases vet h with z|⟨_, r, old⟩
    · cases z
    cases r; exact old

lemma Flash.fresh_target (flash : Flash o e u v s d l) (scene : Scene o) (ev : e.Valid b)
    (fr : channel l ∈ Kin.fresh e.j) :
    ∃ k, (e.showing o.toJar).Speaks d k ∧ l = k.code ∧ Fresh e.j k.r := by
  obtain ⟨_, eq, fr⟩ := fr
  rcases flash.target with z|⟨k, p, r⟩
  · rw [z, channel_zero] at eq; cases eq
  rw [r, scene.channel_eq ev p] at eq; cases eq
  exact ⟨_, p, r, fr⟩

/-! ## Minting -/

omit [Size] [Socket] in
lemma old_mint [Wire] {a : Atlas b} (k : Stem a) {j : ℕ} (old : ¬ Fresh j k.r) :
    Code.mint (hot j) k.code = 0 := by
  have free : Slate.mint (hot j) (k.r.put k.x) = 0 := by
    funext r
    refine ite_eq_right_iff.mpr fun fr => ?_
    rw [Ray.put_apply, ite_eq_right]
    exact fun e => old (e ▸ fr)
  have z := Wire.law.mint_off (hot_line _) free
  exact Prod.ext z (show Slate.mint (hot j) (a.lane k.c k.job • rect (k.r.put k.x)) = 0 by
    rw [map_smul, z, smul_zero])

lemma Base.has_mint [Wire] (u₀ : Base o e u cold) : HasMint e.j u 0 := by
  intro _ _ int ne
  rcases u₀.seats int ne with z|⟨k, _, eq, _, old, _⟩
  · rw [z, map_zero]
  rw [eq]; exact old_mint k old

lemma Flash.host_mint [Wire] (flash : Flash o e u v s d l) (scene : Scene o) (ev : e.Valid b)
    (host : channel l ∈ Kin.host e.j) :
    Code.mint (hot e.j) l = 0 := by
  rcases flash.host_target scene ev host False.elim with z|⟨k, _, eq, old, _⟩
  · rw [z, map_zero]
  rw [eq]; exact old_mint k old

abbrev lot {a : Atlas b} (k : Stem a) : Lot a :=
  ⟨k.r, some (k.c, k.x)⟩

omit [Size] [Socket] in
lemma stem_eq {a : Atlas b} {k k' : Stem a} (cell : k.c = k'.c) (r : k.r = k'.r) (x : k.x = k'.x) :
    k = k' :=
  Prod.ext cell (Prod.ext r x)

omit [Size] [Socket] in
lemma spotted_only {a : Atlas b} {k k' : Stem a} (r : k'.r = (lot k).r)
    (sp : (lot k).spot = none ∨ (lot k).spot = some (k'.c, k'.x)) : k' = k := by
  rcases sp with z|sp
  · cases z
  have e := Option.some.inj sp
  obtain ⟨c, x⟩ := Prod.mk.inj e.symm
  exact stem_eq c r x

lemma Issued.has_mint {g : Lot o.a} {ζ} {f} (hf : Issued o e g ζ f) {x}
    (sp : g.spot = some (c, x)) :
    HasMint e.j f (Code.mint (hot e.j) (wire (o.a.lane c g.r.node.job) (g.r.put x))) := by
  intro d l int ne
  obtain ⟨k, _, eq, r, spot⟩ := hf.seats int ne
  rw [sp] at spot
  rcases spot with z|spot
  · cases z
  cases spot
  rw [eq, ← r]
  rfl

/-! ## Markets for primary directions -/

def roster (o : Office b) (e : Age) (d : SeatPoint) (c : o.a.Cell) (cold : Prop) : Set (Ray b.page) :=
  {r | Present o e d c r ∧ (cold → ¬ Fresh e.j r → r.node.date.val + 1 < e.j)}

abbrev Ledger (o : Office b) (e : Age) (d : SeatPoint) (c : o.a.Cell) (cold : Prop)
    (g : ι → Lot o.a) (s : Finset ι) : Credit b.page :=
  orders e.j g s c (roster o e d c cold)

/-- Assignment fails. -/
def Default (o : Office b) (e : Age) (d : SeatPoint) (c : o.a.Cell) (cold : Prop)
    (g : ι → Lot o.a) (s : Finset ι) : Prop :=
  ¬ Market o.a c (Ledger o e d c cold g s)

variable {g : ι → Lot o.a}

section
omit [Socket]
variable [Wire] (scene : Scene o) (ev : e.Valid b) (desk : Desk o e d c)
include scene desk

lemma Default.short (bad : Default o e d c cold g s) (size : #s ≤ dims.order + 3) :
    ∃ h x, Short e.j (Ledger o e d c cold g s) h x :=
  run _ g s c _ scene.banked (fun _ p => p.1.works)
    (desk.chamber.mono (fun _ p => p.1)) size bad

lemma Default.rank (bad : Default o e d c cold g s) (size : #s ≤ dims.order + 1) :
    dims.order ≤ #s ∧ (cold → ¬ Many g s) := by
  obtain ⟨h, x, q⟩ := bad.short scene desk (by omega)
  refine ⟨q.count, fun hc many => ?_⟩
  obtain ⟨r, arm, prev, time, mem⟩ := q.peril size many
  have pit := scene.pit_of_hits h fun p => (q.ray p).1
  have lt := mem.2 hc (Scene.pit_prev pit prev).2
  rw [time] at lt
  exact (not_le.mpr lt) q.fresh

lemma Default.accord (bad : Default o e d c cold g s) (size : #s ≤ dims.order)
    (spotted : Spotted g s) (hole : Part)
    (ok : ∀ i ∈ s, ∀ x, (g i).spot = some (c, x) →
      (g i).r.Visible x ∧ x ≠ 0 ∧ ((g i).r.part ≠ hole → x ((g i).r.node.date, .head) ≠ 0))
    (zero : ∀ x : ι → _, (∀ i ∈ s, (g i).spot = some (c, x i)) →
      ∑ i ∈ s, Code.mint (hot e.j)
        (wire (o.a.lane c (g i).r.node.job) ((g i).r.put (x i))) = 0) :
    ∃ h z, Accord g s c h z ∧ Pit o e d c h.node := by
  obtain ⟨h, w, q⟩ := bad.short scene desk (by omega)
  obtain ⟨inj, shape⟩ := q.shape size
  have sp (i) (hi : i ∈ s) : ∃ x, (g i).spot = some (c, x) := by
    obtain ⟨⟨c', x⟩, eq⟩ := Option.ne_none_iff_exists.mp (spotted i hi)
    exact ⟨x, by rw [← (shape i hi).2 eq.symm]; exact eq.symm⟩
  choose! x hx using sp
  have ne : s.Nonempty := card_pos.mp ((by have := dims.big; omega : 0 < dims.order).trans_le q.count)
  have legs i hi := ok i hi _ (hx i hi)
  obtain ⟨z, dz, head, matchLeg⟩ := matched h q.fresh s ne (fun i => (g i).r) x hole inj
    (fun i hi => (shape i hi).1)
    (fun i hi => (legs i hi).1) (fun i hi => (legs i hi).2.1) (fun i hi => (legs i hi).2.2)
    _ (zero x hx)
  refine ⟨h, z, ⟨dz, head, fun i hi => (shape i hi).1, ?_, inj⟩,
    scene.pit_of_hits h (fun p => (q.ray p).1)⟩
  intro i hi
  rw [hx i hi, matchLeg i hi]

end

lemma Flash.unfunded (flash : Flash o e u v s d l) (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold) (dirs : Funded o e v s g)
    (desk : Desk o e d c)
    {ι' : Type} (g' : ι' → Lot o.a) (s' : Finset ι')
    (cover : ∀ i ∈ s, ∃ j ∈ s', g' j = g i)
    (target : l = 0 ∨ ∃ k, (e.showing o.toJar).Speaks d k ∧ l = k.code ∧
      k.x ∈ Ledger o e d c cold g' s' k.r) :
    Default o e d c cold g' s' := by
  rintro ⟨L, pay⟩
  have payAt k (p : (e.showing o.toJar).Speaks d k) (mem : k.x ∈ Ledger o e d c cold g' s' k.r) :
      Pays o.a k.c L k.r k.x := by
    rw [scene.desk_unique ev desk (speaks_present p)]
    exact pay p.visible mem
  have baseRing := base.ring scene ev (L := L) (d := d) (fun _ p _ old vet =>
    payAt _ p (Open.mem _ _ _ _ _ ⟨⟨scene.present ev desk p, fun h _ => vet h⟩,
      fun fr => (old fr).elim⟩))
  have dirRing (i) (hi : i ∈ s) : Rings b d L (v i) := by
    obtain ⟨j, hj, eq⟩ := cover i hi
    have dir := dirs i hi
    rw [← eq] at dir
    apply dir.ring_zero scene ev
    intro k p r spot
    have fr : Fresh e.j k.r := r.symm ▸ dir.valid.fresh
    rw [scene.desk_unique ev desk (speaks_present p)] at spot
    exact payAt _ p (Open.mem _ _ _ _ _
      ⟨⟨scene.present ev desk p, fun _ old => (old fr).elim⟩, fun _ => ⟨j, hj, r.symm, spot⟩⟩)
  apply flash.fault L ⟨baseRing, dirRing⟩
  rcases target with z|⟨k, p, eq, mem⟩
  · rw [z, map_zero, coin_zero]
  rw [eq, scene.coin_eq ev p]; exact payAt k p mem

omit [Socket] in
lemma Lot.Valid.ok {g : Lot o.a} (v : g.Valid e.j) (hole : Part) {x} (sp : g.spot = some (c, x)) :
    g.r.Visible x ∧ x ≠ 0 ∧ (g.r.part ≠ hole → x (g.r.node.date, .head) ≠ 0) :=
  ⟨v.visible sp, fun z => v.head sp (by rw [z]; rfl), fun _ => v.head sp⟩

lemma Flash.full [Wire] (flash : Flash o e u v s d l) (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold) (dirs : Funded o e v s g)
    (size : #s ≤ dims.order)
    (host : channel l ∈ Kin.host e.j)
    (vet : cold → channel l ∈ Kin.veteran e.j) :
    #s = dims.order ∧
    (cold → ¬ Many g s) ∧
    (Spotted g s → ∃ c h z, Accord g s c h z ∧ Pit o e d c h.node) := by
  obtain ⟨c, desk⟩ := flash.desk scene ev base (fun i hi => ⟨_, _, dirs i hi⟩)
  have bad := flash.unfunded scene ev base dirs desk g s (fun i hi => ⟨i, hi, rfl⟩) (by
    rcases flash.host_target scene ev host vet with z|⟨k, p, eq, old, vet⟩
    · exact .inl z
    exact .inr ⟨k, p, eq, Open.mem _ _ _ _ _
      ⟨⟨scene.present ev desk p, fun h _ => vet h⟩, fun fr => (old fr).elim⟩⟩)
  obtain ⟨le, few⟩ := bad.rank scene desk (by omega)
  refine ⟨size.antisymm le, few, fun spotted => ⟨c,
    bad.accord scene desk size spotted dims.mate
      (fun i hi _ sp => (dirs i hi).valid.ok _ sp) ?_⟩⟩
  intro x hx
  rw [← flash.host_mint scene ev host]
  exact (flash.mint base.has_mint _ (fun i hi => (dirs i hi).has_mint (hx i hi))).symm

/-- The missing output occupies a part not previously issued;
its *negative* cap completes the accord. -/
structure Completion (g : ι → Lot o.a) (s : Finset ι) (k : Stem o.a)
    (h : Ask b.page) (z : Chit b.page K) : Prop extends Accord g s k.c h z where
  target : k.r = h.hit k.r.part
  amount : k.x = -k.r.cap z
  omitted (i) : i ∈ s → (g i).r.part ≠ k.r.part

omit [Size] [Socket] in
lemma neg_visible {r : Ray m} {x : Chit m K} (h : r.Visible x) :
    r.Visible (-x) :=
  fun i no => by rw [Pi.neg_apply, h i no, neg_zero]

lemma Flash.missing [Wire] (flash : Flash o e u v s d k.code)
    (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold) (dirs : Funded o e v s g)
    (size : #s ≤ dims.order)
    (p : (e.showing o.toJar).Speaks d k) (fr : Fresh e.j k.r) :
    dims.order ≤ #s + 1 ∧
    (cold → ¬ Many g s) ∧
    (#s + 1 ≤ dims.order → Spotted g s →
      ∃ h z, Completion g s k h z ∧ Pit o e d k.c h.node) := by
  obtain ⟨c, desk⟩ := flash.desk scene ev base (fun i hi => ⟨_, _, dirs i hi⟩)
  obtain rfl := scene.desk_unique ev desk (speaks_present p)
  let g' (i : Option ι) := i.elim (lot (k.c, k.r, -k.x)) g
  have bad := flash.unfunded scene ev base dirs desk g' (insertNone s)
    (fun i hi => ⟨some i, some_mem_insertNone.mpr hi, rfl⟩)
    (.inr ⟨k, p, rfl, by
      apply (Submodule.neg_mem_iff _).mp
      exact Open.mem _ _ _ _ _ ⟨⟨speaks_present p, fun _ old => (old fr).elim⟩,
        fun _ => ⟨none, none_mem_insertNone, rfl, .inr rfl⟩⟩⟩)
  obtain ⟨le, few⟩ := bad.rank scene desk (by rw [card_insertNone]; omega)
  rw [card_insertNone] at le
  refine ⟨le, fun hc many => few hc ?_, fun size spotted => ?_⟩
  · unfold Many at *
    refine many.trans (card_le_card_of_injOn some ?_ (Option.some_injective _).injOn)
    intro i hi
    obtain ⟨hi, w⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨some_mem_insertNone.mpr hi, w⟩
  have sp : Spotted g' (insertNone s) := by
    rintro (_|i) hi
    · exact Option.some_ne_none _
    exact spotted i (some_mem_insertNone.mp hi)
  obtain ⟨h, z, accord, pit⟩ := bad.accord scene desk
    (by rw [card_insertNone]; exact size) sp k.r.part (by
      rintro (_|i) hi x eq
      · have hx : -k.x = x := (Prod.mk.inj (Option.some.inj eq)).2
        rw [← hx]
        exact ⟨neg_visible p.visible, neg_ne_zero.mpr p.ne, fun ne => (ne rfl).elim⟩
      exact (dirs i (some_mem_insertNone.mp hi)).valid.ok _ eq) (by
      intro x hx
      have hole := (Prod.mk.inj (Option.some.inj (hx none none_mem_insertNone))).2
      rw [sum_insertNone, ← hole, map_neg, map_neg, map_neg, neg_add_eq_zero]
      exact flash.mint base.has_mint _ fun i hi =>
        (dirs i hi).has_mint (hx (some i) (some_mem_insertNone.mpr hi)))
  have amount := (Prod.mk.inj (Option.some.inj (accord.spot none none_mem_insertNone))).2
  have small : Accord g s k.c h z :=
    ⟨accord.dated, accord.head,
      fun i hi => accord.hit (some i) (some_mem_insertNone.mpr hi),
      fun i hi => accord.spot (some i) (some_mem_insertNone.mpr hi),
      fun _ hi _ hj eq => Option.some.inj (accord.inj (some_mem_insertNone.mpr hi)
        (some_mem_insertNone.mpr hj) eq)⟩
  refine ⟨h, z, ⟨small, accord.hit none none_mem_insertNone,
    neg_eq_iff_eq_neg.mp amount, fun i hi eq => ?_⟩, pit⟩
  cases accord.inj (some_mem_insertNone.mpr hi) none_mem_insertNone eq

/-! ## Wages on a fixed ask -/

section
variable {a : Atlas b} (c : a.Cell) (h : Ask b.page) (x : Chit b.page K)

/-- Stem spent by the given part. -/
abbrev item (p : Part) : Stem a :=
  (c, h.hit p, (h.hit p).cap x)

abbrev tab (p : Part) : Lot a := lot (item c h x p)

/-- Stem of the debt. -/
abbrev note (p : Part) : Stem a :=
  (c, h.hit p, -(h.hit p).cap x)

end

variable {h : Ask b.page} {p : Part} {x : Chit b.page K}

omit [Socket] in
lemma read_old (scene : Scene o) (ev : e.Valid b)
    (pit : Pit o e d c h.node) (fr : h.node ∈ hot e.j)
    (recpt : Receipt o.a c h p L)
    (sp : (e.showing o.toJar).Speaks d k) (old : ¬ Fresh e.j k.r) :
    Pays o.a k.c L k.r k.x := by
  have ec := (scene.age_unique ev sp.active pit.active).1
  rw [ec]
  refine recpt.other _ ?_ ?_ _ sp.visible
  · rw [← scene.pit_wing ev pit, ← ec]; exact speaks_present sp
  · intro eq; apply old; unfold Fresh; rw [eq]; exact fr

lemma Base.receipt (base : Base o e u cold) (scene : Scene o) (ev : e.Valid b)
    (pit : Pit o e d c h.node) (fr : h.node ∈ hot e.j)
    (recpt : Receipt o.a c h p L) :
    Rings b d L u :=
  base.ring scene ev fun _ sp _ old _ => read_old scene ev pit fr recpt sp old

omit [Size] [Socket] in
lemma same_amount (h : Ask m) (p : Part)
    {x y : Chit m K} (dx : h.node.Dated x) (dy : h.node.Dated y)
    (matchCap : ∀ q, q ≠ p → (h.hit q).cap x = (h.hit q).cap y) : x = y := by
  funext i
  by_cases hi : h.node.Live i
  · obtain ⟨q, ne, see⟩ := other ((tagAt h.node.date i).getD dims.stamp) p
    have sees : (h.hit q).Sees i := by
      refine ⟨hi, ?_⟩
      change held _ (tagAt h.node.date i)
      rw [part_hit]
      revert see
      cases tagAt h.node.date i with
      | none => intro; trivial
      | some => exact id
    have eq := congrFun (matchCap q ne) i
    simpa only [Ray.cap_at, ite_eq_left sees] using eq
  rw [dx i hi, dy i hi]

omit [Size] [Socket] in
private lemma align {a : Atlas b} {c c' : a.Cell} {h h' : Ask b.page}
    {x z : Chit b.page K} {s : Finset Part}
    (accord : Accord (tab c h x) s c' h' z) (two : 1 < #s) :
    h = h' ∧ c = c' := by
  have eq q (hq : q ∈ s) : h.hit q = h'.hit q := by
    have u : h.hit q = h'.hit (h.hit q).part := accord.hit q hq
    rwa [part_hit] at u
  obtain ⟨p, hp⟩ := card_pos.mp (zero_lt_one.trans two)
  obtain ⟨q, hq, ne⟩ := exists_mem_ne two p
  exact ⟨ask_unique ne (eq q hq) (eq p hp),
    (Prod.mk.inj (Option.some.inj (accord.spot p hp))).1⟩

omit [Socket] in
private lemma finish {h' z}
    (endgame : Completion (tab c h x) (univ.erase p) k h' z)
    (dated : h.node.Dated x) :
    h = h' ∧ k = note c h x p := by
  obtain ⟨rfl, ec⟩ := align endgame.toAccord (by
    rw [card_erase_of_mem (mem_univ _), card_part]; have := dims.big; omega)
  have ep : k.r.part = p := by
    by_contra ne
    exact endgame.omitted _ (mem_erase.mpr ⟨ne, mem_univ _⟩) (part_hit ..)
  have r : k.r = h.hit p := endgame.target.trans (congrArg h.hit ep)
  have ex : x = z := same_amount h p dated endgame.dated (fun q ne =>
    (Prod.mk.inj (Option.some.inj
      (endgame.spot q (mem_erase.mpr ⟨ne, mem_univ _⟩)))).2)
  exact ⟨rfl, stem_eq ec.symm r
    (show k.x = -(h.hit p).cap x by rw [endgame.amount, r, ex])⟩

omit [Size] [Socket] in
lemma spotted_tab {a : Atlas b} (c : a.Cell) (h : Ask b.page) (x : Chit b.page K) (s : Finset Part) :
    Spotted (tab c h x) s :=
  fun _ _ => Option.some_ne_none _

/-- Effect of a flash at a spoken output: stem is as expected,
in the pit, and hears a rule with exactly the required surcharge. -/
structure Credited (o : Office b) (e : Age) (u : Packet b.page) (v : ι → Packet b.page)
    (s : Finset ι) (d : SeatPoint) (k expected : Stem o.a) (ζ : K) : Prop where
  stem : k = expected
  pit : Pit o e d expected.c expected.r.node
  paid : ∃ L, Hearing u v s d L ∧ L k.code = coin o d.2.2 k.code + ζ*b.mz

private lemma credited [Wire] (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold)
    (sp : (e.showing o.toJar).Speaks d k)
    (pit : Pit o e d c h.node) (nc : h.node.kind ≠ .cut)
    (fr : h.node ∈ hot e.j)
    (eq : k = note c h x p)
    (ring : ∀ L, Receipt o.a c h p L → ∀ i ∈ s, Rings b d L (v i)) :
    Credited o e u v s d k (note c h x p) (x (h.node.date, .cash)) := by
  obtain ⟨L, recpt⟩ := receipt scene.banked h nc pit.active.slot.works p
  refine ⟨eq, pit, L, ⟨base.receipt scene ev pit fr recpt, ring L recpt⟩, ?_⟩
  rw [scene.coin_eq ev sp, eq, mul_comm _ b.mz]
  exact recpt.missing x

section
variable [Wire] {v : Part → Packet b.page}

/-- Missing leg on a fixed transaction. -/
lemma Flash.owed (flash : Flash o e u v (univ.erase p) d k.code)
    (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold)
    (dirs : Funded o e v (univ.erase p) (tab c h x))
    (nc : h.node.kind ≠ .cut)
    (dated : h.node.Dated x)
    (sp : (e.showing o.toJar).Speaks d k) (fr : Fresh e.j k.r) :
    Credited o e u v (univ.erase p) d k (note c h x p) (x (h.node.date, .cash)) := by
  have sz : #(univ.erase p) < dims.order := (card_erase_lt_of_mem (mem_univ _)).trans_eq card_part
  obtain ⟨_, _, complete⟩ := flash.missing scene ev base dirs sz.le sp fr
  obtain ⟨h', z, accord, pit⟩ := complete sz (spotted_tab _ _ _ _)
  obtain ⟨rfl, eq⟩ := finish accord dated
  rw [eq] at pit fr
  refine credited scene ev base sp pit nc fr eq (fun L recpt q hq => ?_)
  apply (dirs q hq).ring_zero scene ev
  intro k' sp' r spot
  have eq' : k' = item c h x q := spotted_only r spot
  subst k'
  exact recpt.hit q (mem_erase.mp hq).1 _ sp'.visible

omit [Wire] in
lemma Base.relax (u₀ : Base o e u cold) : Base o e u False := by
  refine ⟨u₀.tone, ?_⟩
  intro d l int ne
  rcases u₀.seats int ne with z | ⟨k, sp, eq, desk, old, _⟩
  · exact .inl z
  exact .inr ⟨k, sp, eq, desk, old, False.elim⟩

/-- Payment back into host from all primary legs of a fixed transaction. -/
lemma Flash.back (flash : Flash o e u v univ d l)
    (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold)
    (dirs : Funded o e v univ (tab c h x))
    (host : channel l ∈ Kin.host e.j) :
    Pit o e d c h.node := by
  obtain ⟨_, _, done⟩ := flash.full scene ev base.relax dirs card_part.le host False.elim
  obtain ⟨c', h', z, accord, pit⟩ := done (spotted_tab _ _ _ _)
  obtain ⟨rfl, rfl⟩ := align accord (by rw [card_part]; have := dims.big; omega)
  exact pit

end

/-! ## Debts -/

/-- A debt direction, always issued at the meeting, with its
cash surcharge. -/
structure Pawn (o : Office b) (e : Age) (c : o.a.Cell) (h : Ask b.page)
    (x : Chit b.page K) (p : Part) (f : Packet b.page) : Prop where
  issue : Issued o e (lot (note c h x p)) (x (h.node.date, .cash)) f
  pit {d : _} {l : _} : CartInt l → f.seats d l ≠ 0 → Pit o e d c h.node

variable {f : Packet b.page}

lemma Issued.vis {ζ} (hf : Issued o e (lot k) ζ f) : k.r.Visible k.x :=
  hf.valid.visible rfl

lemma Issued.ne {ζ} (hf : Issued o e (lot k) ζ f) : k.x ≠ 0 :=
  fun eq => hf.valid.head rfl (by rw [eq]; rfl)

lemma Pawn.ring (pawn : Pawn o e c h x p f)
    (scene : Scene o) (ev : e.Valid b)
    (recpt : Receipt o.a c h p L) :
    Rings b d L f := by
  apply pawn.issue.ring scene ev
  intro k _ r spot
  rw [spotted_only r spot, mul_comm _ b.mz]
  exact recpt.missing x

lemma Pawn.silent (pawn : Pawn o e c h x p f)
    (scene : Scene o) (ev : e.Valid b)
    (no : ¬ Pit o e d c h.node) :
    Rings b d L f :=
  rings pawn.issue.tone (pawn.issue.ret scene ev)
    (fun int ne close => (no (scene.pit_close ev (pawn.pit int ne) close)).elim)

lemma Flash.host_fault (flash : Flash o e u v s d l) (scene : Scene o) (ev : e.Valid b)
    (host : channel l ∈ Kin.host e.j)
    (hear : Hearing u v s d L)
    (old : ∀ (k : Stem o.a), (e.showing o.toJar).Speaks d k →
      ¬ Fresh e.j k.r → Pays o.a k.c L k.r k.x) : False := by
  apply flash.fault _ hear
  rcases flash.host_target scene ev host False.elim with z|⟨k, p, eq, g, _⟩
  · rw [z, map_zero, coin_zero]
  rw [eq, scene.coin_eq ev p]; exact old k p g

variable [Wire]

lemma Flash.pawn_mint (flash : Flash o e u (fun _ : Unit => f) univ d l)
    (base : Base o e u cold)
    (pawn : Pawn o e c h x p f) :
    Code.mint (hot e.j) l = Code.mint (hot e.j) (note c h x p).code := by
  let z := Code.mint (hot e.j) (note c h x p).code
  have q := flash.mint base.has_mint (fun _ => z) (fun _ _ => pawn.issue.has_mint rfl)
  simpa using q

lemma Flash.not_host (flash : Flash o e u (fun _ : Unit => f) univ d l)
    (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold)
    (pawn : Pawn o e c h x p f) :
    channel l ∉ Kin.host e.j := by
  intro host
  have zero := (flash.pawn_mint base pawn).symm.trans (flash.host_mint scene ev host)
  have z := congrArg Prod.fst zero
  exact Wire.law.mint_ne (hot_line _) pawn.issue.valid.fresh pawn.issue.vis pawn.issue.ne z

omit [Wire] [Socket] [Size] [Zoom] in
private lemma one_size (r : Ray m) : #({r} : Finset (Ray m)) < dims.order := by
  rw [card_singleton]
  have := dims.big
  omega

lemma Flash.redeem (flash : Flash o e u (fun _ : Unit => f) univ d k.code)
    (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold)
    (pawn : Pawn o e c h x p f)
    (sp : (e.showing o.toJar).Speaks d k) :
    Credited o e u (fun _ : Unit => f) univ d k (note c h x p) (x (h.node.date, .cash)) := by
  obtain ⟨r, z, _⟩ := Wire.law.mint_single (hot_line _) pawn.issue.valid.fresh
    pawn.issue.vis pawn.issue.ne sp.visible (flash.pawn_mint base pawn).symm
  have fr : Fresh e.j k.r := r ▸ pawn.issue.valid.fresh
  have nc : h.node.kind ≠ .cut := pawn.issue.uncut
  have pit : Pit o e d c h.node := by
    by_contra no
    have q := scene.quorum ev (one_size k.r) d
    apply flash.fault _ ⟨base.rate_ring scene ev q, fun _ _ => pawn.silent scene ev no⟩
    rw [scene.coin_eq ev sp]
    exact q.fresh scene ev (speaks_present sp) fr (by rw [← r]; exact nc) (mem_singleton_self _) sp.visible
  have ec := (scene.age_unique ev sp.active pit.active).1
  exact credited scene ev base sp pit nc pawn.issue.valid.fresh (stem_eq ec r.symm z.symm)
    (fun _ recpt _ _ => pawn.ring scene ev recpt)

lemma Flash.pair {w : Packet b.page}
    (flash : Flash o e u (fun i => bif i then f else w) univ d l)
    (scene : Scene o) (ev : e.Valid b)
    (base : Base o e u cold)
    (pawn : Pawn o e c h x p f)
    (pri : Issued o e (lot k) 0 w)
    (host : channel l ∈ Kin.host e.j) :
    Pit o e d c h.node ∧ k = item c h x p := by
  have pit : Pit o e d c h.node := by
    obtain ⟨c', desk⟩ := flash.desk scene ev base (by
      rintro (_|_) _
      · exact ⟨_, _, pri⟩
      · exact ⟨_, _, pawn.issue⟩)
    by_contra no
    have q := scene.quorum ev (one_size k.r) d
    refine flash.host_fault scene ev host ⟨base.rate_ring scene ev q, ?_⟩ ?_
    · rintro (_|_) _
      · exact pri.rate_ring scene ev q (mem_singleton_self _)
      exact pawn.silent scene ev no
    · intro k sp old
      have ec := scene.desk_unique ev desk (speaks_present sp)
      subst c'
      exact q desk (speaks_present sp) (fun fr => (old fr).elim) sp.visible
  have ec : k.c = c := by
    by_contra ne
    obtain ⟨L, recpt⟩ := receipt scene.banked h pawn.issue.uncut pit.active.slot.works p
    have fr : h.node ∈ hot e.j := pawn.issue.valid.fresh
    refine flash.host_fault scene ev host ⟨base.receipt scene ev pit fr recpt, ?_⟩
      (fun _ => read_old scene ev pit fr recpt)
    rintro (_|_) _
    · apply pri.ring scene ev
      intro k' sp r spot
      obtain rfl : k' = k := spotted_only r spot
      exact (ne (scene.age_unique ev sp.active pit.active).1).elim
    exact pawn.ring scene ev recpt
  have net := flash.mint base.has_mint
    (fun i => Code.mint (hot e.j) (bif i then (note c h x p).code else k.code)) (by
      rintro (_|_) _
      · exact pri.has_mint rfl
      exact pawn.issue.has_mint rfl)
  rw [flash.host_mint scene ev host, Fintype.sum_bool] at net
  have sign : (note c h x p).code = -(item c h x p).code := by
    change wire _ ((h.hit p).put (-_)) = _
    rw [map_neg, map_neg]
    rfl
  change 0 = Code.mint (hot e.j) (note c h x p).code + _ at net
  rw [sign, map_neg, eq_comm, neg_add_eq_zero] at net
  have vis : (h.hit p).Visible ((h.hit p).cap x) := (h.hit p).visible _
  obtain ⟨r, y, _⟩ := Wire.law.mint_single (hot_line _) pri.valid.fresh pri.vis pri.ne vis net.symm
  exact ⟨pit, stem_eq ec r y⟩

/-- With no background ray issuance there's no payment at a
negative leg of a feature edge when the payload has a nonzero
carry into an older ray. We only need it at zero background. -/
lemma Flash.no_carry {v : Part → Packet b.page}
    (flash : Flash o e u v (univ.erase p) d (note c h x p).code)
    (scene : Scene o) (ev : e.Valid b)
    (dirs : Funded o e v (univ.erase p) (tab c h x))
    (sp : (e.showing o.toJar).Speaks d (note c h x p))
    (ring : ∀ L, Rings b d L u)
    (head : x (h.node.date, .head) ≠ 0)
    (copy : h.copy? = some r) (given : r.cap x ≠ 0) : False := by
  obtain ⟨L, price⟩ := wire_costed_feature h x head copy given (o.a.lane c h.node.job)
    (fun q => o.a.coin c (h.hit q) ((h.hit q).cap x))
  have pos q : Pays o.a c L (h.hit q) ((h.hit q).cap x) := by
    rw [Pays, put_cap]; exact price q
  apply flash.fault L ⟨ring L, fun q hq => ?_⟩
  · rw [scene.coin_eq ev sp]
    change L (wire _ ((h.hit p).put (-_))) = o.a.coin c _ (-_)
    rw [map_neg, map_neg, map_neg, pos p]
    exact (neg_dotProduct ..).symm
  · apply (dirs q hq).ring_zero scene ev
    intro k _ r spot
    obtain rfl : k = item c h x q := spotted_only r spot
    exact pos q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse
