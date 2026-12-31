module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSession

/-!
# Currency assignments

For F.D9. Ward payments can be enforced when the axial charges on issue
are compatible with a linear functional on the E hard labels (the expected
behavior is then a symmetry). We prove criteria for such an assignment at
one aperture slot, and characterize the possible obstructions.

* `Record.toll_invoice`: an invoice at a non-cutting node (including a
  node in a cutting job that's not the cut itself), charges exactly the cash amount.
* `wire_costed` etc: also some global rank lemmas for small groups of issuers.
* `obstruction`: in the regimes of interest, failure of assignment implies
  that we see a full cash payment, involving every part of an edge. In
  particular there are at least order many distinct fresh rays involved.
  Here feasibility is purely linear, even when actual payers will also meet
  integrality or budget conditions.
* `orders`/`run`: apply this when fresh permissions come from a collection
  of primary lots, each possibly carrying an exact imprint. `Short.shape`:
  exact-order payments force a bijection with the lots, coherent in
  calendar cell; use `matched` if we know a minted sum of the exact
  imprints vanishes. `Short.peril`: if too many fragile shipments are
  involved, an immediate predecessor is involved too. Indeed, three
  parts on the payment are uniquely supplied, by fragile shipments.
  So it's a feature edge; take one of those parts and observe that any
  nonzero involvement must copy a nonzero amount onto that predecessor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place
open ZoomCalc Finset

variable [Request] [Design] [Forecast] [Zoom] {m : Menu} {b : Book}

namespace Engine.Kiln.Fuse

omit [Zoom] in
lemma wing_job {n : Node m} {r} (h : r ∈ n.wing) :
    r.node.job = n.job := by
  rcases h with e|⟨_, e⟩
  · rw [e]
  · cases n using Node.cases
    · cases e
    · cases e; rfl

end Engine.Kiln.Fuse

namespace Place.Atlas
variable [FrameTheory]
variable {r : G.Head.Roll b.page K} {s : Sprite b r} {o : Assay} {tests : List Touch.Test}
variable {a : Atlas b} {c : a.Cell}

private lemma axBar (ok : a.Record s o tests) (j : Job b.page) (z : K)
    {p} (hp : p ∈ a.window c) :
    a.bar c j z 0 (T.Glide.slide 0 (a.ax c) p) =
      a.bar c j z 0 p + a.ax c * unit b * z := by
  rw [bar, ok.meter.unroll _ _ hp, tram, div_self (ok.tariff.ax c).low.ne_zero,
    bar]
  rw [T.Glide.slide, Pi.add_apply]
  change _ * (_ + 1) = _
  rw [mul_add, mul_one]
  rw [add_right_inj]
  rw [Touch.Chart.frequency]
  change _ * (z * unit b * (a.lensAt c).C) = _
  rw [ax]
  ring

lemma Record.toll_invoice [Wire] (ok : a.Record s o tests)
    (h : Ask b.page) (nw : h.node.kind ≠ .cut)
    (works : a.works c h.node.job) (x : Chit b.page K) :
    a.toll c (h.invoice x) = b.mz * x (h.node.date, .cash) := by
  have wi := Wire.law.invoice_in h x
  have van := Wire.law.rect_invoice h x
  have own : (h.invoice x).Owned h.node.job :=
    fun _ k => Engine.Kiln.Fuse.wing_job (wi _ k)
  have cp : Slate.copy (h.invoice x) = 0 := by
    rw [Wire.law.wing_copy wi (z := 0) (fun _ g => (g rfl).elim) (by rw [van, map_zero]) nw,
      map_zero]
  have th := (ok.change works own).copy_free cp 0
  have TZ (q) : a.theme c 0 0 q = 0 := by simp [theme, note]
  simp only [van, TZ, zero_add, Wire.law.cash_invoice] at th
  let p := Glass.center (a.y c)
  have hp : p ∈ a.window c := ⟨.zero, (sub_self (a.y c)).symm ▸ Price.zero⟩
  have sl := ((ok.receipt works).ticket own).slide 0 hp 0 (a.ax c)
  rw [zero_mul, add_zero, th, th p, axBar ok _ _ hp, add_right_inj] at sl
  exact mul_left_cancel₀ (mul_ne_zero (ok.tariff.ax c).low.ne_zero
    (div_ne_zero ok.tariff.unit_low.ne_zero (by norm_num))) sl.symm

end Place.Atlas

namespace Engine.Kiln.Fuse

open scoped Classical

/-! ## Rank -/

omit [Request] [Design] [Forecast] in
private lemma factor {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (f : U →ₗ[K] V) (g : U →ₗ[K] W)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ L : V →ₗ[K] W, ∀ x, L (f x) = g x := by
  obtain ⟨k, hk⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨L, hL⟩ := (g.comp k).exists_extend
  refine ⟨L, fun x => ?_⟩
  let t := f.rangeRestrict x
  have e : f (k t) = f x := congrArg Subtype.val (LinearMap.congr_fun hk t)
  have gk : g (k t) = g x :=
    sub_eq_zero.mp (by rw [← map_sub]; exact h _ (by rw [map_sub, e, sub_self]))
  exact (LinearMap.congr_fun hL t).trans gk

omit [Zoom] in
lemma part_hit (h : Ask m) (p : Part) : (h.hit p).part = p :=
  dims.part_hit h.edge p

lemma cap_head (r : Ray m) (x : Chit m K) :
    r.cap x (r.node.date, .head) = x (r.node.date, .head) := by
  rw [Ray.cap_at, ite_eq_left]; exact ⟨le_rfl, trivial⟩

lemma cap_cash (r : Ray m) (x : Chit m K) :
    r.cap x (r.node.date, .cash) = x (r.node.date, .cash) := by
  rw [Ray.cap_at, ite_eq_left]; exact ⟨le_rfl, trivial⟩

omit [Forecast] [Zoom] in
lemma card_part : #(univ : Finset Part) = dims.order :=
  card_univ.trans (ZMod.card _)

lemma mint_of (u : Set (Node m)) (y : Slate m K) {r} (hr : r.node ∈ u) :
    Slate.mint u y r = y r := ite_eq_left hr

/-- Net minting test, allowing one hole (a part whose issuer needn't have
a head letter). At most one issuer per part. Then either they all face
nothing or this is a full coherent transaction. -/
lemma clear_or [Wire] {u : Set (Node m)} (hu : Hotline u)
    {ι : Type} (t : Finset ι) (r : ι → Ray m) (x : ι → Chit m K) (hole : Part)
    (part : Set.InjOn (fun i => (r i).part) t)
    (hot : ∀ i ∈ t, (r i).node ∈ u)
    (head : ∀ i ∈ t, (r i).cap (x i) ≠ 0 → (r i).part ≠ hole →
      x i ((r i).node.date, .head) ≠ 0)
    (zero : Slate.mint u (rect (∑ i ∈ t, (r i).put (x i))) = 0) :
    (∀ i ∈ t, (r i).cap (x i) = 0) ∨
    ∃ (h : Ask m) (z : Chit m K), h.node ∈ u ∧ h.node.Dated z ∧
      z (h.node.date, .head) ≠ 0 ∧
      ∀ p, ∃ i ∈ t, r i = h.hit p ∧ (r i).cap (x i) = (r i).cap z := by
  let y := ∑ i ∈ t, (r i).put (x i)
  let Y := Slate.mint u y
  have one {i} (hi : i ∈ t) : Y (r i) = (r i).cap (x i) := by
    unfold Y
    rw [mint_of _ _ (hot _ hi)]
    unfold y; rw [Finset.sum_apply, sum_eq_single_of_mem i hi, Ray.put_apply, ite_eq_left rfl]
    intro j hj ne
    rw [Ray.put_apply, ite_eq_right]
    exact fun e => ne (part hj hi (congrArg Ray.part e.symm))
  by_cases h0 : Y = 0
  · exact .inl (fun i hi => by rw [← one hi, h0]; rfl)
  right
  have reaches {v} (ne : Y v ≠ 0) : ∃ i ∈ t, r i = v := by
    by_contra! no
    have ky : y v = 0 := by
      unfold y; rw [Finset.sum_apply]
      exact sum_eq_zero fun i hi => by rw [Ray.put_apply, ite_eq_right (no i hi).symm]
    apply ne
    exact ite_eq_right_iff.mpr (fun _ => ky)
  have sz : #{v | Y v ≠ 0} ≤ dims.order + 3 := calc
    _ ≤ #(t.image r) := card_le_card (fun v hv => mem_image.mpr (reaches (mem_filter.mp hv).2))
    _ ≤ #t := card_image_le
    _ ≤ #(univ : Finset Part) := card_le_card_of_injOn _ (fun _ _ => mem_univ _) part
    _ ≤ _ := by rw [card_part]; exact Nat.le_add_right ..
  obtain ⟨h, z, hot, d, inv, -⟩ := Wire.law.mint_invoice hu zero h0 sz
  change Y = _ at inv
  have nz : z ≠ 0 := by rintro rfl; rw [map_zero, map_zero] at inv; contradiction
  have center (p) : Y (h.hit p) = h.invoice z (h.hit p) := by
    rw [inv]; exact mint_of _ _ hot
  have hd (p) : Y (h.hit p) (h.node.date, .head) = z (h.node.date, .head) := by
    rw [center, Wire.law.invoice_hit]
    exact cap_head _ _
  have zh : z (h.node.date, .head) ≠ 0 := by
    obtain ⟨p, hp, ne⟩ := exists_mem_ne (s := {p | h.invoice z (h.hit p) ≠ 0})
      ((by have := dims.base_bound; have := dims.big; omega :
        1 < dims.order - dims.base).trans_le (Wire.law.invoice_not_small d nz)) hole
    have yp : Y (h.hit p) ≠ 0 := by rw [center]; exact (mem_filter.mp hp).2
    obtain ⟨i, hi, e⟩ := reaches yp
    rw [← hd p, ← e, one hi, show h.node = (r i).node by rw [e]; rfl, cap_head]
    exact head i hi (by rw [← one hi, e]; exact yp) (by rw [e, part_hit]; exact ne)
  refine ⟨h, z, hot, d, zh, fun p => ?_⟩
  obtain ⟨i, hi, e⟩ := reaches (v := h.hit p)
    (fun g => zh (by rw [← hd p, g]; rfl))
  exact ⟨i, hi, e, by rw [← one hi, e, center, Wire.law.invoice_hit]⟩

section

omit [Request] [Design] [Forecast] in
private lemma values {U V ι : Type} [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V]
    (s : Finset ι) (u : ι → U) (v : ι → V)
    (h : ∀ x : ι → K, ∑ i ∈ s, x i • u i = 0 → ∀ i ∈ s, x i = 0) :
    ∃ L : U →ₗ[K] V, ∀ i ∈ s, L (u i) = v i := by
  let f : (ι → K) →ₗ[K] U :=
    { toFun := fun x => ∑ i ∈ s, x i • u i
      map_add' := by simp [add_smul, sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum, mul_smul] }
  let g : (ι → K) →ₗ[K] V :=
    { toFun := fun x => ∑ i ∈ s, x i • v i
      map_add' := by simp [add_smul, sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum, mul_smul] }
  obtain ⟨L, hL⟩ := factor f g (fun x e => sum_eq_zero fun i hi => by
    rw [h x e i hi, zero_smul])
  refine ⟨L, fun i hi => ?_⟩
  simpa [f, g, Pi.single_apply, ite_smul, hi] using hL (Pi.single i 1)

private lemma heads [Wire] {s : Finset Part}
    (r : Part → Ray m) (x : Part → Chit m K)
    (part : ∀ p ∈ s, (r p).part = p)
    (head : ∀ p ∈ s, x p ((r p).node.date, .head) ≠ 0)
    (k w : Part → K)
    (eq : ∑ i ∈ s, w i • wire (k i) ((r i).put (x i)) = 0) :
    (∀ i ∈ s, w i = 0) ∨
    ∃ z : Chit m K, ∀ i, i ∈ s ∧
      w i * x i ((r i).node.date, .head) = z ((r i).node.date, .head) := by
  let p := dims.mate
  let u : Set (Node m) := Set.univ
  have hu : Hotline u := fun _ _ _ _ _ => True.intro
  let y p := w p • x p
  have hy (i) (hi : i ∈ s) (nz : (r i).cap (y i) ≠ 0) (_ : (r i).part ≠ p) :
      y i ((r i).node.date, .head) ≠ 0 := by
    refine mul_ne_zero ?_ (head i hi)
    intro e; apply nz; unfold y; rw [e, zero_smul, map_zero]
  have z : rect (∑ i ∈ s, (r i).put (y i)) = 0 := by
    have a := congrArg Prod.fst eq
    rw [Prod.fst_sum] at a
    simp only [map_sum, y, Ray.put_smul, map_smul]; exact a
  rcases clear_or hu s r y p (fun _ hi _ hj e => by rw [← part _ hi, ← part _ hj]; exact e)
      (fun _ _ => True.intro) hy (by rw [z, map_zero]) with zero | ⟨a, y', _, _, _, all⟩
  · left
    intro i hi
    have az := congrFun (zero i hi) ((r i).node.date, .head)
    rw [cap_head] at az
    exact (mul_eq_zero.mp az).resolve_right (head i hi)
  right
  refine ⟨y', fun j => ?_⟩
  obtain ⟨i, hi, e, q⟩ := all j
  have : i = j := by rw [← part i hi, e, part_hit]
  subst i
  refine ⟨hi, ?_⟩
  have test := congrFun q ((r j).node.date, .head)
  rwa [cap_head, cap_head] at test

/-- Any proper collection, one head-bearing lot per part, can be priced
arbitrarily. Even with arbitrary lanes. -/
lemma wire_costed [Wire] {s : Finset Part} (proper : sᶜ.Nonempty)
    (r : Part → Ray m) (x : Part → Chit m K)
    (part : ∀ p ∈ s, (r p).part = p)
    (head : ∀ p ∈ s, x p ((r p).node.date, .head) ≠ 0)
    (k : Part → K) {V : Type} [AddCommGroup V] [Module K V] (v : Part → V) :
    ∃ L : Code m K →ₗ[K] V, ∀ p ∈ s, L (wire (k p) ((r p).put (x p))) = v p := by
  apply values
  intro w eq
  obtain ⟨p, hp⟩ := proper
  rcases heads r x part head k w eq with zero|⟨_, all⟩
  · exact zero
  exact (mem_compl.mp hp (all p).1).elim

/-- In the special case with a nonzero carry we can even price
all parts arbitrarily (for a fixed payload). -/
lemma wire_costed_feature [Wire] (h : Ask m) (x : Chit m K) (head : x (h.node.date, .head) ≠ 0)
    {r} (copy : h.copy? = some r) (given : r.cap x ≠ 0)
    (k : K) {V : Type} [AddCommGroup V] [Module K V] (v : Part → V) :
    ∃ L : Code m K →ₗ[K] V, ∀ p, L (wire k ((h.hit p).put x)) = v p := by
  have total : ∑ p, wire k ((h.hit p).put x) ≠ 0 := by
    have eq : wire k (h.invoice x) = 0 := wire_eq_zero.mpr (Wire.law.rect_invoice ..)
    rw [Ask.invoice_eq, map_sub, map_sum, Ask.carry, copy, sub_eq_zero] at eq
    rw [eq]
    intro z
    apply given
    have rect := wire_eq_zero.mp z
    have in_two : (r.put x).In {r, r} := by
      intro s ne
      by_contra hs
      exact ne (by rw [Ray.put_apply, ite_eq_right]; intro e; exact hs (.inl e))
    have zero := congrFun (Wire.law.cross_zero in_two rect) r
    rwa [Ray.put_apply, ite_eq_left rfl] at zero
  suffices ∃ L : Code m K →ₗ[K] V, ∀ p ∈ univ, L (wire k ((h.hit p).put x)) = v p by
    obtain ⟨L, g⟩ := this
    exact ⟨L, fun p => g p (mem_univ _)⟩
  apply values
  intro w eq
  rcases heads h.hit (fun _ => x) (fun _ _ => part_hit ..) (fun _ _ => head)
      (fun _ => k) w eq with zero|⟨_, scalar⟩
  · exact zero
  intro p _
  have net : w p • ∑ q, wire k ((h.hit q).put x) = 0 := by
    rw [Finset.smul_sum]
    exact (sum_congr rfl fun q _ =>
      congrArg (· • wire k ((h.hit q).put x))
        (mul_right_cancel₀ head ((scalar p).2.trans (scalar q).2.symm))).trans eq
  exact (smul_eq_zero.mp net).resolve_right total

end

/-! ## Markets

Raw currency (computational axial rate). Thus one cash unit trades at mz.
Always ask on *visible* chits. Only concerned with linear (not budget)
compatibility.
-/

/-- Linear spaces of chits; only visible ones are used. -/
abbrev Credit (m : Menu) := Ray m → Submodule K (Chit m K)

/-- A ray is current or future. -/
def hot (j : ℕ) : Set (Node m) := {n | j ≤ n.date.val}
def Fresh (j : ℕ) (r : Ray m) : Prop := r.node ∈ hot j

omit [Zoom] in
lemma hot_line (j : ℕ) : Hotline (hot (m := m) j) :=
  fun _ _ hn _ e => Nat.le_trans hn (Fin.le_def.mp e.le)

/-- Acceptable footprint of issuers: crossing or a fresh meeting. We
allow dropping unused rays, e.g., older meetings before the crop don't
matter if there isn't incumbent issuance there. -/
def Chamber (j : ℕ) (s : Set (Ray m)) : Prop :=
  (∃ r r', s ⊆ {r, r'}) ∨ ∃ (n : Node m), n ∈ hot j ∧ n.kind ≠ .cut ∧ s ⊆ n.wing

omit [Zoom] in
lemma Chamber.mono {j} {s t : Set (Ray m)} (h : Chamber j s) (le : t ⊆ s) :
    Chamber j t := by
  rcases h with ⟨r, r', sub⟩|⟨n, hn, kn, sub⟩
  · exact .inl ⟨r, r', le.trans sub⟩
  · exact .inr ⟨n, hn, kn, le.trans sub⟩

variable (a : Atlas b) (c : a.Cell)

/-- One ticket priced right. -/
def Pays (L : Code b.page K →ₗ[K] K) (r : Ray b.page) (x : Chit b.page K) : Prop :=
  L (wire (a.lane c r.node.job) (r.put x)) = a.coin c r x

/-- A simultaneous assignment exists. -/
def Market (C : Credit b.page) : Prop :=
  ∃ L, ∀ ⦃r x⦄, r.Visible x → x ∈ C r → Pays a c L r x

def tollMap : Slate b.page K →ₗ[K] K where
  toFun := a.toll c
  map_add' := by
    intros
    simp only [Atlas.toll, Atlas.coin, Pi.add_apply, add_dotProduct, sum_add_distrib]
  map_smul' := by
    intros
    simp only [Atlas.toll, Atlas.coin, Pi.smul_apply, smul_dotProduct,
      RingHom.id_apply, Finset.smul_sum]

lemma toll_put (r : Ray b.page) (x : Chit b.page K) :
    tollMap a c (r.put x) = a.coin c r (r.cap x) := by
  unfold tollMap
  change ∑ s, a.coin c s ((r.put x) s) = _
  rw [sum_eq_single_of_mem r (mem_univ _), Ray.put_apply, ite_eq_left rfl]
  intro s _ ne
  rw [Ray.put_apply, ite_eq_right ne, Atlas.coin, zero_dotProduct]

variable {a c}

private lemma fault {C : Credit b.page} (bad : ¬ Market a c C) :
    ∃ y : Slate b.page K, rect y = 0 ∧ tollMap a c y ≠ 0 ∧ ∀ r, y r ∈ C r := by
  let P := Submodule.pi Set.univ C
  by_contra! no
  obtain ⟨L, ok⟩ := factor (rect.comp P.subtype) ((tollMap a c).comp P.subtype) (by
    intro y ky
    by_contra nz
    obtain ⟨r, ne⟩ := no y ky nz
    exact ne (y.property r (Set.mem_univ _)))
  apply bad
  refine ⟨L.comp (LinearMap.fst ..), fun {r x} v mem => ?_⟩
  have y : r.put x ∈ P := by
    intro s _
    rw [Ray.put_apply]
    split
    · subst s; rwa [v.eq]
    · exact Submodule.zero_mem _
  rw [Pays, ← v.eq]
  -- restore the input of put
  rw [← toll_put, v.eq]
  exact ok ⟨_, y⟩

def atRisk (C : Credit m) : Set (Ray m) :=
  {r | ∃ x, x ∈ C r ∧ x ≠ 0}

/-- A fault on one edge. -/
structure Short (j : ℕ) (C : Credit m) (h : Ask m) (x : Chit m K) : Prop where
  fresh : h.node ∈ hot j
  kind : h.node.kind ≠ .cut
  due : x (h.node.date, .cash) ≠ 0
  dated : h.node.Dated x
  issued (r) : h.invoice x r ∈ C r

namespace Short
variable {j : ℕ} {C : Credit m} {h : Ask m} {x : Chit m K} (k : Short j C h x)

include k
lemma ne (p : Part) : (h.hit p).cap x ≠ 0 :=
  fun e => k.due ((cap_cash (h.hit p) x).symm.trans (congrFun e _))

lemma cap [Wire] (p : Part) : (h.hit p).cap x ∈ C (h.hit p) :=
  Wire.law.invoice_hit h x p ▸ k.issued _

lemma risk [Wire] (p : Part) : h.hit p ∈ atRisk C := ⟨_, k.cap p, k.ne p⟩

end Short

/-- Portion of credentials used here. -/
structure Banked (a : Atlas b) : Prop where
  mz : b.mz ≠ 0
  charge {c : a.Cell} (h : Ask b.page) (nw : h.node.kind ≠ .cut)
    (works : a.works c h.node.job) (x : Chit b.page K) :
    tollMap a c (h.invoice x) = b.mz * x (h.node.date, .cash)

lemma Banked.mk_of [Wire] [FrameTheory]
    {r : G.Head.Roll b.page K} {s : Sprite b r} {o : Assay} {tests : List Touch.Test}
    (ok : a.Record s o tests) : Banked a :=
  ⟨ok.tariff.mz.ne_zero, ok.toll_invoice⟩

def Roster (j : ℕ) (C : Credit m) (fresh : Finset (Ray m)) : Prop :=
  ∀ r ∈ atRisk C, Fresh j r → r ∈ fresh

section

variable [Wire] (ok : Banked a) {j : ℕ} {C : Credit b.page} {fresh : Finset (Ray b.page)}

include ok

/-- Failure of assignment forces a full invoice. -/
lemma obstruction (works : ∀ r ∈ atRisk C, a.works c r.node.job)
    (chamber : Chamber j (atRisk C)) (covers : Roster j C fresh)
    (size : #fresh ≤ dims.order + 3) (bad : ¬ Market a c C) :
    ∃ h x, Short j C h x := by
  obtain ⟨y, zero, due, risk⟩ := fault bad
  have yr : y.In (atRisk C) := fun r ne => ⟨_, risk r, ne⟩
  have nz : y ≠ 0 := fun e => due (by rw [e, map_zero])
  rcases chamber with ⟨r, r', sub⟩|⟨n, hn, kn, sub⟩
  · exact (nz (Wire.law.cross_zero (fun v ne => sub (yr v ne)) zero)).elim
  have why : a.works c n.job := by
    have : ∃ r, y r ≠ 0 := by
      by_contra! no
      exact nz (funext no)
    obtain ⟨r, ne⟩ := this
    rw [← wing_job (sub (yr r ne))]
    exact works r (yr r ne)
  have wi : y.In n.wing := fun v ne => sub (yr v ne)
  obtain ⟨h, x, rfl, d, rfl, -⟩ := Wire.law.wing_invoice wi zero (by
    refine le_trans (card_le_card_of_injOn n.ray ?_ ?_) size
    · intro i hi; exact covers _ (yr _ (mem_filter.mp hi).2) hn
    · intro _ _ _ _ e; cases e; rfl)
  rw [ok.charge h kn why] at due
  exact ⟨h, x, hn, kn, right_ne_zero_of_mul due, d, risk⟩

lemma fund_small (works : ∀ r ∈ atRisk C, a.works c r.node.job)
    (chamber : Chamber j (atRisk C)) (covers : Roster j C fresh)
    (size : #fresh < dims.order) : Market a c C := by
  by_contra bad
  obtain ⟨h, x, k⟩ := obstruction ok works chamber covers
    (size.le.trans (Nat.le_add_right ..)) bad
  apply (not_le_of_gt size)
  rw [← card_part]
  exact card_le_card_of_injOn h.hit (fun p _ => covers _ (k.risk p) k.fresh)
    (fun p _ q _ e => by rw [← part_hit h p, e, part_hit])

end

lemma assign_small [Wire] (ok : Banked a) {j : ℕ} {s : Set (Ray b.page)}
    (works : ∀ r ∈ s, a.works c r.node.job)
    (chamber : Chamber j s)
    {fresh : Finset (Ray b.page)} (covers : ∀ r ∈ s, Fresh j r → r ∈ fresh)
    (size : #fresh < dims.order) :
    ∃ L, ∀ r ∈ s, ∀ x, r.Visible x → Pays a c L r x := by
  let C : Credit b.page := fun r => if r ∈ s then ⊤ else ⊥
  have sub : atRisk C ⊆ s := by
    rintro r ⟨x, hx, ne⟩
    contrapose! hx
    simp [C, hx, ne]
  obtain ⟨L, hL⟩ := fund_small ok (fun _ h => works _ (sub h)) (chamber.mono sub)
    (fun _ h => covers _ (sub h)) size
  exact ⟨L, fun _ h _ v => hL v (by simp [C, h])⟩

/-! ## Missing-leg assignments

For the currency of the fee whose inputs are all but one of the new
parts on the edge. -/

/-- Unit mismatch rule. Expressed on *negative* payloads for reading
the emitted wave. -/
structure Receipt (a : Atlas b) (c : a.Cell) (h : Ask b.page) (p : Part)
    (L : Code b.page K →ₗ[K] K) : Prop where
  other (r) : r ∈ h.node.wing → r.node ≠ h.node →
    ∀ x, r.Visible x → Pays a c L r x
  hit (q) : q ≠ p → ∀ x, (h.hit q).Visible x → Pays a c L (h.hit q) x
  missing (x) :
    let r := h.hit p
    let z := -r.cap x
    L (wire (a.lane c r.node.job) (r.put z)) =
      a.coin c r z + b.mz * x (h.node.date, .cash)

omit [Zoom] in
lemma prev_copied {h : Ask m} {r} (e : h.copy? = some r) : ∃ b, h.node.prev? = some (r, b) := by
  unfold Ask.copy? at e
  split at e
  · revert e
    cases h.node.prev? with
    | none => intro e; cases e
    | some t => intro e; cases e; exact ⟨t.2, rfl⟩
  · contradiction

lemma put_cap (r : Ray m) (x : Chit m K) : r.put (r.cap x) = r.put x := by
  funext s; rw [Ray.put_apply, Ray.put_apply, (r.visible x).eq]

lemma receipt [Wire] (ok : Banked a) (h : Ask b.page) (nw : h.node.kind ≠ .cut)
    (works : a.works c h.node.job) (p : Part) :
    ∃ L, Receipt a c h p L := by
  let s := {r : Ray b.page | (∃ b, h.node.prev? = some (r, b)) ∨ ∃ q, q ≠ p ∧ r = h.hit q}
  have wing : s ⊆ h.node.wing := by
    rintro r (ph|⟨_, _, rfl⟩)
    · exact .inr ph
    · exact .inl rfl
  have ch : Chamber h.node.date.val s := .inr ⟨_, Nat.le_refl _, nw, wing⟩
  let t := (univ.erase p).image h.hit
  have size : #t < dims.order := by
    rw [← card_part]
    exact card_image_le.trans_lt (card_erase_lt_of_mem (mem_univ p))
  have covers : ∀ r ∈ s, Fresh h.node.date.val r → r ∈ t := by
    rintro r (⟨_, ph⟩ | ⟨q, ne, rfl⟩) fr
    · exact (not_le.mpr (Fin.lt_def.mp (Node.prior_lt ph)) fr).elim
    exact mem_image_of_mem _ (mem_erase.mpr ⟨ne, mem_univ _⟩)
  obtain ⟨L, hL⟩ := assign_small ok (c := c)
    (fun _ hr => by rw [wing_job (wing hr)]; exact works) ch covers size
  refine ⟨L, ?_, ?_, ?_⟩
  · intro r wh ne
    exact hL _ (.inl (wh.resolve_left ne))
  · intro q ne; exact hL _ (.inr ⟨q, ne, rfl⟩)
  intro x r z
  let w := wire (m := b.page) (a.lane c h.node.job)
  let D := tollMap a c - L.comp w
  have net : D (h.invoice x) = b.mz * x (h.node.date, .cash) := by
    have e : w (h.invoice x) = 0 := wire_eq_zero.mpr (Wire.law.rect_invoice h x)
    rw [LinearMap.sub_apply, LinearMap.comp_apply, e, map_zero, sub_zero]
    exact ok.charge h nw works x
  have zero (v) (hv : v ∈ s) : D (v.put x) = 0 := by
    have p := hL v hv (v.cap x) (v.visible x)
    rw [Pays, wing_job (wing hv), put_cap] at p
    exact sub_eq_zero.mpr ((toll_put ..).trans p.symm)
  have carry : D (h.carry x) = 0 := by
    rw [Ask.carry]
    cases e : h.copy? with
    | none => exact map_zero _
    | some v => exact zero v (.inl (prev_copied e))
  rw [Ask.invoice_eq, map_sub, map_sum, sum_eq_single_of_mem p (mem_univ _), carry, sub_zero] at net
  · rw [← net, LinearMap.sub_apply, LinearMap.comp_apply, toll_put]
    have coin : a.coin c r z = -a.coin c r (r.cap x) := neg_dotProduct ..
    rw [coin]
    unfold z
    rw [map_neg, put_cap, map_neg, map_neg]
    change -L (w (r.put x)) = _ + (a.coin c r (r.cap x) - L (w (r.put x)))
    abel
  · intro q _ ne; exact zero _ (.inr ⟨q, ne, rfl⟩)

/-! ## Primary lots -/

/-- Description of a direction as using a particular fresh ray.
Sometimes a particular cell and visible chit with nonzero head;
none allows a residual direction with no control on the digits. -/
structure Lot (a : Atlas b) where
  r : Ray b.page
  spot : Option (a.Cell × Chit b.page K)

namespace Lot

variable (g : Lot a)

/-- Exposed to a lower price allowance. Locations on a feature edge
targeting an immediate predecessor, carrying something visible there. -/
def Peril : Prop :=
  g.r.Fragile ∧ ∃ c x, g.spot = some (c, x) ∧
    ∀ r arm, g.r.node.prev? = some (r, arm) → r.cap x ≠ 0

structure Valid (j : ℕ) : Prop where
  fresh : Fresh j g.r
  visible {c x} : g.spot = some (c, x) → g.r.Visible x
  head {c x} : g.spot = some (c, x) → x (g.r.node.date, .head) ≠ 0

def Here (c : a.Cell) : Prop :=
  ∀ ⦃c' : a.Cell⦄ ⦃x⦄, g.spot = some (c', x) → c' = c

end Lot

variable {ι : Type}

section
variable (j : ℕ) (g : ι → Lot a) (s : Finset ι)
  (c : a.Cell) (rays : Set (Ray b.page))

/-- Orders to consider. On old rays all chits. On fresh rays, lot chits
or residuals, with any specified cell matching. -/
structure Open (r : Ray b.page) (x : Chit b.page K) : Prop where
  ray : r ∈ rays
  localLot : Fresh j r → ∃ i ∈ s, (g i).r = r ∧
    ((g i).spot = none ∨ (g i).spot = some (c, x))

def orders : Credit b.page :=
  fun r => Submodule.span K {x | Open j g s c rays r x}

lemma Open.mem {r} {x} (h : Open j g s c rays r x) :
    x ∈ orders j g s c rays r := Submodule.subset_span h

lemma of_risk {r} (h : r ∈ atRisk (orders j g s c rays)) :
    ∃ x, Open j g s c rays r x := by
  by_contra! no
  have e : orders j g s c rays r ≤ ⊥ := Submodule.span_le.mpr fun x hx => (no x hx).elim
  obtain ⟨x, m, n⟩ := h
  exact n (e m)

lemma risk_sub : atRisk (orders j g s c rays) ⊆ rays :=
  fun _ h => (of_risk _ _ _ _ _ h).choose_spec.ray

lemma risk_lot {r} (h : r ∈ atRisk (orders j g s c rays)) (fr : Fresh j r) :
    ∃ i ∈ s, (g i).r = r ∧ (g i).Here c := by
  obtain ⟨_, w⟩ := of_risk _ _ _ _ _ h
  obtain ⟨i, m, e, l⟩ := w.localLot fr
  refine ⟨i, m, e, fun _ _ o => ?_⟩
  rw [o] at l; rcases l with l|l
  · cases l
  cases l; rfl

lemma order_line {r} (fr : Fresh j r) {i}
    (alone : ∀ k ∈ s, (g k).r = r → k = i)
    {c' x} (spot : (g i).spot = some (c', x)) :
    orders j g s c rays r ≤ Submodule.span K {x} := by
  apply Submodule.span_le.mpr
  rintro x' ⟨_, t⟩
  obtain ⟨k, m, e, l⟩ := t fr
  rw [alone k m e, spot] at l
  rcases l with l|l
  · cases l
  cases l
  exact Submodule.subset_span (Set.mem_singleton _)

variable [Wire]

lemma run (ok : Banked a) (works : ∀ r ∈ rays, a.works c r.node.job)
    (chamber : Chamber j rays)
    (size : #s ≤ dims.order + 3)
    (bad : ¬ Market a c (orders j g s c rays)) :
    ∃ h x, Short j (orders j g s c rays) h x := by
  have sub := risk_sub j g s c rays
  let fresh := s.image (fun i => (g i).r)
  apply obstruction ok (fun _ h => works _ (sub h)) (chamber.mono sub)
    (fresh := fresh) _ (card_image_le.trans size) bad
  intro r risk fr
  obtain ⟨i, m, e, _⟩ := risk_lot _ _ _ _ _ risk fr
  exact mem_image.mpr ⟨i, m, e⟩

end

section Combinatorics

variable {B : Type} [Fintype B] {s : Finset ι} (f : ι → B) (q : B → ι)

omit [Request] [Design] [Forecast] [Zoom] in
/-- Lose at most two indices to redundancy. -/
private lemma keep_three
    (right : ∀ p, q p ∈ s ∧ f (q p) = p)
    (size : #s ≤ Fintype.card B + 1)
    (t : Finset ι) (sub : t ⊆ s) (big : 5 ≤ #t) :
    ∃ u : Finset B, 3 ≤ #u ∧ ∀ p ∈ u, q p ∈ t ∧ ∀ i ∈ s, f i = p → i = q p := by
  let good := univ.image q
  have inj : Function.Injective q := fun p p' e =>
    (right p).2.symm.trans ((congrArg f e).trans (right p').2)
  have n : #good = Fintype.card B := (card_image_of_injective _ inj).trans card_univ
  have gs : good ⊆ s := by
    intro i h; obtain ⟨_, _, rfl⟩ := mem_image.mp h; exact (right _).1
  let bad := s \ good
  have b0 : #bad ≤ 1 := by rw [card_sdiff_of_subset gs, n]; omega
  let v := univ.filter fun p => q p ∈ t
  have cover : t ⊆ bad ∪ v.image q := by
    intro i h
    by_cases g : i ∈ good
    · obtain ⟨p, _, rfl⟩ := mem_image.mp g
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨sub h, g⟩)
  refine ⟨v \ bad.image f, ?_, ?_⟩
  · have : #t ≤ #bad + #v :=
      (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
    have k : #(bad.image f) ≤ #bad := card_image_le
    have := le_card_sdiff (bad.image f) v
    omega
  · intro p hp
    obtain ⟨g, b⟩ := mem_sdiff.mp hp
    refine ⟨(mem_filter.mp g).2, fun i h e => ?_⟩
    have gi : i ∈ good := by
      by_contra ng
      exact b (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨h, ng⟩, e⟩)
    obtain ⟨p', _, rfl⟩ := mem_image.mp gi
    exact congrArg q ((right p').2.symm.trans e)

end Combinatorics

omit [Request] [Design] [Forecast] [Zoom] in
private lemma few_features (d : Dim) (k : Kind) :
    ∃ s : Finset (d.Edge k), #s ≤ 2 ∧ ∀ e, d.Feature e → e ∈ s := by
  by_cases ek : k = .pair
  · subst k
    refine ⟨univ.image Sum.inr, card_image_le.trans ?_, fun e f => ?_⟩
    · simp
    · obtain ⟨b, rfl⟩ := d.feature_pair.mp f; exact mem_image_of_mem _ (mem_univ _)
  exact ⟨∅, by simp, fun _ f => (ek (d.feature_kind f)).elim⟩

omit [Zoom] in
lemma feature_of_three (h : Ask m) (u : Finset Part) (big : 3 ≤ #u)
    (fr : ∀ p ∈ u, (h.hit p).Fragile) :
    dims.Feature h.edge := by
  obtain ⟨s, few, all⟩ := few_features dims h.node.kind
  have pick (p) (hp : p ∈ u) : ∃ e, dims.Feature (k := h.node.kind) e ∧
      dims.hit e p = dims.hit h.edge p := by
    obtain ⟨_, e, feat, on⟩ := fr p hp
    change dims.hit e (dims.part (dims.hit h.edge p)) = _ at on
    rw [dims.part_hit] at on
    exact ⟨e, feat, on⟩
  let q p := if hp : p ∈ u then (pick p hp).choose else h.edge
  have ok (p) (hp : p ∈ u) :
      dims.Feature (q p) ∧ dims.hit (q p) p = dims.hit h.edge p := by
    unfold q; rw [dite_eq_left hp]; exact (pick p hp).choose_spec
  by_contra no
  have : #u ≤ #s := card_le_card_of_injOn q (fun _ hp => all _ (ok _ hp).1) (by
    intro p hp p' hp' eq; by_contra ne
    have k := dims.linear ne (ok p hp).2 (by rw [eq]; exact (ok p' hp').2)
    exact no (k ▸ (ok p hp).1))
  omega

lemma cap_twice (r t : Ray m) (earlier : t.node.date < r.node.date) (x : Chit m K) :
    t.cap (r.cap x) = t.cap x := by
  funext i
  rw [Ray.cap_at, Ray.cap_at t]
  split
  · rename_i v
    rw [Ray.cap_at, ite_eq_left (Ray.sees_earlier (lt_of_le_of_lt v.1 earlier))]
  · rfl

def Many (g : ι → Lot a) (s : Finset ι) : Prop :=
  5 ≤ #(s.filter fun i => (g i).Peril)

namespace Short

variable [Wire] {j : ℕ} {g : ι → Lot a} {s : Finset ι}
  {rays : Set (Ray b.page)} {h : Ask b.page} {x : Chit b.page K}
  (k : Short j (orders j g s c rays) h x)
include k

lemma all (p : Part) :
    ∃ i ∈ s, (g i).r = h.hit p ∧ (g i).Here c :=
  risk_lot _ _ _ _ _ (k.risk p) k.fresh

lemma ray (p : Part) : h.hit p ∈ rays :=
  risk_sub _ _ _ _ _ (k.risk p)

lemma count : dims.order ≤ #s := by
  choose f mem eq here using k.all
  rw [← card_part]
  exact card_le_card_of_injOn f (fun p _ => mem p)
    (fun p _ p' _ e => by rw [← part_hit h p, ← eq p, e, eq, part_hit])

lemma peril (size : #s ≤ dims.order + 1) (many : Many g s) :
    ∃ r arm, h.node.prev? = some (r, arm) ∧ r.node.date.val + 1 = h.node.date.val ∧
      r ∈ rays := by
  choose q mem eq here using k.all
  obtain ⟨u, big, only⟩ := keep_three (fun i => (g i).r.part) q
    (fun p => ⟨mem p, by rw [eq, part_hit]⟩) (by rw [← card_univ, card_part]; exact size)
    _ (filter_subset ..) many
  have pl (p) (hp : p ∈ u) : (g (q p)).Peril :=
    (mem_filter.mp (only p hp).1).2
  have fr (p) (hp : p ∈ u) : (h.hit p).Fragile := eq p ▸ (pl p hp).1
  have feat := feature_of_three h u big fr
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < #u)
  obtain ⟨r, arm, prev, time⟩ := (fr p hp).1
  change h.node.prev? = _ at prev
  refine ⟨r, arm, prev, time, ?_⟩
  obtain ⟨_, c', y, spot, given⟩ := pl p hp
  rw [eq p] at given
  have prior : r.node.date < h.node.date := Node.prior_lt prev
  have alone (i) (hi : i ∈ s) (e : (g i).r = h.hit p) : i = q p :=
    (only p hp).2 i hi (by rw [e, part_hit])
  obtain ⟨w, wc⟩ := Submodule.mem_span_singleton.mp
    (order_line j g s c rays (r := h.hit p) k.fresh alone spot (k.cap p))
  have wn : w ≠ 0 := by
    intro e; rw [e, zero_smul] at wc
    exact k.ne p wc.symm
  have nz : r.cap x ≠ 0 := by
    rw [← cap_twice (h.hit p) r prior, ← wc, Ray.cap_smul]
    exact smul_ne_zero wn (given _ _ prev)
  have cp : h.copy? = some r := by rw [Ask.copy?, ite_eq_left feat, prev]; rfl
  apply risk_sub j g s c rays
  refine ⟨_, k.issued r, ?_⟩
  rw [Wire.law.invoice_far _ _ _ (fun e => prior.ne (congrArg Node.date e)), ite_eq_left cp]
  exact neg_ne_zero.mpr nz

lemma shape (size : #s ≤ dims.order) :
    Set.InjOn (fun i => (g i).r.part) s ∧
    ∀ i ∈ s, (g i).r = h.hit (g i).r.part ∧ (g i).Here c := by
  choose f mem eq here using k.all
  have inj : Function.Injective f := fun p p' e => by
    rw [← part_hit h p, ← eq p, e, eq, part_hit]
  have range : univ.image f = s := eq_of_subset_of_card_le (by
    intro i hi; obtain ⟨_, _, rfl⟩ := mem_image.mp hi; exact mem _) (by
      rw [card_image_of_injective _ inj, card_part]; exact size)
  rw [← range]
  constructor
  · intro i hi i' hi' e
    obtain ⟨_, _, rfl⟩ := mem_image.mp hi
    obtain ⟨_, _, rfl⟩ := mem_image.mp hi'
    dsimp only at e
    rw [eq, eq, part_hit, part_hit] at e
    exact congrArg f e
  · intro i hi
    obtain ⟨_, _, rfl⟩ := mem_image.mp hi
    exact ⟨by rw [eq, part_hit], here _⟩

end Short

omit [Zoom] in
lemma ask_unique {h h' : Ask m} {p q : Part} (ne : p ≠ q)
    (hp : h.hit p = h'.hit p) (hq : h.hit q = h'.hit q) : h = h' := by
  obtain ⟨n, e⟩ := h
  obtain ⟨n', e'⟩ := h'
  have : n = n' := congrArg Ray.node hp
  subst n'
  exact congrArg (Ask.mk n)
    (dims.linear ne (eq_of_heq (Ray.mk.inj hp).2) (eq_of_heq (Ray.mk.inj hq).2))

lemma matched [Wire] (h : Ask m) {j : ℕ} (fr : h.node ∈ hot j)
    (s : Finset ι) (ne : s.Nonempty)
    (r : ι → Ray m) (x : ι → Chit m K) (hole : Part)
    (part : Set.InjOn (fun i => (r i).part) s)
    (shape : ∀ i ∈ s, r i = h.hit (r i).part)
    (vis : ∀ i ∈ s, (r i).Visible (x i))
    (nz : ∀ i ∈ s, x i ≠ 0)
    (head : ∀ i ∈ s, (r i).part ≠ hole → x i ((r i).node.date, .head) ≠ 0)
    (lane : ι → K)
    (zero : ∑ i ∈ s, Code.mint (hot j) (wire (lane i) ((r i).put (x i))) = 0) :
    ∃ z : Chit m K, h.node.Dated z ∧ z (h.node.date, .head) ≠ 0 ∧
      ∀ i ∈ s, x i = (r i).cap z := by
  have eq := congrArg Prod.fst zero
  rw [Prod.fst_sum] at eq
  rcases clear_or (hot_line j) s r x hole part
      (fun _ hi => by rw [shape _ hi]; exact fr)
      (fun _ hi _ => head _ hi)
      (by rw [map_sum, map_sum]; exact eq)
    with all | ⟨h', z, _, dated, hd, all⟩
  · obtain ⟨i, hi⟩ := ne
    have g := all i hi
    rw [(vis i hi).eq] at g
    exact (nz i hi g).elim
  have same (p) : h'.hit p = h.hit p := by
    obtain ⟨i, hi, e, _⟩ := all p
    have k := shape i hi
    rwa [e, part_hit] at k
  obtain rfl := ask_unique dims.mate_ne (same _) (same _)
  refine ⟨z, dated, hd, fun i hi => ?_⟩
  obtain ⟨i', hi', e, q⟩ := all (r i).part
  have : i' = i := part hi' hi (by dsimp only; rw [e, part_hit])
  subst i'
  exact (vis i hi).eq.symm.trans q

/-! ## Signed transaction reconstruction -/

omit [Forecast] [Zoom] in
lemma other (t : Tag) (q : Part) : ∃ p : Part, p ≠ q ∧ dims.sees p t := by
  by_contra! no
  have : univ.erase q ⊆ ({p | ¬ dims.sees p t} : Finset Part) :=
    fun p hp => mem_filter.mpr ⟨mem_univ _, no p (mem_erase.mp hp).1⟩
  have le := (card_le_card this).trans (dims.hidden_bound t)
  rw [card_erase_of_mem (mem_univ q), card_part] at le
  have := dims.base_bound
  have := dims.big
  omega

/-- Dated payload matching (possibly negated) session lots through
all but one of the participants is itself a (possibly negated) valid
session payload. No hypothesis on what counts as valid (session
data only; includes cell). -/
lemma signed (h : Ask b.page) (q : Part)
    (z : Chit b.page K) (dz : h.node.Dated z) (A : Session a → Prop)
    (leg : ∀ p, p ≠ q → ∃ (s : Session a) (t : Tags b), A s ∧ h.node.Dated (s.pay h.node t) ∧
      ((h.hit p).cap z = (h.hit p).cap (s.pay h.node t) ∨
       (h.hit p).cap z = -(h.hit p).cap (s.pay h.node t))) :
    ∃ (s : Session a) (t : Tags b), A s ∧ (z = s.pay h.node t ∨ z = -s.pay h.node t) := by
  let plus := z (h.node.date, .head) = 1
  let y := if plus then z else -z
  have dy : h.node.Dated y := by
    unfold y; split; exact dz
    intro i hi
    rw [Pi.neg_apply, dz i hi, neg_zero]
  have current (p) (ne : p ≠ q) : ∃ (s : Session a) (t : Tags b),
      A s ∧ h.node.Dated (s.pay h.node t) ∧
      ∀ i, (h.hit p).Sees i → y i = s.pay h.node t i := by
    obtain ⟨s, t, f, d, e⟩ := leg p ne
    have head : (h.hit p).cap (s.pay h.node t) (h.node.date, .head) = 1 :=
      (cap_head ..).trans (by simp [Ask.hit, Node.ray, Session.pay, Session.fill])
    have ye : (h.hit p).cap y = (h.hit p).cap (s.pay h.node t) := by
      rcases e with pos|neg
      · have : plus := (cap_head ..).symm.trans ((congrFun pos _).trans head)
        unfold y; rw [ite_eq_left this, pos]
      · have : ¬ plus := by
          have hx : z (h.node.date, .head) = -1 :=
            (cap_head (h.hit p) z).symm.trans
              ((congrFun neg _).trans (congrArg Neg.neg head))
          exact fun one => (by norm_num : (-1 : K) ≠ 1) (hx.symm.trans one)
        unfold y; rw [ite_eq_right this, map_neg, neg, neg_neg]
    refine ⟨s, t, f, d, fun i sees => ?_⟩
    simpa only [Ray.cap_at, ite_eq_left sees] using congrFun ye i
  have foil (k : Tag) : ∃ v : b.cup.set, y (h.node.date, .foil k) = v.val.val := by
    obtain ⟨p, ne, see⟩ := other k q
    obtain ⟨s, t, _, _, e⟩ := current p ne
    refine ⟨t k, ?_⟩
    have sees : (h.hit p).Sees (h.node.date, .foil k) :=
      (Ray.sees_foil ..).mpr ((part_hit h p).symm ▸ see)
    rw [e _ sees]; simp [Session.pay, Session.fill]
  choose t tg using foil
  obtain ⟨p, ne, _⟩ := other dims.stamp q
  obtain ⟨s, u, f, d, e⟩ := current p ne
  have matchY : y = s.pay h.node t := by
    funext i
    cases tag : tagAt h.node.date i with
    | some k =>
      rw [tagAt_some.mp tag, tg]
      simp [Session.pay, Session.fill]
    | none =>
      have pub : y i = s.pay h.node u i := by
        by_cases live : h.node.Live i
        · apply e; refine ⟨live, ?_⟩
          change held _ (tagAt h.node.date i)
          rw [tag]; trivial
        rw [dy i live, d i live]
      rw [pub]
      unfold Session.pay Session.fill
      rcases i with ⟨dd, kind⟩
      dsimp only
      split
      · subst dd
        cases kind <;> first | rfl | simp [tagAt] at tag
      · rfl
  refine ⟨s, t, f, ?_⟩
  unfold y at matchY
  split at matchY
  · exact .inl matchY
  · exact .inr (by rw [← matchY, neg_neg])

end Engine.Kiln.Fuse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
