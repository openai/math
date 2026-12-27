module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Kite

/-!
# Edge transport in a cruise

Deck window isomorphism moving the carrier from one end to the
other of the short edge.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {N : Net b} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
    {A : Walls α K} {B : Walls α I}
    {o : Ends I} {E : Edge b.bump.u}
    {p : N.Ferry} {z : N.Fabric I}
    {ps qs : N.Ps I}


abbrev Pt.post (i : N.Pt) {w} (c : Courier w o E) :
    Courier (i.pre w) o (i.ed E) := c.comp i.rr

lemma Pt.fee {I : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {o : Ends I} {E : Edge b.bump.u} (i : N.Pt) {w} (c : Courier w o E) :
    i.pinCut c.fee = (i.post c).fee :=
  Subtype.ext (Twist.reindex_unary ..)

lemma Pt.edge_mem {I : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {o : Ends I} {E : Edge b.bump.u} {ps : N.Ps I} (i : N.Pt) (hp : o.cut E ∈ ps) :
    o.cut (i.ed E) ∈ (i.see ps).cuts := by
  rw [cuts_see,← i.pinCut_edge]
  exact List.mem_map_of_mem hp

namespace Ferry

abbrev load (p : N.Ferry) (z : N.Fabric I) (j : I) :=
  (p.withAt j z).pattern

abbrev cargo (p : N.Ferry) (c : Courier p.word o E) (z : N.Fabric I) (i) :
    WOp ((p.load z o.x).word i) ((p.load z o.y).word i) :=
  c.flyWith z.word i


variable (p) (c : Courier p.word o E) (z)

lemma sing (i) : (p.cargo c z i).Single (o.key E i) :=
  c.single_flyWith i

open scoped Kronecker

lemma axial (e : N.Link) (i) (ℓ) (g h : Unit → GQ) (σ : GQ) :
    (p.action e i).op.mat ℓ g * (p.word (e.tgt.rr i)).coeff.act ℓ σ =
      (p.word (e.tgt.rr i)).coeff.act ℓ σ * (p.action e i).op.mat ℓ h := by
  rw [action]
  split
  · exact (p.baton.commute _ ℓ σ).eq.symm
  · simp

lemma kronecker_square {R : Type} [CommRing R] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq n]
    {a b c : Matrix m m R} (h : a * c = c * b) (z : Matrix n n R) :
    (a ⊗ₖ z) * (c ⊗ₖ 1) = (c ⊗ₖ 1) * (b ⊗ₖ z) := by
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h,Matrix.mul_one,Matrix.one_mul]

lemma cargo_actor {I : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {o : Ends I} {E : Edge b.bump.u} (p : N.Ferry) (z : N.Fabric I) (c : Courier p.word o E)
    (e : N.Link) (i) (ℓ) (g : I → GQ) :
    ((p.load z o.y).act e i).mat ℓ g * (p.cargo c z (e.tgt.rr i)).mat ℓ g =
      (p.cargo c z (e.tgt.rr i)).mat ℓ g * ((p.load z o.x).act e i).mat ℓ g := by
  have m (j) : ((p.load z j).act e i).mat ℓ g =
      (p.action e i).op.mat ℓ (g ∘ place j) ⊗ₖ (z.actor e i).op.mat ℓ g := by
    have h := WOp.mat_tensor ((p.action e i).op.reaxis (place j)) ℓ g (z.actor e i).op
    rw [WOp.mat_reaxis] at h
    exact h
  rw [m,m]
  have h := WOp.mat_right (c.fly (e.tgt.rr i)) ℓ g (z.word (e.tgt.rr i))
  rw [c.mat] at h
  erw [h]
  exact without_expected_type kronecker_square
    (p.axial e i ℓ (g ∘ place o.y) (g ∘ place o.x) (g o.y / g o.x))
    ((z.actor e i).op.mat ℓ g)


lemma pass {x y : N.Weft I} (shift : UpBy x y c.fee) (hp : o.cut E ∈ ps) :
    Pass R B ps (p.load z o.x) (p.load z o.y) x y (p.cargo c z) where
  atPt i := by
    have top : x i + (i.post c).fee.val = y i := by rw [← i.fee c]; exact shift i
    exact without_expected_type (i.post c).vote (R:=R) (B:=i.pre B) (a:=i.pre z.word)
      (i.edge_mem hp) top.le
  compatible e := by
    rw [Vote.arrow_comp,Vote.arrow_comp]
    refine Vote.eq_edge _ _ (e.tgt.edge_mem hp) (fun i => ?_) (fun i => ?_)
      (fun i ℓ g => ?_)
    · exact (p.sing z c _).comp (Brush.single _)
    · exact (Brush.single _).comp (p.sing z c _)
    · rw [WOp.mat_comp,WOp.mat_comp,p.cargo_actor z c]

end Ferry


variable {s : Audience N} {L : Stencil s I} {W : Set I}
    {M : ModelPlan} {n : ℕ∞}
    {C : Catalog R M n} {t : Tier N Φ A B} {m : Cost b I} {e : Amount b}

structure Convoy (C : Catalog R M n) (t : Tier N Φ A B)
    (o : Ends I) (E : Edge b.bump.u) (W : Set I) (L : Stencil s I)
    (p : N.Ferry) (e : Amount b) (z : N.Fabric I) (m : Cost b I) where
  bg : Cruise C t o E W L z m
  rate : p.Rate e
  courier : Courier p.word o E
  light : courier.Light

variable {D D' : N.Weft I} {j : I}

lemma Surf.extra {I : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {o : Ends I} {E : Edge b.bump.u} {m : Cost b I} {D : N.Weft I} {j : I}
    (h : Surf o E D m) (hj : j ∈ o.set) (e) :
    Surf o E D (Short.extra m j e) :=
  h.mono fun _ hk => (extra_away _ _ (by rintro rfl; exact hk hj)).le

lemma Surf.base {I : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {o : Ends I} {E : Edge b.bump.u} {m : Cost b I} {D : N.Weft I} {j : I}
    {e} (h : Surf o E D (Short.extra m j e)) (hj : j ∈ o.set) :
    Surf o E D m :=
  h.mono fun _ hk => (extra_away _ _ (by rintro rfl; exact hk hj)).ge

lemma Pt.crown (i : N.Pt) (hj : j ∈ o.set) (E : Edge b.bump.u) (d) :
    Chamber o.set (i.see [iarch j d, o.cut E]) := by
  rw [see_cons,pinCut_iarch,Ends.eq_panel (i.see_edge ..)]
  exact o.chamber hj _ _

namespace Convoy

variable (h : Convoy C t o E W L p e z m)
include h


omit h in
lemma here {α I K : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {N : Net b} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
    {A : Walls α K} {B : Walls α I} {o : Ends I} {E : Edge b.bump.u} {p : N.Ferry} {z : N.Fabric I}
    {s : Audience N} {L : Stencil s I} {W : Set I} {M : ModelPlan} {n : ℕ∞}
    {C : Catalog R M n} {t : Tier N Φ A B} {m : Cost b I} {e : Amount b}
    {j : I} (h : Convoy C t o E W L p e z m) (hj : j ∈ o.set) :
    Cruise C t o E W L (p.withAt j z) (extra m j e) where
  ready := p.ready_withAt h.bg.ready _
  kite := h.bg.kite
  keys := p.keys_withAt j z ▸ Set.union_subset
    (Set.singleton_subset_iff.mpr (.inl hj)) h.bg.keys
  paid := h.rate.withAt _ h.bg.paid
  gust := h.bg.gust

abbrev left := h.here o.x_mem
abbrev right := h.here o.y_mem

local notation "X" => p.withAt o.x z
local notation "Y" => p.withAt o.y z
local notation "S" => o.cut E

abbrev next (D : N.Weft I) := D.up h.courier.fee.val

omit h in
lemma shift {α I K : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {N : Net b} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
    {A : Walls α K} {B : Walls α I} {o : Ends I} {E : Edge b.bump.u} {p : N.Ferry} {z : N.Fabric I}
    {s : Audience N} {L : Stencil s I} {W : Set I} {M : ModelPlan} {n : ℕ∞}
    {C : Catalog R M n} {t : Tier N Φ A B} {m : Cost b I} {e : Amount b}
    (h : Convoy C t o E W L p e z m) (D : N.Weft I) : UpBy D (h.next D) h.courier.fee :=
  upBy_up _ _

lemma top (D : N.Weft I) (i) :
    D i + (i.post h.courier).fee.val = (h.next D) i := by
  rw [← i.fee h.courier]
  exact h.shift D i

lemma pass (hp : S ∈ ps) (D : N.Weft I) :
    Pass R B ps (X).pattern (Y).pattern D (h.next D) (p.cargo h.courier z) :=
  p.pass z h.courier (h.shift D) hp

def dispatch (hp : S ∈ ps) (D) :
    t.station X D ps ⟶ t.station Y (h.next D) ps :=
  t.send.map (h.pass hp D).arrow

lemma dispatch_ride (hp : S ∈ ps) (hq : S ∈ qs)
    (r : Ride R B D ps D' qs) (l : Ride R B (h.next D) ps (h.next D') qs) :
    t.hop X r ≫ h.dispatch hq D' = h.dispatch hp D ≫ t.hop Y l := by
  simp only [dispatch, Tier.hop,Fabric.ride,← Functor.map_comp,
    (h.pass hp D).ride (h.pass hq D') r l]


lemma dispatch_wire (surf : Surf o E D m) (hp : S ∈ [S]) :
    IsIso (h.dispatch hp D) := by
  refine t.iso _ (fun i => ?_)
  have k := (i.post h.courier).propel (R:=R) (h.light.comp i.rr) (i.pre z.word) (i.pre B)
  rw [← Ends.eq_panel (i.see_edge o E)] at k
  exact without_expected_type (t.echo i).spin (h.bg.gust.comp i.r)
    (h.left.paid.meter.point i) (h.right.paid.meter.point i).ctrl
    (surf.extra o.x_mem e i) (i.see_edge o E) k (h.top D i)

lemma fee_wire (surf : Surf o E D m) :
    IsIso (t.hop Y (ps:=[S]) (h.shift D).ride) :=
  t.rise h.bg.gust h.right.paid.meter (surf.extra o.y_mem e) (h.shift D)
    (fun i => by rw [i.fee]; exact (i.post h.courier).slick (h.light.comp i.rr))

lemma dispatch_mark (hj : j ∈ o.set) (D) (d) (hp : S ∈ [iarch j d,S]) :
    IsIso (h.dispatch hp D) := by
  have : IsIso (h.pass hp D).arrow :=
    Graph.Rep.isIso _ fun i =>
      (i.post h.courier).iso_fly (a:=i.pre z.word) (h.top D i) (i.crown hj E d) (i.edge_mem hp)
        ((h.pass hp D).atPt i)
  unfold dispatch; infer_instance

lemma fee_mark (hj : j ∈ o.set) (D) (d) :
    IsIso (t.hop Y (ps:=[iarch j d,S]) (h.shift D).ride) := by
  let r : Ride R B D [iarch j d,S] (h.next D) [iarch j d,S] := (h.shift D).ride
  have : IsIso ((Y).ride r) :=
    Graph.Rep.isIso _ fun i =>
      (i.post h.courier).iso_fee (a:=i.pre (Y).word) (h.top D i) (i.crown hj E d)
        (r.atPt i)
  exact inferInstanceAs (IsIso (t.send.map ((Y).ride r)))

lemma dispatch_strong (hp : S ∈ ps) (D)
    (a : L.Fits (X).keys ps) (b : L.Fits (Y).keys ps) (q : L.Fits o.set ps) :
    (h.left.ready.port t a D).Strong (h.right.ready.port t b (h.next D)) (h.dispatch hp D) := by
  have m : (h.left.ready.mural a.read D).Clear (h.right.ready.mural b.read (h.next D))
      (h.pass hp D).arrow :=
    fun i w => without_expected_type
      (i.post h.courier).clear_fly (z:=z.here i) (h.top D i) (q i w)
        (List.subset_append_left ..) (i.edge_mem hp)
        (h.left.ready.here i) (h.right.ready.here i)
        (a i w) (b i w) ((h.pass hp D).atPt i)
  exact m.lens t


lemma fee_strong (D) (a : L.Fits (Y).keys ps) (q : L.Fits o.set ps)
    (r : Ride R B D ps (h.next D) ps) :
    (h.right.ready.port t a D).Strong (h.right.ready.port t a (h.next D)) (t.hop Y r) := by
  have m : (h.right.ready.mural a.read D).Clear (h.right.ready.mural a.read (h.next D))
      ((Y).ride r) :=
    fun i w => (i.post h.courier).clear_fee (h.top D i) (q i w) (List.subset_append_left ..)
      (h.right.ready.here i) (a i w) (r.atPt i)
  exact m.lens t

variable {J : Type} [Preorder J]

section
variable (hj : j ∈ o.set) (l : Schedule b.bump J)

include hj in
lemma chamber (d) : L.Fits o.set [iarch j d,S] :=
  (h.bg.kite.drag hj E d).mono Set.subset_union_left

def dart (D) : h.left.deck hj l D ⟶ h.right.deck hj l (h.next D) :=
  ⟨h.dispatch (by simp) D, fun _ => h.dispatch (by simp) D,
    fun _ => h.dispatch_ride _ _ (.openCut _) (.openCut _),
    fun k => h.dispatch_ride _ _ (.snip ((l.cuts j).monotone k))
      (.snip ((l.cuts j).monotone k)),
    fun k => (h.dispatch_strong (by simp) D
      (h.left.drag hj (l k)) (h.right.drag hj (l k)) (h.chamber hj _)).reads⟩

def tax (D) : h.right.deck hj l D ⟶ h.right.deck hj l (h.next D) :=
  h.right.ready.roll t (h.right.glass hj l) (h.right.glass hj l)
    (h.shift D).ride (fun _ => (h.shift D).ride)


lemma dart_iso (surf : Surf o E D m) : IsIso (h.dart hj l D) :=
  Window.isIso_strong _ (h.dispatch_wire surf (by simp))
    (fun k => h.dispatch_mark hj D (l k) (by simp))
    (fun k => h.dispatch_strong (by simp) D
      (h.left.drag hj (l k)) (h.right.drag hj (l k)) (h.chamber hj _))

lemma tax_iso (surf : Surf o E D m) : IsIso (h.tax hj l D) :=
  Window.isIso_strong _ (h.fee_wire surf) (fun k => h.fee_mark hj D (l k))
    (fun k => h.fee_strong D (h.right.drag hj (l k)) (h.chamber hj _) (h.shift D).ride)

/-- The transport isomorphism. -/
def ship (surf : Surf o E D m) :
    h.left.deck hj l D ≅ h.right.deck hj l D :=
  have := h.dart_iso hj l surf
  have := h.tax_iso hj l surf
  asIso (h.dart hj l D) ≪≫ (asIso (h.tax hj l D)).symm

lemma ship_tax (surf : Surf o E D m) :
    (h.ship hj l surf).hom ≫ h.tax hj l D = h.dart hj l D := by
  have := h.tax_iso hj l surf
  simp [ship]

lemma ship_fee (surf : Surf o E D m) (hp : S ∈ [S]) :
    (h.ship hj l surf).hom.wire ≫ t.hop Y (h.shift D).ride = h.dispatch hp D :=
  congrArg Window.Hom.wire (h.ship_tax hj l surf)

end


abbrev sail (hj : j ∈ o.set) (l : Schedule b.bump J) (surf : Surf o E D m) :
    t.station X D [S] ≅ t.station Y D [S] :=
  Window.wireIso (h.ship hj l surf)

lemma sail_fee (hj : j ∈ o.set) (l : Schedule b.bump J) (surf : Surf o E D m)
    (hp : S ∈ [S]) :
    (h.sail hj l surf).hom ≫ t.hop Y (h.shift D).ride = h.dispatch hp D :=
  h.ship_fee hj l surf hp

lemma sail_natural {J' : Type} [Preorder J'] {j' : I}
    (hj : j ∈ o.set) (hj' : j' ∈ o.set) (l : Schedule b.bump J) (l' : Schedule b.bump J')
    (surf : Surf o E D m) (surf' : Surf o E D' m)
    (r : Ride R B D [S] D' [S]) :
    t.hop X r ≫ (h.sail hj' l' surf').hom = (h.sail hj l surf).hom ≫ t.hop Y r := by
  have hp : S ∈ [S] := by simp
  have u : Ride R B (h.next D) [S] (h.next D') [S] :=
    .inc fun i => add_le_add_left (r.atPt i).le _
  have := h.fee_wire surf'
  rw [← cancel_mono (t.hop Y (h.shift D').ride), Category.assoc,Category.assoc,
    h.sail_fee _ _ _ hp, h.dispatch_ride hp hp r u, ← h.sail_fee hj l surf hp,
    Category.assoc,t.hops,t.hops]

end Convoy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
