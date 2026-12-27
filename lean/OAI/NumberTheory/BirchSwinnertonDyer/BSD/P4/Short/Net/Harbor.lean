module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Berth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Ship
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Wind

/-!
# Harbor for edge transit

At the active block, take on a scalar spare axis; restrict to
the edge (when the gate allows); ferry across.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log Plus
variable {α I K J : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {x : I} {m : Cost b I} {e : Amount b} {E : Edge b.bump.u}
    {t : Tier N Φ T B} {c : Cabin M B Y A D} {C : Catalog R M n}
    {p : N.Ferry} {w : N.Fabric I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)}


inductive Pennant (s : Audience N) (x : I) : Set I → Stencil s I → Stencil s (Plus I) → Prop
  | none : Pennant s x ∅ (.blank s _) (.blank s _)
  | focus {X : Focus s} {j : I} (hx : X.Tidy) (ne : j ≠ x) :
      Pennant s x {j} (X.mark j) (X.mark (old j))

namespace Pennant
variable (h : Pennant s x W L Q)
include h

lemma kite : Kite (ends x) (old '' W) Q := by
  cases h with
  | none => rw [Set.image_empty]; exact .blank _
  | focus hx ne =>
    rw [Set.image_singleton]; exact .focus (by simp [Ends.set, ne]) hx

omit h in
lemma same {α I : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N} {x : I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)}
    (h : Pennant s x W L Q) (i a) : Seamless [] (L.panel i a).cuts (Q.panel i a).cuts := by
  cases h
  · exact .nil
  · exact .iold .nil _ _

lemma glass [Preorder J] (l : Schedule b.bump J) :
    Glass L ({x} ∪ W) [] (l.cuts x) := by
  cases h
  · rw [Set.union_empty]; exact glass_blank s x l
  · rw [Set.union_comm,Set.singleton_union]
    exact Focus.glass _ ‹_› l

lemma stake : L.Fits W [] := by
  cases h
  · exact fun _ _ => .empty Panel.safe_nil
  · exact Focus.nil _ _

variable (i : N.Pt) {d : OTb i.full I} {μ : Cost i.budget I}

omit h in
lemma hot {α I : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N} {x : I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)}
    (h : Pennant s x W L Q) (i : N.Pt) {d : OTb i.full I} {μ : Cost i.budget I}
    (r : Room i.v ∅ d μ) (a : s i) :
    Hot i.v W d μ (L.panel i a).cuts := by
  cases h with
  | none => exact Hot.nil.mpr r
  | focus hx =>
    exact ((Hot.nil.mpr r).enlarge (Set.empty_subset _)).pin (Set.mem_singleton _) (hx i a)

lemma hot' (r : Room i.v ∅ d μ) {f : Duration b.bump} (hf : Small (rate₀ b) f.val)
    (a : s i) :
    Hot i.v ({x} ∪ W) d μ (L.add [iarch x f] i a).cuts :=
  ((h.hot i r a).enlarge Set.subset_union_right).pin (d:=i.dur f) (.inl (Set.mem_singleton x)) (i.amt_small hf)

end Pennant

def Entry (E : Edge b.bump.u) (x : I) (d : N.Weft I) (m : Cost b I) :=
  ∀ i, Gate i.v (i.ed E) x (d i) (i.profile m)

structure Harbor (C : Catalog R M n) (t : Tier N Φ T B)
    (_c : Cabin M B Y A D)
    (x : I) (W : Set I) (L : Stencil s I) (Q : Stencil s (Plus I))
    (w : N.Fabric I) (m : Cost b I)
    (p : N.Ferry) (e : Amount b) (E : Edge b.bump.u) : Prop where
  pennant : Pennant s x W L Q
  ready : Ready C A w
  keys : w.keys ⊆ W
  paid : PaidFor M w m
  rate : p.Rate e
  deal : Deal R b t.n p.word E

namespace Harbor
variable (h : Harbor C t c x W L Q w m p e E)
include h

omit h in
lemma active {α I K : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {x : I} {m : Cost b I} {e : Amount b} {E : Edge b.bump.u}
    {t : Tier N Φ T B} {c : Cabin M B Y A D} {C : Catalog R M n}
    {p : N.Ferry} {w : N.Fabric I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)}
    (h : Harbor C t c x W L Q w m p e E) : Ready C A (p.withAt x w) :=
  p.ready_withAt h.ready x

lemma base : Ready C B (p.withAt x w) :=
  c.readyB h.active

omit h in
lemma paid_active {α I K : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {x : I} {m : Cost b I} {e : Amount b} {E : Edge b.bump.u}
    {t : Tier N Φ T B} {c : Cabin M B Y A D} {C : Catalog R M n}
    {p : N.Ferry} {w : N.Fabric I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)}
    (h : Harbor C t c x W L Q w m p e E) : PaidFor M (p.withAt x w) (extra m x e) :=
  h.rate.withAt _ h.paid

omit h in
lemma keys_active {α I K : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {x : I} {m : Cost b I} {e : Amount b} {E : Edge b.bump.u}
    {t : Tier N Φ T B} {c : Cabin M B Y A D} {C : Catalog R M n}
    {p : N.Ferry} {w : N.Fabric I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)}
    (h : Harbor C t c x W L Q w m p e E) : (p.withAt x w).keys ⊆ {x} ∪ W :=
  p.keys_withAt .. ▸ Set.union_subset_union Set.Subset.rfl h.keys

abbrev next ( _h : Harbor C t c x W L Q w m p e E) :=
  c.next E.fits t

omit h in
lemma keys_bg {α I K : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {x : I} {m : Cost b I} {e : Amount b} {E : Edge b.bump.u}
    {t : Tier N Φ T B} {c : Cabin M B Y A D} {C : Catalog R M n}
    {p : N.Ferry} {w : N.Fabric I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)}
    (h : Harbor C t c x W L Q w m p e E) : (w.reaxis old).keys ⊆ old '' W :=
  Set.image_mono h.keys

def convoy : Convoy C h.next (ends x) E (old '' W) Q p e (w.reaxis old) (append m 0) where
  bg := {
    ready := h.ready.extend c.allowsD _
    kite := h.pennant.kite
    keys := h.keys_bg.trans Set.subset_union_right
    paid := h.paid.oldAxes
    gust := h.deal.gust }
  rate := h.rate
  courier := (h.deal.send _).choose
  light := (h.deal.send _).choose_spec

lemma keys_port : (fore p x w).keys ⊆ {old x} ∪ old '' W :=
  (p.keys_withAt (old x) (w.reaxis old)) ▸ Set.union_subset_union Set.Subset.rfl h.keys_bg

lemma keys_starboard : (p.withNew w).keys ⊆ {new} ∪ old '' W :=
  (p.keys_withAt new (w.reaxis old)) ▸ Set.union_subset_union Set.Subset.rfl h.keys_bg

lemma port :
    Cruise C h.next (ends x) E (old '' W) Q (fore p x w) (append (extra m x e) 0) := by
  rw [← extra_old]
  exact h.convoy.left

lemma starboard :
    Cruise C h.next (ends x) E (old '' W) Q (p.withNew w) (append m e) := by
  rw [← extra_new]
  exact h.convoy.right

def berth : Berth c h.active h.port.ready E.fits s E.w :=
  (Berth.fore c h.active h.port.ready E.fits s h.deal.multiplies).some

variable {d : N.Weft I}

omit h in
lemma slip {α I K : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {x : I} {m : Cost b I} {e : Amount b} {E : Edge b.bump.u}
    {t : Tier N Φ T B} {c : Cabin M B Y A D} {C : Catalog R M n}
    {p : N.Ferry} {w : N.Fabric I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)} :
    (h : Harbor C t c x W L Q w m p e E) →
    {d : N.Weft I} →
    (en : Entry E x d (extra m x e)) →
    Slipway (ends x) (old x) E (d.hang E.w) (append (extra m x e) 0) := by
  intro _ d en i
  rw [Weft.hang_val,Pt.profile_append]
  exact (en i).slip

lemma surf (en : Entry E x d (extra m x e)) :
    Surf (ends x) E (d.hang E.w) (append m 0) := by
  have u := (h.slip en).surf
  rw [← extra_old] at u
  exact u.base (ends x).x_mem

lemma sail (en : Entry E x d (extra m x e)) :
    Surf (ends x) E (d.hang E.w) (append m e) := by
  rw [← extra_new]
  exact (h.surf en).extra (ends x).y_mem e

variable [Preorder J] (l : Schedule b.bump J)

lemma glass : Glass L (p.withAt x w).keys [] (l.cuts x) :=
  (h.pennant.glass l).mono h.keys_active

abbrev shore (d : N.Weft I) :=
  h.base.window t (h.glass l) d

lemma full (tame : l.Tame) (en : Entry E x d (extra m x e)) (j) :
    (h.active.mural (h.glass l j).read d).Full :=
  h.active.full <| h.active.fever h.paid_active (h.pennant.glass l j)
    fun i a => h.pennant.hot' i (en i).space (tame j) a

abbrev pier (d : N.Weft I) :=
  h.port.pier (ends x).x_mem h.keys_port l (d.hang E.w)

def join (tame : l.Tame) (en : Entry E x d (extra m x e)) :
    h.shore l d ≅ h.pier l d :=
  h.berth.window t _ _ h.pennant.same (h.full l tame en)

abbrev deck (z : N.Weft (Plus I)) :=
  h.starboard.deck (ends x).x_mem l z

def shove (tame : l.Tame) (en : Entry E x d (extra m x e)) :=
  (h.port.dock (ends x).x_mem h.keys_port (h.slip en) l tame).choose

def launch (tame : l.Tame) (en : Entry E x d (extra m x e)) :
    h.shore l d ≅ h.deck l (d.hang E.w) :=
  h.join l tame en ≪≫ h.shove l tame en ≪≫ h.convoy.ship (ends x).x_mem l (h.surf en)

def castOff (d : N.Weft I) :
    t.station (p.withAt x w) d [] ⟶
      h.next.station (fore p x w) (d.hang E.w) [(ends x).cut E] :=
  (h.berth.board t (Berth.empty d)).hom ≫ h.next.tap (fore p x w) _ _

abbrev fly (en : Entry E x d (extra m x e)) :
    h.next.station (fore p x w) (d.hang E.w) [(ends x).cut E] ≅
      h.next.station (p.withNew w) (d.hang E.w) [(ends x).cut E] :=
  h.convoy.sail (ends x).x_mem l (h.surf en)

abbrev rope (tame : l.Tame) (en : Entry E x d (extra m x e)) :
    t.station (p.withAt x w) d [] ≅
      h.next.station (p.withNew w) (d.hang E.w) [(ends x).cut E] :=
  Window.wireIso (h.launch l tame en)

lemma shove_wire (tame : l.Tame) (en : Entry E x d (extra m x e)) :
    (h.shove l tame en).hom.wire = h.next.tap (fore p x w) (d.hang E.w) [(ends x).cut E] :=
  (h.port.dock (ends x).x_mem h.keys_port (h.slip en) l tame).choose_spec

lemma rope_hom (tame : l.Tame) (en : Entry E x d (extra m x e)) :
    (h.rope l tame en).hom = h.castOff d ≫ (h.fly l en).hom := by
  unfold castOff
  rw [Category.assoc, ← h.shove_wire l tame en]
  rfl

variable {d' : N.Weft I} (u : ∀ i, d i ≤ d' i)
    (r : Ride R D (d.hang E.w) [(ends x).cut E] (d'.hang E.w) [(ends x).cut E])

lemma natural :
    t.hop _ (.inc u) ≫ h.castOff d' =
      h.castOff d ≫ h.next.hop _ r := by
  have a : Ride R D (d.hang E.w) [] (d'.hang E.w) [] := .inc fun i => (r.atPt i).le
  unfold castOff Tier.tap
  rw [← Category.assoc, ← (h.berth.across t (Berth.empty d) (Berth.empty d') (.inc u)
    (.inc u) a).hom, Category.assoc, Category.assoc]
  congr 1
  rw [Tier.hops,Tier.hops]

lemma across (tame : l.Tame) (en : Entry E x d (extra m x e))
    (en' : Entry E x d' (extra m x e)) :
    Across (h.rope l tame en) (h.rope l tame en') (t.hop _ (.inc u)) (h.next.hop _ r) := by
  have k : h.next.hop _ r ≫ (h.fly l en').hom =
      (h.fly l en).hom ≫ h.next.hop _ r :=
    h.convoy.sail_natural (ends x).x_mem (ends x).x_mem l l (h.surf en) (h.surf en') r
  constructor
  rw [h.rope_hom,h.rope_hom,← Category.assoc _ (h.castOff d'),h.natural u r,
    Category.assoc,Category.assoc,k]

end Harbor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
