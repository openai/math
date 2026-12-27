module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Plenty
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Dye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Dominate

/-!
# From a concert to detector packs

Fill the routing criteria:

* Choose anchors and pairwise transfers on fresh seats;
  require equivariance for any ears.
* After point specialization choose remaining transfers.
  All requisite comparisons automatic by studio coherence.
* Snake equations upgraded from trios by uniqueness.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open BSD.SharedCat BSD.P3.Vol

namespace BSD.P6.Gear

open Route Chamber Motion

variable {C : Type*} [Category C] [Preadditive C]
  [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
  {W : C}
  {m : Pitch} {k : ℤ}

/-! ## Transfers across scopes -/

namespace Book

variable {I : Type} {u : I → ℝ} {D : Chamber W u}
  {s t a c core : Scope} (B : Book m D core)
  {K : D.C s} {L : D.C t}

abbrev carry (h : s ⊆ a) (ha : a ⊆ core) (x : Seat (B.page s (h.trans ha)) K) :=
  (B.up h ha).push x

variable {hs : s ⊆ a} {ht : t ⊆ a}

/-- Inter-scope transfer criterion. -/
def Match (ha : a ⊆ core)
    (x : Seat (B.page s (hs.trans ha)) K)
    (y : Seat (B.page t (ht.trans ha)) L)
    (p : PMor k K K) (f : D.Morl k hs ht K L) : Prop :=
  Sends (B.carry hs ha x) (B.carry ht ha y) (D.appear hs p) f


lemma takes (hs : s ⊆ a) (h : a ⊆ c) (hc : c ⊆ core)
    (x : Seat (B.page s (hs.trans (h.trans hc))) K) :
    (B.up h hc).move.Takes (B.carry hs (h.trans hc) x).a
      (B.carry (hs.trans h) hc x).a :=
  ((B.up hs (h.trans hc)).takes x).second
    (((B.up (hs.trans h) hc).takes x).same (B.same hs h hc).symm)

variable {B} {ha : a ⊆ core}
  {x : Seat (B.page s (hs.trans ha)) K}
  {y : Seat (B.page t (ht.trans ha)) L}
  {p : PMor k K K} {f : D.Morl k hs ht K L}

lemma Match.delayed (hf : B.Match ha x y p f) : f.Delayed 10 :=
  Sends.delayed hf

lemma Match.lend (hf : B.Match ha x y p f) (h : a ⊆ c) (hc : c ⊆ core) :
    B.Match hc x y p (D.lend h f) := by
  rw [Match, ← D.lend_appear hs h]
  exact Sends.carry (B.up h hc) (B.takes hs h hc x) (B.takes ht h hc y) hf

lemma pointTakes {i : I} (O : Over B i) (hs : s ⊆ a) (ha : a ⊆ core)
    (x : Seat (B.page s (hs.trans ha)) K) :
    (O.pt a ha).move.Takes (B.carry hs ha x).a
      (O.full.carry hs (Finset.subset_univ _) ((O.pt s (hs.trans ha)).push x)).a :=
  ((B.up hs ha).takes x).second
    ((((O.pt s _).takes x).trans ((O.full.up hs _).takes _)).same (O.square hs ha).symm)

lemma Match.pt {i : I} (O : Over B i) (hf : B.Match ha x y p f) :
    O.full.Match (Finset.subset_univ _)
      ((O.pt s (hs.trans ha)).push x)
      ((O.pt t (ht.trans ha)).push y)
      (p.map (D.point i s))
      (D.atMorl i f) :=
  Sends.carry (O.pt a ha) (pointTakes O hs ha x) (pointTakes O ht ha y) hf


lemma someMatch (hs : s ⊆ a) (ht : t ⊆ a) (ha : a ⊆ core)
    (x : Seat (B.page s (hs.trans ha)) K)
    (y : Seat (B.page t (ht.trans ha)) L)
    (hp : Tuned x p) :
    ∃ f : D.Morl k hs ht K L, B.Match ha x y p f :=
  (hp.push (B.up hs ha)).send (B.carry ht ha y)

lemma selfMatch (hs : s ⊆ a) (ha : a ⊆ core)
    (x : Seat (B.page s (hs.trans ha)) K)
    (hp : Tuned x p) :
    B.Match ha x x p (D.appear hs p) :=
  (hp.push (B.up hs ha)).self

end Book

/-! ## Obtaining equivariance -/

lemma Glides.iter {s : Region W} {R : Ray W} {K : CX s}
    {u : Tones R K} {p : PMor k K K}
    (hp : Glides R u u p) {n : ℕ} (hn : 0 < n) :
    Glides R u u (p.iter n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using hp
    | succ n => exact (ih (by omega)).comp hp

namespace Echo

variable {s : Region W} {S : Studio m s.stage}
  (E : Echo S)
  {K L : CX s} {x : Seat S K} {y : Seat S L} {p : PMor k K K}

lemma glides {R : Ray W} (e : Ear E R)
    {f : PMor k K L} (hf : f.Delayed 10)
    (g : x.a.Every y.a E.ink f)
    {u : Tones R K} {v : Tones R L}
    (hu : Hums R x.drv e.act u) (hv : Hums R y.drv e.act v) :
    Glides R u v f :=
  glides_entries hu hv (.ten hf) (fun n i j => e.safe _ (g n i j))

lemma tune (hx : x.Ready k) :
    ∃ p : PMor k K K, Tuned x p ∧
      ∀ ⦃R⦄ (e : Ear E R) ⦃u⦄, Hums R x.drv e.act u → Glides R u u p := by
  obtain ⟨t,ht⟩ := dyed S.stage S.fast E.gleam E.shiny
  obtain ⟨p,hp,g⟩ := ht.legs x.a x.a hx
  obtain ⟨n,pos,hn⟩ := hp.power
  exact ⟨_,.of_anchor hx hn,fun _ e _ hu => (E.glides e hp.delayed g hu hu).iter pos⟩

lemma send (hp : Tuned x p) (y : Seat S L) :
    ∃ f, Sends x y p f ∧
      ∀ ⦃R⦄ (e : Ear E R) ⦃u v⦄,
        Hums R x.drv e.act u → Hums R y.drv e.act v →
        Glides R u u p → Glides R u v f := by
  obtain ⟨t,ht⟩ := dyed S.stage S.fast E.gleam E.shiny
  obtain ⟨f,hf,g⟩ := ht.legs x.a y.a hp.ready
  exact ⟨_,.of_transfer hp.ready (hf.transfer (hp.cert t)),
    fun _ e _ _ hu hv m => m.comp (E.glides e hf.delayed g hu hv)⟩

end Echo

variable {D : Chamber W Motion.Place.cost} {P : Album m D} {R : Ray W}

namespace Choir
variable {E : Record P} (χ : Choir E R)
  {s t : Scope} {hs : s ⊆ aux} {K : D.C s}

abbrev Wound (x : Seat (P.page s hs) K)
    (u : Tones (s := D.region s) R K) :=
  Hums R x.drv (χ.ear s hs).act u

abbrev wide (h : s ⊆ t) (ht : t ⊆ aux) (u : Tones (s := D.region s) R K) :
    Tones (s := D.region t) R (D.send h K) :=
  fun n => χ.w.widen h ht (u n)

lemma wind (h : s ⊆ t) (ht : t ⊆ aux) (x : Seat (P.page s (h.trans ht)) K)
    {u} (hu : χ.Wound x u) :
    χ.Wound (P.carry h ht x) (χ.wide h ht u) :=
  (χ.waves h ht).push hu

lemma appear (h : s ⊆ t) (ht : t ⊆ aux) {p : PMor k K K}
    {u : Tones (s := D.region s) R K}
    (g : Glides R u u p) :
    Glides R (χ.wide h ht u) (χ.wide h ht u) (D.appear h p) :=
  g.map (D.adds (.of_subset h)) (χ.w.wire _ (Finset.sdiff_subset.trans ht))

end Choir

/-! ## Fresh seats -/

def Concert.bar (α : Concert P k) : ∀ q, Bar P k q
  | .b j => (α.trio j).b
  | .c j => (α.trio j).c

abbrev leftF (q r : Fresh) := pairL (.made q) (.made r)
abbrev rightF (q r : Fresh) := pairR (.made q) (.made r)
abbrev within (q r : Fresh) := pair_sub (aux_fresh q) (aux_fresh r)

structure Performance (α : Concert P k) where
  path (q) : PMor k (α.bar q).K (α.bar q).K
  tuned (q) : Tuned (α.bar q).seat (path q)
  post (q r) : D.Morl k (leftF q r) (rightF q r) (α.bar q).K (α.bar r).K
  fits (q r) : P.Match (within q r) (α.bar q).seat (α.bar r).seat (path q) (post q r)
  glide (q r) {R : Ray W} (χ : Choir α.record R)
    {u v} (hu : χ.Wound (α.bar q).seat u) (hv : χ.Wound (α.bar r).seat v) :
    Glides R (χ.wide (leftF q r) (within q r) u) (χ.wide (rightF q r) (within q r) v) (post q r)

lemma Concert.perform (α : Concert P k) : Nonempty (Performance α) := by
  choose p hp g using fun q => (α.record _ _).tune (α.bar q).ready
  choose post fits h using fun q r =>
    (α.record _ _).send ((hp q).push (P.up (leftF q r) (within q r)))
      (P.carry (rightF q r) (within q r) (α.bar r).seat)
  exact ⟨p,hp,post,fits,fun q r _ χ _ _ hu hv =>
    h q r (χ.ear _ _) (χ.wind _ _ _ hu) (χ.wind _ _ _ hv) (χ.appear _ _ (g q (χ.ear _ _) hu))⟩

namespace Performance

variable {α : Concert P k} (r : Performance α)

def fleet : D.Fleet k where
  A q := (α.bar q).K
  go q := (α.bar q).seat.go
  nailed q := (α.bar q).nailed
  bright q := (α.bar q).bright
  bounded q := (α.bar q).bounded
  thin j := (α.trio j).thin
  post := r.post
  delay q t := (r.fits q t).delayed

abbrev link (j) : r.fleet.Link j := (α.trio j).tie

lemma runs (h : α.Sings R) : r.fleet.Runs r.link R := by
  obtain ⟨χ,hχ⟩ := h
  have tones (q) : ∃ u, χ.Wound (α.bar q).seat u :=
    (α.bar q).fixed.tones _ _
  choose u hu using tones
  exact ⟨χ.w, ⟨u,fun q t _ => (r.glide q t χ (hu q) (hu t)).safe⟩,
    fun j => hχ j _ _ (hu (.b j)) (hu (.c j))⟩

lemma snakes (j) : r.fleet.Snakes j (r.link j) := by
  obtain ⟨f,e,⟨h⟩⟩ := (α.trio j).snake
  refine ⟨PMor.ofHom k f,fun n => (PMor.ofHom_f ..).trans (e n),?_⟩
  have g := (r.fits (.b j) (.c j)).lend
    (pair_sub (splitB_LC j).left (splitBL_C j).right) (aux_triple j)
  have g' := (r.fits (.b j) (.b j)).lend
    (pair_sub (splitB_LC j).left (splitB_LC j).left) (aux_triple j)
  refine Sends.replace (D.base _).Dcut g g' (α.trio j).rc (α.trio j).rb (PMor.ofHom k f) ?_
  rw [← PMor.classOf_comp,← PMor.ofHom_comp]
  exact PMor.class_eq (HomotopyLE.ofHomotopy k h)

lemma meet {X : D.PointX} {p : PMor k X X} (H : Hosts P X p) (i : Motion.Place) :
    Nonempty (r.fleet.Meet X p i) := by
  obtain ⟨O,x,hx⟩ := H i
  let A := r.fleet.allPos X i

  let y : ∀ q, Seat (O.full.page (home q) (Finset.subset_univ _)) (A q)
    | .x => x
    | .made q => (O.pt _ _).push (α.bar q).seat

  let P' : ∀ q, PMor k (A q) (A q)
    | .x => p
    | .made q => (r.path q).map (D.point i _)

  have tune : ∀ q, Tuned (y q) (P' q)
    | .x => hx
    | .made q => (r.tuned q).push (O.pt _ _)

  choose defaultMove good using fun q t =>
    Book.someMatch (pairL q t) (pairR q t) (Finset.subset_univ _) (y q) (y t) (tune q)

  let move : ∀ q t, (D.atIndex i).Morl k (pairL q t) (pairR q t) (A q) (A t)
    | .x, .x => (D.atIndex i).appear _ p
    | .made q, .made t => D.atMorl i (r.post q t)
    | .x, .made t => defaultMove .x (.made t)
    | .made q, .x => defaultMove (.made q) .x

  have ok : ∀ q t, O.full.Match (Finset.subset_univ _) (y q) (y t) (P' q) (move q t)
    | .x, .x => Book.selfMatch _ _ x hx
    | .made q, .made t => (r.fits q t).pt O
    | .x, .made t => good .x (.made t)
    | .made q, .x => good (.made q) .x

  refine ⟨move,rfl,fun _ _ => rfl,fun q t => (ok q t).delayed,?_⟩
  intro s a b c ha hb hc
  have step (q t) (hq : home q ⊆ s) (ht : home t ⊆ s) :=
    (ok q t).lend (pair_sub hq ht) (Finset.subset_univ s)
  exact (Sends.comp (step a b ha hb) (step b c hb hc)).unique (step a c ha hc)

end Performance

/-- Build detector pack. -/
public theorem Concert.pack (α : Concert P k)
    {X : D.PointX} {p : PMor k X X}
    (host : Hosts P X p) (seed : Seed X p)
    (test : WalkTest W) (sing : ∀ R : Ray W, test R.t R.G → α.Sings R)
    (n : ℤ) (hn : n ≤ k - 9) :
    Nonempty (Pack (seed.aim n (by omega)) (D.S aux) (D.S Finset.univ) test (D.p aux)) := by
  obtain ⟨r⟩ := α.perform
  exact route D r.fleet seed (r.meet host) r.link
    (fun j => (α.trio j).sunk) r.snakes test
    (fun R h => r.runs (sing R h)) n hn

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
