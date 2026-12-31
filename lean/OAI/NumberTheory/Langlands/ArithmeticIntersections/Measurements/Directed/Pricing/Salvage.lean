module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Discard
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Place
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Gather
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Erase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.NumberTheory.Langlands.BatchSum

/-!
# Moving a bid back through erasures

First, the finite accounting.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac

namespace Salvage

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Tensor C]

/-- One bid (desk action specified), valued on a payload arrow. -/
def bet {A B X Y X' Y' S T : C} (x : Jack .send X Y A) (y : Jack .take X' Y' B)
    (m : Mor S T) : Mor A B →+ Mor ((X ⊗ₒ X') ⊗ₒ S) ((Y ⊗ₒ Y') ⊗ₒ T) :=
  AddMonoidHom.mk' (fun f => Jack.attach f x y ⊗ₐ m) (by
    intro f g
    simp only [Jack.attach,tMap_add,Mor.add_seq,Mor.seq_add,add_tMap])

section

variable {A B X Y X' Y' S T : C} (x : Jack .send X Y A) (y : Jack .take X' Y' B)
variable {L K U : Type} [Finite L] [Finite K] [Finite U]

lemma bet_zero (f : Mor A B) : bet x y (0 : Mor S T) f = 0 := tMap_zero ..

lemma bet_tap (a : Mor A A) (b : Mor B B) (m : Mor S T) (f : Mor A B) :
    bet x y m (a ≫ₐ f ≫ₐ b) = bet (x.tap a) (y.tap b) m f :=
  congrArg (· ⊗ₐ m) (Jack.attach_tap ..).symm

private lemma bets_erase {r : L → Option K} {m : K → Mor S T} {n : L → Mor S T}
    {f : L → Mor A B}
    (yes : ∀ l k, f l ≠ 0 → r l = some k → n l = m k)
    (no : ∀ l, f l ≠ 0 → r l = none → n l = 0) :
    ∑ᶠ k, bet x y (m k) (eraseSum r f k) = ∑ᶠ l, bet x y (n l) (f l) := by
  simp only [eraseSum, AddMonoidHom.map_finsum _ (Set.toFinite _)]
  rw [flip_finsum]
  refine finsum_congr fun l => ?_
  by_cases h : f l = 0
  · simp [h]
  cases e : r l with
  | none => simp [no l h e,bet_zero]
  | some k =>
    rw [finsum_eq_single _ k,yes l k h e, ite_eq_left rfl]
    intro j hj
    rw [ite_eq_right (fun q => hj (Option.some.inj q).symm),map_zero]

lemma bets_eq {r : U → L → Option K} {m : K → Mor S T} {n : U → L → Mor S T}
    {f : L → Mor A B} {g : K → Mor A B} {a : U → Mor A A} {b : U → Mor B B}
    (yes : ∀ u l k, f l ≠ 0 → r u l = some k → n u l = m k)
    (no : ∀ u l, f l ≠ 0 → r u l = none → n u l = 0)
    (patch : ∀ k, g k = ∑ᶠ u, a u ≫ₐ eraseSum (r u) f k ≫ₐ b u) :
    ∑ᶠ k, bet x y (m k) (g k) =
    ∑ᶠ u, ∑ᶠ l, bet (x.tap (a u)) (y.tap (b u)) (n u l) (f l) := by
  simp only [patch, AddMonoidHom.map_finsum _ (Set.toFinite _),bet_tap]
  rw [flip_finsum]
  exact finsum_congr fun u => bets_erase _ _ (yes u) (no u)

end

/-! ## Aggregate payment -/

variable {I H : Type} {A B : I → C} {S K : Label I}
variable (x : Probe H .send S A) (y : Probe H .take S B)
    (m : Offer C H (S ×ₗ K))

abbrev tag := (x.toTray.pair y.toTray).pair m.toTray

lemma add_payment (g h : Payload K A B) :
    ((deliver (g + h) x y).pair m).total =
    ((deliver g x y).pair m).total + ((deliver h x y).pair m).total := by
  funext i
  rw [Pi.add_apply,Offer.total,Offer.total,Offer.total,
    ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact finsum_congr fun p =>
    map_add (bet (x.run i p.1) (y.run i p.1) (m.run i p)) _ _

/-- Evaluating a payload gives the total operation. -/
def cash : Payload K A B →+ Arr (tag x y m).src.obj (tag x y m).tgt.obj :=
  AddMonoidHom.mk' (fun g => ((deliver g x y).pair m).total) (add_payment x y m)

lemma cash_eq (g : Payload K A B) (i) :
    cash x y m g i =
      ∑ᶠ s, ∑ᶠ k, bet (x.run i s) (y.run i s) (m.run i (s,k)) (g i k) :=
  finsum_prod _

end Salvage

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Patch principle

Suppose the target payload is given by a patch: a sum of terms indexed by
a small label, each term obtained from source payload by erasure and
free tapping at ports.

Then we can simulate each payout on target by one on source, only
adding that small label to the slack. Key: we can make the gates for
every summand with **fixed** interface (tray/baths).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac
open Tensor (Format)

namespace Salvage

variable {I H : Type} {t : Timer I}
variable {L K : Type} [Finite L] [Finite K]
variable {W : Finset (H × ℝ)} {F : Format (H × ℝ) L} {G : Format (H × ℝ) K}
variable {S U : Label I}
variable {C : Ac.{0}} [Tensor C]

abbrev wordsAt (t : Timer I) (F : Format (H × ℝ) L) (i) :
    Format (H × ℝ) (words t L i) :=
  .pi fun _ => F

/-- An ensemble of erasures (one per auxiliary label) treated as
a request relation. -/
def wanted
    (r : ∀ i, U i → words t L i → Option (words t K i))
    (live : ∀ i, words t L i → Prop)
    (i) (p : ((S ×ₗ U) ×ₗ words t L) i) (q : (S ×ₗ words t K) i) :=
  p.1.1 = q.1 ∧ live i p.2 ∧ r i p.1.2 p.2 = some q.2

variable [Zero H]

abbrev house (t : Timer I) (W : Finset (H × ℝ)) (F : Format (H × ℝ) L) :=
  (Desk.layout t W F).porch

section

variable {r : ∀ i, U i → words t L i → Option (words t K i)}
  {live : ∀ i, words t L i → Prop}
  (h : ∀ i u, Erasure (wordsAt t F i) (wordsAt t G i) (live i) (r i u))
include h

private lemma reads (j) :
    (((house t W F).see j).plus (S ×ₗ U)).Reads (((house t W G).see j).plus S)
      (wanted r live) := by
  rintro i ⟨⟨s,u⟩,l⟩ ⟨_,k⟩ ⟨_,l'⟩ ⟨_,k'⟩ ⟨rfl,a,e⟩ ⟨rfl,b,e'⟩ ⟨eq,g⟩
  cases eq
  cases j with
  | inl j => exact ⟨rfl,(h i u).localize _ _ a b k k' e e' (Desk.seat W j) g⟩
  | inr => exact ⟨rfl,trivial⟩

private lemma blank (fw : F.On W) (i) (s : S i)
    {u l} (a : live i l) (e : r i u l = none) :
    ∃ j, (((house t W F).see j).plus (S ×ₗ U)).Blank (wanted r live) i ((s,u),l) := by
  obtain ⟨x,d⟩ := (h i u).drop l a e
  have : ∃ j, ∀ l', (((house t W F).see j) i).r l l' →
      (wordsAt t F i).eqAt x l l' := by
    by_cases hx : x ∈ W
    · obtain ⟨j,rfl⟩ := Desk.seat_surj hx
      exact ⟨.inl j, fun _ => id⟩
    · exact ⟨.inr (),fun _ _ _ => fw hx _ _⟩
  obtain ⟨j,jx⟩ := this
  refine ⟨j,?_⟩
  rintro ⟨_,l'⟩ _ ⟨eq,g⟩ ⟨_,b,k⟩
  cases eq
  cases k.symm.trans (d _ b (jx _ g))

private lemma agents [QLinear C] {w : World I C H} (fw : F.On W)
    {m : Offer C H (S ×ₗ words t K)} (p : ((house t W G).play w).permits m) :
    ∃ run,
      ((house t W F).play w).permits (S := S ×ₗ U) ⟨m.toTray,run⟩ ∧
      (∀ i s u l k, live i l → r i u l = some k → run i ((s,u),l) = m.run i (s,k)) ∧
      (∀ i s u l, live i l → r i u l = none → run i ((s,u),l) = 0) := by
  obtain ⟨_,q,eq,no⟩ := (house t W G).permits_rel (wanted r live)
    (house t W F).see (reads h) p
  refine ⟨_,q,fun _ _ _ _ _ a e => eq _ _ _ ⟨rfl,a,e⟩,?_⟩
  intro i s u l a e
  obtain ⟨j,b⟩ := blank h fw i s a e
  exact no _ _ j b

end

variable [QLinear C] {w : World I C H}

abbrev cargo (w : World I C H) (A B : Ports C) (K : Type) [Finite K] :=
  Payload (words w.t K) (cable w.t A) (cable w.t B)

abbrev tapper (t : Timer I) (U : Label I) (A : Ports C) :=
  Payload U (cable t A) (cable t A)

def Adapt (w : World I C H) (A : Ports C) (a : tapper w.t U A) :=
  ∀ i u, Adapter w.k (A.pow (phase w.t i)) (a i u)

def Patch (w : World I C H) (A B : Ports C) (F : Format (H × ℝ) L) (G : Format (H × ℝ) K)
    (f : L → Mor A.obj B.obj) (g : cargo w A B K) (v : ℝ) :=
  let src := load w.t A B f
  ∃ (U : Label I) (a : tapper w.t U A) (b : tapper w.t U B)
    (r : ∀ i, U i → words w.t L i → Option (words w.t K i)),
    Small w.t U v ∧ Adapt w A a ∧ Adapt w B b ∧
    (∀ i u, Erasure (wordsAt w.t F i) (wordsAt w.t G i)
      (fun l => src i l ≠ 0) (r i u)) ∧
    ∀ i k, g i k = ∑ᶠ u, a i u ≫ₐ eraseSum (r i u) (src i) k ≫ₐ b i u

abbrev booth (w : World I C H) (W : Finset (H × ℝ)) (A B : Ports C)
    (F : Format (H × ℝ) L) (f : L → Mor A.obj B.obj) :=
  job w A B f * (house w.t W F).play w

/-- Receipt: the operation can be tendered (for a click) at this slack. -/
def Tender {M} (P : Player w M) (ε : ℝ) (d : Tray I C H) (op : Arr d.src.obj d.tgt.obj) :=
  Safe w.t w.k d.src d.tgt op ∧
  ∀ z, 0 < w.b.call d.src d.tgt op (z-d.bill) → P.Click ε z

private lemma tender_of {M} {P : Player w M} {x : Offer C H (S ×ₗ M)}
    {ε} (s : Slack w.t S ε) (p : P.permits x) (bal : x.Balance) :
    Tender P ε x.toTray x.total :=
  ⟨(P.legal p).safe bal,fun _ h => ⟨_,s,_,p,bal,h⟩⟩

variable {A B : Ports C} {f : L → Mor A.obj B.obj}
variable {ε v z : ℝ}

lemma Patch.tender {g : cargo w A B K} (h : Patch w A B F G f g v) (fw : F.On W)
    {x : Probe H .send S (cable w.t A)}
    {y : Probe H .take S (cable w.t B)}
    {m : Offer C H (S ×ₗ words w.t K)}
    (s : Slack w.t S ε) (px : Panel w.t w.k A x) (py : Panel w.t w.k B y)
    (p : ((house w.t W G).play w).permits m) (bal : (tag x y m).Balance) :
    Tender (booth w W A B F f) (ε+v) (tag x y m) (cash x y m g) := by
  obtain ⟨U,a,b,r,small,ha,hb,e,bill⟩ := h
  obtain ⟨run,n,yes,no⟩ := agents e fw p
  let q : (S ×ₗ U).Arr S := fun _ => Prod.fst
  let x' := (x.pull q).tap fun i z => a i z.2
  let y' := (y.pull q).tap fun i z => b i z.2
  have px' : Panel w.t w.k A x' := (px.pull q).tap fun _ _ => ha ..
  have py' : Panel w.t w.k B y' := (py.pull q).tap fun _ _ => hb ..
  have cost : cash x y m g = cash x' y' ⟨m.toTray,run⟩ (load w.t A B f) := by
    funext i
    rw [cash_eq,cash_eq,finsum_prod]
    refine finsum_congr fun s => ?_
    exact bets_eq _ _ (yes i s) (no i s) (bill i)
  rw [cost]
  exact tender_of (s.by_small small) ((parcel_permits f px' py').mul n) bal

/-! ## Retransmit clicks -/

lemma Patch.click {g : K → Mor A.obj B.obj} (h : Patch w A B F G f (load w.t A B g) v)
    (fw : F.On W) (c : (booth w W A B G g).Click ε z) :
    (booth w W A B F f).Click (ε+v) z :=
  let ⟨_,s,_,⟨_,_,⟨_,_,px,py,rfl⟩,p,rfl⟩,win⟩ := c
  (h.tender fw s px py p win.balance).2 z win.pos

lemma click_or {f' : L → Mor A.obj B.obj} {g : K → Mor A.obj B.obj} {u u' : cargo w A B K}
    (h : Patch w A B F G f u v) (h' : Patch w A B F G f' u' v)
    (add : load w.t A B g = u + u') (fw : F.On W)
    (c : (booth w W A B G g).Click ε z) :
    (booth w W A B F f).Click (ε+v) z ∨ (booth w W A B F f').Click (ε+v) z := by
  obtain ⟨_,s,_,⟨_,m,⟨x,y,px,py,rfl⟩,p,rfl⟩,win⟩ := c
  obtain ⟨a,e⟩ := h.tender fw s px py p win.balance
  obtain ⟨b,k⟩ := h'.tender fw s px py p win.balance
  let d := tag x y m
  have pos : 0 < w.b.call d.src d.tgt (cash x y m (load w.t A B g)) (z-d.bill) := win.pos
  rw [add,map_add] at pos
  have orpos {r s : ℝ} (h : 0 < r+s) : 0 < r ∨ 0 < s := by
    by_contra! h'
    exact h.not_ge (add_nonpos h'.1 h'.2)
  exact (orpos (pos.trans_le (w.law.add a b _))).imp (e z) (k z)

lemma no_click (h : load w.t A B f = 0) (c : (booth w W A B F f).Click ε z) : False := by
  obtain ⟨_,s,_,⟨_,m,⟨x,y,px,py,rfl⟩,p,rfl⟩,win⟩ := c
  let d := tag x y m
  have h1 : Safe w.t w.k d.src d.tgt (cash x y m (load w.t A B f)) :=
    ((booth w W A B F f).legal ((parcel_permits f px py).mul p)).safe win.balance
  have pos : 0 < w.b.call d.src d.tgt (cash x y m (load w.t A B f)) (z-d.bill) := win.pos
  rw [h,map_zero] at h1 pos
  exact pos.ne' (w.law.zero h1 _)

end Salvage

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# The discard rules

Erasure via a single piece; dominance via patches of cost log 4 and
charging that slack.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac
open Tensor (Format)
open Real

namespace Salvage

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
variable {L K : Type} [Finite L] [Finite K]
variable {W : Finset (H × ℝ)} {F : Format (H × ℝ) L} {G : Format (H × ℝ) K}
variable {A B : Ports C} {f g h : L → Mor A.obj B.obj}

lemma by_lt {u v : WithBot ℝ} (h : ∀ r : ℝ, ↑r < u → ↑r ≤ v) : u ≤ v := by
  by_contra! lt
  obtain ⟨x,hx,hy⟩ := exists_between lt
  cases x with
  | bot => exact not_lt_bot hx
  | coe x => exact hx.not_ge (h x hy)

lemma zero (lists : ListedMarket w) (a : A.Good w.k.good) (b : B.Good w.k.good) :
    (market w).val A B F 0 0 = ⊥ := by
  apply le_bot_iff.mp
  refine by_lt fun _ h => ?_
  have c := lists.click (.zero a b (.const _)) (Desk.fits_canonical ..) h one_pos
  exact (no_click (funext fun _ => powEntries_zero ..) c).elim

lemma patch_erase (w : World I C H)
    {r} (e : Erasure F G (fun i => f i ≠ 0) r) :
    Patch w A B F G f (load w.t A B (eraseSum r f)) 0 := by
  refine ⟨.one, fun _ _ => aid _,fun _ _ => aid _,
    fun _ _ => piErase fun _ => r,
    small_one w.t, fun _ _ => .id .., fun _ _ => .id ..,
    fun _ _ => e.pow _, fun i k => ?_⟩
  rw [finsum_unique, Mor.aid_seq, Mor.seq_aid]
  exact congrFun (powEntries_eraseSum ..) k

lemma erase (lists : ListedMarket w) (hf : Allowed w.k.good A B F 0 f)
    (r) (e : Erasure F G (fun i => f i ≠ 0) r) :
    (market w).val A B G 0 (eraseSum r f) ≤ (market w).val A B F 0 f := by
  classical
  have a : Allowed w.k.good A B G 0 (eraseSum r f) :=
    ⟨hf.source,hf.target,.const _,Runs.eraseSum hf.runs _⟩
  let W := F.support ∪ G.support
  have fw : F.On W := Format.on_iff.mpr Finset.subset_union_left
  have gw : G.On W := Format.on_iff.mpr Finset.subset_union_right
  refine by_lt fun z hz => (lists.le_iff hf (Desk.fits_layout _ fw)).mpr ?_
  intro ε y h lt
  have c := lists.click a (Desk.fits_layout _ gw) ((WithBot.coe_lt_coe.mpr lt).trans hz) h
  have p := (patch_erase w e).click fw c
  rwa [add_zero] at p

/-! ## Dominance -/

omit [Finite L] [Zero H] [QLinear C] in
lemma tap_piece {f g : L → Mor A.obj B.obj} (k : Kit C) (p : IsPiece A B F f g) :
    ∃ a b r, Adapter k A a ∧ Adapter k B b ∧ Erasure F F (fun l => f l ≠ 0) r ∧
      ∀ l, g l = a ≫ₐ eraseSum r f l ≫ₐ b := by
  obtain ⟨r,_,_,e,u,v,h⟩ := p
  refine ⟨_,_,r,⟨_,fun j => (loose_of_structural k (u j)).1,rfl⟩,
    ⟨_,fun j => (loose_of_structural k (v j)).1,rfl⟩,?_,h⟩
  constructor
  · intro i _ n
    obtain ⟨x,d⟩ := e.drop i trivial n
    exact ⟨x,fun j _ => d j trivial⟩
  · intro i j _ _
    exact e.localize i j trivial trivial

def Pieced (w : World I C H) (A B : Ports C) (F : Format (H × ℝ) L)
    (f : L → Mor A.obj B.obj) (u : cargo w A B L) :=
  ∀ i, ∃ (U : Type) (_ : Finite U),
    Nat.card U ≤ 4 ^ Nat.card (phase w.t i).pos ∧
    ∃ t : U → _, u i = (∑ᶠ j : U, t j) ∧
      ∀ j, IsPiece (A.pow (phase w.t i)) (B.pow (phase w.t i)) (wordsAt w.t F i) (load w.t A B f i) (t j)

lemma Pieced.patch {u : cargo w A B L} (p : Pieced w A B F f u) :
    Patch w A B F F f u (log 4) := by
  choose U fin le t eq piece using p
  choose a b r ha hb e act using fun i j => tap_piece w.k (piece i j)
  refine ⟨⟨U,fin⟩,a,b,r,?_,ha,hb,e,?_⟩
  · have s := small_words w.t (Fin 4)
    rw [Nat.card_fin,Nat.cast_ofNat] at s
    refine s.of_le (.of_forall fun i => ?_)
    change Nat.card (U i) ≤ Nat.card ((phase w.t i).pos → Fin 4)
    rw [Nat.card_fun,Nat.card_fin]
    exact le i
  · intro i l
    let := Fintype.ofFinite (U i)
    change u i l = ∑ᶠ j : U i, _
    rw [eq i,finsum_eq_sum_of_fintype,Finset.sum_apply,finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ => act i j l

lemma split_click (d : PowerDominated A B F f g h) (fw : F.On W)
    {ε z} (c : (booth w W A B F h).Click ε z) :
    (booth w W A B F f).Click (ε + log 4) z ∨ (booth w W A B F g).Click (ε + log 4) z := by
  choose u v p q add using fun i => d (phase w.t i)
  exact click_or (Pieced.patch (u := u) p) (Pieced.patch (u := v) q) (funext add) fw c

lemma dominance [TableLaw w] (lists : ListedMarket w) (audit : AuditJobs w)
    (hf : Allowed w.k.good A B F 0 f) (hg : Allowed w.k.good A B F 0 g)
    (hh : Allowed w.k.good A B F 0 h) (d : PowerDominated A B F f g h)
    (a : A.On W) (b : B.On W) (fw : F.On W) (root : (0,0) ∈ W) :
    (market w).val A B F 0 h ≤ max ((market w).val A B F 0 f)
      ((market w).val A B F 0 g) + ↑((1 + log 4)*tariff w.g W) := by
  have s := Desk.fits_layout w.t fw
  refine by_lt fun z hz => ?_
  rw [← sub_add_cancel z ((1 + log 4)*tariff w.g W),WithBot.coe_add]
  gcongr
  rcases split_click d fw (lists.click hh s hz one_pos) with c|c
  · exact (lists.pay audit hf s a b (Desk.seat_mem _) root c).trans (le_max_left ..)
  · exact (lists.pay audit hg s a b (Desk.seat_mem _) root c).trans (le_max_right ..)

end Salvage

public theorem discard {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}
    [TableLaw w] (lists : ListedMarket w) (audit : AuditJobs w) : Discard w where
  zero := Salvage.zero lists
  erase := by intros; exact Salvage.erase lists ‹_› _ ‹_›
  dominance W := by
    classical
    let W' := insert (0,0) W
    refine ⟨(1+log 4)*tariff w.g W', mul_nonneg
      (add_nonneg zero_le_one (log_nonneg (by norm_num))) (tariff_nonneg ..),?_⟩
    intro _ _ _ _ _ _ _ _ hf hg hh a b fw d
    have k : W ⊆ W' := Finset.subset_insert ..
    exact Salvage.dominance lists audit hf hg hh d (fun i => k (a i)) (fun i => k (b i))
      (fw.mono k) (Finset.mem_insert_self ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
