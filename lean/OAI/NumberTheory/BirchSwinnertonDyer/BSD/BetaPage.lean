module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BetaSense
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FiLens

/-!
# Expansion of Betti columns mod prime powers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Realization.TestF

open _root_.CategoryTheory CategoryTheory Log Proj.Hom

variable {R : Realization} {p : Nat.Primes} {n : ℕ}
variable {A B A' B' U U' : Raw R.A}

lemma zsmul {f a} (h : R.TestF (X := A) (Y := B) p n f a) (m : ℤ) :
    R.TestF p n (m • f) (m • a) := by
  cases m
  · simpa using h.nsmul _
  · simpa using (h.nsmul _).neg

lemma sum {α : Type*} [Fintype α] {f : α → (A.finite p ⟶ B.finite p)} {a : α → _}
    (h : ∀ i, R.TestF p n (f i) (a i)) :
    R.TestF p n (∑ i, f i) (∑ i, a i) := by
  classical
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h _).add ih

lemma coupled (f : A.rational ⟶ B.rational) (f' : A'.rational ⟶ B'.rational)
    (v : A ⟶ U) (e : B ⟶ U)
    (v' : A' ⟶ U') (e' : B' ⟶ U') [IsIso e'.rational]
    (hf : f ≫ e.rational = v.rational)
    (hf' : f' ≫ e'.rational = v'.rational)
    (a : A.finite p ⟶ A'.finite p) (b : B.finite p ⟶ B'.finite p)
    (h : ∀ n, ∃ x y z, R.TestF p n a x ∧ R.TestF p n b y ∧
      x ≫ (R.trialF p n).map v' = (R.trialF p n).map v ≫ z ∧
      y ≫ (R.trialF p n).map e' = (R.trialF p n).map e ≫ z) :
    a ≫ f'.toFinite p = f.toFinite p ≫ b := by
  obtain ⟨k,hk,g,hg⟩ := clear_to_integral f
  have eq : g ≫ e = k • v :=
    rational_inj (by rw [rational_comp, hg, Preadditive.nsmul_comp, hf, rational_nsmul])
  have := finite_iso p e'
  apply ncancel hk
  rw [← Preadditive.nsmul_comp (f := f.toFinite p), ← toFinite_nsmul, ← hg, rational_toFinite]
  apply (cancel_mono (e'.finite p)).mp
  rw [Preadditive.nsmul_comp, Category.assoc, ← rational_toFinite p e', ← toFinite_comp, hf',
    rational_toFinite, rational_toFinite]
  refine joint (fun n => ?_)
  obtain ⟨x,y,z,hx,hy,hv,he⟩ := h n
  refine ⟨_, (hx.comp (finite R p n v')).nsmul _, ?_⟩
  have t := ((finite R p n g).comp hy).comp (finite R p n e')
  rw [hv]
  rw [Category.assoc _ y, he, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    eq, Functor.map_nsmul, Preadditive.nsmul_comp] at t
  exact t

end BSD.P2.Realization.TestF

namespace BSD.P4.Viewer

open _root_.CategoryTheory CategoryTheory P2

universe h

variable {P Q : Type*} [Category.{h} P] [Category.{h} Q] [Preadditive P] [Preadditive Q]
variable {F : P ⥤ Q} [F.Additive]
variable {x y x' y' : Q}

section
variable {X Y X' Y' : Obj P}

lemma peer_zsmul (r : Viewer F X x) (s : Viewer F Y y) (n : ℤ) (f) :
    r.peer s (n • f) = n • r.peer s f := by
  cases n <;> simp

lemma peer_square (r : Viewer F X x) (s : Viewer F Y y) (r' : Viewer F X' x')
    (s' : Viewer F Y' y')
    {a : X ⟶ X'} {b : Y ⟶ Y'} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g g'}
    (hf : r.peer s f = g) (hf' : r'.peer s' f' = g') (h : a ≫ f' = f ≫ b) :
    r.peer r' a ≫ g' = g ≫ s.peer s' b := by
  rw [← hf, ← hf', ← peer_comp, h, peer_comp _ s]
end

open SharedCat

variable {I : Type*} [Finite I] {T : Type*} [Preorder T]
variable {X Y X' Y' : Sh I T (Obj P)} {d : T}

lemma peer_degree (r : Viewer F ((Γ X).obj d) x) (s : Viewer F ((Γ Y).obj d) y)
    (r' : Viewer F ((Γ X').obj d) x') (s' : Viewer F ((Γ Y').obj d) y')
    {a : X ⟶ X'} {b : Y ⟶ Y'} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g g'}
    (hf : r.peer s ((Γmap f).app d) = g) (hf' : r'.peer s' ((Γmap f').app d) = g')
    (h : a ≫ f' = f ≫ b) :
    r.peer r' ((Γmap a).app d) ≫ g' = g ≫ s.peer s' ((Γmap b).app d) :=
  peer_square _ _ _ _ hf hf' (by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Γmap_comp, ← Γmap_comp, h])

lemma peer_go {e} (r : Viewer F ((Γ X).obj d) x) (s : Viewer F ((Γ X).obj e) y)
    (r' : Viewer F ((Γ X').obj d) x') (s' : Viewer F ((Γ X').obj e) y')
    (a : X ⟶ X') {le : d ≤ e} {g g'}
    (hf : r.peer s ((Γ X).go le) = g) (hf' : r'.peer s' ((Γ X').go le) = g') :
    r.peer r' ((Γmap a).app d) ≫ g' = g ≫ s.peer s' ((Γmap a).app e) :=
  peer_square _ _ _ _ hf hf' ((Γmap a).naturality _).symm

private lemma peer_weighted (r : Viewer F ((Γ X).obj d) x) (s : Viewer F ((Γ X').obj d) x')
    {ι : Type*} [Fintype ι] (v : ι → ℤ) (a : ι → (X ⟶ X')) :
    r.peer s ((Γmap (∑ i, v i • a i)).app d) =
      ∑ i, v i • r.peer s ((Γmap (a i)).app d) := by
  let p : (X ⟶ X') →+ (x ⟶ x') :=
    { toFun := fun f => r.peer s ((Γmap f).app d)
      map_zero' := by simp
      map_add' := fun f g => by simp }
  change p _ = ∑ i, v i • p (a i)
  simp only [map_sum, map_zsmul]

lemma peer_code (r : Viewer F ((Γ X).obj d) x) (s : Viewer F ((Γ X').obj d) x')
    (u : Viewer F ((Γ Y).obj d) y)
    {ι : Type*} [Fintype ι] {v : ι → ℤ}
    {a : ι → (X ⟶ X')} {b : ι → (Y ⟶ Y')}
    {π : X ⟶ Y} {π' : X' ⟶ Y'} {f : Y' ⟶ Y} {φ : Y ⟶ Y}
    (h : ∀ i, a i ≫ π' = π ≫ b i) (hφ : ∑ i, v i • (b i ≫ f) = φ)
    {k l m} (hk : r.peer u ((Γmap π).app d) = k)
    (hl : s.peer u ((Γmap (π' ≫ f)).app d) = l)
    (hm : u.peer u ((Γmap φ).app d) = m) :
    (∑ i, v i • r.peer s ((Γmap (a i)).app d)) ≫ l = k ≫ m := by
  have he : (∑ i, v i • a i) ≫ (π' ≫ f) = π ≫ φ := by
    simp_rw [Preadditive.sum_comp, Preadditive.zsmul_comp, ← Category.assoc,
      h, Category.assoc, ← Preadditive.comp_zsmul (f := π), ← Preadditive.comp_sum, hφ]
  rw [← peer_weighted, ← hm]
  exact peer_degree r u s u hk hl he
end BSD.P4.Viewer
namespace BSD.P4.WX.Box

open _root_.CategoryTheory CategoryTheory P2 Log

variable {C : Context} {W : WX C} (k : W.Probe)
variable {x y : W.Tray} (hx : x.Solid) (hy : y.Solid)

lemma peer_slot {d} {A B : W.vp} {r : RepBy (x.box d).sec A} {s : RepBy (y.box d).sec B}
    {f : x.slot ⟶ y.slot} {g : x.skin k ⟶ y.skin k} {a}
    (h : r.Rel s ((Γmap f).app d) a)
    (t : (hx.test k).NatRel (hy.test k) f g) :
    (lamp k hx r).peer (lamp k hy s) ((Γmap g).app (tw k d)) = k.raw.map (a.raw k.i) :=
  peer_lamp k hx hy _ _ h (t d)

lemma slot_π (hl : x.leaf.Solid) :
    (hl.test k).NatRel (hx.test k) x.π (sensorπ k x) :=
  (W.scan hx.valid).natRel_π hx.reg hx.regSense k

end BSD.P4.WX.Box


namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat WX.Box Scroll

variable {C : Context} (B : Bead C)
variable {P : Width}

lemma pageHolster (C : Context) : (master C).W.Holster [] :=
  ⟨fun _ hw => Station.slotNil _ hw, hub_bounded C⟩

def ink (V : Primary) (hs : B.roofS ≤ P) (hp : B.roof V ≤ P)
    (p : Nat.Primes) (i : V.obj.ι) :
    (B.wireSec P).finite p ⟶ (B.sec V P).finite p :=
  ((atopF (B.bookS.rep hs) p).send (atopF ((B.book V).rep hp) p)
    ((Γmap ((pageHolster C).beta () B.lo V p i)).app _)).raw B.x

namespace Day

variable {B} (d : B.Day)
variable (V : Primary)
variable (hs : B.roofS ≤ P) (hp : B.roof V ≤ P)

abbrev inkSense (ps) (i) := d.watch.beta ps () B.lo V i

abbrev inkPeer (hs : B.roofS ≤ P) (hp : B.roof V ≤ P) (i) :=
  (d.pageView B.bookS hs).peer (d.pageView (B.book V) hp)
    ((Γmap (d.inkSense V [] i)).app (d.date P))

lemma test_ink (i) : C.R.TestF d.p d.n (B.ink V hs hp d.p i) (d.inkPeer V hs hp i) :=
  WX.Tray.test_slotF d.k (B.bookS.rep hs) ((B.book V).rep hp)
    ((pageHolster C).rel_beta () B.lo V d.p i) ((pageHolster C).test_betaFi () B.lo V d.p i B.x d.n) (RepBy.rel_send ..)

abbrev inkBand (P) (τ) (i) :=
  (d.bandView 1 P τ).peer (d.bandView (plus V B.lo) P τ)
    ((Γmap (d.inkSense V (d.cuts τ) i)).app (d.date P))

abbrev inkBead (τ) (i) :=
  (d.beadView 1 τ).peer (d.beadView (plus V B.lo) τ)
    ((Γmap (d.inkSense V (d.cuts τ) i)).app d.zero)

lemma ink_take (τ i) :
    d.inkPeer V hs hp i ≫ d.red.map (B.take (B.book V) hp τ) =
    d.red.map (B.take B.bookS hs τ) ≫ d.inkBand V P τ i :=
  Viewer.peer_degree _ _ _ _ (d.peer_take B.bookS hs τ)
    (d.peer_take (B.book V) hp τ) (d.watch.beta_mul_pi (d.cuts τ) () B.lo V i)

lemma ink_rise (hn : nominal C ≤ P) (τ i) :
    d.inkBead V τ i ≫ d.red.map (B.rise (plus V B.lo) hn τ) =
    d.red.map (B.rise 1 hn τ) ≫ d.inkBand V P τ i :=
  Viewer.peer_go _ _ _ _ (d.inkSense V (d.cuts τ) i)
    (d.peer_rise 1 hn τ) (d.peer_rise _ hn τ)

variable {h : ℝ} (he : P infinity = h) (j : ℕ)

abbrev run (C : Context) (j : ℕ) := (master C).days j

abbrev printSlot (w) := (run C j).pad d.k w

abbrev padπ (w) : d.house w ⟶ d.printSlot j w := QSlot.π _ _

abbrev printView (he : P infinity = h) (j : ℕ) :
    Viewer d.k.forget ((Γ (d.printSlot j 1)).obj (d.date P)) (d.red.obj (B.paneObj h j)) :=
  (run C j).paneLamp d.k he

lemma peer_padπ :
    (d.pageView B.bookS hs).peer (d.printView he j)
      ((Γmap (d.padπ j 1)).app (d.date P)) = d.red.map (B.expandS P h j) := by
  have e := (run C j).rel_readPage B.toSpec hs he
  rewrite [pageRep_master] at e
  exact (peer_slot d.k _ _ e (slot_π d.k ((run C j).paneSolid 1) ((master C).sheetSolid _))).trans
    (congrArg d.red.map ((run C j).read_raw he B.toSpec B.x))

lemma peer_hue (φ) :
    (d.printView he j).peer (d.printView he j)
      ((Γmap ((run C j).sensedHue d.k φ)).app (d.date P)) = d.red.map (B.paneSector h j φ) := by
  let n := run C j
  have e := peer_slot d.k (n.paneSolid 1) (n.paneSolid 1) (n.paneRep_paint φ he)
    ((n.paintHas φ).listenedRel d.k)
  exact e.trans (congrArg d.red.map (n.paint_raw h φ B.toSpec B.x))

abbrev sensedPrism (i) :=
  d.padπ j (plus V B.lo) ≫ (run C j).sensedRow d.k V B.lo i

lemma peer_prism (i) :
    (d.pageView (B.book V) hp).peer (d.printView he j)
      ((Γmap (d.sensedPrism V j i)).app (d.date P)) = d.red.map (B.expand V i P h j) := by
  have e := (run C j).rel_readPrimary B.toSpec V i hp he
  rewrite [pageRep_master] at e
  exact (peer_slot d.k ((master C).sheetSolid _) ((run C j).paneSolid 1) e
    ((slot_π d.k ((run C j).paneSolid _) ((master C).sheetSolid _)).horiz
      (((run C j).rowHas V B.lo i).listenedRel d.k))).trans
    (congrArg d.red.map ((run C j).readPrimary_raw B.toSpec V i hp he B.x))

include he in
lemma peer_print {v i φ} (hv : V.Codes d.p d.n v i φ) :
    (∑ l, v l • d.inkPeer V hs hp l) ≫ d.red.map (B.expand V i P h j) =
    d.red.map (B.expandS P h j) ≫ d.red.map (B.paneSector h j φ) :=
  Viewer.peer_code _ _ (d.printView he j)
    (fun l => d.watch.beta_mul_pi [(run C j).cut d.k] () B.lo V l)
    ((run C j).read_code d.k V B.lo hv) (d.peer_padπ hs he j)
    (d.peer_prism V hp he j i) (d.peer_hue he j φ)

end Day

variable (V : Primary) (hs : B.roofS ≤ P) (hp : B.roof V ≤ P)
variable (p : Nat.Primes) (τ : ℕ)

def inkVec (hs : B.roofS ≤ P) (hp : B.roof V ≤ P) (p : Nat.Primes)
    (v : V.obj.ι → ℤ) :=
  ∑ i, v i • B.ink V hs hp p i

open Realization

lemma ink_print {h : ℝ} (he : P infinity = h) (j n) {v i φ}
    (hv : V.Codes p n v i φ) :
    C.R.TestF p n (B.inkVec V hs hp p v ≫ (B.expand V i P h j).finite p)
      ((C.R.trialF p n).map (B.expandS P h j ≫ B.paneSector h j φ)) := by
  let d : B.Day := ⟨p,n⟩
  have heq := d.peer_print V hs hp he j hv
  rw [CategoryTheory.Functor.map_comp]
  exact heq ▸ (TestF.sum (fun i => (d.test_ink V hs hp i).zsmul (v i))).comp (.finite ..)

lemma ink_file (i)
    (b : (B.S τ).finite p ⟶ (B.L V τ).finite p)
    (hb : ∀ n, C.R.TestF p n b (Day.mk (B := B) p n |>.inkBead V τ i)) :
    B.ink V hs hp p i ≫ (B.restrict V P τ).toFinite p =
    (B.restrictS P τ).toFinite p ≫ b := by
  refine TestF.coupled (B.file B.bookS P τ) (B.file (B.book V) P τ)
    _ (B.rise 1 (B.reaches hs) τ)
    _ (B.rise (plus V B.lo) (B.reaches hp) τ)
    (B.file_rise B.bookS hs τ) (B.file_rise (B.book V) hp τ) _ _ ?_
  intro n
  let d : B.Day := ⟨p,n⟩
  exact ⟨_, _, _, d.test_ink V hs hp i, hb n, d.ink_take V hs hp τ i, d.ink_rise V _ τ i⟩

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
