module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Keel.Lyre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.PairedSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Knot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Stow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Loft

/-!
# Costs and correspondence in depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C] [HasColimitsOfShape ℕ C]
variable {D : Type*} [Category* D] [Preadditive D] {p : Nat.Primes}
variable (K : Keel C D p)

open Rec Adic Ripple Keel P3.Paired

/-- Band projector. -/
def peak (R : Stack D) (s c : ℝ) (i : ℤ) :=
  𝟙 _ - R.move c s i ≫ R.move s c i

def crest (R : Stack D) (s c : ℝ) :=
  (R.slot c).dia (R.slot c) (peak R s c)

lemma crest_eq (R : Stack D) (s c : ℝ) (i : ℤ) :
    crest R s c i = 𝟙 _ - R.slide c s i ≫ R.slide s c i := by
  unfold crest peak Stack.slide
  rw [Slots.dia_dia,Slots.dia_sub,Slots.dia_id]

namespace Keel

variable {K} {H : Pair C ℤ} {A : PairedSlot p H} {R : Stack D} {r : Reactor R}

lemma Weighs.crest (w : K.Weighs r) (s c : ℝ) :
    K.Safe bill (crest R s c) := by
  have j : K.Safe bill (fun i => 𝟙 ((R.slot c).term i)) := .of_int fun i => K.int_id _
  exact (j.bounded.add (((w.slide c s).comp (w.slide s c)).bounded.neg)).congr
    fun i => by rw [crest_eq,Functor.map_sub,sub_eq_add_neg]

def duet (A : PairedSlot p H) (S : Slots D) (x : K.Tune A.lane S.lane) :
    K.Tune A.term S.term :=
  fun i => merge (std H.R i) ((S.sum i).image K.rev) (x (i-1)) (x i)

lemma Melodic.duet {m dly : ℕ} {fill : Prop} (S : Slots D) (x : K.Tune A.lane S.lane)
    (h : K.Melodic m dly fill x) (w : ∀ i, K.Sober (S.sum i).fixed) :
    K.Melodic m dly fill (duet A S x) :=
  .merge _ _ (h.reindex _ (bill_sub 1)) h w

end Keel
end BSD.P4.Landing

namespace BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat FM Local
open Subobject

variable {C : Type*} [Category* C] [Abelian C] [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]

open Rec Depth Knot Keel

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys D} {r : Regime}
  [T.Law] [T.RankComplete] [T.integral.RankComplete]
local notation "π" => SCat.forget T r
section
variable {p : ℕ} {K : Keel C (SCat T r) p}

namespace Keel.Obeys
variable (k : K.Obeys)
include k

lemma safe_charge {I : Type} {M N : I → SCat T r}
    {u : I → ℝ} {f : ∀ i, M i ⟶ N i} {a : ℝ}
    (h : ChargeAt u a (fun i => (π).map (f i))) : K.Safe u f :=
  let ⟨_,_,s⟩ := h
  k.safe s

lemma safe_single {X Y : SCat T r} (f : X ⟶ Y) :
    K.Safe (fun _ : Unit => 0) (fun _ => f) := by
  obtain ⟨_,h⟩ := ChargeAt.const (fun _ : Unit => 0) (potent_forget f)
  exact k.safe_charge h

lemma sober {X Y Z : SCat T r} {s : SumFrame X Y Z} (h : IntFrame (s.image π)) :
    K.Sober s :=
  ⟨k.integral h.inl, k.integral h.inr, k.integral h.fst, k.integral h.snd⟩

lemma hawser_tie (x : Hawser π K.rev)
    (h : IntSlots x.weak) (d : ∀ n, K.Tie (x.i n)) (n : ℤ) : K.Tie (x.hook n) :=
  x.tie d n (k.sober (h.sum n))

lemma weighs {R : Stack (RCat T r)} {q : Reactor R} (g : Annotated q) (h : q.Potent) :
    K.Weighs (q.raiseStrong h) where
  sober s i := k.sober ((g.int s).sum i)
  move s t := k.safe_charge (g.move s t)
  d s := k.safe_charge (g.d s)

lemma bound {X Y : SCat T r} (f : X ⟶ Y) :
    ∃ j : ℕ, (K.wt X).push (K.rev.map f) ≤ Adic.scale p (-j) (K.wt Y) :=
  let ⟨_,_,h⟩ := (k.safe_single f).bounded.big.choose_poly
  ⟨_,h ()⟩

end Keel.Obeys

namespace Keel
variable (K)

/-- Full knot of strong realization. -/
abbrev top (X : SCat T r) : Knot π K.rev := tops π K.rev X

/-- Confirmation of linkage for a potent arrow. -/
lemma raise {X Y : RCat T r} {f : X ⟶ Y} (h : f.Potent) :
    (K.top _).Lash (K.top _) f (K.rev.map (f.raiseStrong h)) :=
  .top (f.raiseStrong h)

lemma top_map {X Y : SCat T r} (f : X ⟶ Y) :
    (K.top X).Lash (K.top Y) ((π).map f) (K.rev.map f) := .top f

abbrev top_slots (X : Slots (SCat T r)) : Hawser π K.rev := Hawser.tops _ _ X

end Keel

namespace Knot.Lash
variable {x y : Knot (SCat.forget T r) K.rev} {f : x.weak ⟶ y.weak} {a : x.A ⟶ y.A}

lemma potent (h : x.Lash y f a) : f.Potent :=
  let ⟨g,e,_⟩ := h
  e ▸ potent_forget g

lemma agree (h : x.Lash y f a) :
    x.i ≫ K.rev.map (f.raiseStrong h.potent) = a ≫ y.i :=
  h.square rfl

lemma top_agree {Y : SCat T r} {f : x.weak ⟶ (π).obj Y}
    {a : x.A ⟶ K.rev.obj Y} (h : x.Lash (K.top Y) f a) :
    x.i ≫ K.rev.map (f.raiseStrong h.potent) = a :=
  h.agree.trans (comp_id _)

lemma bound {Y : SCat T r} {f : x.weak ⟶ (π).obj Y}
    {a : x.A ⟶ K.rev.obj Y} (h : x.Lash (K.top Y) f a)
    (k : K.Obeys) (e : K.Tie x.i) :
    ∃ j : ℕ, imageSubobject a ≤ Adic.scale p (-j) (K.wt Y) := by
  rw [← h.top_agree,e.image]
  exact k.bound _

lemma nsmul_reflect {n : ℕ} (h : x.Lash y (n • f) (n • a))
    (k : K.Obeys) (hn : 0 < n) : x.Lash y f a := by
  have hf : f.Potent := by
    obtain ⟨s,t,d,hd,e⟩ := h.potent
    exact ⟨s,t,d*n,mul_pos hd hn, by rw [mul_smul]; exact e⟩
  refine ⟨f.raiseStrong hf,rfl,?_⟩
  have e := h.square (g := n • f.raiseStrong hf) rfl
  rw [Functor.map_nsmul, Preadditive.comp_nsmul, Preadditive.nsmul_comp] at e
  have := (Frac.isLocal_none_iff _).mp (k.rational y.X) n hn
  rw [← cancel_mono (n • 𝟙 (K.rev.obj y.X)), Preadditive.comp_nsmul, comp_id,
    Preadditive.comp_nsmul, comp_id, e]

end Knot.Lash

end

/-! ## Readings combined with slots -/

open P3.Paired

variable {p : Nat.Primes} {K : Keel C (SCat T r) p}
  {H : Pair C ℤ} (A : PairedSlot p H)

abbrev pane (s : ℝ) : Slots C where
  lane n := (A.lane n).U s 0
  sum i := (std H.R i).subSum _ _

namespace Keel

lemma duet_app (S : Slots (SCat T r)) (x : K.Tune A.lane S.lane) (s : ℝ) (i : ℤ) :
    (duet A S x i).app s = (pane A s).dia (S.image K.rev) (fun n => (x n).app s) i :=
  Ripple.merge_app _ _ _ _ _

variable {Y : ℤ → SCat T r}

/-- Assemble the two directed readings of each term. -/
def chorus (x : ∀ b : Rest, K.Tune (fun i => A.lane (b.idx i)) Y) : K.Tune A.term Y :=
  fun i => Ripple.combine (std H.R i) (x .echo i) (x .new i)

variable (x : ∀ b : Rest, K.Tune (fun i => A.lane (b.idx i)) Y)

@[reassoc]
lemma chorus_feed (s : ℝ) (i : ℤ) (b : Rest) :
    (pane A s).feed b i ≫ (chorus A x i).app s = (x b i).app s := by
  rw [chorus, Ripple.combine_app]
  exact (pane A s).feed_input b i (fun c => (x c i).app s)

lemma melodic_chorus {m dly : ℕ} {fill : Prop} (h : ∀ b, K.Melodic m dly fill (x b)) :
    K.Melodic m dly fill (chorus A x) :=
  Melodic.combine _ (h .echo) (h .new)

variable {x A} (S : Slots (SCat T r))
  (u : Hawser (SCat.forget T r) K.rev)
  {s : ℝ} (col : ∀ n, u.A.lane n ⟶ (pane A s).lane n)

lemma lash_chorus (i : ℤ) {f : u.weak.term i ⟶ (π).obj (Y i)}
    (h : ∀ b : Rest, (u.lane (b.idx i)).Lash (K.top (Y i))
      (u.weak.feed b i ≫ f) (col _ ≫ (x b i).app s)) :
    (u.term i).Lash (K.top (Y i)) f
      (u.A.dia (pane A s) col i ≫ (chorus A x i).app s) :=
  u.from_feed i fun b => (h b).congr rfl (by rw [Slots.feed_dia_assoc, chorus_feed])

lemma lash_duet {y : K.Tune A.lane S.lane}
    {g : ∀ n, u.weak.lane n ⟶ (π).obj (S.lane n)}
    (h : ∀ n, (u.lane n).Lash (K.top (S.lane n)) (g n) (col n ≫ (y n).app s)) (i : ℤ) :
    (u.term i).Lash (K.top (S.term i)) (u.weak.dia (S.image π) g i)
      (u.A.dia (pane A s) col i ≫ (duet A S y i).app s) := by
  rw [duet_app,Slots.dia_dia]
  exact u.dia (K.top_slots S) h i

end Keel

omit [HasColimitsOfShape ℕ C]

abbrev outline (H : Pair C ℤ) : Slots C := ⟨H.R, std H.R⟩

lemma pane_arrow (s : ℝ) (i : ℤ) :
    ((A.term i).U s 0).arrow =
      (pane A s).dia (outline H) (fun n => ((A.lane n).U s 0).arrow) i :=
  BinSum.subSum_arrow (std H.R i) _ _

lemma pane_of_inr {s : ℝ} {i : ℤ} {W : C} {v : W ⟶ H.R i} {u : W ⟶ (pane A s).term i}
    (h : u ≫ ((A.term i).U s 0).arrow = v ≫ (std H.R i).inr) :
    ∃ f : W ⟶ (pane A s).lane i, f ≫ ((A.lane i).U s 0).arrow = v ∧
      f ≫ ((pane A s).sum i).inr = u := by
  have e : (u ≫ ((pane A s).sum i).snd) ≫ ((A.lane i).U s 0).arrow = v := by
    rw [assoc, ← (pane A s).dia_snd (outline H) (fun n => ((A.lane n).U s 0).arrow),
      ← pane_arrow, ← assoc, h]
    simp [outline]
  refine ⟨_,e,?_⟩
  erw [← cancel_mono ((A.term i).U s 0).arrow, h, assoc, pane_arrow, Slots.inr_dia,
    ← assoc, e]

end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
