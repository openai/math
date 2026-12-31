module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
import OAI.NumberTheory.Langlands.BUP.Matches.UltraRank
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Aperture gates

Run the Bulletin's exact aperture quote through returns.
The Home parameter needs only be matched via the *final*
representation; Quote itself handles non-summable gate
costs, with controlled tolerance rather than identity.
We use here the aperture-preserving exact leg
payload on T (with workspace extension already absorbed);
the miss is identified after displays, with multiplicative
scales exactly one.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Cache Sweep _root_.CategoryTheory DG Filter Topology UpperHalfPlane

variable {M : Type} {C D : DGCat.{0}}

/-- Evaluate a coupon on a mask. -/
abbrev press (r : Nick M C D) (w : M) : r.src.h ⟶ r.tgt.h :=
  (underlying _ _).map (r.cash w)

namespace Gift

lemma miss_cash [Stable D] (P : Price D.triCat) {r s : Row M D.Obj}
    (e : r ≅ s) (w : M) (p : ℝ) : miss P p (r.cash w) = miss P p (s.cash w) :=
  (miss_square P p (e.hom.comm w)).symm

lemma miss_across [Stable C] [Stable D] {r : Nick M C C} {s : Nick M D D}
    {f : C ⟶ D} (sq : r.Square s f f)
    {P : Price C.triCat} {Q : Price D.triCat} (h : f.Shows P Q 1)
    {v : C.Obj} {u : D.Obj} (e : f.obj v ≅ u) (w : M) (p : ℝ) :
    miss P p ((press r w).app v) = miss Q p ((press s w).app u) :=
  (miss_display (DMap.shows_one.mp h) p ((press r w).app v)).symm.trans
    (miss_cash Q ((sq.eval v).some ≪≫ s.plays.mapIso e) w p)

lemma miss_transport [Stable D] {r : Nick M C C} {s : Nick M D D}
    {f : C ⟶ D} (sq : r.Square s f f) (Q : Price D.triCat)
    {F : C.Obj ⥤ D.Obj} (n : f.h ≅ F)
    (v : C.Obj) (w : M) (p : ℝ) :
    miss Q p (F.map ((press r w).app v)) =
      miss Q p ((press s w).app (F.obj v)) :=
  miss_cash Q ((r.eval v).moveIso n.symm ≪≫ (sq.eval v).some ≪≫
    s.plays.mapIso (n.app v)) w p

variable {I : Type} {U : UFrame I} [U.CI] {E : I → DGCat.{0}} [∀ i, Stable (E i)]

lemma tendsto_miss [BUP.Law] {K : BUP U E} {P : ∀ i, Price (E i).triCat}
    (m : K.MatchesNow P) {x y : K.pre.Obj} (f : x ⟶ y) (p : ℝ) :
    Tendsto (fun i => miss (P i) p ((K.eval i).h.map f)) U.f
      (𝓝 (miss (K.nowPrice P m.priced) p (K.q.h.map f))) := by
  have t : Tendsto (fun i => (P i).r p (y.1 i)) U.f
      (𝓝 ((K.nowPrice P m.priced).r p (K.ob y))) := by
    unfold BUP.nowPrice
    rw [m.r]
    exact (m.bulk.mp y.2).tendsto_r p
  exact t.sub (m.tendsto_rk p f)

private def aNick (M : Type) (C : DGCat.{0}) : Nick M C C :=
  ⟨DMap.rep (𝟙 C), DMap.rep (𝟙 C), fun _ => 𝟙 _⟩

variable {X : Dial} {x : I → Dial} {K : BUP U (fun i => (x i).C)}

lemma Sample.miss_limit [BUP.Law]
    {f : X.C ⟶ K.cat} (d : ScanDial X x K f)
    {r : Nick M X.C X.C} {S : ∀ i, Set (Nick M (x i).C (x i).C)}
    (h : Sample K K f f r S) :
    ∃ b : ∀ i, Nick M (x i).C (x i).C, (∀ᶠ i in U.f, b i ∈ S i) ∧
    ∀ v (u : K.pre.Obj), Nonempty (f.obj v ≅ K.ob u) →
    ∀ w z p,
      Tendsto (fun i => miss ((x i).price z) p ((press (b i) w).app (u.1 i))) U.f
        (𝓝 (miss (X.price z) p ((press r w).app v))) := by
  obtain ⟨a, c, old, span, many⟩ := h
  have : ∀ i, Nonempty (Nick M (x i).C (x i).C) := fun _ => ⟨aNick ..⟩
  let b i := Classical.epsilon fun d =>
    d ∈ S i ∧ c.Square d (K.eval i).arr (K.eval i).arr
  have freq : ∀ᶠ i in U.f, b i ∈ S i ∧ c.Square (b i) (K.eval i).arr (K.eval i).arr :=
    many.mono fun _ e => Classical.epsilon_spec e
  refine ⟨b, freq.mono fun _ e => e.1, ?_⟩
  rintro v u ⟨e⟩ w z p
  let Q := K.nowPrice (fun i => (x i).price z) (d.fare z).priced
  have e' : miss (X.price z) p ((press r w).app v) =
      miss Q p (K.q.h.map ((press c w).app u)) :=
    (miss_across old (d.shows z) e w p).trans
      (miss_transport span Q (DMap.hMk K.q) u w p).symm
  rw [e']
  refine (tendsto_miss (d.fare z) ((press c w).app u) p).congr' ?_
  exact freq.mono fun i sq =>
    miss_transport sq.2 ((x i).price z) (K.eval i).hArr u w p

variable {Y X' Y' Z : Dial}
variable {a : Gift M X Y} {a' : Gift M X' Y'}
variable {fx : X.C ⟶ X'.C} {fy : Y.C ⟶ Y'.C} {e : X'.C ⟶ Z.C}

lemma Step.miss_eq (h : a.Step a' fx fy e) {y c} (hc : c ∈ a.T y) :
    ∃ c' ∈ a'.T y, ∀ w v z p,
      miss (X.price z) p ((press c w).app v) =
      miss (X'.price z) p ((press c' w).app (fx.obj v)) := by
  obtain ⟨c', hc', _, l, r⟩ := h.T hc
  refine ⟨c', hc', fun w v z p => ?_⟩
  have d : (fx ≫ e).Shows (X.price z) (Z.price z) 1 := by
    simpa using (h.showX z).trans (h.showZ z)
  exact (miss_across l d (DMap.objComp fx e v) w p).trans
    (miss_across r (h.showZ z) (Iso.refl _) w p).symm

/-- The press coverage through gates at one width. -/
def Door (a : Gift M X Y) (B : Bulletin) (home : ℚ → Set X.C.Obj) (τ : Task M)
    (y : ℚ) (ξ : ℝ) : Prop :=
  ∀ c ∈ a.T y, B.Quote home (press c τ.mask) τ.a ((y : ℝ) - τ.label) ξ a.rate

variable {B : Bulletin} {home : ℚ → Set X.C.Obj} {τ : Task M} {y : ℚ} {ξ : ℝ}

lemma Step.door {house : ℚ → Set X'.C.Obj} (h : a.Step a' fx fy e)
    (p : Park X X' fx home house) (g : a'.Door B house τ y ξ) :
    a.Door B home τ y ξ := by
  intro c hc
  obtain ⟨c', hc', eq⟩ := h.miss_eq hc
  rw [h.rate]
  exact (g c' hc').cross h.showX p (eq τ.mask)

end Gift

section

variable {I : Type} {U : UFrame I} {x y : I → Dial}

/-- Keep the house after a whole itinerary. -/
def Parked {E : I → DGCat.{0}} [∀ i, Stable (E i)] (K : BUP U E) (f : C ⟶ K.cat)
    (home : ℚ → Set C.Obj) (house : ∀ i, ℚ → Set (E i).Obj) : Prop :=
  ∀ s, ∀ v ∈ home s, ∃ u : K.pre.Obj, Nonempty (f.obj v ≅ K.ob u) ∧
    ∀ᶠ i in U.f, ∃ w ∈ house i s, Nonempty (u.1 i ≅ w)

variable {X Y : Dial}
variable {K : BUP U (fun i => (x i).C)} {L : BUP U (fun i => (y i).C)}
variable {f : X.C ⟶ K.cat} {g : Y.C ⟶ L.cat}
variable {B : Bulletin} {home : ℚ → Set X.C.Obj}
variable {house : ∀ i, ℚ → Set (x i).C.Obj}
variable {τ : Task M} {z : ℚ} {ξ : ℝ}

abbrev Gift.ScanDial.passport (h : Gift.ScanDial X x K f) : Passport U X x :=
  ⟨K, h.fare, f, h.shows⟩

lemma Parked.parks (p : Parked K f home house) (h : Gift.ScanDial X x K f) :
    h.passport.Parks home house := by
  intro s v hv
  obtain ⟨u, e, l⟩ := p s v hv
  exact ⟨u.1, ⟨u.2, e⟩, l⟩

variable [U.CI] [BUP.Law]

lemma Gift.Scan.door
    {a : Gift M X Y} {b : ∀ i, Gift M (x i) (y i)}
    (h : a.Scan b K L f g) (p : Parked K f home house)
    (q : ∀ᶠ i in U.f, (b i).Door B (house i) τ z ξ) :
    a.Door B home τ z ξ := by
  intro c hc
  obtain ⟨c', good, eq⟩ := (h.T hc).miss_limit h.showX
  refine h.showX.passport.quote (β := fun i => press (c' i) τ.mask)
    h.rate (p.parks h.showX) ?_ ?_
  · rintro v w ⟨hw, e⟩
    exact eq v ⟨w, hw⟩ e τ.mask
  · exact q.mp (good.mono fun i ok t => t (c' i) ok)

lemma Returns.door
    {d : Set (Task M)} {a : Parcel M X Y} {b : ∀ i, Parcel M (x i) (y i)}
    {j : K.cat ⟶ C}
    (h : Returns d b K L j a f g) (t : τ ∈ d) (p : Parked K f home house)
    (q : ∀ᶠ i in U.f, (b i τ).Door B (house i) τ z ξ) :
    (a τ).Door B home τ z ξ := by
  induction h with
  | scan h => exact (h τ t).door p q
  | step fx _ _ _ _ h _ ih =>
    refine (h τ t).door (house := fun s => fx.obj '' home s)
      (fun _ _ m => ⟨_, ⟨_, m, rfl⟩, ⟨Iso.refl _⟩⟩) (ih ?_)
    rintro s _ ⟨v, hv, rfl⟩
    obtain ⟨u, ⟨e⟩, g⟩ := p s v hv
    exact ⟨u, ⟨(DMap.objComp fx _ v).symm ≪≫ e⟩, g⟩

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
