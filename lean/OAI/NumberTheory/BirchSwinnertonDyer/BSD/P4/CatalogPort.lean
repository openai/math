module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog.CatalogPush

/-!
# Catalog port operations

Compatible sensed transactions from ordinary growth and stacking, with
the integral comparisons as realizations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory

variable (R : Realization) [R.World]
variable {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {a : Budget α} {b : Budget β}
    {A : α → AxBlock ℝ I} {B : β → AxBlock ℝ J}

abbrev probes (a : Budget α) (A : α → AxBlock ℝ I) (w : α → Wrd I) :
    ∀ s : Sonde R a A, s.Room :=
  fun s => s.sense.X (w s.i)

abbrev inflateTw (a : Budget α) (e : I ↪ J) : TMap (OTb a I) (OTb a J) :=
  Twist.inflateMap (Ctrl.const a.u R.ref) e

abbrev growTw (r : β → α) (le : (a.comp r).LinLe b) (e : I ↪ J) :
    TMap (OTb a I) (OTb b J) :=
  (Twist.reindexMap r le.lin).trans (inflateTw R b e)

abbrev joinTw (a : Budget α) (e : I ↪ K) (f : J ↪ K) :
    TMap₂ (OTb a I) (OTb a J) (OTb a K) :=
  Twist.joinMap (Ctrl.const a.u R.ref) e f

namespace Sonde

variable {R}

omit [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]

lemma tw_grow (t : Sonde R b B) (A : α → AxBlock ℝ I)
    (r : β → α) (le : (a.comp r).LinLe b) (e : I ↪ J) (x : OTb a I) :
    t.tw (.ord b J) (growTw R r le e x) =
      LegTwist.inflateTMap t.sense.ref e ((t.over a A r).tw (.ord a I) x) := by
  apply LegTwist.ext <;> simp [growTw, inflateTw]

lemma tw_join {C : α → AxBlock ℝ K} (u : Sonde R a C) (A : α → AxBlock ℝ I)
    (B : α → AxBlock ℝ J)
    (e : I ↪ K) (f : J ↪ K) (x : OTb a I) (y : OTb a J) :
    u.tw (.ord a K) (joinTw R a e f x y) =
      LegTwist.joinMap u.sense.ref e f ((u.withBlock A).tw (.ord a I) x)
        ((u.withBlock B).tw (.ord a J) y) := by
  apply LegTwist.ext <;> simp [joinTw]
  rfl

end Sonde

def growPort (r : β → α) (le : (a.comp r).LinLe b) (e : I ↪ J)
    (h : ∀ i, (A (r i)).Sub e (B i)) (w : α → Wrd I) :
    Scan.GrowPort (.ord a I) (.ord b J) r (fun i => (h i).subset) (growTw R r le e)
      (probes R a A w) (probes R b B (fun i => (w (r i)).reaxis e)) where
  tw t := LegTwist.inflateTMap t.sense.ref e
  test t := (t.over a A r).sense.grow e ((h t.i).map phy) (w (r t.i))
  degree t x := (t.tw_grow A r le e x).symm
  rays := (Twist.reindexMap_rays _ _).trans (Twist.inflateMap_rays _ _ _)
  rays' _ := LegTwist.inflateTMap_rays _ _ _

abbrev inflatePort (a : Budget α) (e : I ↪ J) {B : α → AxBlock ℝ J}
    (h : ∀ i, (A i).Sub e (B i)) (w : α → Wrd I) :
    Scan.GrowPort (.ord a I) (.ord a J) id (fun i => (h i).subset) (inflateTw R a e)
      (probes R a A w) (probes R a B (fun i => (w i).reaxis e)) :=
  growPort R id (.refl a) e h w

variable {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}

def stackPort (a : Budget α)
    (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (A i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (A i).s (C i).s) (w : α → Wrd I) (v : α → Wrd J) :
    Scan.StackPort (.ord a I) (.ord a J) (.ord a K)
      (fun i => ⟨(h i).subset, (k i).subset, hd i⟩) (joinTw R a e f)
      (probes R a A w) (probes R a C v)
      (probes R a D (fun i => (w i).reaxis e * (v i).reaxis f)) where
  tw u := LegTwist.joinMap u.sense.ref e f
  test u := (u.withBlock A).sense.stack e f ((h u.i).map phy) ((k u.i).map phy)
    (AxBlock.disjoint_map phy (hd u.i)) (w u.i) (v u.i)
  degree u x y := (u.tw_join A C e f x y).symm
  left := Twist.joinMap_left_rays _ _ _ _
  right := Twist.joinMap_right_rays _ _ _ _
  left' _ := LegTwist.joinMap_left_rays _ _ _ _
  right' _ := LegTwist.joinMap_right_rays _ _ _ _

namespace Catalog

variable {R} {M : ModelPlan} {n : ℕ∞} (G : Catalog R M n)
variable {w : α → Wrd I} (hw : M.OK n a A w)

lemma pulls (r : β → α) (le : (a.comp r).LinLe b) :
    (G.scan hw).Pulls r le (G.scan (hw.reindex r le)) :=
  ⟨G.reindex hw r le, G.reindex_test hw r le⟩

lemma fits_grow (r : β → α) (le : (a.comp r).LinLe b) (e : I ↪ J)
    (h : ∀ i, (A (r i)).Sub e (B i)) (hB : ∀ i, M.Allows (B i)) :
    (growPort R r le e h w).Fits (G.scan hw)
      (G.scan ((hw.reindex r le).reaxis hB (fun _ => e)))
      (G.grow hw r le e h hB) :=
  G.push_grow hw r le e h hB

lemma fits_inflate (e : I ↪ J)
    (h : ∀ i, (A i).Sub e (C i)) (hC : ∀ i, M.Allows (C i)) :
    (inflatePort R a e h w).Fits (G.scan hw)
      (G.scan (hw.reaxis hC (fun _ => e))) (G.inflate hw e h hC) :=
  G.push_inflate hw e h hC

lemma fits_stack {v : α → Wrd J} (hv : M.OK n a C v)
    (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (A i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (A i).s (C i).s)
    (hp : M.OK n a D (fun i => (w i).reaxis e * (v i).reaxis f)) :
    (stackPort R a e f h k hd w v).Fits
      (G.scan hw) (G.scan hv) (G.scan hp) (G.stack hw hv e f h k hd hp) :=
  G.stacks_stack hw hv e f h k hd hp

end Catalog
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
