module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Track

/-!
# Adjacency checks at the hub

We use the mixed-depth point (positive d, negative d+1) and both
arrows into it from diagonal points, so that:
* coevaluation at the mixed point can be calculated in two ways;
* evaluation at both diagonal points can be calculated from the
  evaluation at the mixed point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Log P3.Vol
open P4.Dawn P4.Snake P4.Maneuver
open Motion Gear

namespace Records
variable {A D : Type*} [Category* A] [Category* D] {P : A ⥤ D}

/-- Pass a pair of squares (both into a middle arrow) through P.
No explicit record of the middle arrow needed. -/
lemma fan {x y x' y' a b : A} {X Y X' Y' u v : D}
    {f : x ⟶ y} {f' : x' ⟶ y'} {l : x ⟶ a} {r : y ⟶ b}
    {l' : x' ⟶ a} {r' : y' ⟶ b}
    (h : a ⟶ b)
    {g : X ⟶ Y} {g' : X' ⟶ Y'} {s : X ⟶ u} {t : Y ⟶ v}
    {s' : X' ⟶ u} {t' : Y' ⟶ v}
    (hf : Records P f g) (hl : Records P l s) (hr : Records P r t)
    (left : f ≫ r = l ≫ h)
    (hf' : Records P f' g') (hl' : Records P l' s') (hr' : Records P r' t')
    (right : f' ≫ r' = l' ≫ h) :
    ∃ k : u ⟶ v, g ≫ t = s ≫ k ∧ g' ≫ t' = s' ≫ k :=
  let m := mkSend P hl.tgt hr.tgt h
  ⟨_, (hf.comp hr).eq (hl.comp m) left, (hf'.comp hr').eq (hl'.comp m) right⟩

end Records

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C]
  {W : C}
  {r s t : Region W}

namespace Grid

/-- Diagonal at d → hub. -/
abbrev fromLo : Beat.Turn where
  beat
    | .up n => .mono n
    | b => b
  pos := by rintro (n|n|n) <;> exact le_rfl
  neg := by
    rintro (n|n|n)
    · exact le_rfl
    · exact Nat.le_succ _
    · exact le_rfl

/-- Diagonal at d+1 → hub. -/
abbrev fromHi : Beat.Turn where
  beat
    | .up n => .mono (n+1)
    | b => b
  pos := by
    rintro (n|n|n)
    · exact le_rfl
    · exact Nat.le_succ _
    · exact le_rfl
  neg := by rintro (n|n|n) <;> exact le_rfl

variable (s)

lemma changeHub : (prec s).Change s.stage.Pos (Prod.map id Beat.up) :=
  .of_le (PBase.can_pull _ _ _ (Bound.Poly.refl walkParam)) id (fun _ => le_rfl)

abbrev hub := (changeHub s).functor

section
variable {x y : (pm s).Cat} {x' y' : (s.pm false).Cat}
  {f : x ⟶ y} {g : x' ⟶ y'}

lemma lo (h : Records (walk s) f g) :
    Records (hub s) ((fromLo.spin s).map f) g := by
  cases h.src; cases h.tgt; rw [← h.map_eq]
  exact Records.of_eq ((fromLo.precChange s).re.map_map (changeHub s).re f)

lemma hi (h : Records (walk s) f g) :
    Records (hub s) ((fromHi.spin s).map f) (s.up.map g) := by
  cases h.src; cases h.tgt; rw [← h.map_eq]
  exact Records.of_eq <|
    ((fromHi.precChange s).re.map_map (changeHub s).re f).trans
      ((changeWalk s).re.map_map s.stage.adj.re f).symm

end

/-! Now on transition arrows. These are simply reindexed projections. -/

lemma lo_π (X : PCat s.stage) :
    Records (hub s) (fromLo.π s X) (𝟙 (s.soft X)) :=
  Records.of_eq <| (changeHub s).re_π ((point s).obj X) (fromLo.shift high).level high.level

lemma lo_ι (X : PCat s.stage) :
    Records (hub s) (fromLo.ι s X) (s.ι X) :=
  Records.of_eq <| (changeHub s).re_π ((point s).obj X) (fromLo.shift low).level low.level

lemma hi_π (X : PCat s.stage) :
    Records (hub s) (fromHi.π s X) (s.π X) :=
  Records.of_eq <| (changeHub s).re_π ((point s).obj X) (fromHi.shift high).level high.level

lemma hi_ι (X : PCat s.stage) :
    Records (hub s) (fromHi.ι s X) (𝟙 (s.up.obj (s.soft X))) :=
  Records.of_eq <| (changeHub s).re_π ((point s).obj X) (fromHi.shift low).level low.level

variable {s}

lemma adj_neg (s : Region W) (X Y : PCat s.stage)
    {f : lower s X ⟶ lower s Y} {g : s.soft X ⟶ s.soft Y}
    (hf : Records (walk s) f g) (h : ∀ m, StableNeg m X Y f) :
    s.ι X ≫ s.up.map g = g ≫ s.ι Y := by
  obtain ⟨k, l, r⟩ := Records.fan f
    (lo s hf) (lo_ι s X) (lo_ι s Y) (h fromLo)
    (hi s hf) (hi_ι s X) (hi_ι s Y) (h fromHi)
  rw [Category.comp_id, Category.id_comp] at r
  rw [r, l]

variable (h : r.Joint s t)

lemma hubPair : StrictPairing (k h).biAdd h.k.biAdd (hub r) (hub s) (hub t) :=
  reindex_strict _ _ (changeHub _).re (changeHub _).re (changeHub _).re

lemma hub_pair {x x' : (pm r).Cat} {y y' : (pm s).Cat}
    {a a' : (r.pm false).Cat} {b b' : (s.pm false).Cat}
    {f : x ⟶ x'} {g : y ⟶ y'} {f' : a ⟶ a'} {g' : b ⟶ b'}
    (hf : Records (hub r) f f') (hg : Records (hub s) g g') :
    Records (hub t) ((k h).map f g) (h.k.map f' g') :=
  (hubPair h).pair hf hg

variable (X : PCat r.stage) (Y : PCat s.stage) (V : t.Vacuum Place.cost)

/-- Coevaluation after diagonal reindexing. -/
abbrev CoD := V.softD ⟶ h.k.obj (r.soft X) (s.soft Y)

/-- Evaluation after diagonal reindexing. -/
abbrev EvD := h.k.obj (r.soft X) (s.soft Y) ⟶ V.softD

variable {h X Y V}

lemma canvas_id (V : t.Vacuum Place.cost) :
    Records (hub t) (𝟙 (canvas V)) (𝟙 V.softD) :=
  .id rfl

lemma hiCo {f : Co h X Y V} {g : CoD h X Y V} (hf : Records (walk t) f g) :
    Records (hub t) ((fromHi.spin t).map f) (h.upCo g) :=
  hi t hf

lemma hiEv {f : Ev h X Y V} {g : EvD h X Y V} (hf : Records (walk t) f g) :
    Records (hub t) ((fromHi.spin t).map f) (h.upEv g) :=
  hi t hf

/-- Coevaluation agrees at hub from either diagonal point. -/
lemma adj_co {f : Co h X Y V} {g : CoD h X Y V}
    (hf : Records (walk t) f g) (a : ∀ m, StableCo m f) :
    h.upCo g ≫ h.k.map (r.π X) (𝟙 _) =
      g ≫ h.k.map (𝟙 _) (s.ι Y) := by
  obtain ⟨_, l, u⟩ := Records.fan f
    (lo t hf) (canvas_id V) (hub_pair h (lo_π r X) (lo_ι s Y)) (a fromLo)
    (hiCo hf) (canvas_id V) (hub_pair h (hi_π r X) (hi_ι s Y)) (a fromHi)
  exact u.trans l.symm

/-- The two evaluations come from the hub evaluation; hence agree
on common domain by interchange. -/
lemma adj_ev {f : Ev h X Y V} {g : EvD h X Y V}
    (hf : Records (walk t) f g) (a : ∀ m, StableEv m f) :
    h.k.map (r.ι X) (𝟙 _) ≫ h.upEv g =
      h.k.map (𝟙 _) (s.π Y) ≫ g := by
  obtain ⟨_, l, u⟩ := Records.fan f
    (lo t hf) (hub_pair h (lo_ι r X) (lo_π s Y)) (canvas_id V) (a fromLo)
    (hiEv hf) (hub_pair h (hi_ι r X) (hi_π s Y)) (canvas_id V) (a fromHi)
  rw [Category.comp_id] at l u
  rw [u, l]
  simp only [← Category.assoc, ← Kronecker.map_comp, Category.id_comp, Category.comp_id]

end Grid

variable {T : Theme}

/-! ## From facewise tests to the full transition identities -/

structure ClosedAdd {M : Type*} [AddMonoid M] (P : M → Prop) : Prop where
  zero : P 0
  add (x y : M) : P x → P y → P (x+y)

namespace Promotion

variable {k : Tonality} {b : ℤ} (l : Lyrics T k b) (f : l.factors) (n : ℤ)

/-- Test coevaluation by its components. -/
lemma into
    (P : (l.u ⟶ (k.μ .ba).obj (l.right.curve.X n) (l.back n)) → Prop)
    (Q : ∀ i, (l.u ⟶ (k.μ .ba).obj (l.right.faces.obj i) (l.back n)) → Prop)
    (add : ClosedAdd P)
    (insert : ∀ i a, Q i a → P (a ≫ (k.μ .ba).map (l.right.frame.ι n i) (𝟙 _)))
    (h : ¬ IsZero (l.back n) → ∀ i, Q i (l.inFace f n i)) :
    P (f.η n) := by
  by_cases hz : IsZero (l.back n)
  · exact ((k.μ .ba).isZero₂ _ hz).eq_of_tgt 0 (f.η n) ▸ add.zero
  let := Fintype.ofFinite (Faces T.B)
  erw [← Category.comp_id (f.η n), ← ((l.right.frame.map ((k.μ .ba).right (l.back n))).total n),
      Preadditive.comp_sum]
  refine Finset.sum_induction _ P add.add add.zero fun i _ => ?_
  erw [← Category.assoc]
  exact insert i _ (h hz i)

/-- Test evaluation by its components. -/
lemma out
    (P : ((k.μ .al).obj (l.back n) (l.left.curve.X n) ⟶ l.w) → Prop)
    (Q : ∀ i, ((k.μ .al).obj (l.back n) (l.left.faces.obj i) ⟶ l.w) → Prop)
    (add : ClosedAdd P)
    (insert : ∀ i a, Q i a → P ((k.μ .al).map (𝟙 _) (l.left.frame.π n i) ≫ a))
    (h : ¬ IsZero (l.back n) → ∀ i, Q i (l.outFace f n i)) :
    P (f.e n) := by
  by_cases hz : IsZero (l.back n)
  · exact ((k.μ .al).isZero₁ hz _).eq_of_src 0 (f.e n) ▸ add.zero
  let := Fintype.ofFinite (Faces T.L)
  erw [← Category.id_comp (f.e n), ← ((l.left.frame.map ((k.μ .al).left (l.back n))).total n),
      Preadditive.sum_comp]
  refine Finset.sum_induction _ P add.add add.zero fun i _ => ?_
  erw [Category.assoc]
  exact insert i _ (h hz i)

end Promotion

namespace Grid

section
variable {A : Type*} [Category* A] {S : A ⥤ A} {x y z : A}

private def Follows (a : S.obj x ⟶ x) (b : S.obj y ⟶ y) (f : x ⟶ y) : Prop :=
  S.map f ≫ b = a ≫ f

private lemma follows_id (a : S.obj x ⟶ x) : Follows a a (𝟙 x) := by simp [Follows]

private lemma follows_comp {a : S.obj x ⟶ x} {b : S.obj y ⟶ y} {c : S.obj z ⟶ z}
    {f : x ⟶ y} {g : y ⟶ z} (hf : Follows a b f) (hg : Follows b c g) :
    Follows a c (f ≫ g) := by
  unfold Follows at *
  rw [Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

private lemma follows_closed [Preadditive A] [S.Additive]
    (a : S.obj x ⟶ x) (b : S.obj y ⟶ y) : ClosedAdd (Follows a b) := by
  constructor
  · simp [Follows]
  · intro f g hf hg
    unfold Follows at *
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]

end

variable {m : Beat.Turn} {h : r.Joint s t}

private lemma follows_pair (h : r.Joint s t)
    {x x' : (pm r).Cat} {y y' : (pm s).Cat}
    {a : (m.spin r).obj x ⟶ x} {b : (m.spin s).obj y ⟶ y}
    {a' : (m.spin r).obj x' ⟶ x'} {b' : (m.spin s).obj y' ⟶ y'}
    {f : x ⟶ x'} {g : y ⟶ y'} (hf : Follows a a' f) (hg : Follows b b' g) :
    Follows (S := m.spin t) ((k h).map a b) ((k h).map a' b') ((k h).map f g) := by
  unfold Follows at *
  have e : (m.spin t).map ((k h).map f g) = (k h).map ((m.spin r).map f) ((m.spin s).map g) :=
    (k h).reindex_map (k h) (m.precChange r).re (m.precChange s).re (m.precChange t).re f g
  erw [e, ← (k h).map_comp, ← (k h).map_comp, hf, hg]

variable {X X' : PCat r.stage} {Y Y' : PCat s.stage}
  {V : t.Vacuum Motion.Place.cost}

lemma StableCo.closed (m : Beat.Turn) (h : r.Joint s t) (X Y V) :
    ClosedAdd (StableCo (h := h) (X := X) (Y := Y) (V := V) m) :=
  follows_closed (S := m.spin t) (x := canvas V) (y := (k h).obj (upper r X) (lower s Y))
    (𝟙 (canvas V)) ((k h).map (m.π r X) (m.ι s Y))

lemma StableEv.closed (m : Beat.Turn) (h : r.Joint s t) (X Y V) :
    ClosedAdd (StableEv (h := h) (X := X) (Y := Y) (V := V) m) :=
  follows_closed (S := m.spin t) (x := (k h).obj (lower r X) (upper s Y)) (y := canvas V)
    ((k h).map (m.ι r X) (m.π s Y)) (𝟙 (canvas V))

private lemma follows_leg (m : Beat.Turn) (s : Region W)
    {X X' : PCat s.stage} {g : X ⟶ X'} (hg : Forward g) :
    Follows (m.π s X) (m.π s X') ((forward s).map (s.read hg)) :=
  m.π_natural s hg

lemma StableCo.insert {f : Co h X Y V} (hf : StableCo m f)
    {g : X ⟶ X'} (hg : Forward g) :
    StableCo m (show Co h X' Y V from f ≫ (k h).map ((forward r).map (r.read hg)) (𝟙 _)) :=
  follows_comp (S := m.spin t) (x := canvas V) (f := f)
    (y := (k h).obj (upper r X) (lower s Y)) (b := (k h).map (m.π r X) (m.ι s Y)) (a := 𝟙 (canvas V)) hf
    (follows_pair h (follows_leg m r hg) (follows_id (m.ι s Y)))

lemma StableEv.insert {f : Ev h X Y V} (hf : StableEv m f)
    {g : Y' ⟶ Y} (hg : Forward g) :
    StableEv m (show Ev h X Y' V from (k h).map (𝟙 _) ((forward s).map (s.read hg)) ≫ f) :=
  follows_comp (S := m.spin t) (z := canvas V) (g := f) (c := 𝟙 (canvas V))
    (follows_pair h (follows_id (m.ι r X)) (follows_leg m s hg)) hf

end Grid

namespace Combo

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid

variable {p : Backdrop W} (X : Combo T p) (f : X.track.factors)

abbrev delta (n) : lower p.a (X.N.term (n+1)) ⟶ lower p.a (X.N.term n) := f.δ n
abbrev co (n) : Co (p.joint .ba) (X.B.term n) (X.N.term n) X.u := f.η n
abbrev ev (n) : Ev (p.joint .al) (X.N.term n) (X.L.term n) X.w := f.e n

variable {X f} {d : Beat.Turn}

private lemma track_sounds {n} (h : ¬ IsZero (X.track.back n)) : Sounds T n :=
  of_not_not fun hn => h (X.N.off_track hn)

lemma Stays.stableCo (a : X.Stays f d) (n) : StableCo d (X.co f n) :=
  Promotion.into X.track f n
    (StableCo (h := p.joint .ba) (X := X.B.term n) (Y := X.N.term n) (V := X.u) d)
    (fun i => StableCo (h := p.joint .ba) (X := X.B.face i) (Y := X.N.term n) (V := X.u) d)
    (StableCo.closed ..)
    (fun i _ hi => StableCo.insert hi (X.B.drv.ι n i))
    (fun h i => a.co (track_sounds h) i)

lemma Stays.stableEv (a : X.Stays f d) (n) : StableEv d (X.ev f n) :=
  Promotion.out X.track f n
    (StableEv (h := p.joint .al) (X := X.N.term n) (Y := X.L.term n) (V := X.w) d)
    (fun i => StableEv (h := p.joint .al) (X := X.N.term n) (Y := X.L.face i) (V := X.w) d)
    (StableEv.closed ..)
    (fun i _ hi => StableEv.insert hi (X.L.drv.π n i))
    (fun h i => a.ev (track_sounds h) i)

lemma Stays.stableNeg (a : X.Stays f d) (n) :
    StableNeg d (X.N.term (n+1)) (X.N.term n) (X.delta f n) := by
  by_cases h : Sounds T n
  · by_cases h' : Sounds T (n+1)
    · exact a.delta h' h
    · exact ((d.spin p.a).map_isZero (X.N.off_track h')).eq_of_src ..
  · exact (X.N.off_track h).eq_of_tgt ..

variable (X f)

/-! ## Diagonal coefficients and adjacent identities -/

abbrev dDelta (n) : p.a.soft (X.N.term (n+1)) ⟶ p.a.soft (X.N.term n) :=
  (X.restrict f).δ n

abbrev dCo (n) : CoD (p.joint .ba) (X.B.term n) (X.N.term n) X.u :=
  (X.restrict f).η n

abbrev dEv (n) : EvD (p.joint .al) (X.N.term n) (X.L.term n) X.w :=
  (X.restrict f).e n

lemma adj_delta (h : ∀ d, X.Stays f d) (n) :
    p.a.ι (X.N.term (n+1)) ≫ p.a.up.map (X.dDelta f n) =
      X.dDelta f n ≫ p.a.ι (X.N.term n) :=
  Grid.adj_neg _ _ _ (f := X.delta f n)
    (X.playback.push_delta f n) (fun d => (h d).stableNeg n)

lemma adj_co (h : ∀ d, X.Stays f d) (n) :
    (p.joint .ba).upCo (X.dCo f n) ≫ (p.joint .ba).k.map (p.b.π (X.B.term n)) (𝟙 _) =
      X.dCo f n ≫ (p.joint .ba).k.map (𝟙 _) (p.a.ι (X.N.term n)) :=
  Grid.adj_co (f := X.co f n) (X.playback.push_co f n)
    (fun d => (h d).stableCo n)

lemma adj_ev (h : ∀ d, X.Stays f d) (n) :
    (p.joint .al).k.map (p.a.ι (X.N.term n)) (𝟙 _) ≫ (p.joint .al).upEv (X.dEv f n) =
      (p.joint .al).k.map (𝟙 _) (p.l.π (X.L.term n)) ≫ X.dEv f n :=
  Grid.adj_ev (f := X.ev f n) (X.playback.push_ev f n)
    (fun d => (h d).stableEv n)

/-! ## Strict delay on diagonal -/

variable {X f}

private lemma heated_closed {x y : (pm r).Cat} :
    ClosedAdd ((pm r).Heated (allowed T r) (X := x) (Y := y)) :=
  ⟨.zero, fun _ _ => PMBase.Heated.add⟩

private lemma warm {x y : (pm r).Cat} {x' y' : (r.pm false).Cat}
    {a : x ⟶ y} {b : x' ⟶ y'} (e : Records (walk r) a b)
    (ha : (pm r).Heated (allowed T r) a) : (r.pm false).Warm b := by
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact (ha.reindex (changeWalk r).re (r.stage.Pos.allows_of_nonneg T.pos.le).base).warm T.pos

lemma Cozy.warmDelta (k : X.Cozy f) (n) : (p.a.pm false).Warm (X.dDelta f n) :=
  warm (T := T) (X.playback.push_delta f n) (show (pm p.a).Heated (allowed T _) (X.delta f n) from by
    by_cases h : Sounds T n
    · by_cases h' : Sounds T (n+1)
      · exact k.delta h' h
      · rw [(X.N.off_track h').eq_of_src (X.delta f n) 0]
        exact .zero
    · rw [(X.N.off_track h).eq_of_tgt (X.delta f n) 0]
      exact .zero)

lemma Cozy.warmCo (k : X.Cozy f) (n) : (p.ba.pm false).Warm (X.dCo f n) :=
  warm (T := T) (X.playback.push_co f n) <|
    Promotion.into X.track f n
      ((pm p.ba).Heated (allowed T _))
      (fun _ => (pm p.ba).Heated (allowed T _))
      heated_closed (fun _ _ u => u.post _)
      (fun h => k.co (track_sounds h))

lemma Cozy.warmEv (k : X.Cozy f) (n) : (p.al.pm false).Warm (X.dEv f n) :=
  warm (T := T) (X.playback.push_ev f n) <|
    Promotion.out X.track f n
      ((pm p.al).Heated (allowed T _))
      (fun _ => (pm p.al).Heated (allowed T _))
      heated_closed (fun _ _ u => u.pre _)
      (fun h => k.ev (track_sounds h))

end Combo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
