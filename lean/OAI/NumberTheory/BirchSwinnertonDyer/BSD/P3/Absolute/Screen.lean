module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Camera.Mount
public import OAI.NumberTheory.BirchSwinnertonDyer.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceRead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EW.Generators

/-!
# Palette levels for deck comparison

Vary coloring through finite quotients of G, an ambient global group.
The Weil-group map is compatible via degree and color with the deck
action on tiles.

`Screen`: input to the comparison. The ordinary face diagram
is given as a compatible system of mounts, and the comparison
on those reads cochains by color.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open Mobile

variable {C : Type u} [Category.{v} C]
variable [Abelian C]


open Common
variable {G D : Type} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]

structure View (p : Nat.Primes) {G D : Type} [Group G] [TopologicalSpace G]
    [Group D] [TopologicalSpace D] (ι : D →ₜ* G) where
  q : GQ →ₜ* G
  surj : Function.Surjective q
  deg : D →ₜ* Multiplicative ZHat
  w : WeilGroup p →* D
  degree (x) : deg (w x) = 1 ↔ x.deg = 0
  deck (x) : q (WeilGroup.deck x).g = ι (w x)

variable {ι : D →ₜ* G} {L L' L'' : OpenNormalSubgroup G}
variable {M : CRep ℤ D} {j : ℕ}

/-- A function on a tuple is determined at a finite level. -/
def Visible {A B : Type*} (L : OpenNormalSubgroup G) (f : (A → G) → B) : Prop :=
  ∀ x y, (∀ i, L.quotient (x i) = L.quotient (y i)) → f x = f y

lemma Visible.mono {A B : Type*} {f : (A → G) → B} (h : Visible L f) (k : L' ≤ L) :
    Visible L' f :=
  fun _ _ e => h _ _ (fun i => L.quotient_eq.mpr (k (L'.quotient_eq.mp (e i))))

abbrev matrix (M : CRep ℤ D) (d : D) : Deck.Under M ⟶ Deck.Under M :=
  ModuleCat.ofHom (M.ρ d)

variable [IsTopologicalGroup G] [CompactSpace G]

namespace View
variable (v : View p ι)

abbrev colors (L : OpenNormalSubgroup G) : Coloring where
  Color := G ⧸ L.toSubgroup
  paint := (L.quotient.comp v.q).toMonoidHom
  loc := (IsLocallyConstant.iff_continuous _).mpr (L.quotient.comp v.q).continuous
  surj := L.quotient_surjective.comp v.surj

lemma dye (L : OpenNormalSubgroup G) (x) :
    (v.colors L).dye (WeilGroup.deck x) = L.quotient (ι (v.w x)) :=
  congrArg L.quotient (v.deck x)

def coarse (e : L' ≤ L) : (v.colors L').Push (v.colors L) where
  send := QuotientGroup.map _ _ (.id _) e
  eq _ := rfl

lemma coarse_send (e : L' ≤ L) (g : G) :
    (v.coarse e).send (L'.quotient g) = L.quotient g := rfl

lemma mem {x} : x ∈ (v.colors L).kernel p ↔ v.w x ∈ Deck.K ι v.deg L := by
  rw [Coloring.mem_kernel,v.dye,← v.degree]
  exact and_congr_right (fun _ => QuotientGroup.eq_one_iff _)

lemma kernel (L) : (Deck.K ι v.deg L).comap v.w = (v.colors L).kernel p :=
  SetLike.ext (fun _ => v.mem.symm)

abbrev Tuple (L) := ℝ → Tile p (v.colors L)

def dyeAt (a : Tile p (v.colors L)) : G := (L.quotient_surjective a.color).choose

lemma hue (a : Tile p (v.colors L)) : L.quotient (v.dyeAt a) = a.color :=
  (L.quotient_surjective a.color).choose_spec

/-- Color representatives for a vertex tuple. -/
def hues {A : Type} (a : v.Tuple L) (u : A → ℝ) (i : A) := v.dyeAt (a (u i))

lemma hues_eq {A : Type} (a : v.Tuple L) (u : A → ℝ) (i : A) :
    L.quotient (v.hues a u i) = (a (u i)).color :=
  v.hue _

lemma hues_same {A : Type} {a b : v.Tuple L} {u : A → ℝ}
    {J : Finset ℝ} {s : Faces J} (h : Same s a b) (k : ∀ i, u i ∈ s.val) :
    v.hues a u = v.hues b u := funext fun _ => congrArg _ (h _ (k _))

lemma hues_coarse {A : Type} (e : L' ≤ L) (a : v.Tuple L') (u : A → ℝ) (i) :
    L.quotient (v.hues (project (v.coarse e) a) u i) = L.quotient (v.hues a u i) := by
  rw [hues_eq,← v.coarse_send e,hues_eq]
  rfl

lemma hues_shift {A : Type} (x) (a : v.Tuple L) (u : A → ℝ) (i) :
    L.quotient (v.hues (shift a x) u i) = L.quotient (v.hues a u i * ι (v.w x)) := by
  rw [map_mul,hues_eq,hues_eq,← v.dye]
  rfl

end View

abbrev PW (E : ModuleCat.{0} ℤ ⥤ C) := E ⋙ Pro.const

variable {E : ModuleCat.{0} ℤ ⥤ C} [E.Additive]
variable {J : Finset ℝ} {X : Diagram J (Pro C)}

abbrev MapType (E : ModuleCat.{0} ℤ ⥤ C) [E.Additive] (M : CRep ℤ D) (ι : D →ₜ* G)
    (X : Diagram J (Pro C)) :=
  (Deck.wire (PW E)).obj (M.ambient ι) ⟶ chain X

open EW (gen)

structure Screen (v : View p ι) (ev : MapType E M ι X)
    (N : Camera J I p (E.obj (Deck.Under M))) where
  spin : WeilGroup p →* N.Op
  unit (x) {P Q} (h : P ≤ Q) : N.entry P ≫ N.fire (spin x) h =
    E.map (matrix M (v.w x)) ≫ N.entry Q
  floor : OpenNormalSubgroup G
  splits : Deck.Splits M ι floor
  mount {L : OpenNormalSubgroup G} : L ≤ floor → N.Mount spin (v.colors L) X
  compat {L L' : OpenNormalSubgroup G} (e : L' ≤ L) (h : L ≤ floor) :
    (mount h).inc ≫ N.refineMap (v.coarse e) = (mount (e.trans h)).inc
  reads {L : OpenNormalSubgroup G} (h : L ≤ floor) {j : ℕ}
    (f : (M.ambient ι).X j) (hf : Visible L f.1)
    (s : Faces J) (hs : s.val.card = j+1) (a : v.Tuple L) :
    gen (PW E) f ≫ ev.f j ≫ (F J).π X j s ≫ (mount h).inc.app s ≫
        (N.board (v.colors L)).atTile s a =
      gen (M := Deck.Under M) (PW E) (f.1 (v.hues a (FaceRead.vertices s.val hs))) ≫
        (N.board (v.colors L)).leg s a

namespace Screen

variable {v : View p ι} {ev : MapType E M ι X}
variable {N : Camera J I p (E.obj (Deck.Under M))} (S : Screen v ev N)
variable {s t : Faces J} {u : Fin (j+1) → ℝ}


/-- Use colors indexed by good levels. -/
abbrev Level := {L : OpenNormalSubgroup G // L ≤ S.floor}

variable {d d' d'' : S.Level}

abbrev palette (d : S.Level) := v.colors d.val

abbrev paper (d : S.Level) := N.board (S.palette d)
abbrev Y (d : S.Level) := N.whole (S.palette d)
abbrev tile (d : S.Level) := (S.paper d).atTile
abbrev refineMap (e : d' ≤ d) : S.Y d ⟶ S.Y d' :=
  N.refineMap (v.coarse e)
abbrev turn (d : S.Level) := N.turn S.spin (S.palette d)
abbrev inc (d : S.Level) : X ⟶ S.Y d := (S.mount d.property).inc

lemma refine_mono (e : d' ≤ d) (s) : Mono ((S.refineMap e).app s) :=
  Camera.Mount.refine_mono (S.compat e d.property) s

lemma cancel (e : d' ≤ d) {Z : Pro C} {f g : Z ⟶ (S.Y d).obj s}
    (h : f ≫ (S.refineMap e).app s = g ≫ (S.refineMap e).app s) : f = g :=
  (S.refine_mono e s).right_cancellation _ _ h

lemma refine_id (d : S.Level) :
    S.refineMap (le_refl d) = 𝟙 _ := by
  unfold refineMap
  rw [Subsingleton.elim (v.coarse _) (.id _), N.refine_id]

@[reassoc] lemma refine_two (e : d' ≤ d) (e' : d'' ≤ d') (s) :
    (S.refineMap e).app s ≫ (S.refineMap e').app s =
      (S.refineMap (e'.trans e)).app s := by
  rw [← NatTrans.comp_app,N.refine_two]; unfold refineMap
  rw [Subsingleton.elim ((v.coarse _).trans _) (v.coarse _)]

@[reassoc] lemma inc_refine (e : d' ≤ d) (s) :
    (S.inc d).app s ≫ (S.refineMap e).app s = (S.inc d').app s :=
  congrArg (fun f => f.app s) (S.compat e d.property)

@[reassoc] lemma turn_refine (e : d' ≤ d) (x s) :
    (S.turn d x).app s ≫ (S.refineMap e).app s =
      (S.refineMap e).app s ≫ (S.turn d' x).app s :=
  congrArg (fun f => f.app s) (N.turn_refine S.spin (v.coarse e) x)

/-! ## At a finite level -/

abbrev lit (E : ModuleCat.{0} ℤ ⥤ C) [E.Additive] (M : CRep ℤ D) :
    M →+ ((PW E).obj EW.Z ⟶ Pro.const.obj (E.obj (Deck.Under M))) :=
  gen (PW E) (M := Deck.Under M)

variable (u)

/-- Evaluate a cochain at one level. -/
def ray (d : S.Level) (u : Fin (j+1) → ℝ) (hu : ∀ i, u i ∈ s.val)
    (f : (Fin (j+1) → G) → M) :
    (PW E).obj EW.Z ⟶ (S.Y d).obj s :=
  (S.paper d).draw (fun a => lit E M (f (v.hues a u)) ≫ (S.paper d).leg s a)
    (fun _ _ h => by rw [Category.assoc, Wallpaper.along, v.hues_same h hu])

lemma ray_tile (hu : ∀ i, u i ∈ s.val)
    (f : (Fin (j+1) → G) → M) (a) :
    S.ray d u hu f ≫ S.tile d s a = lit E M (f (v.hues a u)) ≫ (S.paper d).leg s a :=
  (S.paper d).draw_atTile ..

lemma ray_add (hu : ∀ i, u i ∈ s.val) (f g : (Fin (j+1) → G) → M) :
    S.ray d u hu (f + g) = S.ray d u hu f + S.ray d u hu g :=
  (S.paper d).whole_ext (fun _ => by
    rw [Preadditive.add_comp, ray_tile, ray_tile, ray_tile,
        Pi.add_apply,map_add,Preadditive.add_comp])

lemma ray_const (hu : ∀ i, u i ∈ s.val) (x : M) :
    S.ray d u hu (fun _ => x) =
      lit E M x ≫ (N.legs (S.palette d)).app s :=
  (S.paper d).whole_ext (fun _ => by rw [ray_tile, Category.assoc,
    Wallpaper.start_atTile])

lemma ray_natural (hu : ∀ i, u i ∈ s.val)
    (f : (Fin (j+1) → G) → M) (e : s ⟶ t) :
    S.ray d u hu f ≫ (S.Y d).map e =
      S.ray d u (fun i => leOfHom e (hu i)) f :=
  (S.paper d).whole_ext (fun _ => by
    rw [Category.assoc, Wallpaper.map_atTile _ e, ← Category.assoc, ray_tile, ray_tile,
        Category.assoc, Wallpaper.along])

lemma ray_refine (e : d' ≤ d) (hu : ∀ i, u i ∈ s.val)
    (f : (Fin (j+1) → G) → M) (h : Visible d.val f) :
    S.ray d u hu f ≫ (S.refineMap e).app s = S.ray d' u hu f :=
  (S.paper d').whole_ext (fun a => by
    rw [Category.assoc, Camera.refine_tile, ← Category.assoc, ray_tile, ray_tile, Category.assoc,
        N.fly_leg _ _ (𝟙 _) (by
          intro P Q k; rw [N.fire_one,N.entry_r,Category.id_comp]),
        Pro.const.map_id, Category.id_comp,h _ _ (v.hues_coarse e a u)])

@[reassoc] lemma lit_matrix (x : M) (d : D) :
    lit E M x ≫ Pro.const.map (E.map (matrix M d)) = lit E M (M.ρ d x) :=
  EW.gen_map (PW E) (M := Deck.Under M) x (matrix M d)

lemma ray_turn (hu : ∀ i, u i ∈ s.val)
    (f : (Fin (j+1) → G) → M) (h : Visible d.val f) (x) :
    S.ray d u hu f ≫ (S.turn d x).app s =
      S.ray d u hu (fun g => M.ρ (v.w x) (f (fun i => g i * ι (v.w x)))) :=
  (S.paper d).whole_ext (fun a => by
    rw [Category.assoc, Camera.turn_tile, ← Category.assoc,ray_tile,ray_tile,
        Category.assoc, N.fly_leg _ _ _ (S.unit x)]
    erw [lit_matrix_assoc (E := E) (M := M), h _ _ (v.hues_shift x a u)]
    rfl)

lemma ray_d (y : Fin (j+2) → ℝ) (hy : ∀ i, y i ∈ s.val)
    (f : (Fin (j+1) → G) → M) :
    S.ray d y hy (Simplex.δ f) =
      ∑ k : Fin (j+2), ((-1 : ℤ) ^ k.val) • S.ray d (y ∘ k.succAbove) (fun _ => hy _) f :=
  (S.paper d).whole_ext (fun a => by
    rw [ray_tile, Simplex.δ, map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_zsmul,Preadditive.zsmul_comp,Preadditive.zsmul_comp,ray_tile]
    rfl)

lemma ray_ambient (f : (M.ambient ι).X j) (hf : Visible d.val f.1)
    (hs : s.val.card = j+1) :
    S.ray d (FaceRead.vertices s.val hs) (FaceRead.mem _ _) f.1 =
      gen (PW E) f ≫ ev.f j ≫ (F J).π X j s ≫ (S.inc d).app s :=
  (S.paper d).whole_ext (fun a => by
    rw [ray_tile, Category.assoc, Category.assoc, Category.assoc]
    exact (S.reads d.property f hf s hs a).symm)

abbrev K (d : S.Level) := Deck.K ι v.deg d.val
abbrev cover (d : S.Level) := Deck.Cover M ι v.deg d.val

/-- A cover cochain viewed as a function with values in M. -/
def val (f : (S.cover d).X j) (x : Fin (j+1) → G) : M := f.1 x

lemma val_add (f g : (S.cover d).X j) : S.val (f+g) = S.val f + S.val g := rfl

lemma continuous_val (f : (S.cover d).X j) : Continuous (S.val f) := f.1.continuous

lemma invariant (f : (S.cover d).X j) (w) (h : w ∈ S.K d) (x) :
    M.ρ w (S.val f (fun i => x i * ι w)) = S.val f x := by
  have eq : S.val f (fun i => x i * ι w) = M.ρ w⁻¹ (S.val f x) := f.2 x ⟨w,h⟩
  rw [eq, ← Module.End.mul_apply, ← map_mul,mul_inv_cancel,map_one]
  rfl

lemma val_d (f : (S.cover d).X j) :
    S.val ((S.cover d).d j ↑(j+1) f) = Simplex.δ (S.val f) := by
  rw [CRep.ambient_d]
  rfl

abbrev incl (d : S.Level) : M.ambient ι ⟶ S.cover d := Deck.inc ..
abbrev res (e : d' ≤ d) : S.cover d ⟶ S.cover d' := Deck.res _ _ _ e
abbrev const (d : S.Level) : Deck.Under M ⟶ (S.cover d).X 0 :=
  Deck.const _ _ _ _ (S.splits.mono d.property)

lemma val_const (x : Deck.Under M) :
    S.val (j := 0) (S.const d x) = fun _ => x := rfl

lemma val_incl (f : (M.ambient ι).X j) :
    S.val ((S.incl d).f j f) = f.1 := rfl

lemma val_res (e : d' ≤ d) (f : (S.cover d).X j) :
    S.val ((S.res e).f j f) = S.val f := rfl

abbrev act [IsTopologicalGroup D] (d : S.Level) (x : WeilGroup p) : S.cover d ⟶ S.cover d :=
  Deck.act M ι v.deg d.val (v.w x)

lemma val_act [IsTopologicalGroup D] (f : (S.cover d).X j) (x) :
    S.val ((S.act d x).f j f) =
      fun g => M.ρ (v.w x) (S.val f (fun i => g i * ι (v.w x))) := rfl

lemma common (d d' : S.Level) : ∃ k : S.Level, k ≤ d ∧ k ≤ d' :=
  ⟨⟨d.val ⊓ d'.val, inf_le_left.trans d.property⟩,
    _root_.inf_le_left (a := d.val) (b := d'.val),
    _root_.inf_le_right (a := d.val) (b := d'.val)⟩

lemma deeper [TotallyDisconnectedSpace G] [DiscreteTopology M]
    (d' : S.Level) (f : (S.cover d).X j) :
    ∃ k ≤ d', Visible k.val (S.val f) := by
  obtain ⟨k,e,h⟩ := ((Filter.eventually_le_atBot d'.val).and
    (OpenNormalSubgroup.eventually_tuple (S.continuous_val f))).exists
  exact ⟨⟨k,e.trans d'.property⟩,e,h⟩

end Screen
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
