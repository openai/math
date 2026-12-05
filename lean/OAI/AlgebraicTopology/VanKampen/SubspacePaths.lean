module

public import OAI.AlgebraicTopology.VanKampen.Subdivision
public import OAI.AlgebraicTopology.VanKampen.Winding

namespace OAI

@[expose] public section

/-!
# Working with path classes and subspaces
-/
namespace AlgebraicTopology.VanKampen
open scoped unitInterval
open Set
variable {X Y W Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
variable {x y z w : X} {a b c d : Y}

scoped notation "α⦃" p "⦄" => Path.Homotopic.Quotient.mk p

/-- A path class with a representative in the indicated subspace. -/
def RunsIn (U : Set X) (p : Arrow x y) := ∃ r : Path x y, α⦃r⦄ = p ∧ ∀ t, r t ∈ U

namespace RunsIn
variable {U V : Set X} {p : Arrow x y} {q : Arrow y z}
lemma mk {r : Path x y} (h : ∀ t, r t ∈ U) : RunsIn U α⦃r⦄ := ⟨r, rfl, h⟩
lemma refl (hx : x ∈ U) : RunsIn U (Path.Homotopic.Quotient.refl x) := mk (fun _ => hx)
lemma source (h : RunsIn U p) : x ∈ U := by rw [← h.choose.source]; exact h.choose_spec.2 0
lemma target (h : RunsIn U p) : y ∈ U := by rw [← h.choose.target]; exact h.choose_spec.2 1
lemma comp (h : RunsIn U p) (k : RunsIn U q) : RunsIn U (p ▷ q) := by
  rcases h, k with ⟨⟨r, rfl, h⟩, s, rfl, k⟩
  apply mk (r := r.trans s)
  intro t
  have e := Set.mem_range_self (f := r.trans s) t
  rw [Path.trans_range] at e
  exact Set.union_subset (Set.range_subset_iff.mpr h) (Set.range_subset_iff.mpr k) e
lemma rev (h : RunsIn U p) : RunsIn U p.symm := by
  rcases h with ⟨r, rfl, h⟩; exact mk (r := r.symm) (fun t => h _)
lemma liftable {x y : U} {p : Arrow x.val y.val} (h : RunsIn U p) : ∃ a : Arrow x y, a.map
    (into U) = p := by
  obtain ⟨r, rfl, w⟩ := h
  exact ⟨α⦃restrictPath r U w⦄, rfl⟩
lemma liftable' (hx : x ∈ U) (hy : y ∈ U) (h : RunsIn U p) : ∃ a : Arrow (⟨x, hx⟩ : U) ⟨y, hy⟩,
    a.map (into U) = p := h.liftable
lemma induced {x y : U} (p : Arrow x y) : RunsIn U (p.map (into U)) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact mk (r := p.map (into U).continuous) (fun t => (p t).property)
lemma eq [SimplyConnectedSpace U] {q : Arrow x y} (h : RunsIn U p) (k : RunsIn U q) : p = q := by
  obtain ⟨r, er⟩ := liftable' h.source h.target h
  obtain ⟨s, es⟩ := liftable' h.source h.target k
  rw [← er, ← es, Subsingleton.elim r s]
lemma mono (h : RunsIn U p) (e : U ⊆ V) : RunsIn V p :=
  ⟨h.choose, h.choose_spec.1, fun t => e (h.choose_spec.2 t)⟩
lemma map {V : Set Y} (h : RunsIn U p) {f : C(X, Y)} (e : MapsTo f U V) : RunsIn V (p.map f) := by
  obtain ⟨r, rfl, w⟩ := h; exact mk (r := r.map f.continuous) (fun t => e (w t))
lemma cast (hx : z = x) (hy : w = y) (h : RunsIn U p) : RunsIn U (p.cast hx hy) := by
  subst z w; simpa using h
end RunsIn

-- Note: takes proof arguments only after U.
noncomputable def within (U : Set X) [PathConnectedSpace U] (hx : x ∈ U) (hy : y ∈ U) : Arrow x y :=
  (Transport.normalizedPathClass (⟨x, hx⟩ : U) ⟨y, hy⟩).map (into U)

lemma runs_within (U : Set X) [PathConnectedSpace U] (hx : x ∈ U) (hy : y ∈ U) :
    RunsIn U (within U hx hy) := RunsIn.induced _

lemma within_rev (U : Set X) [SimplyConnectedSpace U] (hx : x ∈ U) (hy : y ∈ U) :
    (within U hx hy).symm = within U hy hx := ((runs_within U hx hy).rev).eq (runs_within ..)
lemma within_join (U : Set X) [SimplyConnectedSpace U] (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    within U hx hy ▷ within U hy hz = within U hx hz := ((runs_within U hx hy).comp (runs_within ..)).eq
  (runs_within U hx hz)
lemma within_same (U : Set X) [PathConnectedSpace U] (hx : x ∈ U) :
    within U hx hx = .refl x := by unfold within; rw [Transport.normalizedPathClass_self, map_refl]; rfl
lemma RunsIn.eq_within {U : Set X} [SimplyConnectedSpace U] {p : Arrow x y} (h : RunsIn U p) :
    p = within U h.source h.target := h.eq (runs_within ..)
lemma within_crop (U V : Set X) [PathConnectedSpace U] [SimplyConnectedSpace V] (h : U ⊆ V)
    (hx : x ∈ U)
    (hy : y ∈ U) : within U hx hy = within V (h hx) (h hy) := ((runs_within ..).mono h).eq (runs_within ..)

/-! Small and large casts. `move p f e e'`: map p then cast endpoints. -/
abbrev mapCast (p : Arrow x y) (f : C(X, Y)) (e : f x = a) (e' : f y = b) : Arrow a b :=
  (p.map f).cast e.symm e'.symm
lemma cast_rev {p : Arrow x y} (ex : z = x) (ey : w = y) : p.symm.cast ey ex =
    (p.cast ex ey).symm := by
  subst z w; simp
lemma cast_join {u : X} (p : Arrow x y) (q : Arrow y z) (ex : w = x) (ey : u = y)
    {v : X} (ez : v = z) : (p ▷ q).cast ex ez = p.cast ex ey ▷ q.cast ey ez := by
  subst w u v; simp
lemma cast_eq {p : Arrow x y} {q : Arrow z w} (ex : z = x) (ey : w = y) :
    p.cast ex ey = q ↔ p = q.cast ex.symm ey.symm := by subst z w; simp
lemma cast_refl (e : x = y) : (Path.Homotopic.Quotient.refl y).cast e e = .refl x := by subst y; simp
lemma mapCast_rfl (p : Arrow x y) (f : C(X, Y)) : mapCast p f rfl rfl = p.map f := by simp [mapCast]
lemma mapCast_rev (p : Arrow x y) (f : C(X, Y)) (e : f x = a) (e' : f y = b) :
    mapCast p.symm f e' e = (mapCast p f e e').symm := by rw [mapCast, map_rev, cast_rev]
lemma mapCast_join (p : Arrow x y) (q : Arrow y z) (f : C(X, Y)) (e : f x = a) (e' : f y = b)
    (e'' : f z = c) :
    mapCast (p ▷ q) f e e'' = mapCast p f e e' ▷ mapCast q f e' e'' := by rw [mapCast, map_trans, cast_join _ _ _ e'.symm]
lemma mapCast_map (p : Arrow x y) (f : C(X, Y)) (g : C(Y, Z)) (e : f x = a) (e' : f y = b) :
    (mapCast p f e e').map g = mapCast p (g.comp f) (congrArg g e) (congrArg g e') := by
  unfold mapCast; rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.map_comp]

lemma mapCast_congr (p : Arrow x y) {f g : C(X, Y)} (h : ∀ x, f x = g x) (e : f x = a)
    (e' : f y = b) :
    mapCast p f e e' = mapCast p g ((h x).symm.trans e) ((h y).symm.trans e') := by
  obtain rfl : g = f := ContinuousMap.ext (fun x => (h x).symm); rfl
lemma mapCast_flows {p : Arrow x y} {U : Set X} {V : Set Y} {f : C(X, Y)} (h : RunsIn U p)
    (hf : MapsTo f U V)
    (e : f x = a) (e' : f y = b) : RunsIn V (mapCast p f e e') := RunsIn.cast _ _ (h.map hf)
lemma map_eq_mapCast {p : Arrow x y} {f g : C(X, Y)} (h : ∀ x, f x = g x) :
    p.map g = mapCast p f (h _) (h _) := by rw [mapCast_congr p h, mapCast_rfl]
lemma mapCast_constant (p : Arrow x x) {f : C(X, Y)} (h : ∀ x, f x = b) : p.map f = .refl (f x) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← Path.Homotopic.Quotient.mk_map]
    exact congrArg (fun P : Path (f x) (f x) => α⦃P⦄) (Path.ext (funext fun t => (h (p t)).trans (h x).symm))

/-! Motion naturality. `homotopy_naturality` is the block square written for path classes. -/
section
open ContinuousMap.Homotopy
lemma homotopy_naturality {f g : C(X, Y)} (F : f.Homotopy g) (p : Arrow x y) :
    p.map f ▷ α⦃F.evalAt y⦄ = α⦃F.evalAt x⦄ ▷ p.map g := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt F p)
end

abbrev prodPathClass (p : Arrow x y) (q : Arrow a b) : Arrow (x, a) (y, b) := Path.Homotopic.prod p q

theorem prodPathClass_left (p : Arrow x y) (q : Arrow a b) : (prodPathClass p q).map .fst = p :=
  Path.Homotopic.projLeft_prod ..
theorem prodPathClass_right (p : Arrow x y) (q : Arrow a b) : (prodPathClass p q).map .snd = q :=
  Path.Homotopic.projRight_prod ..
theorem prodPathClass_join (p : Arrow x y) (q : Arrow a b) (u : Arrow y z) (v : Arrow b c) :
    prodPathClass p q ▷ prodPathClass u v = prodPathClass (p ▷ u) (q ▷ v) := Path.Homotopic.comp_prod_eq_prod_comp ..
theorem prodPathClass_split_right (p : Arrow x y) (q : Arrow a b) :
    prodPathClass p q = prodPathClass p (.refl a) ▷ prodPathClass (.refl y) q := by rw [prodPathClass_join]; simp
theorem prodPathClass_split_left (p : Arrow x y) (q : Arrow a b) :
    prodPathClass p q = prodPathClass (.refl x) q ▷ prodPathClass p (.refl b) := by rw [prodPathClass_join]; simp

-- Move a whole loop group on base choices.
noncomputable def changeBasepoint (p : Arrow x y) : Loops X y ≃* Loops X x where
  toFun u := toLoop (p ▷ toPathClass u ▷ p.symm)
  invFun u := toLoop (p.symm ▷ toPathClass u ▷ p)
  left_inv u := toPathClass_injective y (by simp)
  right_inv u := toPathClass_injective x (by simp)
  map_mul' u v := toPathClass_injective x (by simp only [toPathClass_mul, toPathClass_toLoop]; simp)

lemma toPathClass_changeBasepoint (p : Arrow x y) (u) : toPathClass
    (changeBasepoint p u) = p ▷ toPathClass u ▷ p.symm := rfl
lemma mapBasedLoops_changeBasepoint (f : C(X, Y)) (p : Arrow x y) (u) :
    mapLoops f x (changeBasepoint p u) = changeBasepoint (p.map f) (mapLoops f y u) := by apply toPathClass_injective; simp [toPathClass_changeBasepoint]
lemma changeBasepoint_join (p : Arrow x y) (q : Arrow y z) (u) : changeBasepoint p
    (changeBasepoint q u) = changeBasepoint (p ▷ q) u := by
  apply toPathClass_injective; simp [toPathClass_changeBasepoint]
lemma changeBasepoint_refl (x : X) (u) : changeBasepoint
    (.refl x) u = u := by apply toPathClass_injective; simp [toPathClass_changeBasepoint]
lemma changeBasepoint_mapBasedLoops (p : Arrow a b) (f : C(X, Y)) (q : Arrow b (f x)) (u) :
    changeBasepoint p (mapBasedLoops f q u) = mapBasedLoops f (p ▷ q) u := by apply toPathClass_injective; simp [toPathClass_changeBasepoint]
lemma changeBasepoint_mapLoops {f : C(X, Y)} (p : Arrow a (f x)) (u) : changeBasepoint p
    (mapLoops f x u) = mapBasedLoops f p u := by
  apply toPathClass_injective; simp [toPathClass_changeBasepoint]

end AlgebraicTopology.VanKampen

end

end OAI
