module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.MalletHead
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.OpDelta

/-!
# Natural mallet heads

From strictly natural slot cochain maps to pooled DC. This approach avoids
monicity requirements on arbitrary intermediate models when checking
compatibility with connecting maps.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Function Studio DC
open scoped ENNReal

variable {Ω : Type} {u : Ultrafilter Ω} {E : Ω → Point} {w : Ω → ℝ≥0∞} {κ : Ω → Cardinal.{0}}
  (T : Point.Transfer E u w κ)

namespace Point.Transfer
variable {X Y Z : ∀ n, DC (E n).R}

abbrev singleDC (X : ∀ n, DC (E n).R) :=
  T.dc (fun n (_ : Unit) => X n)

abbrev singleMap (f : ∀ n, X n ⟶d Y n) :
    T.singleDC X ⟶d T.singleDC Y :=
  T.dcMap (fun n _ => f n)

def singleH (X : ∀ n, DC (E n).R) (i : ℤ) :
    (T.singleDC X).H i ≃ₗ[T.target.R] T.Obj (fun n => (X n).H i) :=
  (T.dcH _ i).trans (LinearEquiv.ofBijective _ (T.pickLane_bijective _ (fun _ => ())))

theorem singleH_eq (X : ∀ n, DC (E n).R) (i) (x) :
    T.singleH X i x = T.pickLane _ (fun _ => ()) (T.dcH _ i x) := rfl

theorem single_map_H (f : ∀ n, X n ⟶d Y n) (i) (x) :
    T.singleH Y i ((T.singleMap f).H i x) =
      T.lin (fun n => (f n).H i) (T.singleH X i x) := by
  rw [singleH_eq, singleH_eq, singleMap, dcMap_H]
  generalize T.dcH _ _ x = z
  apply T.ext
  let j : Ω → Unit := fun _ => ()
  let h (n : Ω) := (f n).H i
  let k (n : Ω) (_ : Unit) := h n
  change ∀ᶠ ω in T.env, T.rep (T.pickLane _ j (T.flock k z)) ω =
      T.rep (T.lin h (T.pickLane _ j z)) ω
  filter_upwards [T.rep_lin h (T.pickLane _ j z), T.rep_pickLane _ j (T.flock k z),
    T.rep_flock k z, T.rep_pickLane _ j z] with ω a b c d
  rw [a, b, c, d]

theorem rep_single_cls (i) {x : T.singleDC X} (hx : (T.singleDC X).d x = 0) :
    ∀ᶠ ω in T.env, T.rep (T.singleH X i ((T.singleDC X).cls i x)) ω =
      (X _).cls i (T.rep x ω ()) := by
  rw [singleH_eq]
  filter_upwards [T.rep_pickLane _ (fun _ => ()) (T.dcH _ i ((T.singleDC X).cls i x)),
    T.rep_dcH_cls _ i hx] with ω a b
  rw [a, b]

variable {A B C : DC T.target.R}

def tap (p : A ⟶d T.singleDC X) (i : ℤ) :
    A.H i →ₗ[T.target.R] T.Obj (fun n => (X n).H i) :=
  (T.singleH X i).toLinearMap.comp (p.H i)

theorem tap_comp (p : A ⟶d T.singleDC X) (g : ∀ n, X n ⟶d Y n) (i) (x) :
    T.tap ((T.singleMap g).comp p) i x =
      T.lin (fun n => (g n).H i) (T.singleH X i (p.H i x)) := by
  simp only [tap, LinearMap.comp_apply, LinearEquiv.coe_coe, Hom.comp_H, single_map_H]

theorem tap_square {p : A ⟶d T.singleDC X} {q : B ⟶d T.singleDC Y}
    {f : A ⟶d B} {g : ∀ n, X n ⟶d Y n} (h : (T.singleMap g).comp p = q.comp f) (i) (x) :
    T.lin (fun n => (g n).H i) (T.tap p i x) = T.tap q i (f.H i x) := by
  simp only [tap, LinearMap.comp_apply, LinearEquiv.coe_coe, ← single_map_H]
  rw [← LinearMap.comp_apply, ← Hom.comp_H, h, Hom.comp_H]; rfl

private theorem rep_single_pair (f : ∀ n, X n ⟶d Y n)
    {g : A ⟶d B} {p : A ⟶d T.singleDC X} {q : B ⟶d T.singleDC Y}
    (h : (T.singleMap f).comp p = q.comp g)
    {x} {i} (hx : A.p i x = x) :
    ∀ᶠ ω in T.env, (X _).p i (T.rep (p.f x) ω ()) = T.rep (p.f x) ω () ∧
      (X _).d (T.rep (p.f x) ω ()) = T.rep (p.f (A.d x)) ω () ∧
      (f _).f (T.rep (p.f x) ω ()) = T.rep (q.f (g.f x)) ω () := by
  have m : (T.dcMap (fun n (_ : Unit) => f n)).f (p.f x) = q.f (g.f x) :=
    congrArg (fun r => r.f x) h
  filter_upwards [T.rep_dcMap (fun n (_ : Unit) => f n) (p.f x), T.rep_dc_p _ i (p.f x),
    T.rep_dc_d _ (p.f x)] with ω a b c
  rw [← b, Hom.p_f, hx, ← c, Hom.d_f, ← a, m]
  simp only [and_self]

private theorem rep_tap_cls (p : A ⟶d T.singleDC X) (i) {x} (hx : A.d x = 0) :
    ∀ᶠ ω in T.env, T.rep (T.tap p i (A.cls i x)) ω =
      (X _).cls i (T.rep (p.f x) ω ()) := by
  simp only [tap, LinearMap.comp_apply, LinearEquiv.coe_coe, p.H_cls i hx]
  exact T.rep_single_cls _ (by rw [Hom.d_f, hx, map_zero])

-- Short pair calculation, as in `Bridge.repH_δ_local`.
theorem tap_δ
    (p : A ⟶d T.singleDC X) (q : B ⟶d T.singleDC Y) (r : C ⟶d T.singleDC Z)
    {f : A ⟶d B} {g : B ⟶d C} (s : Short f g)
    {a : ∀ n, X n ⟶d Y n} {b : ∀ n, Y n ⟶d Z n} (t : ∀ n, Short (a n) (b n))
    (h : (T.singleMap a).comp p = q.comp f) (k : (T.singleMap b).comp q = r.comp g)
    (i j) (e : i + 1 = j) (x) :
    T.lin (fun n => (t n).δ i j e) (T.tap r i x) = T.tap p j (s.δ i j e x) := by
  apply T.ext
  obtain ⟨x, y, hx, hy, xy, rfl⟩ := s.exists_pair i j e x
  have dx : A.d x = 0 := s.cycle hx (by rw [xy, dd])
  have dy : C.d (g.f y) = 0 := by rw [g.d_f, ← xy, s.zero hx]
  filter_upwards [T.rep_lin (fun n => (t n).δ i j e) (T.tap r i (C.cls i (g.f y))),
    T.rep_tap_cls r i dy, T.rep_tap_cls p j dx, T.rep_single_pair a h hx,
    T.rep_single_pair b k hy] with ω hl hz hw hpx hpy
  rw [hl, hz, s.δ_cls i j e hx hy xy, hw, ← hpy.2.2]
  exact (t _).δ_cls i j e hpx.1 hpy.1 (by rw [hpx.2.2, hpy.2.1, xy])

theorem single_square {W : ∀ n, DC (E n).R}
    {f : ∀ n, X n ⟶d Y n} {g : ∀ n, X n ⟶d Z n}
    {r : ∀ n, Y n ⟶d W n} {s : ∀ n, Z n ⟶d W n}
    (h : ∀ n, (r n).comp (f n) = (s n).comp (g n)) :
    (T.singleMap r).comp (T.singleMap f) = (T.singleMap s).comp (T.singleMap g) := by
  simp only [singleMap, ← dcMap_comp, h]

theorem twin_lin_bij {M N : Ω → Type}
    [∀ n, AddCommGroup (M n)] [∀ n, AddCommGroup (N n)]
    [∀ n, Module (E n).R (M n)] [∀ n, Module (E n).R (N n)]
    (f : Bool → ∀ n, M n →ₗ[(E n).R] N n)
    (h : ∀ n, Bijective (LinearMap.pi fun b => f b n)) :
    Bijective fun x b => T.lin (f b) x := by
  constructor
  · intro x y e
    apply T.ext
    filter_upwards [eventually_all.mpr (fun b => T.rep_lin (f b) x),
      eventually_all.mpr (fun b => T.rep_lin (f b) y)] with ω a c
    refine (h _).1 (funext fun b => ?_)
    have e' : T.lin (f b) x = T.lin (f b) y := congrFun e b
    rw [LinearMap.pi_apply, LinearMap.pi_apply, ← a, ← c, e']
  · intro y
    let e n := LinearEquiv.ofBijective _ (h n)
    let k (n : Ω) : N n × N n →ₗ[(E n).R] (Bool → N n) :=
      LinearMap.pi (fun b => if b then LinearMap.snd .. else LinearMap.fst ..)
    let g n := (e n).symm.toLinearMap.comp (k n)
    have hg (b n z) : f b n (g n z) = k n z b :=
      congrFun ((e n).apply_symm_apply (k n z)) b
    exact Exists.intro (T.lin g (T.pair (y false) (y true))) (by
      funext b
      apply T.ext
      filter_upwards [T.rep_lin (f b) (T.lin g (T.pair (y false) (y true))),
        T.rep_lin g (T.pair (y false) (y true)), T.rep_pair (y false) (y true)] with ω a c d
      rw [a, c, d, hg]
      cases b <;> rfl)

end Point.Transfer
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace D1

/-- Mallet cochain data for one tooth. -/
structure Club (L : Fabric T.target.R (Paint K)) (P : ∀ n, Fabric (E n).R (Paint K)) where
  map (J d) : L.slot J d ⟶d T.singleDC (fun n => (P n).slot J d)
  up {J} : Bits J → ∀ {d e} (h : d ≤ e),
    (T.singleMap (fun n => (P n).up J h)).comp (map J d) = (map J e).comp (L.up J h)
  res {J N} (h : J ⊆ N) : Bits N → ∀ d,
    (T.singleMap (fun n => (P n).res h d)).comp (map J d) = (map N d).comp (L.res h d)

namespace Club

variable {T}
variable {L : Fabric T.target.R (Paint K)}
variable {P Q : ∀ n, Fabric (E n).R (Paint K)}

def mallet (c : Bool → Club T L P) : Mallet T L P :=
  ⟨fun J d j => LinearMap.pi fun b => T.tap ((c b).map J d) j⟩

private theorem bits {J : Set (Paint K)} {a} (h : Hits J a) : Bits J := by
  cases h with
  | forest h _ =>
    have b := Bits.forest h
    exact ⟨b.1.subset (Set.subset_insert _ _), fun _ k => b.2 _ (Set.mem_insert_of_mem _ k)⟩
  | apart _ e _ _ _ _ =>
    refine ⟨Set.finite_singleton _, ?_⟩
    rintro x rfl
    exact seam_nonneg e.le

theorem aligned (c : Bool → Club T L P) : (mallet c).Aligned where
  grow b _ _ h j x := funext fun i => T.tap_square ((c i).up b h) j x
  inlay h b d j x := funext fun i => T.tap_square ((c i).res h b d) j x
  delta hit l p d v := funext fun i =>
    T.tap_δ _ _ _ (l.short d) (fun n => (p n).short d)
      ((c i).up (bits hit) _) ((c i).res _ ((bits hit).insert l.nonneg) _) 0 1 rfl v

def post (c : Club T L Q) (f : ∀ n, (Q n).Op (P n) ∅ 0) : Club T L P where
  map J d := (T.singleMap (fun n => (f n).every J d)).comp (c.map J d)
  up b _ _ h := by
    rw [Hom.comp_assoc, ← c.up b h, ← Hom.comp_assoc, ← Hom.comp_assoc]
    congr 1
    refine T.single_square (fun n => ?_)
    ext x
    exact ((f n).every_up _ _ x).symm
  res h b d := by
    rw [Hom.comp_assoc, ← c.res h b d, ← Hom.comp_assoc, ← Hom.comp_assoc]
    congr 1
    refine T.single_square (fun n => ?_)
    ext x
    exact ((f n).every_res _ _ x).symm

variable (c : Club T L Q) (s : ∀ n, (P n).Spokes (Q n) Bool)

abbrev strike : Mallet T L P :=
  mallet (fun b => c.post (fun n => (s n).proj b))

private theorem strike_fac (J d j) :
    ∃ g, Bijective g ∧
      ⇑((c.strike s).head J d j) = g ∘ (c.map J d).H j := by
  let proj b n := ((s n).proj b).every J d
  let f b n := (proj b n).H j
  let e := T.singleH (fun n => (Q n).slot J d) j
  refine ⟨_, (T.twin_lin_bij f (fun n => (s n).H_bij J d j)).comp e.bijective, ?_⟩
  funext x b
  exact T.tap_comp (c.map J d) (proj b) j x
theorem strike_inj (J d j) (h : Injective ((c.map J d).H j)) :
    Injective ((c.strike s).head J d j) := by
  obtain ⟨g, bij, e⟩ := c.strike_fac s J d j
  rw [e]
  exact bij.1.comp h

theorem strike_surj (J d j) (h : Surjective ((c.map J d).H j)) :
    Surjective ((c.strike s).head J d j) := by
  obtain ⟨g, bij, e⟩ := c.strike_fac s J d j
  rw [e]
  exact bij.2.comp h

end Club
end D1
end OAI.NumberTheory.Langlands.BlochKato.TP
