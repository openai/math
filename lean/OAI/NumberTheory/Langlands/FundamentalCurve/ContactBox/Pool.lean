module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Place
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Glimmer
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Outer sampling: glimmers and rays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open Set Filter

/-- Ultrafilter adding rays and taking a common thin limit. -/
structure Pool (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] where
  ι : Type
  U : UFrame ι
  [ci : U.CI]
  set : ι → Finset (Ray K)
  dot : ι → Glimmer K
  full (r) : ∀ᶠ n in U.f, r ∈ set n
  thin : Tendsto dot U.f (dim K)

attribute [instance] Pool.ci

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]

lemma Pool.exists_pool [T2Space K] [SecondCountableTopology K] : Nonempty (Pool K) := by
  classical
  let f : Filter (Finset (Ray K) × Glimmer K × ℕ) := atTop ×ˢ dim K ×ˢ atTop
  let U : UFrame _ := ⟨Ultrafilter.of f⟩
  have h : U.f ≤ f := Ultrafilter.of_le f
  let : U.CI := ⟨_, (tendsto_snd.comp tendsto_snd).mono_left h⟩
  exact ⟨⟨_, U, Prod.fst, fun n => n.2.1, fun r =>
    (tendsto_fst.mono_left h).eventually (by
      filter_upwards [eventually_ge_atTop ({r} : Finset _)] with s hs
      exact hs (Finset.mem_singleton_self _)),
    (tendsto_fst.comp tendsto_snd).mono_left h⟩⟩

omit [CompactSpace K] in
lemma Ray.turn_inj (a b : TimeGroup K) : Function.Injective (fun (r : Ray K) => r.turn a b) := by
  have e (r : Ray K) : (r.turn a b).turn a⁻¹ b⁻¹ = r := by
    cases r; simp [Ray.turn]; ext; simp
  exact Function.LeftInverse.injective (g := fun (r : Ray K) => r.turn a⁻¹ b⁻¹) e

omit [CompactSpace K] in
@[simp] lemma Ray.turn_one (r : Ray K) : r.turn 1 1 = r := by
  cases r; simp [Ray.turn]; ext; simp

namespace Pool

variable (P : Pool K)

/-- Allowed finite ray sets; if `b` positive, include a spare of width `b`. -/
structure Layout where
  rays : P.ι → Finset (Ray K)
  contains (n) : P.set n ⊆ rays n
  b : ℝ

def base (b : ℝ := 0) : P.Layout := ⟨P.set, fun _ => le_rfl, b⟩

namespace Layout
variable {P} (M : P.Layout) (I : Type) (n : P.ι)

abbrev D := I × I × ↥(M.rays n)
abbrev C := (M.D I n) ⊕ PLift (0 < M.b)

open Classical in
def tray [Fintype I] : Tray K I where
  D := M.D I n
  C := M.C I n
  finC := Fintype.ofFinite _
  deck := ⟨Prod.fst, fun d => d.2.1, .inl,
    fun d => (P.dot n).val.right d.2.2.val.foot, fun d => d.2.2.val.tip⟩
  v := ⟨Sum.elim (fun d => ⟨0,(P.dot n).val.mass + d.2.2.val.tip.mass⟩)
    (fun _ => ⟨0,M.b⟩), by
      rintro (d|p)
      · exact add_pos_of_pos_of_nonneg (P.dot n).pos (Profile.mass_nonneg _)
      · exact p.down⟩
  well := ⟨fun d => by simpa using (P.dot n).pos, fun d => by simp [Light.mass_right,Magazine.size]⟩

variable {I} [Fintype I]

def chip (h : 0 < M.b) : (M.tray I n).C := Sum.inr ⟨h⟩

lemma chip_free (h) : M.chip n h ∉ range (M.tray I n).c :=
  fun ⟨_,e⟩ => Sum.inl_ne_inr e

lemma chip_width (h) : (M.tray I n).v (M.chip n h) = M.b := rfl

open Classical in
def idx (i j : I) (r : Ray K) (n : P.ι) : Option (M.tray I n).D :=
  if h : r ∈ M.rays n then some (i,j,⟨r,h⟩) else none

/-- Eventual readings of any index. -/
structure Entry (i j : I) (r : Ray K) (d : (M.tray I n).D) : Prop where
  val : M.idx i j r n = some d
  src : (M.tray I n).deck.i d = i
  tgt : (M.tray I n).deck.j d = j
  A : (M.tray I n).deck.A d = (P.dot n).val.right r.foot
  F : (M.tray I n).deck.F d = r.tip

lemma entry {i j : I} {r : Ray K} {d} (e : M.idx i j r n = some d) :
    M.Entry n i j r d := by
  unfold idx at e
  split at e
  · cases e
    exact ⟨dite_eq_left ‹_›,rfl,rfl,rfl,rfl⟩
  · cases e

lemma entries (i j : I) (r) : ∀ᶠ n in P.U.f, ∃ d, M.Entry n i j r d := by
  filter_upwards [P.full r] with n hn
  exact ⟨_, M.entry n (dite_eq_left (M.contains n hn))⟩

variable {J : Type} [Fintype J]

/-- Inclusion of turns of every base ray. -/
def Takes (a : I → TimeGroup K) : Prop :=
  ∀ n i j, ∀ r ∈ P.set n, r.turn (a i) (a j) ∈ M.rays n

omit [Fintype I] in
lemma takes_one : M.Takes (1 : I → TimeGroup K) :=
  fun n _ _ r h => by simpa using M.contains n h

variable {a : I → TimeGroup K} (f : I ↪ J) (h : M.Takes a)

def go (f : I ↪ J) (h : M.Takes a) (n : P.ι) :
    ((P.base 0).tray I n).D ↪ (M.tray J n).D where
  toFun d := (f d.1, f d.2.1, ⟨_,h n d.1 d.2.1 _ d.2.2.2⟩)
  inj' := by
    rintro ⟨i,j,r⟩ ⟨k,l,s⟩ e
    obtain rfl : i = k := f.injective (congrArg Prod.fst e)
    obtain rfl : j = l := f.injective (congrArg (fun d => d.2.1) e)
    obtain rfl : r = s := Subtype.ext (Ray.turn_inj (a i) (a j)
      (congrArg (fun d => d.2.2.1) e))
    rfl

lemma no_chip (p : PLift ((0:ℝ) < 0)) : False := (lt_irrefl _ p.down)

def route (f : I ↪ J) (h : M.Takes a) (n : P.ι) :
    ((P.base 0).tray I n).Route (M.tray J n) f a where
  step := M.go f h n
  g :=
    { toFun := Sum.elim (fun d => Sum.inl (M.go f h n d))
        (fun p => (no_chip p).elim)
      inj' := by
        rintro (d | p)
        · rintro (e | p)
          · exact fun he => congrArg _ ((M.go f h n).injective (Sum.inl.inj he))
          · exact (no_chip p).elim
        · exact (no_chip p).elim }
  cartridge := by
    rintro (d | p)
    · change Cartridge.mk _ (_ + (Light.right _ _).mass) = _
      rw [Light.mass_right]; rfl
    · exact (no_chip p).elim
  chip _ := rfl
  fresh := by
    rintro e he ⟨d | p,eq⟩
    · exact he ⟨d, Sum.inl.inj eq⟩
    · exact no_chip p
  src _ := rfl
  tgt _ := rfl
  entry d := by
    change Light.right _ (_ * _) = (Light.right _ _).right _
    ext; simp [mul_assoc]; rfl
  exit _ := rfl

lemma chip_fresh (hb) :
    M.chip n hb ∉ range (M.route f h n).g := by
  rintro ⟨d | p,e⟩
  · exact Sum.inl_ne_inr e
  · exact no_chip p

lemma route_idx (i j : I) (r : Ray K) :
    ∀ᶠ n in P.U.f, M.idx (f i) (f j) (r.turn (a i) (a j)) n =
        ((P.base 0).idx i j r n).map (M.route f h n).step := by
  filter_upwards [P.full r] with n hn
  rw [idx,idx,dite_eq_left (h n i j _ hn),dite_eq_left (show r ∈ (P.base 0).rays n from hn)]
  rfl

lemma route_one (i j : I) (r) :
    ∀ᶠ n in P.U.f, M.idx (f i) (f j) r n =
        ((P.base 0).idx i j r n).map (M.route f M.takes_one n).step := by
  simpa using M.route_idx f M.takes_one i j r

lemma routes {I' : Type} [Fintype I'] {b : I' → TimeGroup K} (f' : I' ↪ J)
    (h' : M.Takes b) (dis : Disjoint (range f) (range f')) :
    Disjoint (range (M.route f h n).g) (range (M.route f' h' n).g) := by
  rw [Set.disjoint_left]
  rintro _ ⟨d | p,rfl⟩
  · rintro ⟨e | p,eq⟩
    · exact Set.disjoint_left.mp dis (mem_range_self d.1) ⟨e.1,congrArg Prod.fst (Sum.inl.inj eq)⟩
    · exact no_chip p
  · exact (no_chip p).elim

end Layout

lemma broaden {I : Type} [Fintype I] (a : I → TimeGroup K) :
    ∃ M : P.Layout, M.Takes a := by
  classical
  let r (n) := Finset.univ.biUnion fun ij : I × I =>
    (P.set n).image fun x => x.turn (a ij.1) (a ij.2)
  exact ⟨⟨fun n => P.set n ∪ r n, fun _ => Finset.subset_union_left, 0⟩,
    fun _ i j _ hx => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,Finset.mem_image_of_mem _ hx⟩)⟩

end Pool

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
